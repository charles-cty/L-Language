let theorem_declaration (theorem : Syntax.theorem) =
  {
    Syntax.name = theorem.theorem_name;
    type_parameters = theorem.type_parameters;
    instances = [];
    dimensions = theorem.dimensions;
    parameters = theorem.parameters;
    result = "proof_result";
    result_type = Syntax.Scalar Syntax.Bool;
    witness = None;
    requires = [];
    ensures = [];
    operation_conditions = [];
    total = false;
    effects = [];
    effect_tail = None;
    bounds = [];
    provider = None;
    row_parameters = [];
    effects_explicit = true;
    span = theorem.span;
    body = [ { Syntax.statement = Syntax.Return theorem.proposition; span = theorem.span } ];
  }

let theorem_environment ?context ?(records = []) ?(sums = []) ?(theorems = [])
    ?(result_type = Syntax.Scalar Syntax.Bool) ?(discard = false) functions
    (theorem : Syntax.theorem) proposition =
  let rec unused_name suffix =
    let name = "proof_subject_" ^ string_of_int suffix in
    if
      List.exists (fun f -> f.Syntax.name = name) functions
      || List.exists (fun (t : Syntax.theorem) -> t.theorem_name = name) theorems
      || List.exists (fun (r : Syntax.record_decl) -> r.record_name = name) records
      || List.exists
           (fun (d : Syntax.sum_decl) -> d.sum_name = name || List.mem_assoc name d.variants)
           sums
    then unused_name (suffix + 1)
    else name
  in
  let formula =
    {
      (theorem_declaration theorem) with
      Syntax.name = unused_name 0;
      total = true;
      result_type = (if discard then Syntax.Scalar Syntax.Unit else result_type);
      body =
        ([
           {
             Syntax.statement =
               (if discard then Syntax.Eval proposition else Syntax.Return proposition);
             span = theorem.span;
           };
         ]
        @
        if discard then
          [
            {
              Syntax.statement = Syntax.Return (Syntax.expr theorem.span (Syntax.Tuple []));
              span = theorem.span;
            };
          ]
        else []);
    }
  in
  let effects =
    Option.fold ~none:[]
      ~some:(fun (context : Syntax.program) -> context.effect_declarations)
      context
  in
  let program = Syntax.program ~effects ~records ~sums (functions @ [ formula ]) theorems in
  let program =
    match context with
    | None -> program
    | Some (context : Syntax.program) ->
        let origin =
          Option.fold ~none:[]
            ~some:(fun owner -> [ (formula.name, owner) ])
            (List.assoc_opt theorem.theorem_name context.module_origins)
        in
        {
          program with
          protocols = context.protocols;
          module_interfaces = context.module_interfaces;
          module_origins = origin @ context.module_origins;
          module_exports = context.module_exports;
          assumptions = context.assumptions;
          externals = context.externals;
          models = formula.name :: context.models;
          abstract_types = context.abstract_types;
        }
  in
  let checked = Core.check program in
  let fn = List.find (fun fn -> fn.Core.source.name = formula.name) (Core.functions checked) in
  let term =
    match fn.body with
    | { operation = Core.Return term | Core.Eval term; _ } :: _ -> term
    | _ -> assert false
  in
  (checked, term)

let theorem_formula ?context ?records ?sums ?theorems functions theorem proposition =
  snd (theorem_environment ?context ?records ?sums ?theorems functions theorem proposition)

let theorem_application ?context ?records ?sums ~theorems functions theorem target arguments =
  let application = Syntax.expr theorem.Syntax.span (Syntax.TheoremApply (target, arguments)) in
  let checked, term =
    theorem_environment ?context ?records ?sums ~theorems functions theorem application
  in
  Core.proof_application checked term

let check (syntax : Syntax.program) =
  let checked = Core.check syntax in
  let names = Hashtbl.create 16 in
  List.iter
    (fun (theorem : Syntax.theorem) -> Hashtbl.add names theorem.theorem_name ())
    syntax.theorems;
  List.iter
    (fun (theorem : Syntax.theorem) ->
      let typed =
        theorem_formula ~context:syntax ~records:syntax.records ~sums:syntax.sums
          ~theorems:syntax.theorems syntax.functions theorem
      in
      let formula expression =
        let term = typed expression in
        if term.Core.typ <> Core.Scalar Syntax.Bool then
          Diagnostic.error expression.Syntax.span "proof claim must be Bool"
      in
      let reference (r : Syntax.proof_reference) =
        if not (Option.is_some (Proof_rule.builtin r.lemma) || Hashtbl.mem names r.lemma) then
          Diagnostic.error r.at "unknown proof rule or theorem %s" r.lemma;
        if r.lemma = "induction" && not (Hashtbl.mem names r.lemma) then
          Option.iter
            (List.iter (fun argument ->
                 ignore
                   (theorem_environment ~context:syntax ~records:syntax.records ~sums:syntax.sums
                      ~theorems:syntax.theorems ~discard:true syntax.functions theorem argument)))
            r.arguments
        else if Option.is_some (Proof_rule.builtin r.lemma) && not (Hashtbl.mem names r.lemma) then (
          if r.arguments <> None then
            Diagnostic.error r.at "builtin proof rule %s takes no arguments" r.lemma)
        else
          Option.iter
            (fun arguments ->
              ignore
                (theorem_application ~context:syntax ~records:syntax.records ~sums:syntax.sums
                   ~theorems:syntax.theorems syntax.functions theorem r.lemma arguments))
            r.arguments
      in
      formula theorem.proposition;
      let rec proof commands =
        List.iter
          (function
            | Syntax.Assume claim -> formula claim
            | Syntax.Subproof (claim, body) ->
                formula claim;
                proof body
            | Syntax.Witness value ->
                ignore
                  (theorem_environment ~context:syntax ~records:syntax.records ~sums:syntax.sums
                     ~theorems:syntax.theorems ~discard:true syntax.functions theorem value)
            | Syntax.Cases (condition, yes, no) ->
                formula condition;
                proof yes;
                proof no
            | Syntax.Generalize (names, command, at) ->
                List.iter
                  (fun name ->
                    if not (List.mem_assoc name theorem.parameters) then
                      Diagnostic.error at "generalization requires a value parameter")
                  names;
                proof [ command ]
            | Syntax.SuggestInduction _ -> ()
            | Syntax.Induct (names, body, at) ->
                let is_nat name =
                  List.assoc_opt name theorem.parameters = Some (Syntax.Scalar Syntax.Nat)
                in
                (match Syntax.induction_kind ~is_nat names body with
                | Natural ->
                    if not (is_nat (List.hd names)) then
                      Diagnostic.error at "induction needs a Nat value parameter"
                | Vector_family ->
                    if
                      names = []
                      || List.length (List.sort_uniq String.compare names) <> List.length names
                    then
                      Diagnostic.error at "array induction needs distinct vector value parameters";
                    List.iter
                      (fun name ->
                        match List.assoc_opt name theorem.parameters with
                        | Some (Syntax.Array (_, [ _ ]) | Syntax.Bytes) -> ()
                        | _ -> Diagnostic.error at "array induction needs a vector value parameter")
                      names);
                Syntax.iter_branches proof body
            | Syntax.Have (claim, r) | Syntax.Show (claim, r) ->
                formula claim;
                reference r
            | Syntax.Calc (first, steps) ->
                let previous = ref first in
                List.iter
                  (fun (step : Syntax.proof_step) ->
                    formula
                      (Syntax.expr step.span (Syntax.Binary (step.relation, !previous, step.term)));
                    reference step.reference;
                    previous := step.term)
                  steps)
          commands
      in
      proof theorem.proof)
    syntax.theorems;
  checked

let parse_and_check ~file source = check (Modules.load_source ~file source)
