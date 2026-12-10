let theorem_formula ?(records = []) ?(sums = []) functions (theorem : Syntax.theorem) proposition =
  let rec unused_name suffix =
    let name = "proof_subject_" ^ string_of_int suffix in
    if
      List.exists (fun f -> f.Syntax.name = name) functions
      || List.exists (fun (r : Syntax.record_decl) -> r.record_name = name) records
      || List.exists
           (fun (d : Syntax.sum_decl) -> d.sum_name = name || List.mem_assoc name d.variants)
           sums
    then unused_name (suffix + 1)
    else name
  in
  let name = unused_name 0 in
  let formula =
    {
      Syntax.name;
      type_parameters = [];
      instances = [];
      dimensions = theorem.dimensions;
      parameters = theorem.parameters;
      result = "proof_result";
      result_type = Syntax.Scalar Syntax.Bool;
      witness = None;
      requires = [];
      ensures = [];
      total = false;
      effects = [];
      span = theorem.span;
      body = [ { Syntax.statement = Syntax.Return proposition; span = theorem.span } ];
    }
  in
  let checked = Core.check (Syntax.program ~records ~sums (functions @ [ formula ]) []) in
  let fn = List.find (fun fn -> fn.Core.source.name = name) (Core.functions checked) in
  match fn.body with [ { operation = Core.Return term; _ } ] -> term | _ -> assert false

let check (syntax : Syntax.program) =
  let checked = Core.check syntax in
  let names = Hashtbl.create 16 in
  List.iter
    (fun (theorem : Syntax.theorem) ->
      if Hashtbl.mem names theorem.theorem_name then
        Diagnostic.error theorem.span "duplicate theorem %s" theorem.theorem_name;
      Hashtbl.add names theorem.theorem_name ();
      ignore
        (theorem_formula ~records:syntax.records ~sums:syntax.sums syntax.functions theorem
           theorem.proposition);
      let previous = ref theorem.first in
      List.iter
        (fun (step : Syntax.proof_step) ->
          ignore
            (theorem_formula ~records:syntax.records ~sums:syntax.sums syntax.functions theorem
               (Syntax.expr step.span (Syntax.Binary (step.relation, !previous, step.term))));
          previous := step.term)
        theorem.steps)
    syntax.theorems;
  checked

let parse_and_check ~file source = check (Modules.load_source ~file source)
