open Diagnostic
open Syntax

type resolver = {
  lookup_name : span -> string -> string;
  record_type_count : string -> int option;
  lookup_proof : span -> string -> string;
}

(* Resolve names on the source AST. Local bindings always take precedence over
   unqualified declarations. Qualified aliases name only declared exports. *)
let rec expression resolve bound (e : expr) =
  let recurse = expression resolve bound in
  let node =
    match e.node with
    | Name name ->
        Name
          (match List.assoc_opt name bound with
          | Some name -> name
          | None -> resolve.lookup_name e.span name)
    | Number _ | StringLiteral _ | Boolean _ -> e.node
    | Vector xs -> Vector (List.map recurse xs)
    | Tuple xs -> Tuple (List.map recurse xs)
    | Call (f, args) -> Call (recurse f, List.map recurse args)
    | Index (x, i) -> Index (recurse x, recurse i)
    | Unary (op, x) -> Unary (op, recurse x)
    | Binary (op, a, b) -> Binary (op, recurse a, recurse b)
    | If (c, a, b) -> If (recurse c, recurse a, recurse b)
    | Lambda (ps, body) ->
        let ps = List.map (fun (name, t) -> (name, typ resolve bound t)) ps in
        Lambda (ps, expression resolve (List.map (fun (n, _) -> (n, n)) ps @ bound) body)
    | Quantify (q, name, domain, body) ->
        Quantify (q, name, recurse domain, expression resolve ((name, name) :: bound) body)
    | Old x -> Old (recurse x)
    | Perform (instance, op, args) ->
        Perform
          (Option.value (List.assoc_opt instance bound) ~default:instance, op, List.map recurse args)
    | Handle (instance, kind, arguments, body, result, returned, clauses) ->
        let add name = (name, name) :: bound in
        Handle
          ( instance,
            (if kind = "Reader" || kind = "Fail" then kind else resolve.lookup_name e.span kind),
            List.map (typ resolve bound) arguments,
            expression resolve (add instance) body,
            result,
            expression resolve (add result) returned,
            List.map
              (fun (operation, argument, clause, abortive) ->
                ( operation,
                  argument,
                  expression resolve
                    (match argument with None -> bound | Some name -> add name)
                    clause,
                  abortive ))
              clauses )
    | Projection (x, index) -> Projection (recurse x, index)
    | Field (x, name) -> Field (recurse x, name)
    | RecordLiteral (name, members) ->
        RecordLiteral
          (resolve.lookup_name e.span name, List.map (fun (n, x) -> (n, recurse x)) members)
    | Match (x, arms) ->
        Match
          ( recurse x,
            List.map
              (fun (name, binder, body) ->
                ( resolve.lookup_name e.span name,
                  binder,
                  expression resolve
                    (List.map (fun n -> (n, n)) (Option.to_list binder) @ bound)
                    body ))
              arms )
  in
  { e with node }

and typ resolve bound = function
  | Array (s, ds) -> Array (typ resolve bound s, List.map (expression resolve bound) ds)
  | Product ts -> Product (List.map (typ resolve bound) ts)
  | Result (a, b) -> Result (typ resolve bound a, typ resolve bound b)
  | Function (ps, r) -> Function (List.map (typ resolve bound) ps, typ resolve bound r)
  | Ranked (callback, ranks) ->
      Ranked (typ resolve bound callback, List.map (expression resolve bound) ranks)
  | Named (name, ds) ->
      let name = resolve.lookup_name Diagnostic.nowhere name in
      Named
        ( name,
          List.mapi
            (fun index -> function
              | DimensionArgument e -> DimensionArgument (expression resolve bound e)
              | TypeArgument _ as arg
                when match resolve.record_type_count name with
                     | Some count -> index >= count
                     | _ -> false ->
                  DimensionArgument
                    (expression resolve bound (Syntax.dimension_expression Diagnostic.nowhere arg))
              | TypeArgument t -> TypeArgument (typ resolve bound t))
            ds )
  | (Scalar _ | Bytes | Borrowed _) as t -> t

let rec proof_block resolve bound commands =
  let expr = expression resolve bound in
  let reference (r : proof_reference) =
    {
      r with
      lemma = resolve.lookup_proof r.at r.lemma;
      arguments = Option.map (List.map expr) r.arguments;
    }
  in
  let proof = proof_block resolve bound in
  List.map
    (function
      | Assume claim -> Assume (expr claim)
      | Have (claim, r) -> Have (expr claim, reference r)
      | Subproof (claim, body) -> Subproof (expr claim, proof body)
      | Show (claim, r) -> Show (expr claim, reference r)
      | Witness value -> Witness (expr value)
      | Cases (c, yes, no) -> Cases (expr c, proof yes, proof no)
      | Induct (n, zero, successor, at) -> Induct (n, proof zero, proof successor, at)
      | ArrayInduct (n, empty, append, at) -> ArrayInduct (n, proof empty, proof append, at)
      | Calc (first, steps) ->
          Calc
            ( expr first,
              List.map
                (fun (step : proof_step) ->
                  { step with term = expr step.term; reference = reference step.reference })
                steps ))
    commands

let rec block resolve bound = function
  | [] -> []
  | (s : stmt) :: rest ->
      let expr = expression resolve bound in
      let statement, next =
        match s.statement with
        | Let (mut, name, t, x) ->
            (Let (mut, name, Option.map (typ resolve bound) t, expr x), (name, name) :: bound)
        | Unpack (w, name, x) -> (Unpack (w, name, expr x), (w, w) :: (name, name) :: bound)
        | Assign (name, x) ->
            (Assign (Option.value (List.assoc_opt name bound) ~default:name, expr x), bound)
        | Return x -> (Return (expr x), bound)
        | Assert x -> (Assert (expr x), bound)
        | HaveProof (claim, r) ->
            ( HaveProof
                ( expr claim,
                  {
                    r with
                    lemma = resolve.lookup_proof r.at r.lemma;
                    arguments = Option.map (List.map expr) r.arguments;
                  } ),
              bound )
        | HaveBlock (claim, commands) ->
            (HaveBlock (expr claim, proof_block resolve bound commands), bound)
        | Eval x -> (Eval (expr x), bound)
        | While (c, invs, dec, body) ->
            ( While (expr c, List.map expr invs, Option.map expr dec, block resolve bound body),
              bound )
        | Branch (c, a, b) -> (Branch (expr c, block resolve bound a, block resolve bound b), bound)
        | Borrow (checked, parent, cut, left, right, body) ->
            ( Borrow
                ( checked,
                  Option.value (List.assoc_opt parent bound) ~default:parent,
                  expr cut,
                  left,
                  right,
                  block resolve ((left, left) :: (right, right) :: bound) body ),
              bound )
        | BufferView (parent, view, body) ->
            ( BufferView
                ( Option.value (List.assoc_opt parent bound) ~default:parent,
                  view,
                  block resolve ((view, view) :: bound) body ),
              bound )
        | Region (name, body) -> (Region (name, block resolve bound body), bound)
        | Buffer (name, scalar, capacity, body) ->
            (Buffer (name, scalar, expr capacity, block resolve ((name, name) :: bound) body), bound)
      in
      { s with statement } :: block resolve next rest

let function_decl resolve rename name (fn : function_decl) =
  let rename n = Option.value (List.assoc_opt n rename) ~default:n in
  let types = List.map rename fn.type_parameters in
  let enclosing = resolve in
  let resolve =
    {
      resolve with
      lookup_name =
        (fun at name ->
          match List.assoc_opt name (List.combine fn.type_parameters types) with
          | Some n -> n
          | None -> enclosing.lookup_name at name);
    }
  in
  let dimensions = List.map rename fn.dimensions in
  let env = List.map2 (fun old name -> (old, name)) fn.dimensions dimensions in
  let instances =
    List.map
      (fun (n, t) ->
        let t =
          match t with
          | Named ((("Reader" | "Fail") as kind), [ TypeArgument payload ]) ->
              Named (kind, [ TypeArgument (typ resolve env payload) ])
          | _ -> typ resolve env t
        in
        (rename n, t))
      fn.instances
  in
  let env = List.map2 (fun (old, _) (name, _) -> (old, name)) fn.instances instances @ env in
  let parameters = List.map (fun (n, t) -> (rename n, typ resolve env t)) fn.parameters in
  let env = List.map2 (fun (old, _) (name, _) -> (old, name)) fn.parameters parameters @ env in
  let post =
    ((fn.result, rename fn.result) :: List.map (fun w -> (w, rename w)) (Option.to_list fn.witness))
    @ env
  in
  {
    fn with
    name;
    type_parameters = types;
    dimensions;
    instances;
    parameters;
    result = rename fn.result;
    witness = Option.map rename fn.witness;
    result_type = typ resolve post fn.result_type;
    requires = List.map (expression resolve env) fn.requires;
    ensures = List.map (expression resolve post) fn.ensures;
    failures =
      List.map
        (fun (name, t, (condition : expr)) ->
          if List.mem_assoc name env || name = fn.result || Some name = fn.witness then
            error condition.span "failure binder must be distinct from function header bindings";
          let rec fresh index =
            let candidate = "$failure$" ^ string_of_int index in
            if List.exists (fun (_, bound) -> bound = candidate) post then fresh (index + 1)
            else candidate
          in
          let binder =
            if List.exists (fun (_, bound) -> bound = name) post then fresh 0 else name
          in
          (binder, typ resolve env t, expression resolve ((name, binder) :: env) condition))
        fn.failures;
    body = block resolve env fn.body;
    effects =
      List.map
        (fun name ->
          Option.value
            (List.assoc_opt name
               (List.map2 (fun (old, _) (name, _) -> (old, name)) fn.instances instances))
            ~default:name)
        fn.effects;
  }

let rec expression_key (e : expr) =
  let recurse = expression_key in
  match e.node with
  | Number n -> `List [ `String "number"; `String (Z.to_string n) ]
  | StringLiteral s -> `List [ `String "string"; `String s ]
  | Boolean b -> `Bool b
  | Name n -> `String n
  | Vector xs -> `List (`String "vector" :: List.map recurse xs)
  | Tuple xs -> `List (`String "tuple" :: List.map recurse xs)
  | Call (f, args) -> `List (`String "call" :: recurse f :: List.map recurse args)
  | Index (x, i) -> `List [ `String "index"; recurse x; recurse i ]
  | Unary (op, x) -> `List [ `String op; recurse x ]
  | Binary (op, a, b) -> `List [ `String op; recurse a; recurse b ]
  | If (c, a, b) -> `List [ `String "if"; recurse c; recurse a; recurse b ]
  | Old x -> `List [ `String "old"; recurse x ]
  | Projection (x, i) -> `List [ `String "projection"; recurse x; `Int i ]
  | Field (x, name) -> `List [ `String "field"; recurse x; `String name ]
  | RecordLiteral (name, members) ->
      `List
        [
          `String "record";
          `String name;
          `List (List.map (fun (n, x) -> `List [ `String n; recurse x ]) members);
        ]
  | Lambda (ps, body) ->
      `List
        [
          `String "lambda";
          `List (List.map (fun (n, t) -> `List [ `String n; type_key t ]) ps);
          recurse body;
        ]
  | Quantify (q, n, d, p) -> `List [ `String q; `String n; recurse d; recurse p ]
  | Match (x, arms) ->
      `List
        [
          `String "match";
          recurse x;
          `List
            (List.map
               (fun (n, b, t) ->
                 `List
                   [ `String n; (match b with None -> `Null | Some n -> `String n); recurse t ])
               arms);
        ]
  | Perform _ | Handle _ -> error e.span "effectful expressions cannot occur in module interfaces"

and type_key = function
  | Borrowed (family, scalar) ->
      `List [ `String "borrowed"; `String family; type_key (Scalar scalar) ]
  | Named (name, ds) ->
      `List
        (`String ("named:" ^ name)
        :: List.map
             (function TypeArgument t -> type_key t | DimensionArgument e -> expression_key e)
             ds)
  | Scalar s ->
      `List
        [
          `String "scalar";
          `Int
            (match s with
            | Bool -> 0
            | Nat -> 1
            | I64 -> 2
            | Integer -> 3
            | Unit -> 4
            | String -> 5);
        ]
  | Bytes -> `List [ `String "bytes" ]
  | Array (s, ds) -> `List (type_key s :: List.map expression_key ds)
  | Product ts -> `List (`String "product" :: List.map type_key ts)
  | Result (a, b) -> `List [ `String "result"; type_key a; type_key b ]
  | Function (ps, r) -> `List [ `String "function"; `List (List.map type_key ps); type_key r ]
  | Ranked (callback, ranks) ->
      `List [ `String "ranked"; type_key callback; `List (List.map expression_key ranks) ]

let interface resolve (signature : function_decl) (definition : function_decl) =
  if
    List.length signature.dimensions <> List.length definition.dimensions
    || List.length signature.type_parameters <> List.length definition.type_parameters
    || List.length signature.instances <> List.length definition.instances
    || List.length signature.parameters <> List.length definition.parameters
    || Option.is_some signature.witness <> Option.is_some definition.witness
  then error definition.span "implementation of %s has a different interface arity" definition.name;
  let rename =
    List.combine signature.type_parameters definition.type_parameters
    @ List.combine signature.dimensions definition.dimensions
    @ List.map2 (fun (n, _) (m, _) -> (n, m)) signature.instances definition.instances
    @ List.map2 (fun (n, _) (m, _) -> (n, m)) signature.parameters definition.parameters
    @ [ (signature.result, definition.result) ]
    @ List.combine (Option.to_list signature.witness) (Option.to_list definition.witness)
  in
  let signature = function_decl resolve rename definition.name signature in
  let same_types =
    List.map (fun (_, t) -> type_key t) signature.parameters
    = List.map (fun (_, t) -> type_key t) definition.parameters
    && type_key signature.result_type = type_key definition.result_type
    && List.map (fun (_, t) -> type_key t) signature.instances
       = List.map (fun (_, t) -> type_key t) definition.instances
  in
  if
    (not same_types)
    || not (List.for_all (fun effect -> List.mem effect signature.effects) definition.effects)
  then
    error definition.span "implementation of %s does not match its signature types or effects"
      definition.name;
  let inherited implementation declared =
    if implementation = [] then declared else implementation
  in
  let implementation =
    {
      definition with
      requires = inherited definition.requires signature.requires;
      ensures = inherited definition.ensures signature.ensures;
      failures = inherited definition.failures signature.failures;
      total = signature.total || definition.total;
    }
  in
  let failure_keys clauses =
    List.map
      (fun (name, typ, condition) ->
        let identity = { resolve with lookup_name = (fun _ n -> n) } in
        (type_key typ, expression_key (expression identity [ (name, "$failure") ] condition)))
      clauses
  in
  let same_contracts =
    List.map expression_key implementation.requires = List.map expression_key signature.requires
    && List.map expression_key implementation.ensures = List.map expression_key signature.ensures
    && failure_keys implementation.failures = failure_keys signature.failures
    && implementation.total = signature.total
    && List.sort_uniq compare implementation.effects = List.sort_uniq compare signature.effects
  in
  if same_contracts then [ implementation ]
  else
    (* A checked forwarding call proves refinement through the ordinary resource
       and contract rules. Clients continue to name only the public signature. *)
    let helper = definition.name ^ "$implementation" in
    let at = definition.span in
    let name value = Syntax.expr at (Name value) in
    let target =
      match List.map (fun (instance, _) -> name instance) implementation.instances with
      | [] -> name helper
      | [ instance ] -> Syntax.expr at (Index (name helper, instance))
      | instances -> Syntax.expr at (Index (name helper, Syntax.expr at (Tuple instances)))
    in
    let call =
      Syntax.expr at
        (Call (target, List.map (fun (parameter, _) -> name parameter) implementation.parameters))
    in
    let identity =
      {
        resolve with
        lookup_name = (fun _ name -> if name = definition.name then helper else name);
        lookup_proof = (fun _ name -> name);
      }
    in
    let bound =
      List.map
        (fun name -> (name, name))
        (implementation.dimensions
        @ List.map fst implementation.instances
        @ List.map fst implementation.parameters)
    in
    let implementation =
      { implementation with name = helper; body = block identity bound implementation.body }
    in
    [
      implementation;
      { signature with body = [ { statement = Return call; span = at } ]; span = at };
    ]

type loaded = {
  file : string;
  digest : string;
  unit : compilation_unit;
  dependencies : (import * loaded) list;
}

let read file =
  let channel = open_in_bin file in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let canonical file =
  let absolute = if Filename.is_relative file then Filename.concat (Sys.getcwd ()) file else file in
  try Unix.realpath absolute with Unix.Unix_error _ -> absolute

let load_source ~file source =
  let cache = Hashtbl.create 16 and active = Hashtbl.create 16 in
  let names = Hashtbl.create 16 and order = ref [] in
  let unique at kind entries =
    let seen = Hashtbl.create 16 in
    List.iter
      (fun name ->
        if Hashtbl.mem seen name then error at "duplicate %s %s" kind name;
        Hashtbl.add seen name ())
      entries
  in
  let rec load at file source =
    let file = canonical file in
    if Hashtbl.mem active file then error at "cyclic module import of %s" file;
    match Hashtbl.find_opt cache file with
    | Some loaded -> loaded
    | None ->
        Hashtbl.add active file ();
        let unit = Syntax.parse_unit ~file source in
        let at = { nowhere with file } in
        if unit.module_name = None && unit.signatures <> [] then
          error at "function signatures require a module declaration";
        if
          unit.module_name = None
          && List.exists (fun (r : record_decl) -> r.opaque_) unit.implementation.records
        then error at "opaque records require a defining module";
        if
          unit.module_name = None
          && List.exists (fun (d : sum_decl) -> d.opaque_) unit.implementation.sums
        then error at "opaque sums require a defining module";
        unique at "import alias" (List.map (fun (i : import) -> i.alias) unit.imports);
        unique at "function"
          (List.map (fun (f : function_decl) -> f.name) unit.implementation.functions);
        unique at "signature" (List.map (fun (f : function_decl) -> f.name) unit.signatures);
        unique at "record"
          (List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records);
        unique at "declaration"
          (List.map (fun (f : function_decl) -> f.name) unit.implementation.functions
          @ List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records
          @ List.map (fun (d : sum_decl) -> d.sum_name) unit.implementation.sums
          @ List.map
              (fun (d : effect_decl) -> d.effect_name)
              unit.implementation.effect_declarations
          @ List.map (fun (t : theorem) -> t.theorem_name) unit.implementation.theorems);
        unique at "constructor"
          (List.concat_map (fun (d : sum_decl) -> List.map fst d.variants) unit.implementation.sums);
        List.iter
          (fun (signature : function_decl) ->
            unique signature.span "signature binding"
              (signature.type_parameters @ signature.dimensions @ List.map fst signature.instances
             @ List.map fst signature.parameters @ [ signature.result ]
             @ Option.to_list signature.witness))
          unit.signatures;
        Option.iter
          (fun name ->
            match Hashtbl.find_opt names name with
            | Some previous when previous <> file ->
                error at "module name %s is already used by %s" name previous
            | _ -> Hashtbl.replace names name file)
          unit.module_name;
        let dependencies =
          List.map
            (fun import ->
              if
                import.path = ""
                || (not (Filename.is_relative import.path))
                || String.contains import.path '\000'
              then error import.at "import path must be a nonempty relative path without NUL";
              let path = canonical (Filename.concat (Filename.dirname file) import.path) in
              let text =
                try read path
                with Sys_error message -> error import.at "cannot read module: %s" message
              in
              let dependency = load import.at path text in
              if dependency.unit.module_name = None then
                error import.at "imported source needs a module declaration";
              (import, dependency))
            unit.imports
        in
        let loaded = { file; digest = Digest.to_hex (Digest.string source); unit; dependencies } in
        Hashtbl.remove active file;
        Hashtbl.add cache file loaded;
        order := loaded :: !order;
        loaded
  in
  let root = load { nowhere with file } file source in
  if root.unit.module_name = None && root.dependencies = [] && root.unit.signatures = [] then
    root.unit.implementation
  else
    let origins = ref [] and exports = ref [] in
    let qualify loaded name =
      if loaded.file = root.file then name else Option.get loaded.unit.module_name ^ "::" ^ name
    in
    let resolve_name loaded public_only at name =
      match String.split_on_char ':' name with
      | [ alias; ""; member ] ->
          let dependency =
            match List.find_opt (fun (import, _) -> import.alias = alias) loaded.dependencies with
            | Some (_, dependency) -> dependency
            | None -> error at "unknown module alias %s" alias
          in
          if
            not
              (List.exists (fun (f : function_decl) -> f.name = member) dependency.unit.signatures
              || List.exists
                   (fun (d : effect_decl) -> d.effect_name = member && d.public_)
                   dependency.unit.implementation.effect_declarations
              || List.exists
                   (fun (r : record_decl) -> r.record_name = member && r.public_)
                   dependency.unit.implementation.records
              || List.exists
                   (fun (d : sum_decl) ->
                     d.public_
                     && (d.sum_name = member
                        || ((not d.opaque_) && List.mem_assoc member d.variants)))
                   dependency.unit.implementation.sums)
          then error at "%s is not exported by module %s" member alias;
          qualify dependency member
      | [ _ ] ->
          let effect =
            List.find_opt
              (fun (d : effect_decl) -> d.effect_name = name)
              loaded.unit.implementation.effect_declarations
          in
          if Option.is_some effect then (
            if public_only && not (Option.get effect).public_ then
              error at "module interface cannot expose private effect %s" name;
            qualify loaded name)
          else
            let sum =
              List.find_opt
                (fun (d : sum_decl) -> d.sum_name = name || List.mem_assoc name d.variants)
                loaded.unit.implementation.sums
            in
            if Option.is_some sum then (
              if public_only && not (Option.get sum).public_ then
                error at "module interface cannot expose private sum %s" name;
              qualify loaded name)
            else if
              List.exists
                (fun (r : record_decl) -> r.record_name = name)
                loaded.unit.implementation.records
            then (
              if
                public_only
                && not
                     (List.exists
                        (fun (r : record_decl) -> r.record_name = name && r.public_)
                        loaded.unit.implementation.records)
              then error at "module interface cannot expose private record %s" name;
              qualify loaded name)
            else if
              List.exists
                (fun (f : function_decl) -> f.name = name)
                loaded.unit.implementation.functions
            then (
              if
                public_only
                && not
                     (List.exists (fun (f : function_decl) -> f.name = name) loaded.unit.signatures)
              then error at "module interface cannot refer to private function %s" name;
              qualify loaded name)
            else name
      | _ -> error at "module reference needs one alias and one member"
    in
    let record_type_count name =
      List.find_map
        (fun loaded ->
          List.find_map
            (fun (r : record_decl) ->
              if qualify loaded r.record_name = name then Some (List.length r.record_types)
              else None)
            loaded.unit.implementation.records)
        !order
    in
    let resolve_reference loaded (reference : proof_reference) =
      let lemma =
        match String.split_on_char ':' reference.lemma with
        | [ alias; ""; member ] ->
            let dependency =
              match List.find_opt (fun (import, _) -> import.alias = alias) loaded.dependencies with
              | Some (_, dependency) -> dependency
              | None -> error reference.at "unknown module alias %s" alias
            in
            if
              not
                (List.exists
                   (fun (t : theorem) -> t.theorem_name = member && t.public_)
                   dependency.unit.implementation.theorems)
            then error reference.at "%s is not an exported theorem of module %s" member alias;
            qualify dependency member
        | [ _ ] ->
            if
              List.exists
                (fun (t : theorem) -> t.theorem_name = reference.lemma)
                loaded.unit.implementation.theorems
            then qualify loaded reference.lemma
            else reference.lemma
        | _ -> error reference.at "theorem reference needs one alias and one member"
      in
      { reference with lemma }
    in
    let resolve loaded public_only =
      {
        lookup_name = resolve_name loaded public_only;
        record_type_count;
        lookup_proof =
          (fun at lemma -> (resolve_reference loaded { lemma; arguments = None; at }).lemma);
      }
    in
    let refinements = ref [] in
    let functions, theorems =
      List.fold_left
        (fun (fs, ts) loaded ->
          List.iter
            (fun (signature : function_decl) ->
              if
                not
                  (List.exists
                     (fun (f : function_decl) -> f.name = signature.name)
                     loaded.unit.implementation.functions)
              then error signature.span "signature %s has no implementation" signature.name)
            loaded.unit.signatures;
          let functions =
            List.concat_map
              (fun (definition : function_decl) ->
                let name = qualify loaded definition.name in
                origins := (name, loaded.file) :: !origins;
                let definition_resolved = function_decl (resolve loaded false) [] name definition in
                match
                  List.find_opt
                    (fun (f : function_decl) -> f.name = definition.name)
                    loaded.unit.signatures
                with
                | Some signature ->
                    exports := name :: !exports;
                    let declarations =
                      interface (resolve loaded true) signature definition_resolved
                    in
                    List.iter
                      (fun (fn : function_decl) ->
                        if fn.name <> name then origins := (fn.name, loaded.file) :: !origins)
                      declarations;
                    List.iter
                      (fun (fn : function_decl) ->
                        if fn.name <> name then refinements := (name, fn.name) :: !refinements)
                      declarations;
                    declarations
                | None ->
                    if
                      loaded.file = root.file && loaded.unit.module_name = None
                      && loaded.unit.signatures = []
                    then exports := name :: !exports;
                    [ definition_resolved ])
              loaded.unit.implementation.functions
          in
          let theorems =
            List.map
              (fun (t : theorem) ->
                origins := (qualify loaded t.theorem_name, loaded.file) :: !origins;
                let env =
                  List.map (fun name -> (name, name)) t.type_parameters
                  @ List.map (fun name -> (name, name)) t.dimensions
                  @ List.map (fun (n, _) -> (n, n)) t.parameters
                in
                let outer = resolve loaded false in
                let resolve =
                  {
                    outer with
                    lookup_name =
                      (fun at name ->
                        if List.mem name t.type_parameters then name else outer.lookup_name at name);
                  }
                in
                let statement_resolve =
                  {
                    resolve with
                    lookup_name =
                      (fun at name ->
                        if List.mem name t.type_parameters then name
                        else resolve_name loaded t.public_ at name);
                  }
                in
                {
                  t with
                  theorem_name = qualify loaded t.theorem_name;
                  parameters =
                    List.map (fun (n, ty) -> (n, typ statement_resolve env ty)) t.parameters;
                  proposition = expression statement_resolve env t.proposition;
                  proof = proof_block resolve env t.proof;
                })
              loaded.unit.implementation.theorems
          in
          (fs @ functions, ts @ theorems))
        ([], []) (List.rev !order)
    in
    let records =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (r : record_decl) ->
              origins := (qualify loaded r.record_name, loaded.file) :: !origins;
              let enclosing = resolve loaded (r.public_ && not r.opaque_) in
              let resolve =
                {
                  enclosing with
                  lookup_name =
                    (fun at name ->
                      if List.mem name r.record_types then name else enclosing.lookup_name at name);
                }
              in
              let bound = List.map (fun n -> (n, n)) r.record_dimensions in
              {
                r with
                record_name = qualify loaded r.record_name;
                fields = List.map (fun (n, t) -> (n, typ resolve bound t)) r.fields;
              })
            loaded.unit.implementation.records)
        (List.rev !order)
    in
    let sums =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (d : sum_decl) ->
              let names = d.sum_name :: List.map fst d.variants in
              List.iter
                (fun name -> origins := (qualify loaded name, loaded.file) :: !origins)
                names;
              let enclosing = resolve loaded (d.public_ && not d.opaque_) in
              let resolve =
                {
                  enclosing with
                  lookup_name =
                    (fun at name ->
                      if List.mem name d.type_parameters then name
                      else enclosing.lookup_name at name);
                }
              in
              {
                d with
                sum_name = qualify loaded d.sum_name;
                variants =
                  List.map
                    (fun (n, t) -> (qualify loaded n, Option.map (typ resolve []) t))
                    d.variants;
              })
            loaded.unit.implementation.sums)
        (List.rev !order)
    in
    let effect_declarations =
      List.concat_map
        (fun loaded ->
          List.map
            (fun (d : effect_decl) ->
              origins := (qualify loaded d.effect_name, loaded.file) :: !origins;
              let outer = resolve loaded d.public_ in
              let resolve =
                {
                  outer with
                  lookup_name =
                    (fun at name ->
                      if List.mem name d.parameters then name else outer.lookup_name at name);
                }
              in
              {
                d with
                effect_name = qualify loaded d.effect_name;
                operations =
                  List.map
                    (fun (op : effect_operation) ->
                      {
                        op with
                        request = typ resolve [] op.request;
                        response = Option.map (typ resolve []) op.response;
                      })
                    d.operations;
              })
            loaded.unit.implementation.effect_declarations)
        (List.rev !order)
    in
    {
      effect_declarations;
      sums;
      records;
      functions;
      theorems;
      module_origins = List.rev !origins;
      module_exports = List.rev !exports;
      module_refinements = List.rev !refinements;
      module_aliases =
        List.concat_map
          (fun (import, dependency) ->
            List.map
              (fun (signature : function_decl) ->
                (import.alias ^ "::" ^ signature.name, qualify dependency signature.name))
              dependency.unit.signatures
            @ List.filter_map
                (fun (d : effect_decl) ->
                  if d.public_ then
                    Some (import.alias ^ "::" ^ d.effect_name, qualify dependency d.effect_name)
                  else None)
                dependency.unit.implementation.effect_declarations
            @ List.filter_map
                (fun (r : record_decl) ->
                  if r.public_ then
                    Some (import.alias ^ "::" ^ r.record_name, qualify dependency r.record_name)
                  else None)
                dependency.unit.implementation.records
            @ List.concat_map
                (fun (d : sum_decl) ->
                  if d.public_ then
                    List.map
                      (fun n -> (import.alias ^ "::" ^ n, qualify dependency n))
                      (d.sum_name :: (if d.opaque_ then [] else List.map fst d.variants))
                  else [])
                dependency.unit.implementation.sums)
          root.dependencies;
      source_files = List.map (fun loaded -> (loaded.file, loaded.digest)) (List.rev !order);
    }

let load ~file = load_source ~file (read file)

let public_name program at name =
  if program.source_files = [] then name
  else
    match List.assoc_opt name program.module_aliases with
    | Some resolved -> resolved
    | None when String.contains name ':' -> error at "unknown or private module member %s" name
    | None
      when List.mem_assoc name program.module_origins
           && (not (List.mem name program.module_exports))
           && (not
                 (List.exists
                    (fun (d : effect_decl) -> d.effect_name = name && d.public_)
                    program.effect_declarations))
           && (not
                 (List.exists
                    (fun (r : record_decl) -> r.record_name = name && r.public_)
                    program.records))
           && not
                (List.exists
                   (fun (d : sum_decl) ->
                     d.public_
                     && (d.sum_name = name || ((not d.opaque_) && List.mem_assoc name d.variants)))
                   program.sums) ->
        error at "entry %s is private or absent from the module interface" name
    | None
      when List.exists
             (fun (d : sum_decl) ->
               ((not d.public_) && (d.sum_name = name || List.mem_assoc name d.variants))
               || (d.opaque_ && name <> d.sum_name && List.mem_assoc name d.variants))
             program.sums ->
        error at "entry %s is private or absent from the module interface" name
    | None -> name

let entry program name =
  let resolved = public_name program nowhere name in
  if program.source_files <> [] && not (List.mem resolved program.module_exports) then
    error nowhere "entry %s is private or absent from the module interface" name;
  resolved

let argument program value =
  expression
    {
      lookup_name = public_name program;
      lookup_proof = (fun _ name -> name);
      record_type_count =
        (fun n ->
          List.find_map
            (fun (r : record_decl) ->
              if r.record_name = n then Some (List.length r.record_types) else None)
            program.records);
    }
    [] value
