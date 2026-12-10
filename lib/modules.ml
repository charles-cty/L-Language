open Diagnostic
open Syntax

(* Resolve names on the source AST. Local bindings always take precedence over
   unqualified declarations. Qualified aliases name only declared exports. *)
let rec expression resolve bound (e : expr) =
  let recurse = expression resolve bound in
  let node =
    match e.node with
    | Name name ->
        Name
          (match List.assoc_opt name bound with Some name -> name | None -> resolve e.span name)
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
    | Perform (instance, op, args) -> Perform (instance, op, List.map recurse args)
    | Handle (instance, kind, payload, body, result, returned, argument, clause) ->
        let add name = (name, name) :: bound in
        Handle
          ( instance,
            kind,
            typ resolve bound payload,
            expression resolve (add instance) body,
            result,
            expression resolve (add result) returned,
            argument,
            expression resolve (match argument with None -> bound | Some name -> add name) clause )
    | Projection (x, index) -> Projection (recurse x, index)
    | Field (x, name) -> Field (recurse x, name)
    | RecordLiteral (name, members) ->
        RecordLiteral (resolve e.span name, List.map (fun (n, x) -> (n, recurse x)) members)
    | MatchResult (x, ok, yes, err, no) ->
        MatchResult
          ( recurse x,
            ok,
            expression resolve ((ok, ok) :: bound) yes,
            err,
            expression resolve ((err, err) :: bound) no )
  in
  { e with node }

and typ resolve bound = function
  | Array (s, ds) -> Array (s, List.map (expression resolve bound) ds)
  | Product ts -> Product (List.map (typ resolve bound) ts)
  | Result (a, b) -> Result (typ resolve bound a, typ resolve bound b)
  | Function (ps, r) -> Function (List.map (typ resolve bound) ps, typ resolve bound r)
  | Named (name, ds) ->
      Named (resolve Diagnostic.nowhere name, List.map (expression resolve bound) ds)
  | (Scalar _ | Bytes) as t -> t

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
        | Eval x -> (Eval (expr x), bound)
        | While (c, invs, dec, body) ->
            ( While (expr c, List.map expr invs, Option.map expr dec, block resolve bound body),
              bound )
        | Branch (c, a, b) -> (Branch (expr c, block resolve bound a, block resolve bound b), bound)
        | Borrow (parent, cut, left, right, body) ->
            ( Borrow
                ( Option.value (List.assoc_opt parent bound) ~default:parent,
                  expr cut,
                  left,
                  right,
                  block resolve ((left, left) :: (right, right) :: bound) body ),
              bound )
        | Region (name, body) -> (Region (name, block resolve bound body), bound)
        | Buffer (name, scalar, capacity, body) ->
            (Buffer (name, scalar, expr capacity, block resolve ((name, name) :: bound) body), bound)
      in
      { s with statement } :: block resolve next rest

let function_decl resolve rename name (fn : function_decl) =
  let rename n = Option.value (List.assoc_opt n rename) ~default:n in
  let dimensions = List.map rename fn.dimensions in
  let env = List.map2 (fun old name -> (old, name)) fn.dimensions dimensions in
  let parameters = List.map (fun (n, t) -> (rename n, typ resolve env t)) fn.parameters in
  let env = List.map2 (fun (old, _) (name, _) -> (old, name)) fn.parameters parameters @ env in
  let post =
    ((fn.result, rename fn.result) :: List.map (fun w -> (w, rename w)) (Option.to_list fn.witness))
    @ env
  in
  {
    fn with
    name;
    dimensions;
    parameters;
    result = rename fn.result;
    witness = Option.map rename fn.witness;
    result_type = typ resolve post fn.result_type;
    requires = List.map (expression resolve env) fn.requires;
    ensures = List.map (expression resolve post) fn.ensures;
    body = block resolve env fn.body;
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
  | MatchResult (x, ok, a, err, b) ->
      `List [ `String "match"; recurse x; `String ok; recurse a; `String err; recurse b ]
  | Perform _ | Handle _ -> error e.span "effectful expressions cannot occur in module interfaces"

and type_key = function
  | Named (name, ds) -> `List (`String ("record:" ^ name) :: List.map expression_key ds)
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
  | Array (s, ds) -> `List (type_key (Scalar s) :: List.map expression_key ds)
  | Product ts -> `List (`String "product" :: List.map type_key ts)
  | Result (a, b) -> `List [ `String "result"; type_key a; type_key b ]
  | Function (ps, r) -> `List [ `String "function"; `List (List.map type_key ps); type_key r ]

let interface resolve (signature : function_decl) (definition : function_decl) =
  if
    List.length signature.dimensions <> List.length definition.dimensions
    || List.length signature.parameters <> List.length definition.parameters
    || Option.is_some signature.witness <> Option.is_some definition.witness
  then error definition.span "implementation of %s has a different interface arity" definition.name;
  let rename =
    List.combine signature.dimensions definition.dimensions
    @ List.map2 (fun (n, _) (m, _) -> (n, m)) signature.parameters definition.parameters
    @ [ (signature.result, definition.result) ]
    @ List.combine (Option.to_list signature.witness) (Option.to_list definition.witness)
  in
  let signature = function_decl resolve rename definition.name signature in
  let same_types =
    List.map (fun (_, t) -> type_key t) signature.parameters
    = List.map (fun (_, t) -> type_key t) definition.parameters
    && type_key signature.result_type = type_key definition.result_type
  in
  if
    (not same_types)
    || List.sort_uniq compare signature.effects <> List.sort_uniq compare definition.effects
  then
    error definition.span "implementation of %s does not match its signature types or effects"
      definition.name;
  let contracts label implementation declared =
    if
      implementation <> []
      && List.map expression_key implementation <> List.map expression_key declared
    then error definition.span "implementation of %s has different %s clauses" definition.name label
  in
  contracts "requires" definition.requires signature.requires;
  contracts "ensures" definition.ensures signature.ensures;
  if definition.total && not signature.total then
    error definition.span "total implementation of %s needs a total signature" definition.name;
  {
    definition with
    requires = signature.requires;
    ensures = signature.ensures;
    total = signature.total;
  }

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
        unique at "import alias" (List.map (fun (i : import) -> i.alias) unit.imports);
        unique at "function"
          (List.map (fun (f : function_decl) -> f.name) unit.implementation.functions);
        unique at "signature" (List.map (fun (f : function_decl) -> f.name) unit.signatures);
        unique at "record"
          (List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records);
        unique at "declaration"
          (List.map (fun (f : function_decl) -> f.name) unit.implementation.functions
          @ List.map (fun (r : record_decl) -> r.record_name) unit.implementation.records);
        List.iter
          (fun (signature : function_decl) ->
            unique signature.span "signature binding"
              (signature.dimensions @ List.map fst signature.parameters @ [ signature.result ]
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
    let resolve loaded public_only at name =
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
                   (fun (r : record_decl) -> r.record_name = member && r.public_)
                   dependency.unit.implementation.records)
          then error at "%s is not exported by module %s" member alias;
          qualify dependency member
      | [ _ ] ->
          if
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
              && not (List.exists (fun (f : function_decl) -> f.name = name) loaded.unit.signatures)
            then error at "module interface cannot refer to private function %s" name;
            qualify loaded name)
          else name
      | _ -> error at "module reference needs one alias and one member"
    in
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
            List.map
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
                    interface (resolve loaded true) signature definition_resolved
                | None ->
                    if
                      loaded.file = root.file && loaded.unit.module_name = None
                      && loaded.unit.signatures = []
                    then exports := name :: !exports;
                    definition_resolved)
              loaded.unit.implementation.functions
          in
          let theorems =
            List.map
              (fun (t : theorem) ->
                let env =
                  List.map (fun name -> (name, name)) t.dimensions
                  @ List.map (fun (n, _) -> (n, n)) t.parameters
                in
                let resolve = resolve loaded false in
                {
                  t with
                  theorem_name = qualify loaded t.theorem_name;
                  parameters = List.map (fun (n, ty) -> (n, typ resolve env ty)) t.parameters;
                  proposition = expression resolve env t.proposition;
                  first = expression resolve env t.first;
                  steps =
                    List.map
                      (fun (step : proof_step) ->
                        { step with term = expression resolve env step.term })
                      t.steps;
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
              let resolve = resolve loaded r.public_ in
              let bound = List.map (fun n -> (n, n)) r.record_dimensions in
              {
                r with
                record_name = qualify loaded r.record_name;
                fields = List.map (fun (n, t) -> (n, typ resolve bound t)) r.fields;
              })
            loaded.unit.implementation.records)
        (List.rev !order)
    in
    {
      records;
      functions;
      theorems;
      module_origins = List.rev !origins;
      module_exports = List.rev !exports;
      module_aliases =
        List.concat_map
          (fun (import, dependency) ->
            List.map
              (fun (signature : function_decl) ->
                (import.alias ^ "::" ^ signature.name, qualify dependency signature.name))
              dependency.unit.signatures
            @ List.filter_map
                (fun (r : record_decl) ->
                  if r.public_ then
                    Some (import.alias ^ "::" ^ r.record_name, qualify dependency r.record_name)
                  else None)
                dependency.unit.implementation.records)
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
           && not
                (List.exists
                   (fun (r : record_decl) -> r.record_name = name && r.public_)
                   program.records) ->
        error at "entry %s is private or absent from the module interface" name
    | None -> name

let entry program name =
  let resolved = public_name program nowhere name in
  if program.source_files <> [] && not (List.mem resolved program.module_exports) then
    error nowhere "entry %s is private or absent from the module interface" name;
  resolved

let argument program value = expression (public_name program) [] value
