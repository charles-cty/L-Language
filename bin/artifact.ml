open L_language
open Yojson.Basic.Util

let string_field name document = document |> member name |> to_string
let hash_file path = Digest.BLAKE256.(to_hex (file path))

let save path fields =
  let payload = `Assoc fields in
  Yojson.Basic.to_file path
    (`Assoc [ ("payload", payload); ("checksum", `String (Modules.digest payload)) ])

let read path kind =
  let document = Yojson.Basic.from_file path in
  let payload = member "payload" document in
  if
    string_field "checksum" document <> Modules.digest payload
    || string_field "format" payload <> kind
  then failwith ("invalid module artifact: " ^ path);
  payload

let interface ~bindings ~imports ~file ~owner ~signature source =
  let parser = { Syntax.tokens = Syntax.Lexer.scan ~file owner; position = 0 } in
  let name = Syntax.module_path parser in
  Syntax.expect parser "<eof>";
  if name <> owner then failwith "invalid logical module path";
  let unit = Syntax.parse_unit ~file source in
  if unit.module_name <> Some ("$spec:" ^ file) then failwith "interface requires signatures only";
  let selected = ref None in
  let on_interfaces interfaces = selected := List.assoc_opt signature interfaces in
  let checked = Modules.load_source ~bindings ~imports ~on_interfaces ~separate:true ~file source in
  if List.mem_assoc owner checked.assumptions then failwith "self-dependent interface";
  let items =
    match !selected with Some items -> items | None -> failwith ("unknown signature: " ^ signature)
  in
  (items, checked.assumptions)

let dependencies assumptions =
  `Assoc (List.map (fun (name, hash) -> (name, `String hash)) assumptions)

let publish ~bindings ~imports ~file ~output ~owner ~signature =
  let source = Modules.read file in
  let items, assumptions = interface ~bindings ~imports ~file ~owner ~signature source in
  save output
    [
      ("format", `String "lmi-1");
      ("module", `String owner);
      ("signature", `String signature);
      ("dependencies", dependencies assumptions);
      ("contract", `String (Modules.contract_hash owner items));
      ("declarations", `String source);
    ]

let bindings uses =
  let read_binding binding =
    let index =
      match String.index_opt binding '=' with
      | None -> failwith "--use requires NAME=PATH"
      | Some index -> index
    in
    let owner = String.sub binding 0 index in
    let file = String.sub binding (index + 1) (String.length binding - index - 1) in
    let data = read file "lmi-1" in
    if owner <> string_field "module" data then failwith ("wrong interface identity: " ^ owner);
    (owner, (file, data))
  in
  let supplied = List.map read_binding uses in
  Modules.unique Diagnostic.nowhere "interface binding" (List.map fst supplied);
  let bindings = ref [] and imports = ref [] in
  let rec load path owner =
    if List.mem owner path then failwith ("cyclic interface: " ^ owner);
    if not (List.mem_assoc owner !bindings) then (
      let file, data =
        match List.assoc_opt owner supplied with
        | Some input -> input
        | None -> failwith ("missing interface: " ^ owner)
      in
      let expected = member "dependencies" data in
      List.iter (fun (name, _) -> load (owner :: path) name) (to_assoc expected);
      let items, assumptions =
        interface ~bindings:!bindings ~imports:!imports ~file ~owner
          ~signature:(string_field "signature" data)
          (string_field "declarations" data)
      in
      if
        dependencies assumptions <> expected
        || Modules.contract_hash owner items <> string_field "contract" data
      then failwith ("stale interface: " ^ owner);
      bindings := (owner, items) :: !bindings;
      imports := (owner, List.map fst assumptions) :: !imports)
  in
  List.iter (fun (owner, _) -> load [] owner) supplied;
  (!bindings, !imports)

let environment runtime =
  Modules.digest
    ( Prove.rules_version,
      hash_file Sys.executable_name,
      hash_file runtime,
      hash_file (Filename.concat (Filename.dirname runtime) "l_machine.h"),
      hash_file (Prove.standard_theory_file ()),
      Sys.getenv_opt "CC" )

let receipt ~environment path =
  let data = read (path ^ ".lmv") "lmv-1" in
  if string_field "environment" data <> environment || string_field "object" data <> hash_file path
  then failwith ("stale verification receipt: " ^ path);
  data

type plan = {
  owner : string;
  guarantee : string option;
  environment : string;
  key : string;
  entry : string;
}

let plan ~runtime ~output ~source ~file ~bindings ~limits (syntax : Syntax.program) =
  let unit = Syntax.parse_unit ~file source in
  let owner = Option.value unit.module_name ~default:"$entry" in
  let guarantee = Option.map (Modules.contract_hash owner) (List.assoc_opt owner bindings) in
  let entry = if guarantee = None then Modules.entry syntax "main" else "" in
  if List.mem entry syntax.externals then failwith "entry must be local";
  let environment = environment runtime in
  let key = Modules.digest (environment, owner, source, syntax.assumptions, guarantee, limits) in
  let cached =
    try string_field "key" (receipt ~environment output) = key
    with Sys_error _ | Failure _ | Yojson.Json_error _ | Type_error _ -> false
  in
  if cached then (
    Printf.printf "up to date: %s\n" output;
    exit 0);
  { owner; guarantee; environment; key; entry }

let compile ~runtime ~output ~limits plan admitted =
  let checked = Prove.Admission.checked admitted in
  let syntax = Core.syntax checked in
  let observed = Prove.observations checked in
  List.iter
    (fun (fn : Core.function_decl) ->
      if
        List.mem fn.source.name syntax.module_exports
        && Prove.observer_header fn
        && not (List.mem fn.symbol observed)
      then
        Diagnostic.error fn.source.span "cannot establish the domain of public observer %s"
          fn.source.name)
    (Core.functions checked);
  Emit_c.build ~owner:plan.owner ~runtime ~output ~limits admitted ~entry:plan.entry;
  save (output ^ ".lmv")
    [
      ("format", `String "lmv-1");
      ("environment", `String plan.environment);
      ("key", `String plan.key);
      ("rules", `String Prove.rules_version);
      ("object", `String (hash_file output));
      ("module", `String plan.owner);
      ("entry", `Bool (plan.entry <> ""));
      ("guarantee", Option.fold ~none:`Null ~some:(fun hash -> `String hash) plan.guarantee);
      ("assumptions", dependencies syntax.assumptions);
    ]

let link ~runtime ~output paths =
  let environment = environment runtime in
  let units =
    List.map
      (fun path ->
        let data = receipt ~environment path in
        (string_field "module" data, data))
      paths
  in
  Modules.unique Diagnostic.nowhere "provider" (List.map fst units);
  if List.length (List.filter (fun (_, data) -> to_bool (member "entry" data)) units) <> 1 then
    failwith "link requires exactly one entry unit";
  let visited = Hashtbl.create 16 in
  let rec discharge path (owner, data) =
    if List.mem owner path then failwith ("cyclic assumption: " ^ owner);
    if not (Hashtbl.mem visited owner) then (
      List.iter
        (fun (name, hash) ->
          match List.assoc_opt name units with
          | None -> failwith ("missing provider: " ^ name)
          | Some provider ->
              if member "guarantee" provider <> hash then failwith ("contract mismatch: " ^ name);
              discharge (owner :: path) (name, provider))
        (to_assoc (member "assumptions" data));
      Hashtbl.add visited owner ())
  in
  List.iter (discharge []) units;
  let compiler = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
  let args = List.map Modules.canonical paths @ [ "-o"; output ] in
  let pid =
    Unix.create_process compiler
      (Array.of_list (compiler :: args))
      Unix.stdin Unix.stdout Unix.stderr
  in
  match snd (Unix.waitpid [] pid) with Unix.WEXITED 0 -> () | _ -> failwith "native link failed"
