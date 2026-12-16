type file = [ `Read | `Write | `TryRead | `TryWrite ]
(** Trusted host adapters. The language checks their ordinary declaration schemas; only this
    boundary and the backends know the OS implementation. *)

type access = Read | Write

type operation = {
  family : string;
  name : string;
  parameters : Syntax.typ list;
  result : Syntax.typ;
  access : access;
  implementation : file;
  native_symbol : string;
}

let instances = [ (-1, "files", "FileSystem") ]
let instance name = List.find_opt (fun (_, n, _) -> n = name) instances

let files =
  let family = "FileSystem" in
  let schema = List.find (fun d -> d.Syntax.effect_name = family) (Syntax.standard_effects ()) in
  List.map
    (fun (name, implementation, access, native_symbol) ->
      let op = List.find (fun op -> op.Syntax.operation = name) schema.operations in
      let parameters = match op.request with Syntax.Product ts -> ts | t -> [ t ] in
      {
        family;
        name;
        parameters;
        result = Option.get op.response;
        access;
        implementation;
        native_symbol;
      })
    [
      ("read", `Read, Read, "l_read_file");
      ("write", `Write, Write, "l_write_file");
      ("tryRead", `TryRead, Read, "l_try_read_file");
      ("tryWrite", `TryWrite, Write, "l_try_write_file");
    ]

let operation family name = List.find_opt (fun op -> op.family = family && op.name = name) files
let recoverable op = match op.implementation with `TryRead | `TryWrite -> true | _ -> false
