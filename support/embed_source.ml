(* Embed source as data; the language parser, rather than this build helper,
   validates its declarations. *)
let () =
  let source = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all in
  Printf.printf "let text = %S\n" source
