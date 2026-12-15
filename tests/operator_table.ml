open L_language

(* The operator table in [lib/operator.ml] is the only place a primitive
   declares its spelling and arity. This test pins that claim: the checker
   must reject both one argument fewer and one argument more for every
   builtin, and every spelling must resolve back to the builtin that owns it. *)

let checked = Harness.parse_and_check ~file:"operator-table.l"

let () =
  List.iter
    (fun (builtin : Operator.builtin) ->
      let descriptor = Operator.describe builtin in
      Harness.ensure (descriptor.arity > 0) ("argument count for " ^ descriptor.spelling);
      Harness.ensure
        (Operator.builtin_of_name descriptor.spelling = Some builtin)
        ("spelling round trip for " ^ descriptor.spelling);
      Harness.ensure
        (Operator.name builtin = descriptor.spelling)
        ("name agrees with the table for " ^ descriptor.spelling);
      Harness.ensure
        (Operator.is_callback descriptor.spelling = descriptor.callback)
        ("callback classification for " ^ descriptor.spelling);
      let arguments count = String.concat "," (List.init count (fun _ -> "0")) in
      List.iter
        (fun count ->
          let source =
            Printf.sprintf "fun probe() => (r:Nat) do return %s(%s) end"
              descriptor.spelling (arguments count)
          in
          let message =
            try
              ignore (checked source);
              None
            with Diagnostic.Error (_, message) -> Some message
          in
          Harness.ensure
            (message
            = Some
                (Printf.sprintf "%s expects %d arguments" descriptor.spelling descriptor.arity))
            (Printf.sprintf "%s with %d arguments: %s" descriptor.spelling count
               (Option.value ~default:"accepted" message)))
        [ descriptor.arity - 1; descriptor.arity + 1 ])
    Operator.builtins;
  Harness.ensure (Operator.builtin_of_name "length" = Some `Size) "length alias";
  Harness.ensure (Operator.builtin_of_name "noSuchPrimitive" = None) "unknown spelling";
  Harness.ensure
    (List.length Operator.builtins = 54)
    "every builtin has a table row: update the count when adding one";
  Printf.printf "%d operator table checks passed\n" !Harness.checks
