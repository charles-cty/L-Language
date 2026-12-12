open L_language
open Lower

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let int n = Int (Z.of_int n)
let number n = Call ("l_number", [ Id "L_NAT"; int n ])
let read_number name = Field (Id name, "number")
let add a b = Call ("l_binary", [ Id "ctx"; Address (Id "scratch"); Id "OP_ADD"; a; b ])
let copy name value = Declare ("LValue", name, Some value)
let eq a b = Binary (`Equal, a, b)

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let with_file suffix action =
  let path = Temp.file "l-native-slots-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let native program =
  with_file ".c" (fun source ->
      with_file "" (fun executable ->
          with_file ".out" (fun output ->
              Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:source program;
              let cc = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
              let args =
                [|
                  cc;
                  "-std=c11";
                  "-O1";
                  "-Wall";
                  "-Wextra";
                  "-Werror";
                  "-Wno-unused-function";
                  "-Wno-unused-variable";
                  "-Wno-unused-parameter";
                  "-Wno-unused-label";
                  "-Wframe-larger-than=8192";
                  "-Werror=frame-larger-than=8192";
                  "-fsanitize=address,undefined";
                  "-fno-omit-frame-pointer";
                  source;
                  "-o";
                  executable;
                |]
              in
              let pid = Unix.create_process cc args Unix.stdin Unix.stdout Unix.stderr in
              ensure
                (snd (Unix.waitpid [] pid) = Unix.WEXITED 0)
                "native slot comparison C compilation";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let status =
                Fun.protect
                  ~finally:(fun () -> Unix.close stdout)
                  (fun () ->
                    let pid =
                      Unix.create_process executable [| executable |] Unix.stdin stdout Unix.stderr
                    in
                    snd (Unix.waitpid [] pid))
              in
              ensure (status = Unix.WEXITED 0) "native slot comparison execution";
              String.trim (read output))))

let run body =
  {
    functions =
      [
        {
          name = "test";
          parameters = [];
          body =
            [
              Declare ("LArena", "scratch", None);
              Eval (Call ("l_arena_open", [ Address (Id "scratch") ]));
            ]
            @ body;
        };
      ];
    entry = "test";
    stack_required = 2 * 1024 * 1024;
  }

let finish value =
  [
    copy "result" value;
    Eval (Call ("l_arena_clear", [ Address (Id "scratch") ]));
    Return (Id "result");
  ]

let cases =
  [
    ( [ copy "t0" (number 19); copy "t1" (number 7); copy "t2" (add (Id "t0") (Id "t1")) ]
      @ finish (Id "t2"),
      "26" );
    ( [
        copy "t0" (number 0);
        copy "t1" (number 1);
        While
          ( Binary (`Lt, read_number "t0", int 7),
            [
              Assign (Id "t1", add (Id "t1") (Id "t0")); Assign (Id "t0", add (Id "t0") (number 1));
            ] );
      ]
      @ finish (Id "t1"),
      "22" );
    ( [
        copy "t0" (number 0);
        copy "t1" (number 3);
        Label "again";
        Assign (Id "t1", add (Id "t1") (Id "t0"));
        Assign (Id "t0", add (Id "t0") (number 1));
        If (Binary (`Lt, read_number "t0", int 5), [ Goto "again" ], []);
      ]
      @ finish (Id "t1"),
      "13" );
    ( [
        copy "t0" (number 0);
        copy "t1" (number 0);
        While
          ( Id "true",
            [
              Assign (Id "t0", add (Id "t0") (number 1));
              If (eq (read_number "t0") (int 4), [ Break ], []);
              Assign (Id "t1", add (Id "t1") (Id "t0"));
            ] );
      ]
      @ finish (Id "t1"),
      "6" );
    ( [
        copy "t0" (number 0);
        copy "t1" (number 0);
        For
          ( "i",
            int 3,
            [
              Assign (Id "t0", add (Id "t0") (number 1));
              While (Id "true", [ Assign (Id "t1", add (Id "t1") (number 7)); Break ]);
            ] );
      ]
      @ finish (add (Id "t0") (Id "t1")),
      "24" );
    ( [
        copy "t0" (number 19);
        Declare ("LValue *", "saved", Some (Address (Id "t0")));
        copy "t1" (number 7);
        copy "t2" (number 23);
        Assign (Id "t0", add (Id "t0") (Id "t1"));
        copy "t3" (number 5);
      ]
      @ finish (add (Subscript (Id "saved", int 0)) (Id "t3")),
      "31" );
    ( [
        copy "t0" (number 19);
        copy "t1" (number 7);
        If
          ( eq (read_number "t0") (int 19),
            [ copy "t2" (number 23); Assign (Id "t1", add (Id "t1") (Id "t2")); Goto "joined" ],
            [] );
        Assign (Id "t1", number 99);
        Label "joined";
      ]
      @ finish (add (Id "t0") (Id "t1")),
      "49" );
  ]

let () =
  List.iter
    (fun (body, expected) ->
      let program = run body in
      ensure (native program = expected) "independent unallocated native model";
      let allocated = Native_slots.allocate program in
      ensure (native allocated = expected) "allocated CFG disagrees with model")
    cases;
  let at = Diagnostic.nowhere in
  let syntax = Syntax.parse ~file:"stack-stress.l" "fn main() returns(r:Nat) do return 0 end" in
  let fn = List.hd syntax.functions in
  let expression node = Syntax.expr at node in
  let literal n = expression (Syntax.Number (Z.of_int n)) in
  let clauses =
    List.init 64 (fun index ->
        {
          Syntax.span = at;
          statement =
            Syntax.Assert
              (expression
                 (Syntax.Binary
                    ( `Equal,
                      expression
                        (Syntax.Call
                           ( expression (Syntax.Name "sum"),
                             [ expression (Syntax.Vector [ literal index; literal 7 ]) ] )),
                      literal (index + 7) )));
        })
  in
  let fn = { fn with body = clauses @ fn.body } in
  let program = Elaborate.check { syntax with functions = [ fn ] } |> Prove.admit in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program ~entry:"main";
      with_file ".out" (fun result ->
          let stdout = Unix.openfile result [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () -> Unix.close stdout)
              (fun () ->
                let pid = Unix.create_process output [| output |] Unix.stdin stdout Unix.stderr in
                snd (Unix.waitpid [] pid))
          in
          ensure
            (status = Unix.WEXITED 0 && String.trim (read result) = "0")
            "source temporary stress behavior"));
  incr checks;
  Printf.printf "%d native CFG, pinned-reference, slot reuse, and stack checks passed\n" !checks
