open L_language

let source =
  "fun read(path:String) => (r:Result[Bytes,String]) effects { files } do return perform \
   files.tryRead(path) end fun write(path:String,bytes:Bytes) => (r:Result[(),String]) \
   effects { files } do return perform files.tryWrite(path,bytes) end fun \
   repeated(directory:String,path:String) => (r:Result[Bytes,String]) effects { files } do \
   var i:Nat=0 while i<64 do let failed=perform files.tryRead(directory) i:=i+1 end return perform \
   files.tryRead(path) end fun nested[n:Nat](a:Array[Nat,n]) => (r:Result[Array[Nat,n],String]) do return \
   Ok(a) end fun nestedTwo() => (r:Result[Array[Nat,2],String]) do return nested([1,2]) end fun \
   checkNested(path:String) => (r:Result[Array[Nat,2],String]) effects { files } do return perform \
   files.tryRead(path) end fun fallback(path:String) => (r:Nat) effects { files } do return \
   match perform files.tryRead(path) with Ok(bytes)=>size(bytes) Err(reason)=>99 end end fun \
   productCheck(path:String) => (r:(Result[Array[Nat,2],String],I64)) effects { files } do let \
   attempt=perform files.tryRead(path) return (attempt,7) end fun \
   validate[n:Nat](expected:Array[Nat,n],actual:Result[Array[Nat,n],String]) => (r:Nat) do return \
   size(expected) end fun viaCall(path:String) => (r:Nat) effects { files } do return \
   validate([1,2],perform files.tryRead(path)) end"

type argument = Path of string | Bytes of int list

let expression node = Syntax.expr Diagnostic.nowhere node

let argument_expression = function
  | Path path -> expression (Syntax.StringLiteral path)
  | Bytes bytes ->
      expression (Syntax.Vector (List.map (fun n -> expression (Syntax.Number (Z.of_int n))) bytes))

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-io-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let write path contents =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel contents)

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let compare ?(limits = Interpret.default_limits) (syntax : Syntax.program) entry arguments expected
    =
  let fn = List.find (fun fn -> fn.Syntax.name = entry) syntax.functions in
  let call =
    expression
      (Syntax.Call (expression (Syntax.Name entry), List.map argument_expression arguments))
  in
  let adapter =
    {
      fn with
      Syntax.name = "io_entry";
      dimensions = [];
      parameters = [];
      requires = [];
      ensures = [];
      failures = [];
      body = [ { Syntax.statement = Syntax.Return call; span = Diagnostic.nowhere } ];
    }
  in
  let native =
    Elaborate.check { syntax with functions = syntax.functions @ [ adapter ] } |> Prove.admit
  in
  let before = Array.length (Sys.readdir "/proc/self/fd") in
  let actual =
    match Interpret.run ~limits native ~entry:"io_entry" [] with
    | Ok value -> Ok (Interpret.display value)
    | Error failure -> Error failure.message
  in
  let describe = function Ok v -> "value " ^ v | Error e -> "failure " ^ e in
  ensure (matches expected actual) ("I/O interpreter result: " ^ entry ^ ": " ^ describe actual);
  ensure
    (Array.length (Sys.readdir "/proc/self/fd") = before)
    "interpreter leaked a file descriptor";
  with_file "" (fun executable ->
      with_file ".stdout" (fun output ->
          with_file ".stderr" (fun errors ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
                ~limits native ~entry:"io_entry";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let status =
                Fun.protect
                  ~finally:(fun () ->
                    Unix.close stdout;
                    Unix.close stderr)
                  (fun () ->
                    let pid =
                      Unix.create_process "prlimit"
                        [| "prlimit"; "--nofile=32:32"; "--"; executable |]
                        Unix.stdin stdout stderr
                    in
                    snd (Unix.waitpid [] pid))
              in
              let actual =
                match status with
                | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
                | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
                | _ -> failwith ("native I/O failure: " ^ read errors)
              in
              ensure (matches expected actual) ("I/O native result: " ^ entry))))

let () =
  let syntax = Syntax.parse ~file:"io.l" source in
  with_file ".input" (fun input ->
      with_file ".output" (fun output ->
          write input "A\000\255\n";
          with_file ".missing" (fun missing ->
              Sys.remove missing;
              compare syntax "read" [ Path missing ] (Ok "Err(\"IoError\")");
              compare syntax "fallback" [ Path missing ] (Ok "99");
              compare syntax "checkNested" [ Path missing ] (Ok "Err(\"IoError\")");
              compare syntax "productCheck" [ Path missing ] (Ok "(Err(\"IoError\"),7)");
              let limits = { Interpret.default_limits with elements = String.length missing } in
              compare ~limits syntax "read" [ Path missing ] (Error "ResourceExhausted"));
          compare syntax "read" [ Path input ] (Ok "Ok([65,0,255,10])");
          compare syntax "write" [ Path output; Bytes [ 0; 255; 10 ] ] (Ok "Ok(())");
          ensure (read output = "\000\255\n") "successful recoverable write changed bytes";
          let directory = Filename.dirname input in
          compare syntax "read" [ Path directory ] (Ok "Err(\"IoError\")");
          let error_limits =
            { Interpret.default_limits with elements = String.length directory + 7 }
          in
          compare ~limits:error_limits syntax "read" [ Path directory ] (Error "ResourceExhausted");
          compare
            ~limits:{ error_limits with elements = error_limits.elements + 1 }
            syntax "read" [ Path directory ] (Ok "Err(\"IoError\")");
          compare syntax "write" [ Path directory; Bytes [ 1 ] ] (Ok "Err(\"IoError\")");
          compare syntax "write" [ Path "/dev/full"; Bytes [ 1 ] ] (Ok "Err(\"IoError\")");
          compare syntax "repeated" [ Path directory; Path input ] (Ok "Ok([65,0,255,10])");
          compare syntax "nestedTwo" [] (Ok "Ok([1,2])");
          compare syntax "checkNested" [ Path input ] (Error "ShapeMismatch");
          compare syntax "productCheck" [ Path input ] (Error "ShapeMismatch");
          compare syntax "viaCall" [ Path input ] (Error "ShapeMismatch");
          let limits = { Interpret.default_limits with elements = String.length input + 4 } in
          compare ~limits syntax "read" [ Path input ] (Error "ResourceExhausted");
          compare
            ~limits:{ limits with elements = limits.elements + 1 }
            syntax "read" [ Path input ] (Ok "Ok([65,0,255,10])");
          compare syntax "write" [ Path output; Bytes [ 256 ] ]
            (Error "DomainError: byte outside 0..255");
          ensure (read output = "\000\255\n") "invalid byte truncated output";
          compare syntax "read" [ Path (input ^ "\000") ] (Error "DomainError: path contains NUL");
          write input "";
          compare syntax "read" [ Path input ] (Ok "Ok([])");
          write input "\001\002";
          compare syntax "checkNested" [ Path input ] (Ok "Ok([1,2])");
          compare syntax "productCheck" [ Path input ] (Ok "(Ok([1,2]),7)");
          compare syntax "viaCall" [ Path input ] (Ok "2");
          let example =
            Syntax.parse ~file:"recoverable_copy.l" (read "../examples/recoverable_copy.l")
          in
          compare example "tryCopy" [ Path input; Path output ] (Ok "Ok(2)");
          ensure (read output = "\001\002") "recoverable example copy"));
  Printf.printf "%d recoverable I/O, descriptor-cleanup, and sanitized native checks passed\n"
    !checks
