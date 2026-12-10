open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let input = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in input)
    (fun () -> really_input_string input (in_channel_length input))

let write path source =
  let output = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out output) (fun () -> output_string output source)

let with_file suffix action =
  let path = Temp.file "l-opaque-records-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process executable
                    (Array.of_list (executable :: arguments))
                    Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          (status, String.trim (read output), String.trim (read errors))))

let native program =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && errors = "") ("opaque native: " ^ errors);
      result)

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Interpret.display value
  | Error error -> failwith error.message

let library =
  "module Sealed record Payload do amount:Nat end export opaque record Counter do payload:Payload \
   end signature fn make(value:Nat) returns(result:Counter) end signature fn read(counter:Counter) \
   returns(result:Nat) end fn make(value:Nat) returns(result:Counter) do return \
   Counter{payload=Payload{amount=value}} end fn read(counter:Counter) returns(result:Nat) do \
   return counter.payload.amount end"

let good =
  [
    ( "module Sealed export opaque record Counter do value:Nat end signature fn make(x:Nat) \
       returns(r:Counter) end signature fn read(x:Counter) returns(r:Nat) end fn make(x:Nat) \
       returns(r:Counter) ensures r.value==x do return Counter{value=x} end fn read(x:Counter) \
       returns(r:Nat) ensures r==x.value do return x.value end",
      "import \"library.l\" as S fn main() returns(r:Nat) do return S::read(S::make(19)) end",
      "19" );
    ( library,
      "import \"library.l\" as S fn main() returns(r:S::Counter) do return S::make(19) end",
      "Sealed::Counter{...}" );
    ( library,
      "import \"library.l\" as S fn main() returns(r:(S::Counter,Result[S::Counter,Nat])) do \
       return (S::make(19),Ok(S::make(7))) end",
      "(Sealed::Counter{...},Ok(Sealed::Counter{...}))" );
    ( "module Sealed export opaque record Empty do end signature fn make() returns(r:Empty) end fn \
       make() returns(r:Empty) do return Empty{} end",
      "import \"library.l\" as S fn main() returns(r:S::Empty) do return S::make() end",
      "Sealed::Empty{...}" );
    ( "module Sealed export opaque record Counter do value:Nat end signature fn make(x:Nat) \
       returns(r:Counter) end signature fn same(a:Counter,b:Counter) returns(r:Bool) end fn \
       make(x:Nat) returns(r:Counter) do return Counter{value=x} end fn same(a:Counter,b:Counter) \
       returns(r:Bool) do return a==b end",
      "import \"library.l\" as S fn main() returns(r:(Bool,Bool)) do return \
       (S::same(S::make(19),S::make(7)),S::same(S::make(19),S::make(19))) end",
      "(false,true)" );
    ( library,
      "import \"library.l\" as S fn main() returns(r:Nat) do let x:S::Counter=S::make(19) let y=x \
       return S::read(y) end",
      "19" );
    ( "module Sealed export opaque record Box[A,n:Nat] do data:Array[A,n] end signature fn \
       make[A,n:Nat](xs:Array[A,n]) returns(r:Box[A,n]) end signature fn \
       size[A,n:Nat](box:Box[A,n]) returns(r:Nat) ensures r==n end signature fn \
       values[A,n:Nat](box:Box[A,n]) returns(r:Array[A,n]) end fn make[A,n:Nat](xs:Array[A,n]) \
       returns(r:Box[A,n]) do return Box{data=xs} end fn size[A,n:Nat](box:Box[A,n]) \
       returns(r:Nat) do return n end fn values[A,n:Nat](box:Box[A,n]) returns(r:Array[A,n]) do \
       return box.data end",
      "import \"library.l\" as S fn relay[A,n:Nat](x:S::Box[A,n]) returns(r:S::Box[A,n]) do return \
       x end fn main() returns(r:(Nat, Nat[3])) do let x:S::Box[Nat,3]=S::make([19,7,23]) let \
       y=relay(x) return (S::size(y),S::values(y)) end",
      "(3,[19,7,23])" );
    ( library,
      "import \"library.l\" as S record Public do counter:S::Counter end fn main() returns(r:Nat) \
       do region work do let pair=(S::make(19),S::make(7)) let \
       xs:Array[S::Counter,2]=[pair.0,pair.1] let saved:Result[S::Counter,Nat]=Ok(xs[1]) return \
       match saved with Ok(value)=> S::read(Public{counter=value}.counter) Err(error)=>error end \
       end end",
      "7" );
    ( library,
      "import \"library.l\" as S fn capture(x:S::Counter) returns(r:Nat -> Nat) do return \
       fn(value:Nat)=>S::read(x)+value end fn main() returns(r:Nat) do let f=capture(S::make(19)) \
       return f(7) end",
      "26" );
    ( "module Sealed export opaque record Counter do value:Nat end signature fn make(x:Nat) \
       returns(r:Counter) end signature fn read(x:Counter) returns(r:Nat) end theorem \
       privateField(x:Counter):x.value==x.value proof show x.value==x.value by reflexivity end \
       export theorem observed(x:Counter):true proof have x.value==x.value by privateField(x) show \
       true by reflexivity end fn make(x:Nat) returns(r:Counter) do have x==x by reflexivity \
       return Counter{value=x} end fn read(x:Counter) returns(r:Nat) do have x.value==x.value by \
       privateField(x) return x.value end",
      "import \"library.l\" as S theorem observed(x:S::Counter):true proof show true by \
       S::observed(x) end fn main() returns(r:Nat) do return S::read(S::make(19)) end",
      "19" );
  ]

let bad =
  [
    "import \"library.l\" as S fn main() do let x=S::make(19) let y=x.payload return () end";
    "import \"library.l\" as S fn main() do let x=S::Counter{payload=()} return () end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return x==x end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return [x]==[x] end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return (x,1)==(x,1) \
     end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x:Result[S::Counter,Nat]= \
     Ok(S::make(19)) return x==x end";
    "import \"library.l\" as S theorem leak(x:S::Counter):x.payload==x.payload proof show \
     x.payload==x.payload by reflexivity end";
    "import \"library.l\" as S fn inspect(x:S::Counter) returns(r:Nat) ensures r==x.payload.amount \
     do return 0 end";
    "import \"library.l\" as S type Hidden=Wrap(S::Counter) fn main() returns(r:Bool) do let \
     x:Hidden=Wrap(S::make(19)) return x==x end";
    "import \"library.l\" as S fn main() returns(r:Nat) do return S::make(19).0 end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return \
     all(eq([x],[x])) end";
  ]

let () =
  let directory = Temp.file "l-opaque-directory-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  let module_path = Filename.concat directory "library.l"
  and main_path = Filename.concat directory "main.l" in
  Fun.protect
    ~finally:(fun () ->
      List.iter (fun p -> if Sys.file_exists p then Sys.remove p) [ module_path; main_path ];
      Unix.rmdir directory)
    (fun () ->
      let load library application =
        write module_path library;
        write main_path application;
        L_language.Modules.load ~file:main_path |> Elaborate.check
      in
      List.iteri
        (fun index (library, application, expected) ->
          let program =
            try load library application
            with Diagnostic.Error (_, message) ->
              failwith (Printf.sprintf "opaque positive %d: %s" index message)
          in
          let report = Prove.run program in
          ensure (Prove.success report)
            (Printf.sprintf "opaque positive %d: %s" index
               (Yojson.Basic.to_string (Prove.json program report)));
          let program = Prove.admit program in
          ensure (interpreted program = expected) "opaque interpreter";
          ensure (native program = expected) "opaque sanitized native")
        good;
      List.iteri
        (fun index application ->
          ensure
            (try
               ignore (load library application);
               false
             with Diagnostic.Error _ -> true)
            (Printf.sprintf "opaque representation access accepted %d" index))
        bad;
      List.iter
        (fun library ->
          ensure
            (try
               ignore (load library "import \"library.l\" as S fn main() do return () end");
               false
             with Diagnostic.Error _ -> true)
            "public representation contract accepted")
        [
          "module Sealed export opaque record Counter do value:Nat end signature fn \
           read(x:Counter) returns(r:Nat) ensures r==x.value end fn read(x:Counter) returns(r:Nat) \
           do return x.value end";
          "module Sealed export opaque record Counter do value:Nat end export theorem \
           leaked(x:Counter): x.value==x.value proof show x.value==x.value by reflexivity end";
          "module Sealed export opaque record Counter do value:Nat end signature fn \
           same(x:Counter) returns(r:Bool) ensures x==x end fn same(x:Counter) returns(r:Bool) do \
           return true end";
          "module Sealed record Private do value:Nat end export record Exposed do data:Private end";
        ];
      let application =
        "import \"library.l\" as S fn main() returns(r:Nat) do return S::read(S::make(19)) end"
      in
      let program = load library application in
      let report = Prove.run program in
      let record = Prove.json program report in
      ensure (Prove.replay program record) "opaque report replay";
      let old =
        match record with
        | `Assoc fields ->
            `Assoc
              (List.map
                 (fun (key, value) ->
                   (key, if key = "rules_version" then `String "l-rules-27" else value))
                 fields)
        | _ -> assert false
      in
      ensure (not (Prove.replay program old)) "opaque old rules replay";
      ensure
        (Yojson.Basic.Util.member "opaque_records" record = `List [ `String "Sealed::Counter" ])
        "opaque interface omitted from report";
      let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
      let admitted = Prove.admit program in
      for n = 0 to 100 do
        match Interpret.run admitted ~entry:"Sealed::make" [ nat n ] with
        | Ok value ->
            ensure
              (Interpret.display value = "Sealed::Counter{...}")
              "opaque display exposed contents";
            ensure
              (Interpret.run admitted ~entry:"Sealed::read" [ value ] = Ok (nat n))
              "independent sealed value roundtrip"
        | Error error -> failwith error.message
      done;
      List.iter
        (fun (argument, expected, status_expected) ->
          let status, output, _ =
            execute "../bin/main.exe" [ "run"; main_path; "--entry"; "S::read"; "--arg"; argument ]
          in
          ensure (status = Unix.WEXITED status_expected) "opaque CLI argument admission";
          if status_expected = 0 then ensure (output = expected) "opaque CLI constructor result")
        [ ("S::make(19)", "19", 0); ("S::Counter{payload=()}", "", 1) ];
      List.iter
        (fun application ->
          write main_path application;
          with_file ".native" (fun output ->
              List.iter
                (fun args ->
                  let status, _, _ = execute "../bin/main.exe" args in
                  ensure (status = Unix.WEXITED 1) "opaque access through CLI policy")
                [
                  [ "check"; main_path ];
                  [ "run"; main_path ];
                  [ "build"; main_path; "-o"; output ];
                  [ "build"; main_path; "--development"; "-o"; output ];
                ]))
        [ List.hd bad; List.nth bad 1; List.nth bad 2 ];
      let forward = Filename.concat directory "forward.l" in
      Fun.protect
        ~finally:(fun () -> Sys.remove forward)
        (fun () ->
          write forward
            "module Forward import \"library.l\" as S export record Wrapped do value:S::Counter \
             end signature fn make(x:Nat) returns(r:Wrapped) end signature fn read(x:Wrapped) \
             returns(r:Nat) end fn make(x:Nat) returns(r:Wrapped) do return \
             Wrapped{value=S::make(x)} end fn read(x:Wrapped) returns(r:Nat) do return \
             S::read(x.value) end";
          write main_path
            "import \"forward.l\" as F fn main() returns(r:Nat) do return F::read(F::make(19)) end";
          let program = L_language.Modules.load ~file:main_path |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "transitive opaque export proof";
          let program = Prove.admit program in
          ensure (interpreted program = "19") "transitive opaque interpreter";
          ensure (native program = "19") "transitive opaque native";
          write forward
            "module Forward import \"library.l\" as S signature fn read(x:S::Counter) \
             returns(r:Nat) end fn read(x:S::Counter) returns(r:Nat) do return x.payload.amount \
             end";
          write main_path
            "import \"forward.l\" as F import \"library.l\" as S fn main() returns(r:Nat) do \
             return F::read(S::make(19)) end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:main_path |> Elaborate.check);
               false
             with Diagnostic.Error (_, message) ->
               message = "opaque record fields require its defining module")
            "transitive forwarding module gained representation"));
  Printf.printf "%d opaque-record, abstraction, generic, proof, and native checks passed\n" !checks
