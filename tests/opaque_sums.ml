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
  let path = Temp.file "l-opaque-sums-" suffix in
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
      match execute output [] with
      | Unix.WEXITED 0, result, "" -> Ok result
      | Unix.WEXITED 2, "", error -> Error error
      | _, result, error -> failwith ("opaque native: " ^ result ^ error))

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error error -> Error error.message

let library =
  "module Sealed record Payload do value:Nat end export opaque type Choice=Empty|Set(Payload) \
   signature fn empty() returns(r:Choice) end signature fn make(value:Nat) returns(r:Choice) end \
   signature fn read(choice:Choice) returns(r:Nat) end signature fn same(a:Choice,b:Choice) \
   returns(r:Bool) end fn empty() returns(r:Choice) do return Empty end fn make(value:Nat) \
   returns(r:Choice) do return Set(Payload{value=value}) end fn read(choice:Choice) returns(r:Nat) \
   do return match choice with Empty=>0 Set(payload)=>payload.value end end fn \
   same(a:Choice,b:Choice) returns(r:Bool) do return a==b end"

let generic =
  "module Sealed export opaque type Box[A]=Boxed(A) signature fn make[A](value:A) \
   returns(r:Box[A]) end signature fn read[A](box:Box[A]) returns(r:A) end fn make[A](value:A) \
   returns(r:Box[A]) do return Boxed(value) end fn read[A](box:Box[A]) returns(r:A) do return \
   match box with Boxed(value)=>value end end"

let shared_name =
  "module Sealed export opaque type Choice=Choice(Nat) signature fn make(value:Nat) \
   returns(r:Choice) end signature fn read(choice:Choice) returns(r:Nat) end fn make(value:Nat) \
   returns(r:Choice) do return Choice(value) end fn read(choice:Choice) returns(r:Nat) do return \
   match choice with Choice(value)=>value end end"

let good =
  [
    ( shared_name,
      "import \"library.l\" as S fn main() returns(r:(Nat,S::Choice)) do return \
       (S::read(S::make(19)),S::make(7)) end",
      Ok "(19,Sealed::Choice{...})" );
    ( library,
      "import \"library.l\" as S fn main() returns(r:(Nat,Nat,Bool,Bool)) do return \
       (S::read(S::make(19)),S::read(S::empty()),S::same(S::make(19),S::make(19)), \
       S::same(S::make(19),S::make(7))) end",
      Ok "(19,0,true,false)" );
    ( library,
      "import \"library.l\" as S fn main() returns(r:(S::Choice,S::Choice)) do return \
       (S::empty(),S::make(19)) end",
      Ok "(Sealed::Choice{...},Sealed::Choice{...})" );
    ( library,
      "import \"library.l\" as S type Wrapper=Wrap(S::Choice) record Public do value:S::Choice end \
       fn main() returns(r:(Array[S::Choice,2],Result[S::Choice,Nat],Wrapper)) do region work do \
       let first=S::make(19) let saved=Public{value=first} return \
       ([saved.value,S::empty()],Ok(first),Wrap(first)) end end",
      Ok
        "([Sealed::Choice{...},Sealed::Choice{...}],Ok(Sealed::Choice{...}),Wrap(Sealed::Choice{...}))"
    );
    ( library,
      "import \"library.l\" as S fn capture(x:S::Choice) returns(r:Nat -> Nat) do return \
       fn(value:Nat)=>S::read(x)+value end fn main() returns(r:Nat) do region work do let \
       f=capture(S::make(19)) return f(7) end end",
      Ok "26" );
    ( generic,
      "import \"library.l\" as S fn relay[A](box:S::Box[A]) returns(r:S::Box[A]) do return box end \
       fn main() returns(r:(Nat[2],S::Box[String])) do let box:S::Box[Nat[2]]=S::make([7,19]) \
       return (S::read(relay(box)),S::make(\"private\")) end",
      Ok "([7,19],Sealed::Box{...})" );
    ( generic,
      "import \"library.l\" as S fn length[n:Nat](extent:Nat[n],box:S::Box[Nat[n]]) returns(r:Nat) \
       ensures r==n do return n end fn main() returns(r:(Nat,Nat)) do let \
       a:S::Box[Nat[0]]=S::make([]) let b:S::Box[Nat[2]]=S::make([19,7]) return \
       (length([],a),length([19,7],b)) end",
      Ok "(0,2)" );
    ( generic,
      "import \"library.l\" as S fn fixed(box:S::Box[Nat[2]]) returns(r:Nat) do return \
       S::read(box)[1] end fn main() returns(r:Nat) do let short:Bytes=[7] return \
       fixed(S::make(short)) end",
      Error "ShapeMismatch" );
    ( library,
      "import \"library.l\" as S fn abort[e:Fail[S::Choice]]() returns(r:S::Choice) effects {e} do \
       region scratch do return perform e.fail(S::make(19)) end end fn main() returns(r:Nat) do \
       return handle e:Fail[S::Choice] in S::read(abort[e]()) with return x=>x \
       fail(choice)=>S::read(choice) end end",
      Ok "19" );
    ( "module Sealed export opaque type State=Idle|Busy signature fn make() returns(r:State) end \
       fn make() returns(r:State) do return Busy end",
      "import \"library.l\" as S fn main() returns(r:S::State) do return S::make() end",
      Ok "Sealed::State{...}" );
    ( "module Sealed export opaque type Optional[A]=Absent|Present(A) signature fn empty[A]() \
       returns(r:Optional[A]) end fn empty[A]() returns(r:Optional[A]) do return Absent end",
      "import \"library.l\" as S fn main() returns(r:S::Optional[Nat[2]]) do return S::empty() end",
      Ok "Sealed::Optional{...}" );
    ( "module Sealed export opaque type Choice=Empty|Set(Nat) signature fn make(x:Nat) \
       returns(r:Choice) end signature fn read(x:Choice) returns(r:Nat) end theorem \
       privateSame(x:Choice): x==x proof show x==x by reflexivity end export theorem \
       observed(x:Choice):true proof have x==x by privateSame(x) show true by reflexivity end fn \
       make(x:Nat) returns(r:Choice) do have Empty==Empty by reflexivity return Set(x) end fn \
       read(x:Choice) returns(r:Nat) do have x==x by privateSame(x) return match x with Empty=>0 \
       Set(value)=>value end end",
      "import \"library.l\" as S theorem observed(x:S::Choice):true proof show true by \
       S::observed(x) end fn main() returns(r:Nat) do return S::read(S::make(19)) end",
      Ok "19" );
  ]

let bad =
  [
    "import \"library.l\" as S fn main() returns(r:S::Choice) do return S::Empty end";
    "import \"library.l\" as S fn main() returns(r:S::Choice) do return S::Set(19) end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return x==x end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return x!=x end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return [x]==[x] end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x=S::make(19) return (x,7)==(x,7) \
     end";
    "import \"library.l\" as S fn main() returns(r:Bool) do let x:Result[S::Choice,Nat]= \
     Ok(S::make(19)) return x==x end";
    "import \"library.l\" as S type Wrapped=Wrap(S::Choice) fn main() returns(r:Bool) do let \
     x:Wrapped=Wrap(S::make(19)) return x==x end";
    "import \"library.l\" as S fn main() returns(r:Nat) do return match S::make(19) with Empty=>0 \
     Set(value)=>19 end end";
    "import \"library.l\" as S theorem leak(x:S::Choice):x==x proof show x==x by reflexivity end";
    "import \"library.l\" as S record Wrapped do value:S::Choice end fn main() returns(r:Bool) do \
     let x=Wrapped{value=S::make(19)} return x==x end";
  ]

let () =
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library_path = Filename.concat directory "library.l"
      and main_path = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library_path; main_path ];
          Unix.rmdir directory)
        (fun () ->
          let load library application =
            write library_path library;
            write main_path application;
            L_language.Modules.load ~file:main_path |> Elaborate.check
          in
          List.iteri
            (fun index (library, application, expected) ->
              let program =
                try load library application
                with Diagnostic.Error (_, message) ->
                  failwith (Printf.sprintf "opaque sum positive %d: %s" index message)
              in
              ensure
                (Prove.success (Prove.run program))
                (Printf.sprintf "opaque sum proof %d" index);
              let admitted = Prove.admit program in
              ensure
                (interpreted admitted = expected)
                (Printf.sprintf "opaque sum interpreter %d" index);
              ensure (native admitted = expected) (Printf.sprintf "opaque sum native %d" index))
            good;
          List.iteri
            (fun index application ->
              ensure
                (try
                   ignore (load library application);
                   false
                 with Diagnostic.Error _ -> true)
                (Printf.sprintf "opaque sum access accepted %d" index))
            bad;
          List.iter
            (fun source ->
              ensure
                (try
                   ignore (load source "import \"library.l\" as S fn main() do return () end");
                   false
                 with Diagnostic.Error _ -> true)
                "public sum representation exposed")
            [
              "module Sealed export opaque type Choice=Empty|Set(Nat) signature fn read(x:Choice) \
               returns(r:Nat) ensures r==match x with Empty=>0 Set(value)=>value end end fn \
               read(x:Choice) returns(r:Nat) do return 0 end";
              "module Sealed export opaque type Choice=Empty|Set(Nat) signature fn read(x:Choice) \
               returns(r:Nat) ensures x==x end fn read(x:Choice) returns(r:Nat) do return 0 end";
              "module Sealed export opaque type Choice=Empty|Set(Nat) export theorem \
               leak(x:Choice):x==Empty proof show x==Empty by reflexivity end";
              "module Sealed record Private do value:Nat end export type Choice=Empty|Set(Private)";
            ];
          ensure
            (try
               ignore
                 (Elaborate.parse_and_check ~file:"unowned.l"
                    "export opaque type Choice=Empty|Set(Nat)");
               false
             with Diagnostic.Error _ -> true)
            "opaque sum without module accepted";
          let application =
            "import \"library.l\" as S fn main() returns(r:S::Choice) do return S::make(19) end"
          in
          let program = load library application in
          let report = Prove.run program in
          let record = Prove.json program report in
          ensure (Prove.replay program record) "opaque sum replay";
          let old =
            match record with
            | `Assoc fields ->
                `Assoc
                  (List.map
                     (fun (key, value) ->
                       (key, if key = "rules_version" then `String "l-rules-30" else value))
                     fields)
            | _ -> assert false
          in
          ensure (not (Prove.replay program old)) "opaque sum old evidence replayed";
          ensure
            (Yojson.Basic.Util.member "opaque_sums" record = `List [ `String "Sealed::Choice" ])
            "opaque sum absent from report";
          let admitted = Prove.admit program in
          let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
          let random = Random.State.make [| 0x4f504151; 0x53554d53 |] in
          for _sample = 1 to 240 do
            let n = Random.State.int random 10001 in
            match Interpret.run admitted ~entry:"Sealed::make" [ nat n ] with
            | Ok value ->
                ensure (Interpret.display value = "Sealed::Choice{...}") "opaque sum display";
                ensure
                  (Interpret.run admitted ~entry:"Sealed::read" [ value ] = Ok (nat n))
                  "independent sum roundtrip"
            | Error error -> failwith error.message
          done;
          List.iter
            (fun argument ->
              let status, result, _ =
                execute "../bin/main.exe"
                  [ "run"; main_path; "--entry"; "S::read"; "--arg"; argument ]
              in
              ensure
                (status = Unix.WEXITED (if argument = "S::make(19)" then 0 else 1))
                "opaque sum CLI argument access";
              if argument = "S::make(19)" then ensure (result = "19") "opaque sum CLI observation")
            [ "S::make(19)"; "S::Set(19)"; "S::Empty" ];
          List.iter
            (fun application ->
              write main_path application;
              with_file ".native" (fun output ->
                  List.iter
                    (fun args ->
                      let status, _, _ = execute "../bin/main.exe" args in
                      ensure (status = Unix.WEXITED 1) "opaque sum CLI access policy")
                    [
                      [ "check"; main_path ];
                      [ "run"; main_path ];
                      [ "build"; main_path; "-o"; output ];
                      [ "build"; main_path; "--development"; "-o"; output ];
                    ]))
            [ List.hd bad; List.nth bad 2; List.nth bad 8 ];
          ignore (load shared_name application);
          ensure
            (try
               ignore
                 (load shared_name
                    "import \"library.l\" as S fn main() returns(r:S::Choice) do return \
                     S::Choice(19) end");
               false
             with Diagnostic.Error (_, message) ->
               message = "opaque sum construction requires its defining module")
            "shared type/constructor name granted construction";
          write library_path shared_name;
          write main_path application;
          List.iter
            (fun (path, entry, argument, success) ->
              let status, output, _ =
                execute "../bin/main.exe" [ "run"; path; "--entry"; entry; "--arg"; argument ]
              in
              ensure (status = Unix.WEXITED (if success then 0 else 1)) "shared name CLI access";
              if success then ensure (output = "19") "shared name CLI type annotation")
            [
              (main_path, "S::read", "S::Choice(19)", false);
              (library_path, "read", "Choice(19)", false);
              (library_path, "read", "(fn(value:Choice)=>value)(make(19))", true);
            ];
          let forward_path = Filename.concat directory "forward.l" in
          Fun.protect
            ~finally:(fun () -> Sys.remove forward_path)
            (fun () ->
              write library_path library;
              write forward_path
                "module Forward import \"library.l\" as S export record Wrapped do value:S::Choice \
                 end signature fn make(x:Nat) returns(r:Wrapped) end signature fn read(x:Wrapped) \
                 returns(r:Nat) end fn make(x:Nat) returns(r:Wrapped) do return \
                 Wrapped{value=S::make(x)} end fn read(x:Wrapped) returns(r:Nat) do return \
                 S::read(x.value) end";
              write main_path
                "import \"forward.l\" as F fn main() returns(r:Nat) do return F::read(F::make(19)) \
                 end";
              let program =
                L_language.Modules.load ~file:main_path |> Elaborate.check |> Prove.admit
              in
              ensure (interpreted program = Ok "19") "transitive sum interpreter";
              ensure (native program = Ok "19") "transitive sum native";
              write forward_path
                "module Forward import \"library.l\" as S signature fn inspect(x:S::Choice) \
                 returns(r:Nat) end fn inspect(x:S::Choice) returns(r:Nat) do return match x with \
                 Empty=>0 Set(payload)=>19 end end";
              write main_path
                "import \"forward.l\" as F import \"library.l\" as S fn main() returns(r:Nat) do \
                 return F::inspect(S::make(19)) end";
              ensure
                (try
                   ignore (L_language.Modules.load ~file:main_path |> Elaborate.check);
                   false
                 with Diagnostic.Error (_, message) ->
                   message = "opaque sum matching requires its defining module")
                "forwarding module acquired match permission")));
  Printf.printf "%d opaque sum, interface, lifetime, and native checks passed\n" !checks
