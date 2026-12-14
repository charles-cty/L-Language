open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read file =
  let channel = open_in_bin file in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write file source =
  let channel = open_out_bin file in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let file = Temp.file "l-module-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists file then Sys.remove file)
    (fun () -> action file)

let execute executable arguments =
  with_file ".stdout" (fun output ->
      with_file ".stderr" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
          (status, read output, read errors)))

let lc arguments = execute "../bin/main.exe" arguments

let library =
  "module Numbers signature fn next(value:I64) returns (result:I64) requires value>=0 requires \
   value<9223372036854775807 ensures result==value+1 end fn privateNext(x:I64) returns (r:I64) do \
   return x+1 end fn next(input:I64) returns (output:I64) do return privateNext(input) end"

let application =
  "module Application import \"numbers.l\" as Numbers signature fn main() returns (result:I64) \
   ensures result==4 end fn main() returns (answer:I64) do return Numbers::next(3) end"

let () =
  let directory = Temp.file "l-modules-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  let files = ref [] and directories = ref [] in
  Fun.protect
    ~finally:(fun () ->
      List.iter (fun file -> if Sys.file_exists file then Sys.remove file) !files;
      List.iter Unix.rmdir !directories;
      Unix.rmdir directory)
    (fun () ->
      let put name source =
        let file = Filename.concat directory name in
        if not (List.mem file !files) then files := file :: !files;
        write file source;
        file
      in
      let main = put "main.l" application in
      ignore (put "numbers.l" library);
      let load () = Modules.load ~file:main |> Elaborate.check in
      let interpret p =
        match Interpret.run (Prove.admit p) ~entry:"main" [] with
        | Ok value -> Interpret.display value
        | Error failure -> failwith failure.message
      in
      let check_run expected =
        let p = load () in
        ensure (interpret p = expected) "linked module execution";
        p
      in
      let program = check_run "4" in
      ensure
        (Prove.success (Prove.run program))
        "module implementation and imported contract proofs";
      let syntax = Core.syntax program in
      ensure (List.length syntax.source_files = 2) "module source manifest";
      ensure
        (List.mem "Numbers::next" syntax.module_exports)
        "public function missing from export table";
      ensure
        (not (List.mem "Numbers::privateNext" syntax.module_exports))
        "private helper was exported";
      let proof = Prove.json program (Prove.run program) in
      ensure (Prove.replay program proof) "linked proof report replay";
      let projection = Facts.project program in
      let symbol name =
        List.find
          (fun (s : Facts.symbol) -> s.category = "function" && s.name = name)
          projection.symbols
      in
      let next = (symbol "Numbers::next").id
      and private_next = (symbol "Numbers::privateNext").id in
      ensure
        (List.mem { Facts.relation = "Exported"; fields = [ next ] } projection.facts
        && not
             (List.mem { Facts.relation = "Exported"; fields = [ private_next ] } projection.facts)
        )
        "analysis export facts disagree with module visibility";
      let facts_directory = Filename.concat directory "facts" in
      Unix.mkdir facts_directory 0o700;
      directories := facts_directory :: !directories;
      Facts.run ~rules:"../analysis/analysis.dl" ~directory:facts_directory program;
      Array.iter
        (fun file -> files := Filename.concat facts_directory file :: !files)
        (Sys.readdir facts_directory);
      let cross = read (Filename.concat facts_directory "CrossModuleCall.csv") in
      ensure
        (String.trim cross = Printf.sprintf "%d\t%d" (symbol "main").id next)
        "relational projection lost cross-module call identity";
      let manifest = Yojson.Basic.Util.member "modules" proof |> Yojson.Basic.Util.to_list in
      ensure (List.length manifest = 2) "proof report omitted module source digests";
      let status, output, errors = lc [ "run"; main ] in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "4" && errors = "")
        "CLI module loading";
      let status, output, errors = lc [ "run"; main; "--entry"; "Numbers::next"; "--arg"; "3" ] in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "4" && errors = "")
        "qualified CLI entry adapter";
      let status, _, errors = lc [ "run"; main; "--entry"; "Numbers::privateNext"; "--arg"; "3" ] in
      ensure
        (status = Unix.WEXITED 1 && String.contains errors ':')
        "private CLI entry was accepted";
      let status, _, errors =
        lc [ "run"; main; "--entry"; "Numbers::next"; "--arg"; "Numbers::privateNext(3)" ]
      in
      ensure
        (status = Unix.WEXITED 1 && String.starts_with ~prefix:"<argument>" errors)
        "CLI argument AST bypassed export checking";
      with_file "" (fun executable ->
          let status, _, errors =
            lc
              [
                "build"; main; "--runtime"; "../runtime/l_runtime.h"; "--sanitize"; "-o"; executable;
              ]
          in
          ensure (status = Unix.WEXITED 0) ("native module build: " ^ errors);
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "4" && errors = "")
            "sanitized module execution");
      let old = library ^ "\n// An unrelated private edit still changes source evidence.\n" in
      ignore (put "numbers.l" old);
      let changed = load () in
      ensure (not (Prove.replay changed proof)) "imported source edit reused old proof evidence";
      ignore (put "numbers.l" library);
      let reject ?call source message =
        ignore (put "main.l" source);
        try
          ignore (Prove.admit (load ()));
          failwith ("expected module rejection: " ^ message)
        with Diagnostic.Error (_, actual) ->
          ensure (String.starts_with ~prefix:message actual) actual;
          Option.iter
            (fun name ->
              let suffix =
                "call to " ^ name ^ " has an unproved precondition; execution rejected"
              in
              ensure (String.ends_with ~suffix actual) actual)
            call
      in
      reject "import \"numbers.l\" as N fn main() returns (r:I64) do return N::privateNext(3) end"
        "privateNext is not exported";
      reject "import \"numbers.l\" as N fn main() returns (r:I64) do return privateNext(3) end"
        "unsupported primitive";
      reject "import \"numbers.l\" as N fn main() returns (r:I64) do return Missing::next(3) end"
        "unknown module alias";
      reject
        "import \"numbers.l\" as N import \"numbers.l\" as N fn main() returns (r:I64) do return 0 \
         end"
        "duplicate import alias";
      reject "import \"absent.l\" as Missing fn main() returns (r:I64) do return 0 end"
        "cannot read module";
      reject
        "module Main signature fn missing() returns (r:I64) end fn main() returns (r:I64) do \
         return 0 end"
        "signature missing has no implementation";
      reject "signature fn main() returns (r:I64) end fn main() returns (r:I64) do return 0 end"
        "function signatures require a module declaration";
      reject
        "module Main signature fn main(x:I64) returns (r:I64) end fn main() returns (r:I64) do \
         return 0 end"
        "implementation of main has a different interface arity";
      reject
        "module Main signature fn main(x:I64) returns (r:I64) end fn main(x:Nat) returns (r:I64) \
         do return 0 end"
        "implementation of main does not match";
      reject
        "module Main signature fn main() returns (r:I64) end fn main() returns (r:I64) effects \
         {files} do return 0 end"
        "implementation of main does not match";
      reject ~call:"main$implementation"
        "module Main signature fn main(x:I64) returns (r:I64) requires x>=0 end fn main(x:I64) \
         returns (r:I64) requires x>0 do return x end"
        "precondition unproved: (x > 0)";
      ignore
        (put "main.l"
           "module Main signature fn main(x:I64) returns (r:I64) ensures r==x end fn main(x:I64) \
            returns (r:I64) ensures r==x+1 do return x end");
      ensure (not (Prove.success (Prove.run (load ())))) "false implementation contract accepted";
      ignore
        (put "main.l"
           "module Main signature fn main() returns (r:I64) end total fn main() returns (r:I64) do \
            return 0 end");
      ensure (Prove.success (Prove.run (load ()))) "total implementation of partial interface";
      reject
        "module Main signature fn main() returns (r:I64) ensures r==private() end fn private() \
         returns (r:I64) do return 3 end fn main() returns (r:I64) do return 3 end"
        "module interface cannot refer to private function";
      reject
        "module Main signature fn main() returns (r:I64) end signature fn main() returns (r:I64) \
         end fn main() returns (r:I64) do return 0 end"
        "duplicate signature";
      reject
        "module Main signature fn main(x:I64,x:I64) returns (r:I64) end fn main(a:I64,b:I64) \
         returns (r:I64) do return a end"
        "duplicate signature binding";
      reject ~call:"Numbers::next"
        "import \"numbers.l\" as N fn main() returns (r:I64) do return N::next(-1) end"
        "precondition ";
      let cycle = put "cycle.l" "module Cycle import \"main.l\" as Main" in
      ignore cycle;
      reject "module Main import \"cycle.l\" as Cycle" "cyclic module import";
      let raw = put "raw.l" "fn value() returns (r:I64) do return 0 end" in
      ignore raw;
      reject "import \"raw.l\" as Raw" "imported source needs a module declaration";
      let other = put "other.l" "module Numbers" in
      ignore other;
      reject "import \"numbers.l\" as One import \"other.l\" as Two"
        "module name Numbers is already used";
      ignore (put "main.l" "module Hidden fn main() returns (r:I64) do return 7 end");
      let status, _, _ = lc [ "check"; main ] in
      ensure (status = Unix.WEXITED 0) "checking a module needs no public main";
      let status, _, errors = lc [ "run"; main ] in
      ensure
        (status = Unix.WEXITED 1 && String.starts_with ~prefix:"<internal>" errors)
        "private entry must be rejected";
      ignore
        (put "numbers.l"
           "module Numbers signature fn value() returns (r:I64) end fn value() returns (r:I64) do \
            return 7 end");
      ignore
        (put "main.l"
           "import \"numbers.l\" as N fn main() returns (r:I64) ensures r==7 do return N::value() \
            end");
      let hidden = load () in
      ensure
        (not (Prove.success (Prove.run hidden)))
        "caller proof unfolded a hidden implementation";
      ignore
        (put "numbers.l"
           "module Numbers signature fn value() returns (r:I64) ensures r==7 end fn value() \
            returns (r:I64) do return 7 end");
      let established = load () in
      ensure
        (Prove.success (Prove.run established))
        "established export contract unavailable to caller";
      ignore
        (put "numbers.l"
           "module Numbers signature fn value() returns (r:I64) ensures r==7 end fn value() \
            returns (r:I64) do return 3 end");
      let wrong = load () in
      let wrong_report = Prove.run wrong in
      ensure (not (Prove.success wrong_report)) "unproved exported contract was accepted";
      ensure
        (List.exists
           (fun (goal : Prove.evidence) -> goal.subject = "main" && not (Prove.proved goal))
           wrong_report.goals)
        "caller used an unproved exported postcondition";
      ignore (put "numbers.l" library);
      ignore (put "main.l" application);
      let sub = Filename.concat directory "sub" in
      Unix.mkdir sub 0o700;
      directories := sub :: !directories;
      ignore
        (put "sub/left.l"
           "module Left import \"../numbers.l\" as N signature fn value() returns (r:I64) end fn \
            value() returns (r:I64) do return N::next(1) end");
      ignore
        (put "sub/right.l"
           "module Right import \"../numbers.l\" as N signature fn value() returns (r:I64) end fn \
            value() returns (r:I64) do return N::next(2) end");
      ignore
        (put "main.l"
           "import \"sub/left.l\" as L import \"sub/right.l\" as R fn main() returns (r:I64) do \
            return L::value()+R::value() end");
      let diamond = check_run "5" in
      ensure (List.length (Core.syntax diamond).source_files = 4) "diamond dependency loaded twice";
      ignore
        (put "main.l"
           "import \"numbers.l\" as First import \"./numbers.l\" as Second fn main() returns \
            (r:I64) do return First::next(1)+Second::next(2) end");
      let shared = check_run "5" in
      ensure
        (List.length (Core.syntax shared).source_files = 2)
        "path aliases created duplicate module identity";
      ignore
        (put "numbers.l"
           "module Numbers signature fn first[n:Nat](x:I64[n]) returns (r:I64) requires n>0 end fn \
            first[m:Nat](values:I64[m]) returns (answer:I64) do return values[0] end");
      ignore
        (put "main.l"
           "import \"numbers.l\" as N fn main() returns (r:I64) do return N::first([3,7]) end");
      ignore (check_run "3");
      ignore
        (put "numbers.l"
           "module Numbers signature fn positive[n:Nat](x:I64[n]) returns exists k:Nat.(r:I64[k]) \
            end fn positive[m:Nat](values:I64[m]) returns exists count:Nat.(answer:I64[count]) do \
            return compress(values>0,values) end");
      ignore
        (put "main.l"
           "import \"numbers.l\" as N fn main() returns (r:Nat) do let \
            unpack(k,values)=N::positive([3,-1,7]) return k end");
      ignore (check_run "2");
      ignore
        (put "numbers.l"
           "module Numbers signature fn identity[n:Nat](x:I64[n]) returns (r:I64[n]) ensures r==x \
            end fn identity[m:Nat](values:I64[m]) returns (answer:I64[m]) do return values end");
      let native_source =
        "import \"numbers.l\" as N fn main() returns (r:I64[2,2]) do return \
         rank(N::identity,1)(reshape([2,2],[3,7,11,13])) end"
      in
      ignore (put "main.l" native_source);
      ignore (check_run "reshape([2,2],[3,7,11,13])");
      with_file "" (fun executable ->
          let p = load () in
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
            (Prove.admit p) ~entry:"main";
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0
            && String.trim output = "reshape([2,2],[3,7,11,13])"
            && errors = "")
            "qualified module callback native execution");
      ignore
        (put "main.l"
           "import \"numbers.l\" as N fn main() returns (r:I64) do let f=fn(x:I64)=>x-1 return \
            f(7) end");
      ignore (check_run "6");
      ignore
        (put "numbers.l"
           "module Numbers signature fn make(amount:I64) returns (r:I64 -> I64) end fn \
            make(offset:I64) returns (f:I64 -> I64) do region scratch do return \
            fn(value:I64)=>value-offset end end theorem same(x:Integer):x==x proof calc x ==x by \
            reflexivity end end");
      ignore
        (put "main.l"
           "import \"numbers.l\" as N fn main() returns (r:I64) do return N::make(7)(3) end");
      let closures = check_run "-4" in
      ensure (Prove.success (Prove.run closures)) "imported theorem or returned closure proof";
      with_file "" (fun executable ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
            (Prove.admit closures) ~entry:"main";
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "-4" && errors = "")
            "imported closure capture lifetime");
      ignore
        (put "numbers.l"
           "module Numbers signature fn write(path:String) effects {files} end fn \
            write(destination:String) effects {files} do perform \
            files.write(destination,[65,0,66]) end");
      reject "import \"numbers.l\" as N fn main() do N::write(\"output\") end"
        "callee effects must be declared";
      with_file ".bytes" (fun output ->
          ignore
            (put "main.l"
               "import \"numbers.l\" as N fn copy(path:String) effects {files} do N::write(path) \
                end");
          let status, _, errors =
            lc [ "run"; main; "--entry"; "copy"; "--arg"; Yojson.Basic.to_string (`String output) ]
          in
          ensure
            (status = Unix.WEXITED 0 && errors = "" && read output = "A\000B")
            "imported external-effect interface");
      let symlink = Filename.concat directory "alias.l" in
      Unix.symlink "numbers.l" symlink;
      files := symlink :: !files;
      ignore
        (put "main.l"
           "import \"numbers.l\" as First import \"alias.l\" as Second fn main() do return () end");
      let aliases = load () in
      ensure
        (List.length (Core.syntax aliases).source_files = 2)
        "symlink aliases duplicated module identity");
  Printf.printf
    "%d module-resolution, interface, encapsulation, proof-replay, and native checks passed\n"
    !checks
