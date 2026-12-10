open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-module-refinement-" suffix in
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
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true program
        ~entry:"main";
      let status, output, errors = execute executable [] in
      ensure (status = Unix.WEXITED 0 && errors = "") ("refinement native: " ^ errors);
      output)

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Interpret.display value
  | Error error -> failwith error.message

let library =
  "module R signature fn next(x:Nat) returns(r:Nat) requires x<=100 ensures r>x end fn next(v:Nat) \
   returns(out:Nat) requires true ensures out==v+1 do return v+1 end"

let good =
  [
    ( "module R theorem local(x:Nat):x==x proof show x==x by reflexivity end signature fn \
       id(value:Nat) returns(result:Nat) requires value>0 ensures result==value end fn id(x:Nat) \
       returns(r:Nat) requires true ensures r==x do have x==x by local(x) return x end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return R::id(19) end",
      "19" );
    ( "module R signature fn floor[a:Reader[Nat],b:Reader[Nat]](x:Nat) returns(r:Nat) effects \
       {a,b} ensures r>=x end fn floor[left:Reader[Nat],right:Reader[Nat]](value:Nat) \
       returns(out:Nat) effects {left,right} ensures out>=value and out>=0 do return \
       max(value,perform left.get()+perform right.get()) end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return handle first:Reader[Nat] in \
       handle second:Reader[Nat] in R::floor[first,second](2) with return x=>x get() resume k=> \
       resume k(7) end with return y=>y get() resume k=>resume k(3) end end",
      "10" );
    ( "module R signature fn make(value:Nat) returns(result:Nat -> Nat) requires value>0 end fn \
       make(x:Nat) returns(r:Nat -> Nat) requires true do region scratch do return fn(y:Nat)=>x+y \
       end end",
      "import \"library.l\" as R fn main() returns(r:Nat) do let f=R::make(19) return f(7) end",
      "26" );
    ( "module R signature fn count(n:Nat) returns(r:Nat) requires n<=8 ensures true end fn \
       count(value:Nat) returns(out:Nat) requires true ensures true do if value==0 then return 0 \
       else return count(value-1)+1 end end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return R::count(7) end",
      "7" );
    ( "module R signature fn fail[e:Fail[Nat]](b:borrow Buffer[Nat],x:Nat) effects {e} requires \
       bufferLength(b)==0 requires bufferCapacity(b)>0 ensures false fails error:Nat ensures \
       bufferLength(b)==1 end fn fail[errors:Fail[Nat]](out:borrow Buffer[Nat],value:Nat) effects \
       {errors} requires bufferLength(out)<bufferCapacity(out) ensures false fails problem:Nat \
       ensures problem==value and bufferValues(out)==concat(old(bufferValues(out)),[value]) do \
       assert tryAppend(out,[value]) perform errors.fail(value) end",
      "import \"library.l\" as R fn main() returns(r:Bytes) do buffer b:Nat capacity 1 do return \
       handle e:Fail[Nat] in R::fail[e](b,19) with return value=>[] fail(error)=>bufferValues(b) \
       end end end",
      "[19]" );
    ( "module R signature fn fail[e:Fail[Nat]](x:Nat) returns(r:Nat) effects {e} end fn \
       fail[errors:Fail[Nat]](value:Nat) returns(out:Nat) effects {errors} ensures false fails \
       problem:Nat ensures true do return perform errors.fail(value) end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return handle e:Fail[Nat] in \
       R::fail[e](7) with return value=>value fail(error)=>error end end",
      "7" );
    ( library,
      "import \"library.l\" as R fn main() returns(r:Nat) ensures r>7 do return R::next(7) end",
      "8" );
    ( "module R signature fn copy[A,n:Nat](x:Array[A,n]) returns(r:Array[A,n]) requires n>0 \
       ensures size(r)==n end fn copy[B,m:Nat](values:Array[B,m]) returns(result:Array[B,m]) \
       requires true ensures size(result)==m ensures m>=0 do return values end",
      "import \"library.l\" as R fn main() returns(r:Nat[3]) do return R::copy([19,7,23]) end",
      "[19,7,23]" );
    ( "module R signature fn grow(b:borrow Buffer[Nat],v:Nat) requires bufferLength(b)==0 requires \
       bufferCapacity(b)>0 ensures bufferLength(b)==1 end fn grow(out:borrow Buffer[Nat],x:Nat) \
       requires bufferLength(out)<bufferCapacity(out) ensures \
       bufferLength(out)==old(bufferLength(out))+1 ensures \
       bufferValues(out)==concat(old(bufferValues(out)),[x]) do assert tryAppend(out,[x]) end",
      "import \"library.l\" as R fn main() returns(r:Bytes) do buffer b:Nat capacity 1 do \
       R::grow(b,19) return bufferValues(b) end end",
      "[19]" );
    ( "module R signature fn fail[e:Fail[Nat]](x:Nat) returns(r:Nat) effects {e} ensures false \
       fails error:Nat ensures error>=x end fn fail[errors:Fail[Nat]](value:Nat) returns(out:Nat) \
       effects {errors} ensures false fails problem:Nat ensures problem==value+1 do return perform \
       errors.fail(value+1) end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return handle e:Fail[Nat] in \
       R::fail[e](7) with return value=>value fail(error)=>error end end",
      "8" );
    ( "module R signature fn id[c:Reader[Nat]](x:Nat) returns(r:Nat) effects {c} ensures r==x end \
       fn id[reader:Reader[Nat]](value:Nat) returns(result:Nat) ensures result==value do return \
       value end",
      "import \"library.l\" as R fn main() returns(r:Nat) do return handle c:Reader[Nat] in \
       R::id[c](19) with return value=>value get() resume k=>resume k(23) end end",
      "19" );
    ( "module R signature fn constant() returns(r:Nat) ensures r>0 end total fn constant() \
       returns(r:Nat) ensures r==19 do return 19 end",
      "import \"library.l\" as R fn main() returns(r:Nat) ensures r>0 do return R::constant() end",
      "19" );
    ( "module R signature fn copy[n:Nat](x:Nat[n]) returns exists k:Nat.(r:Nat[k]) requires n>0 \
       ensures k==n end fn copy[m:Nat](values:Nat[m]) returns exists \
       length:Nat.(result:Nat[length]) requires true ensures length==m ensures result==values do \
       return values end",
      "import \"library.l\" as R fn main() returns(r:Nat[3]) do return R::copy([19,7,23]) end",
      "[19,7,23]" );
  ]

let () =
  let directory = Temp.file "l-refinement-directory-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  let module_path = Filename.concat directory "library.l"
  and main_path = Filename.concat directory "main.l" in
  Fun.protect
    ~finally:(fun () ->
      List.iter
        (fun path -> if Sys.file_exists path then Sys.remove path)
        [ module_path; main_path ];
      Unix.rmdir directory)
    (fun () ->
      let load library application =
        write module_path library;
        write main_path application;
        L_language.Modules.load ~file:main_path |> Elaborate.check
      in
      List.iteri
        (fun index (library, application, expected) ->
          let program = load library application in
          let report = Prove.run program in
          ensure (Prove.success report)
            (Printf.sprintf "module refinement positive %d: %s" index
               (Yojson.Basic.to_string (Prove.json program report)));
          let admitted = Prove.admit program in
          ensure (interpreted admitted = expected) "refinement interpreter";
          ensure (native admitted = expected) "refinement sanitized native")
        good;
      let valid =
        load library
          "import \"library.l\" as R fn main() returns(r:Nat) ensures r>7 do return R::next(7) end"
        |> Prove.admit
      in
      let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
      for n = 0 to 101 do
        ensure
          (Interpret.run valid ~entry:"R::next$implementation" [ nat n ] = Ok (nat (n + 1)))
          "independent implementation wider-domain model";
        match Interpret.run valid ~entry:"R::next" [ nat n ] with
        | Ok value -> ensure (n <= 100 && value = nat (n + 1)) "independent public refinement model"
        | Error error ->
            ensure
              (n > 100 && error.message = "PreconditionFailed")
              "public precondition boundary model"
      done;
      let program =
        load library
          "import \"library.l\" as R fn main() returns(r:Nat) ensures r==8 do return R::next(7) end"
      in
      ensure (not (Prove.success (Prove.run program))) "private stronger contract leaked to caller";
      let bad =
        [
          "module R signature fn id(x:Nat) returns(r:Nat) requires x>=1 end fn id(v:Nat) \
           returns(out:Nat) requires v>1 do return v end";
          "module R signature fn id(x:Nat) returns(r:Nat) requires x>=1 ensures r>0 end fn \
           id(v:Nat) returns(out:Nat) requires true ensures out>0 do return v end";
          "module R signature fn id(x:Nat) returns(r:Nat) ensures r==x end fn id(v:Nat) \
           returns(out:Nat) ensures out==v+1 do return v end";
          "module R signature fn id(x:Nat) returns(r:Nat) ensures r>x end fn id(v:Nat) \
           returns(out:Nat) ensures out>=v do return v end";
          "module R signature fn id(x:Nat) returns(r:Nat) ensures r==x end fn id(v:Nat) \
           returns(out:Nat) ensures out==v do return v+1 end";
          "module R signature total fn id(x:Nat) returns(r:Nat) requires x>0 end fn id(v:Nat) \
           returns(out:Nat) requires true do var n=v while n>0 do n:=n-1 end return 0 end";
          "module R signature fn id[n:Nat](xs:Nat[n]) returns(r:Nat) requires n==0 ensures r==0 \
           end fn id[m:Nat](values:Nat[m]) returns(out:Nat) requires m==0 ensures out==values[0] \
           do return 0 end";
          "module R signature fn fail[e:Fail[Nat]](x:Nat) returns(r:Nat) effects {e} ensures false \
           fails error:Nat ensures error==x end fn fail[errors:Fail[Nat]](value:Nat) \
           returns(out:Nat) effects {errors} ensures false fails problem:Nat ensures \
           problem>=value do return perform errors.fail(value+1) end";
          "module R signature fn fail[e:Fail[Nat]](x:Nat,b:borrow Buffer[Nat]) effects {e} \
           requires bufferLength(b)==0 requires bufferCapacity(b)>0 ensures false fails error:Nat \
           ensures bufferLength(b)==1 end fn fail[errors:Fail[Nat]](value:Nat,out:borrow \
           Buffer[Nat]) effects {errors} requires true ensures false fails problem:Nat ensures \
           true do perform errors.fail(value) end";
        ]
      in
      List.iteri
        (fun index library ->
          let program =
            load library "import \"library.l\" as R fn main() returns(r:Nat) do return 19 end"
          in
          ensure
            (not (Prove.success (Prove.run program)))
            (Printf.sprintf "invalid behavioral refinement %d" index))
        bad;
      let strengthened =
        load
          "module R signature fn id(x:Nat) returns(r:Nat) requires x>=1 end fn id(v:Nat) \
           returns(out:Nat) requires v>1 do return v end"
          "import \"library.l\" as R fn main() returns(r:Nat) do return R::id(1) end"
      in
      ensure
        (try
           ignore (Prove.admit strengthened);
           false
         with Diagnostic.Error _ -> true)
        "strengthened implementation precondition admitted";
      with_file ".native" (fun output ->
          List.iter
            (fun args ->
              let status, _, _ = execute "../bin/main.exe" args in
              ensure (status = Unix.WEXITED 1) "strengthened precondition CLI admission")
            [
              [ "check"; main_path ];
              [ "run"; main_path ];
              [ "build"; main_path; "-o"; output ];
              [ "build"; main_path; "--development"; "-o"; output ];
            ]);
      let invalid =
        load
          "module R signature fn next(x:Nat) returns(r:Nat) ensures r>x end fn next(v:Nat) \
           returns(out:Nat) ensures out>=v do return v end"
          "import \"library.l\" as R fn main() returns(r:Nat) do let value=R::next(7) have value>7 \
           by arithmetic return value end"
      in
      ensure
        (try
           ignore (Prove.admit invalid);
           false
         with Diagnostic.Error _ -> true)
        "unproved refinement supplied evidence to erased claim";
      with_file ".native" (fun output ->
          List.iter
            (fun args ->
              let status, _, _ = execute "../bin/main.exe" args in
              ensure (status = Unix.WEXITED 1) "unproved refinement claim CLI admission")
            [
              [ "check"; main_path ];
              [ "run"; main_path ];
              [ "build"; main_path; "-o"; output ];
              [ "build"; main_path; "--development"; "-o"; output ];
            ]);
      let public =
        load library
          "import \"library.l\" as R fn main() returns(r:Nat) ensures r>7 do return R::next(7) end"
      in
      let report = Prove.run public in
      let record = Prove.json public report in
      ensure (Prove.replay public record) "refinement report replay";
      ensure
        ((Core.syntax public).module_refinements = [ ("R::next", "R::next$implementation") ])
        "explicit refinement identity missing";
      let old =
        match record with
        | `Assoc fields ->
            `Assoc
              (List.map
                 (fun (key, value) ->
                   (key, if key = "rules_version" then `String "l-rules-26" else value))
                 fields)
        | _ -> assert false
      in
      ensure (not (Prove.replay public old)) "refinement old rules replayed";
      ensure
        (not (List.mem "R::next$implementation" (Core.syntax public).module_exports))
        "private refinement helper exported";
      let facts = Facts.project public in
      let find name =
        List.find (fun (s : Facts.symbol) -> s.category = "function" && s.name = name) facts.symbols
      in
      let helper = (find "R::next$implementation").id and wrapper = (find "R::next").id in
      ensure
        (List.exists
           (fun (f : Facts.fact) ->
             f.relation = "DirectCall"
             &&
             match f.fields with
             | [ _; caller; callee ] -> caller = wrapper && callee = helper
             | _ -> false)
           facts.facts)
        "refinement wrapper call omitted from analysis";
      let status, _, _ =
        execute "../bin/main.exe"
          [ "run"; main_path; "--entry"; "R::next$implementation"; "--arg"; "7" ]
      in
      ensure (status = Unix.WEXITED 1) "private refinement helper exposed as CLI entry";
      write module_path
        "module R signature fn next(x:Nat) returns(r:Nat) requires x<=100 ensures r>x end fn \
         next(v:Nat) returns(out:Nat) requires true ensures out==v+1 do return v+1 end // Evidence \
         changes when an imported source changes.\n";
      let changed = L_language.Modules.load ~file:main_path |> Elaborate.check in
      ensure (not (Prove.replay changed record)) "stale refinement report replayed");
  List.iter
    (fun source ->
      let program = Elaborate.parse_and_check ~file:"refinement-negative.l" source in
      ensure (not (Prove.success (Prove.run program))) "unrelated typed outcomes conflated")
    [
      "fn get[e:Reader[Nat]]() returns(r:Nat) effects {e} ensures r==0 do return perform e.get() \
       end";
      "fn get[e:Reader[Nat]]() returns(r:Bool) effects {e} ensures r do return perform \
       e.get()==perform e.get() end";
      "fn next(x:Nat) returns(r:Nat) ensures r>x do return x+1 end fn compare() returns(r:Bool) \
       ensures r do return next(0)==next(1) end";
    ];
  let template =
    Syntax.parse_unit ~file:"refinement-variance.l"
      "module R signature fn constant(x:Nat) returns(r:Nat) requires x<=0 ensures r>=0 end fn \
       constant(value:Nat) returns(out:Nat) requires value<=0 ensures out>=0 do return 5 end"
  in
  let signature = List.hd template.signatures
  and implementation = List.hd template.implementation.functions in
  let resolver : L_language.Modules.resolver =
    {
      lookup_name = (fun _ name -> name);
      record_type_count = (fun _ -> None);
      lookup_proof = (fun _ name -> name);
    }
  in
  let comparison parameter operator bound =
    Syntax.expr signature.span
      (Syntax.Binary
         ( operator,
           Syntax.expr signature.span (Syntax.Name parameter),
           Syntax.expr signature.span (Syntax.Number (Z.of_int bound)) ))
  in
  List.iter
    (fun public_max ->
      List.iter
        (fun private_max ->
          List.iter
            (fun public_min ->
              List.iter
                (fun private_min ->
                  let signature =
                    {
                      signature with
                      requires = [ comparison "x" "<=" public_max ];
                      ensures = [ comparison "r" ">=" public_min ];
                    }
                  in
                  let implementation =
                    {
                      implementation with
                      requires = [ comparison "value" "<=" private_max ];
                      ensures = [ comparison "out" ">=" private_min ];
                    }
                  in
                  let declarations =
                    L_language.Modules.interface resolver signature implementation
                  in
                  let program = Syntax.program declarations [] |> Elaborate.check in
                  let expected =
                    public_max <= private_max && private_min <= 5 && public_min <= private_min
                  in
                  ensure
                    (Prove.success (Prove.run program) = expected)
                    "independent finite refinement-variance model")
                [ 0; 5; 6 ])
            [ 0; 5; 6 ])
        [ 0; 2; 4 ])
    [ 0; 2; 4 ];
  Printf.printf "%d module refinement, contract, state, and native checks passed\n" !checks
