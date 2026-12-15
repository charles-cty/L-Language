open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"entry-audit.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-entry-audit-" suffix in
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
          (status, read output, read errors)))

let cases =
  [
    (Audit.Satisfiable, "fun entry()do end");
    (Audit.Satisfiable, "fun entry(x:I64)requires x>=-3 requires x<=7 do end");
    (Audit.Inconsistent, "fun entry(x:Integer)requires x>7 requires x<3 do end");
    (Audit.Inconsistent, "fun entry(x:Nat)requires x<0 do end");
    (Audit.Satisfiable, "fun entry(x:I64)requires x==-9223372036854775808 do end");
    (Audit.Inconsistent, "fun entry(x:I64)requires toInteger(x)>9223372036854775807 do end");
    (Audit.Inconsistent, "fun entry(x:I64)requires x==9223372036854775807 requires x+1==x+1 do end");
    ( Audit.Satisfiable,
      "fun entry(x:I64)requires x==9223372036854775806 requires x+1==9223372036854775807 do end" );
    (Audit.Satisfiable, "fun entry(x:Nat)requires x==0 requires x==0 or x-1==0 do end");
    (Audit.Inconsistent, "fun entry(x:Nat)requires x==0 requires x-1==x-1 do end");
    ( Audit.Satisfiable,
      "fun entry(x:I64,b:Bool)requires b requires if b then x==3 else x+9223372036854775807==x end \
       do end" );
    (Audit.Inconsistent, "fun entry(b:Bool)requires b requires not b do end");
    (Audit.Undetermined, "fun entry(x:Integer)requires x*x==2 do end");
    (Audit.Undetermined, "fun entry[n:Nat](xs:Array[Integer,n])requires all(xs>=0)do end");
    ( Audit.Inconsistent,
      "fun entry[n:Nat](xs:Array[Integer,n])requires n==0 requires minimum(xs)==minimum(xs)do end" );
    (Audit.Undetermined, "fun entry[n:Nat](xs:Array[Integer,n])requires n>0 requires minimum(xs)>=0 do end");
    ( Audit.Inconsistent,
      "fun entry[n:Nat](xs:Array[Integer,n])requires n==0 requires n>0 requires all(xs>=0)do end" );
    (Audit.Undetermined, "fun entry(b:borrow Buffer[Nat])requires bufferLength(b)>0 do end");
    (Audit.Undetermined, "fun entry(f:fn(I64)->I64)requires f(0)==0 do end");
    (Audit.Satisfiable, "fun entry(x:Integer)requires min(x,3)==x requires max(x,7)==7 do end");
  ]

let independent_model () =
  let template =
    Syntax.parse ~file:"bounded-entry-model.l"
      "fun entry(x:Integer,y:Integer,b:Bool)requires x>=-3 requires x<=3 requires y>=-3 requires \
       y<=3 requires x>=lowerBound requires x<=upperBound requires b iff x<y requires b implies \
       y==2 requires b do end"
  in
  let fn = List.hd template.functions in
  let rec expression lower upper (term : Syntax.expr) =
    let node =
      match term.node with
      | Syntax.Name "lowerBound" -> Syntax.Number (Z.of_int lower)
      | Syntax.Name "upperBound" -> Syntax.Number (Z.of_int upper)
      | Syntax.Binary (op, a, b) ->
          Syntax.Binary (op, expression lower upper a, expression lower upper b)
      | node -> node
    in
    { term with node }
  in
  for lower = -4 to 4 do
    for upper = -4 to 4 do
      let inputs = List.init 7 (fun index -> index - 3) in
      let possible =
        List.exists
          (fun x ->
            List.exists
              (fun y ->
                List.exists
                  (fun b -> b && x >= lower && x <= upper && b = (x < y) && ((not b) || y = 2))
                  [ false; true ])
              inputs)
          inputs
      in
      let source =
        {
          template with
          functions = [ { fn with requires = List.map (expression lower upper) fn.requires } ];
        }
      in
      let program = Elaborate.check source in
      let entry = List.hd (Audit.run program) in
      ensure
        (entry.status = if possible then Audit.Satisfiable else Audit.Inconsistent)
        "entry audit differs from independent finite scalar/Boolean model"
    done
  done

let () =
  List.iter
    (fun (expected, source) ->
      let program = checked source in
      let entry = List.hd (Audit.run program) in
      ensure (entry.status = expected) (Audit.status_name entry.status ^ ": " ^ source))
    cases;
  independent_model ();
  let program =
    checked
      "fun entry(x:Integer) => (r:Integer)requires x>7 requires x<3 ensures r==0 do return 1 end"
  in
  ensure
    (Prove.success (Prove.run program))
    "inconsistent implication remains a valid partial contract";
  ensure (not (Audit.success (Audit.run program))) "vacuous contract entry was not reported";
  let example = L_language.Modules.load ~file:"../examples/entry_audit.l" |> Elaborate.check in
  let entries = Audit.run example in
  ensure
    (List.map (fun (entry : Audit.entry) -> (entry.subject, entry.status)) entries
    = [
        ("bounded", Audit.Satisfiable);
        ("impossible", Audit.Inconsistent);
        ("vectorEntry", Audit.Undetermined);
        ("main", Audit.Satisfiable);
      ])
    "example entry statuses";
  let record = Audit.json example entries in
  ensure (Yojson.Basic.Util.member "certificate_checked" record = `Bool false) "audit trust label";
  with_file ".l" (fun source ->
      with_file ".json" (fun report ->
          write source "fun entry(x:Integer)requires x>7 requires x<3 do end fun main()do end";
          let status, output, errors =
            execute "../bin/main.exe" [ "audit"; source; "--json"; report ]
          in
          ensure
            (status = Unix.WEXITED 1 && errors = "" && String.contains output ':')
            "CLI inconsistent status";
          let entries =
            Yojson.Basic.from_file report
            |> Yojson.Basic.Util.member "entries"
            |> Yojson.Basic.Util.to_list
          in
          ensure
            (List.map
               (fun entry ->
                 (Yojson.Basic.Util.member "subject" entry, Yojson.Basic.Util.member "status" entry))
               entries
            = [ (`String "entry", `String "inconsistent"); (`String "main", `String "satisfiable") ]
            )
            "CLI audit record";
          write source "fun main()do have false by arithmetic end";
          let status, _, _ = execute "../bin/main.exe" [ "audit"; source ] in
          ensure (status = Unix.WEXITED 0) "entry audit must remain available before body admission";
          let status, _, _ = execute "../bin/main.exe" [ "run"; source ] in
          ensure (status = Unix.WEXITED 1) "audit result authorized unproved execution";
          write source "fun main(xs:Array[Integer,3])requires all(xs>=0)do end";
          let status, output, _ = execute "../bin/main.exe" [ "audit"; source ] in
          ensure
            (status = Unix.WEXITED 0
            && String.ends_with ~suffix:"source input feasibility remains undetermined.\n" output)
            "array relaxation reported feasible"));
  let executable = Sys.getenv_opt "L_CVC5" in
  Fun.protect
    ~finally:(fun () -> Unix.putenv "L_CVC5" (Option.value executable ~default:"cvc5"))
    (fun () ->
      Unix.putenv "L_CVC5" (Filename.concat (Temp.directory ()) "missing-entry-audit-solver");
      let entry = List.hd (Audit.run (checked "fun entry(x:I64)requires x==3 do end")) in
      ensure (entry.status = Audit.Undetermined) "missing solver reported feasible");
  Printf.printf
    "%d entry feasibility, scalar boundary, domain, abstraction, and CLI checks passed\n" !checks
