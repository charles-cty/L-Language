open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"existential-proofs.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-existential-" suffix in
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

let good =
  [
    "fun stop[f:Fail[Nat],n:Nat](xs:Array[I64,n]) effects {f} requires exists v in xs. v>0 fails \
     error:Nat ensures error>0 do return perform f.fail(n) end";
    "theorem prefixes[n:Nat](xs:Array[Nat,n]):(exists k in iota(n). size(take(k,xs))>0) implies n>1 \
     proof assume exists k in iota(n). size(take(k,xs))>0 show n>1 by arithmetic end";
    "theorem outer(n:Nat):(forall i in iota(1). exists j in iota(n). j>i) implies n>1 proof assume \
     forall i in iota(1). exists j in iota(n). j>i show n>1 by arithmetic end";
    "theorem pair[n:Nat](xs:Array[(Nat,Nat),n]):(exists v in xs. v.0>7) implies n>0 proof assume \
     exists v in xs. v.0>7 show n>0 by arithmetic end";
    "theorem nonempty(n:Nat):(exists i in iota(n). true) implies n>0 proof assume exists i in \
     iota(n). true show n>0 by arithmetic end";
    "theorem existsBound(n:Nat,k:I64):(exists i in iota(n). toInteger(i)==toInteger(k)) implies \
     k>=0 proof assume exists i in iota(n). toInteger(i)==toInteger(k) show k>=0 by arithmetic end";
    "theorem nonempty[n:Nat](xs:Array[Nat,n]):(exists v in xs. v>7) implies n>0 proof assume exists v in \
     xs. v>7 show n>0 by arithmetic end";
    "theorem weaken[n:Nat](xs:Array[Nat,n]):(exists i in iota(n). xs[i]>7) implies exists i in iota(n). \
     xs[i]>0 proof assume exists i in iota(n). xs[i]>7 show exists i in iota(n). xs[i]>0 by \
     arithmetic end";
    "theorem weaken[n:Nat](xs:Array[I64,n]):(exists v in xs. v>7) implies exists v in xs. v>0 proof \
     assume exists v in xs. v>7 show exists v in xs. v>0 by arithmetic end";
    "theorem contradiction[n:Nat](xs:Array[Nat,n]):(exists i in iota(n). xs[i]>0) implies (forall i in \
     iota(n). xs[i]==0) implies false proof assume exists i in iota(n). xs[i]>0 assume forall i in \
     iota(n). xs[i]==0 show false by arithmetic end";
    "theorem contradiction[n:Nat](xs:Array[Nat,n]):(exists v in xs. v>0) implies (forall v in xs. v==0) \
     implies false proof assume exists v in xs. v>0 assume forall v in xs. v==0 show false by \
     arithmetic end";
    "theorem nested(n:Nat,m:Nat):(exists i in iota(n). exists j in iota(m). i<j) implies n>0 and \
     m>1 proof assume exists i in iota(n). exists j in iota(m). i<j show n>0 and m>1 by arithmetic \
     end";
    "theorem nested(n:Nat):(exists i in iota(n). exists j in iota(i). true) implies n>1 proof \
     assume exists i in iota(n). exists j in iota(i). true show n>1 by arithmetic end";
    "theorem bools[n:Nat](bits:Array[Bool,n]):any(bits) implies n>0 proof assume any(bits) show n>0 by \
     arithmetic end";
    "theorem matrix[m:Nat,n:Nat](bits:Array[Bool,m,n]):(exists i in iota(m). exists j in iota(n). \
     bits[i,j]) implies m>0 and n>0 proof assume exists i in iota(m). exists j in iota(n). \
     bits[i,j] show m>0 and n>0 by arithmetic end";
    "theorem dual[n:Nat](xs:Array[I64,n]):(not forall v in xs. v<=7) implies n>0 proof assume not forall \
     v in xs. v<=7 show n>0 by arithmetic end";
    "theorem literal(x:I64):(exists v in [3,7,11]. v==x) implies x>=3 and x<=11 proof assume \
     exists v in [3,7,11]. v==x show x>=3 and x<=11 by arithmetic end";
    "theorem literalBit(b:Bool):(exists v in [false]. v==b) implies not b proof assume exists v in \
     [false]. v==b show not b by arithmetic end";
    "theorem empty():(exists i in iota(0). true) implies false proof assume exists i in iota(0). \
     true show false by arithmetic end";
    "theorem conjunction(n:Nat):(true and (exists i in iota(n). i>=0)) implies n>0 proof assume \
     true and (exists i in iota(n). i>=0) show n>0 by arithmetic end";
    "theorem scalar(n:Nat):(exists i in iota(n). i>3) implies n>=5 proof assume exists i in \
     iota(n). i>3 show n>=5 by arithmetic end";
    "theorem same(n:Nat):(exists i in iota(n). i>3) implies exists j in iota(n). j>3 proof assume \
     exists i in iota(n). i>3 show exists j in iota(n). j>3 by arithmetic end";
    "fun use[n:Nat](xs:Array[I64,n]) requires exists v in xs. v>0 ensures n>0 do end";
    "fun use[n:Nat](xs:Array[I64,n]) ensures (exists v in xs. v>0) implies n>0 do end";
    "fun use[n:Nat](xs:Array[I64,n]) do if exists v in xs. v>0 then have n>0 proof show n>0 by arithmetic \
     end end end";
    "fun use[n:Nat](xs:Array[I64,n]) requires exists i in iota(n). xs[i]>0 do have exists v in xs. v>0 by \
     arithmetic end";
    "fun use[n:Nat](xs:Array[I64,n]) requires exists v in xs. v>0 do have exists i in iota(n). xs[i]>0 by \
     arithmetic end";
    "fun use(xs:borrow MutSlice[Nat]) requires exists v in values(xs). v>0 ensures viewLength(xs)>0 \
     do fill(xs,0) end";
    "fun use(b:borrow Buffer[Nat]) requires exists v in bufferValues(b). v>0 ensures \
     bufferLength(b)>0 do end";
    "fun use(b:borrow Buffer[Nat]) requires exists v in bufferValues(b). v>0 ensures exists v in \
     old(bufferValues(b)). v>0 do end";
  ]

let bad =
  [
    "fun stop[f:Fail[Nat],n:Nat](xs:Array[I64,n]) effects {f} requires exists v in xs. v>0 fails \
     error:Nat ensures error>1 do return perform f.fail(n) end";
    "theorem witnesses(n:Nat,m:Nat):(exists i in iota(n). i==0) implies (exists i in iota(m). \
     i==1) implies false proof assume exists i in iota(n). i==0 assume exists i in iota(m). i==1 \
     show false by arithmetic end";
    "fun use() do have true proof have exists i in iota(0). true by arithmetic show true by \
     reflexivity end end";
    "theorem allFromSome[n:Nat](xs:Array[I64,n]):(exists v in xs. v>0) implies forall v in xs. v>0 proof \
     assume exists v in xs. v>0 show forall v in xs. v>0 by arithmetic end";
    "theorem wrong(n:Nat):(exists i in iota(n). true) implies n>1 proof assume exists i in \
     iota(n). true show n>1 by arithmetic end";
    "theorem distinct[n:Nat](xs:Array[Nat,n]):(exists v in xs. v==0) implies (exists v in xs. v==1) \
     implies false proof assume exists v in xs. v==0 assume exists v in xs. v==1 show false by \
     arithmetic end";
    "theorem nested(n:Nat,m:Nat):(exists i in iota(n). exists j in iota(m). i<j) implies n>1 proof \
     assume exists i in iota(n). exists j in iota(m). i<j show n>1 by arithmetic end";
    "theorem guard(n:Nat,b:Bool):(b implies exists i in iota(n). true) implies n>0 proof assume b \
     implies exists i in iota(n). true show n>0 by arithmetic end";
    "theorem disjunction(n:Nat):((exists i in iota(n). true) or n==0) implies n>0 proof assume \
     (exists i in iota(n). true) or n==0 show n>0 by arithmetic end";
    "theorem absent(n:Nat):(not exists i in iota(n). i>0) implies n==0 proof assume not exists i \
     in iota(n). i>0 show n==0 by arithmetic end";
    "theorem literal(x:I64):(exists v in [3,7,11]. v==x) implies x==7 proof assume exists v in \
     [3,7,11]. v==x show x==7 by arithmetic end";
    "theorem unused(n:Nat):n>0 proof have (exists i in iota(n). true) implies n>0 proof assume \
     exists i in iota(n). true show n>0 by arithmetic end show n>0 by arithmetic end";
    "fun use[n:Nat](xs:Array[I64,n]) do if exists v in xs. v>0 then have n>0 by arithmetic else have n>0 \
     by arithmetic end end";
    "fun use[n:Nat](xs:Array[I64,n]) do if exists v in xs. v>0 then have n>0 by arithmetic end have n>0 \
     by arithmetic end";
    "fun use(xs:borrow MutSlice[Nat]) requires exists v in values(xs). v>0 ensures exists v in \
     values(xs). v>0 do fill(xs,0) end";
    "fun use(xs:borrow MutSlice[Nat]) requires exists v in values(xs). v>0 ensures forall v in \
     values(xs). v>0 do end";
    "fun use(b:borrow Buffer[Nat]) requires bufferLength(b)==0 and bufferCapacity(b)>=1 ensures \
     exists v in old(bufferValues(b)). v>0 do assert tryAppend(b,[7]) end";
    "fun use[n:Nat](xs:Array[I64,n]) requires exists i in iota(n). xs[i]>0 do have xs[n]==xs[n] by \
     reflexivity end";
  ]

let good_program source =
  let p = checked source in
  let report = Prove.run p in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit p);
  p

let () =
  let template =
    Syntax.parse ~file:"existential-bound-model.l"
      "fun bound(n:Nat,k:Nat) requires n==3 requires k==1 ensures (exists i in iota(n). i>=k) \
       implies n>k+1 do end"
  in
  let declaration = List.hd template.functions in
  let fixed name value =
    Syntax.expr declaration.span
      (Syntax.Binary
         ( `Equal,
           Syntax.expr declaration.span (Syntax.Name name),
           Syntax.expr declaration.span (Syntax.Number (Z.of_int value)) ))
  in
  for n = 0 to 7 do
    for k = 0 to 8 do
      let premise = ref false in
      for i = 0 to n - 1 do
        if i >= k then premise := true
      done;
      let expected = (not !premise) || n > k + 1 in
      let program =
        Elaborate.check
          {
            template with
            functions = [ { declaration with requires = [ fixed "n" n; fixed "k" k ] } ];
          }
      in
      ensure
        (Prove.success (Prove.run program) = expected)
        "existential elimination differs from independent bounded implication model"
    done
  done;
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let p = checked source in
      ensure (not (Prove.success (Prove.run p))) source;
      if Core.proofs p <> [] then
        ensure
          (try
             ignore (Prove.admit p);
             false
           with Diagnostic.Error _ -> true)
          ("existential premise admitted a false erased claim: " ^ source))
    bad;
  with_file ".l" (fun source ->
      write source
        "fun requirePositive[n:Nat](xs:Array[I64,n]) requires exists v in xs. v>0 do end fun main() do \
         requirePositive([-3,0,-7]) end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"has an unproved precondition; execution rejected"
                     errors)
                ("false existential precondition admitted: " ^ errors))
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  let p = good_program (read "../examples/existential_proofs.l") in
  let report = Prove.run p in
  let record = Prove.json p report in
  ensure (Prove.replay p record) "existential proof replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         List.mem "trusted bounded existential elimination" e.dependencies
         && List.exists
              (function Prove.Op (`ExistentialEvidence, _) -> true | _ -> false)
              e.assumptions)
       report.goals)
    "existential witness evidence omitted";
  let admitted = Prove.admit p in
  let rec vectors length =
    if length = 0 then [ [] ]
    else
      List.concat_map
        (fun tail -> List.map (fun value -> value :: tail) [ -3; 0; 11 ])
        (vectors (length - 1))
  in
  for length = 0 to 4 do
    List.iter
      (fun values ->
        let positive = List.exists (fun value -> value > 7) values in
        let vector =
          Interpret.Vector
            (Array.of_list
               (List.map (fun value -> Interpret.Num (Syntax.I64, Z.of_int value)) values))
        in
        let outcome = Interpret.run admitted ~entry:"checkedFirst" [ vector ] in
        ensure
          (match outcome with
          | Ok (Interpret.Num (_, value)) -> positive && Z.equal value (Z.of_int (List.hd values))
          | Error _ -> not positive
          | _ -> false)
          "independent existential entry and first-value model")
      (vectors length)
  done;
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "-3"
    | _ -> false)
    "existential example interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure (status = Unix.WEXITED 0 && result = "-3" && errors = "") "existential example native");
  let resource =
    good_program
      "fun clear(xs:borrow MutSlice[Nat]) requires exists v in values(xs). v>0 ensures exists v in \
       old(values(xs)). v>0 ensures viewLength(xs)>0 ensures forall v in values(xs). v==0 do have \
       viewLength(xs)>0 by arithmetic fill(xs,0) end fun main() => (r:Array[Nat,2]) do buffer b:Nat \
       capacity 2 do assert tryAppend(b,[0,7]) borrow bufferView(b) as xs do clear(xs) end return \
       bufferValues(b) end end"
    |> Prove.admit
  in
  ensure
    (match Interpret.run resource ~entry:"main" [] with
    | Ok value -> Interpret.display value = "[0,0]"
    | _ -> false)
    "existential snapshot and mutated slice interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true resource ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "[0,0]" && errors = "")
        "existential snapshot and mutated slice native");
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-35" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay p stale)) "pre-existential proof rules replayed";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "lemmas.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter (fun path -> if Sys.file_exists path then Sys.remove path) [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Lemmas export theorem nonempty[n:Nat](xs:Array[I64,n]): (exists v in xs. v>0) \
             implies n>0 proof assume exists v in xs. v>0 show n>0 by arithmetic end";
          write main
            "import \"lemmas.l\" as L fun use[n:Nat](xs:Array[I64,n]) => (r:Nat) requires exists v in \
             xs. v>0 ensures r>0 do have n>0 by L::nonempty(xs) return n end fun main() \
             => (r:Nat) do return use([-3,0,11]) end";
          let program = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run program in
          ensure (Prove.success report) "imported existential lemma";
          let proof = Prove.json program report in
          ensure (Prove.replay program proof) "imported existential replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) ->
                 e.subject = "use"
                 && List.mem "trusted bounded existential elimination" e.dependencies
                 && List.mem "theorem:Lemmas::nonempty" e.dependencies)
               report.goals)
            "existential dependencies lost across module application";
          write library
            "module Lemmas export theorem nonempty[n:Nat](xs:Array[I64,n]): (exists v in xs. v>0) \
             implies n>0 proof have false by arithmetic assume exists v in xs. v>0 show n>0 by \
             arithmetic end";
          let changed = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (not (Prove.replay changed proof)) "changed existential module replayed";
          ensure
            (try
               ignore (Prove.admit changed);
               false
             with Diagnostic.Error _ -> true)
            "failed existential theorem supplied erased fact"));
  Printf.printf
    "%d bounded existential elimination, scope, state, replay, and native checks passed\n" !checks
