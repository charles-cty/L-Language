open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"structured-proofs.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-structured-proof-" suffix in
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

let good =
  [
    "theorem twice[n:Nat](x:Array[Integer,n]):x*2==x+x proof show x*2==x+x by arithmetic end theorem \
     infer[m:Nat](y:Array[Integer,m]):y*2==y+y proof show y*2==y+y by twice end";
    "record Pair[n:Nat] do first:Array[Nat,n],second:Array[Nat,n] end theorem \
     same[n:Nat](p:Pair[n]):size(p.first)==size(p.second) proof show size(p.first)==size(p.second) \
     by arithmetic end theorem wrapped[m:Nat](value:Pair[m]):size(value.first)==size(value.second) \
     proof show size(value.first)==size(value.second) by same(value) end";
    "theorem bounded(n:Nat): forall i in iota(n). i<n proof show forall i in iota(n). i<n by \
     arithmetic end theorem inferred(m:Nat): forall j in iota(m). j<m proof show forall j in \
     iota(m). j<m by bounded end";
    "theorem disjoint(x:Integer):x+1>x proof show x+1>x by arithmetic end theorem \
     chain(y:Integer): y+1>y proof show y+1>y by disjoint end";
    "theorem identity(x:Integer): x==x proof show x==x by reflexivity end theorem use(y:Integer): \
     y==y proof show y==y by identity(y) end";
    "theorem commutative(x:Integer,y:Integer): x+y==y+x proof show x+y==y+x by arithmetic end \
     theorem inferred(a:Integer,b:Integer): a+b==b+a proof show a+b==b+a by commutative end";
    "theorem user(y:Integer): y>=0 implies y+1>0 proof assume y>=0 show y+1>0 by later(y) end \
     theorem later(x:Integer): x>=0 implies x+1>0 proof assume x>=0 show x+1>0 by arithmetic end";
    "theorem implication(x:Integer): x>=0 implies x+1>0 proof assume x>=0 have x+1>=1 by \
     arithmetic show x+1>0 by arithmetic end";
    "theorem nested(x:Integer,y:Integer): x>=0 implies y>=x implies y+1>0 proof assume x>=0 assume \
     y>=x show y+1>0 by arithmetic end";
    "theorem calcWithPremise(x:Integer): x>=0 implies x+1>=1 proof calc (x>=0) implies (x+1>=1) by \
     arithmetic end end";
    "theorem length[n:Nat](x:Array[Nat,n]): size(x)==n proof show size(x)==n by arithmetic end theorem \
     renamed[m:Nat](y:Array[Nat,m]): size(y)==m proof show size(y)==m by length(y) end";
    "theorem bounded(n:Nat): forall i in iota(n). i<n proof show forall j in iota(n). j<n by \
     arithmetic end theorem alpha(m:Nat): forall k in iota(m). k<m proof show forall q in iota(m). \
     q<m by bounded(m) end";
    "theorem bounded(x:Integer): x>=0 implies x+1>0 proof assume x>=0 show x+1>0 by arithmetic end \
     theorem inferred(y:Integer): y>=0 implies y+1>0 proof assume y>=0 show y+1>0 by bounded end";
    "theorem nonnegative(x:Nat): x>=0 proof show x>=0 by arithmetic end theorem constant(): 7>=0 \
     proof show 7>=0 by nonnegative(7) end";
    "theorem ordered[n:Nat](x:Array[Nat,n]): (forall i in iota(n). x[i]>0) implies (forall i in iota(n). \
     x[i]>=0) proof assume forall j in iota(n). x[j]>0 show forall k in iota(n). x[k]>=0 by \
     arithmetic end";
  ]

let unproved =
  [
    "theorem arithmetic(x:Integer):false proof show false by arithmetic end";
    "theorem hidden(n:Nat):forall i in iota(n). i<n proof assume false show forall i in iota(n). \
     i<n by arithmetic end";
    "theorem same[n:Nat](x:Array[Nat,n],y:Array[Nat,n]):size(x)==size(y) proof show size(x)==size(y) by \
     arithmetic end theorem wrong[m:Nat,k:Nat](a:Array[Nat,m],b:Array[Nat,k]):size(a)==size(b) proof show \
     size(a)==size(b) by same(a,b) end";
    "theorem natural(x:Nat):x>=0 proof show x>=0 by arithmetic end theorem noCapture(): forall i \
     in iota(3). i>=0 proof show forall i in iota(3). i>=0 by natural end";
    "theorem point(n:Nat): forall i in iota(n). i<n proof show forall i in iota(n). i<n by \
     arithmetic end theorem mismatched(n:Nat): forall i in iota(n). i<n+1 proof show forall i in \
     iota(n). i<n+1 by point(n) end";
    "theorem arbitrary(x:Integer): false proof assume false show false by arithmetic end";
    "theorem wrongPremise(x:Integer): x>=0 implies x>0 proof assume x>0 show x>0 by arithmetic end";
    "theorem failedHave(): false proof have false by arithmetic show false by arithmetic end";
    "theorem unrelated(x:Integer): x>0 proof show x==x by reflexivity end";
    "theorem missing(x:Integer): x>0 proof have x==x by reflexivity end";
    "theorem self(x:Integer): x>0 proof show x>0 by self(x) end";
    "theorem a(x:Integer): x>0 proof show x>0 by b(x) end theorem b(y:Integer): y>0 proof show y>0 \
     by a(y) end";
    "theorem bad(x:Integer): x>0 proof show x>0 by arithmetic end theorem caller(y:Integer): y>0 \
     proof show y>0 by bad(y) end";
    "theorem lemma(x:Integer): x>=0 implies x+1>0 proof assume x>=0 show x+1>0 by arithmetic end \
     theorem caller(y:Integer): y+1>0 proof show y+1>0 by lemma(y) end";
    "theorem id(x:Integer): x==x proof show x==x by reflexivity end theorem wrong(x:Integer): \
     x+1==x proof show x+1==x by id(x) end";
    "theorem signed(x:I64): x>=-9223372036854775808 proof show x>=-9223372036854775808 by \
     arithmetic end theorem wrong(x:Integer): x>=-9223372036854775808 proof show \
     x>=-9223372036854775808 by signed end";
    "theorem overflow(x:I64): x==x proof have x+1>x by arithmetic show x==x by reflexivity end";
    "theorem domain(x:Integer): x==x proof have 1/0==1/0 by reflexivity show x==x by reflexivity \
     end";
    "theorem empty(): false proof end";
    "theorem unsafe[n:Nat](x:Array[I64,n]): x[n]==x[n] proof show x[n]==x[n] by reflexivity end";
    "theorem natural(x:Nat): x>=0 proof show x>=0 by arithmetic end theorem bad(): -1>=0 proof \
     show -1>=0 by natural end";
    "theorem ignored(x:I64): true proof show true by arithmetic end theorem unsafe(): true proof \
     show true by ignored(9223372036854775807+1) end";
  ]

let rejected =
  [
    "theorem unknown(x:Integer): x==x proof show x==x by missing end";
    "theorem bad(x:Integer): x==x proof show x==x by arithmetic(x) end";
    "theorem duplicate(x:Integer): x==x proof show x==x by arithmetic end theorem \
     duplicate(y:Integer): y==y proof show y==y by arithmetic end";
    "fun same() do end theorem same(x:Integer):x==x proof show x==x by arithmetic end";
    "theorem f(x:Integer): x==x proof show x==x by arithmetic end theorem bad(): true proof show \
     true by f(true) end";
    "theorem f(x:Integer): x==x proof show x==x by arithmetic end theorem bad(): true proof show \
     true by f() end";
    "theorem f(x:Integer): x==x proof show 7 by arithmetic end";
  ]

let prove source =
  let p = checked source in
  let report = Prove.run p in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  (p, report)

let () =
  List.iter (fun source -> ignore (prove source)) good;
  List.iter
    (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source)
    unproved;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"rejected-proof.l" source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  let p, report = prove (read "../examples/structured_proofs.l") in
  let record = Prove.json p report in
  ensure (Prove.replay p record) "structured proof replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-17" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay p old)) "old proof-language rules replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "positivePair"
         && List.mem "theorem:positiveStep" e.dependencies
         && List.mem "integer bounds" e.dependencies
         && not (List.mem "cvc5" e.dependencies))
       report.goals)
    "transitive theorem dependencies";
  let admitted = Prove.admit p in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "[6,14,22]"
    | _ -> false)
    "proof erasure interpreter";
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true admitted
        ~entry:"main";
      let status, output, errors = execute executable [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "[6,14,22]" && errors = "")
        "proof erasure native");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "lemmas.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun path -> if Sys.file_exists path then Sys.remove path)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Lemmas export theorem positive(x:Integer): x>=0 implies x+1>0 proof assume \
             x>=0 show x+1>0 by arithmetic end theorem privateIdentity(x:Integer):x==x proof show \
             x==x by reflexivity end";
          write application
            "import \"lemmas.l\" as L theorem client(y:Integer): y>=0 implies y+1>0 proof assume \
             y>=0 show y+1>0 by L::positive(y) end fun main() => (r:Nat) do return 7 end";
          let load () = L_language.Modules.load ~file:application |> Elaborate.check in
          let p = load () in
          let report = Prove.run p in
          ensure (Prove.success report) "exported theorem application";
          let record = Prove.json p report in
          ensure (Prove.replay p record) "module theorem replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) -> List.mem "theorem:Lemmas::positive" e.dependencies)
               report.goals)
            "qualified theorem dependency";
          write application
            "import \"lemmas.l\" as L theorem client(y:Integer):y==y proof show y==y by \
             L::privateIdentity(y) end";
          ensure
            (try
               ignore (load ());
               false
             with Diagnostic.Error _ -> true)
            "private theorem exported";
          write application
            "import \"lemmas.l\" as L theorem client(y:Integer): y>=0 implies y+1>0 proof assume \
             y>=0 show y+1>0 by L::positive(y) end";
          write library
            "module Lemmas export theorem positive(x:Integer): x>=0 implies x+1>0 proof assume \
             x>=0 have false by arithmetic show x+1>0 by arithmetic end";
          let changed = load () in
          let changed_report = Prove.run changed in
          ensure
            (List.exists
               (fun (e : Prove.evidence) -> e.subject = "client" && not (Prove.proved e))
               changed_report.goals)
            "failed exported theorem reached client";
          ensure (not (Prove.replay changed record)) "changed theorem replayed";
          write library
            "module Lemmas fun hidden(x:Integer) => (r:Integer) do return x end export theorem \
             leak(x:Integer):hidden(x)==hidden(x) proof show hidden(x)==hidden(x) by reflexivity \
             end";
          ensure
            (try
               ignore (load ());
               false
             with Diagnostic.Error _ -> true)
            "public theorem exposed a private function"));
  with_file ".l" (fun source ->
      write source
        "theorem invalid():false proof show false by invalid() end fun main() => (r:Nat) do \
         return 7 end";
      let status, _, _ = execute "../bin/main.exe" [ "prove"; source ] in
      ensure (status = Unix.WEXITED 1) "CLI accepted circular theorem";
      with_file "" (fun output ->
          let status, _, _ = execute "../bin/main.exe" [ "build"; source; "-o"; output ] in
          ensure (status = Unix.WEXITED 1) "normal build accepted incomplete proof";
          let status, _, _ =
            execute "../bin/main.exe"
              [
                "build";
                source;
                "--runtime";
                "../runtime/l_runtime.h";
                "--development";
                "-o";
                output;
              ]
          in
          ensure (status = Unix.WEXITED 0) "development build lost its functional policy"));
  let model_source =
    "theorem positive(x:Integer,y:Integer):x>=0 implies y>=x implies x+2*y>=0 proof assume x>=0 \
     assume y>=x show x+2*y>=0 by arithmetic end theorem instance(a:Integer,b:Integer):a>=0 \
     implies b>=a implies a+2*b>=0 proof assume a>=0 assume b>=a show a+2*b>=0 by positive(a,b) \
     end fun observe(x:Integer,y:Integer) => (r:Bool) do return x>=0 implies y>=x implies \
     x+2*y>=0 end"
  in
  let model, _ = prove model_source in
  let admitted = Prove.admit model in
  for x = -8 to 8 do
    for y = -9 to 9 do
      let number n = Interpret.Num (Syntax.Integer, Z.of_int n) in
      let expected = x < 0 || y < x || x + (2 * y) >= 0 in
      ensure
        (match Interpret.run admitted ~entry:"observe" [ number x; number y ] with
        | Ok (Interpret.Bool actual) -> actual = expected
        | _ -> false)
        "independent asymmetric implication model"
    done
  done;
  Printf.printf "%d structured proof, theorem dependency, scope, domain, and native checks passed\n"
    !checks
