open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"inductive-proofs.l" source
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
  let path = Temp.file "l-inductive-proof-" suffix in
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
    "theorem nestedCases(n:Nat):sum(iota(n))+1>=n proof case n==0 do show sum(iota(n))+1>=n by \
     arithmetic else induct n do case zero do show sum(iota(n))+1>=n by arithmetic end case \
     successor do show sum(iota(n))+1>=n by induction end end end end";
    "theorem both():exists bit in [true]. bit proof witness true end";
    "theorem nestedWitness():exists i in [3]. exists j in [7]. i<j proof witness 3 witness 7 show \
     3<7 by arithmetic end";
    "theorem useEarlier(x:Integer):max(x,0)>=0 proof case x>=0 do show max(x,0)>=0 by later(x) \
     else show max(x,0)>=0 by later(x) end end theorem later(x:Integer):max(x,0)>=0 proof show \
     max(x,0)>=0 by arithmetic end";
    "theorem explicit():exists i in iota(2). i>0 proof witness 1 show 1>0 by arithmetic end";
    "theorem clamp(x:Integer):max(x,0)>=0 proof case x>=0 do show max(x,0)>=0 by arithmetic else \
     show max(x,0)>=0 by arithmetic end end";
    "theorem nested(x:Integer,y:Integer):max(max(x,y),0)>=0 proof case x>=y do case x>=0 do show \
     max(max(x,y),0)>=0 by arithmetic else show max(max(x,y),0)>=0 by arithmetic end else show \
     max(max(x,y),0)>=0 by arithmetic end end";
    "theorem present(n:Nat,k:Nat):k<n implies exists i in iota(n). i==k proof assume k<n witness k \
     show k==k by reflexivity end";
    "theorem literal():exists i in [3,7,11]. i>5 proof witness 7 show 7>5 by arithmetic end";
    "theorem bit():exists bit in [false,true]. bit proof witness true show true by arithmetic end";
    "theorem vector[n:Nat](input:Array[Nat,n]): n>0 implies exists value in input. value==input[0] proof \
     assume n>0 witness input[0] show input[0]==input[0] by reflexivity end";
    "theorem branchWitness(n:Nat): n>0 implies exists i in iota(n). i<n proof assume n>0 case n==1 \
     do witness 0 show 0<n by arithmetic else witness n-1 show n-1<n by arithmetic end end";
    "theorem sum(n:Nat):sum(iota(n))+1>=n proof induct n do case zero do show sum(iota(n))+1>=n by \
     arithmetic end case successor do have sum(iota(n-1))+1>=n-1 by induction show \
     sum(iota(n))+1>=n by induction end end end";
    "theorem parameter(n:Nat,offset:Nat):sum(iota(n))+offset+1>=n proof induct n do case zero do \
     show sum(iota(n))+offset+1>=n by arithmetic end case successor do show \
     sum(iota(n))+offset+1>=n by induction end end end";
    "theorem generalized(n:Nat):n>0 implies sum(iota(n))+1>=n proof induct n do case zero do show \
     n>0 implies sum(iota(n))+1>=n by arithmetic end case successor do show n>0 implies \
     sum(iota(n))+1>=n by induction end end end";
    "theorem independent(n:Nat,b:Bool):b implies sum(iota(n))+1>=n proof assume b induct n do case \
     zero do show sum(iota(n))+1>=n by arithmetic end case successor do show sum(iota(n))+1>=n by \
     induction end end end";
    "theorem use(n:Nat):sum(iota(n))+1>=n proof induct n do case zero do show sum(iota(n))+1>=n by \
     arithmetic end case successor do case n==1 do show sum(iota(n))+1>=n by induction else show \
     sum(iota(n))+1>=n by induction end end end end theorem caller(m:Nat):sum(iota(m))+1>=m proof \
     show sum(iota(m))+1>=m by use(m) end";
  ]

let bad =
  [
    "theorem badValue():exists bit in [false]. bit proof witness true show true by arithmetic end";
    "theorem undefinedMember(x:I64):exists v in [x]. v==x proof witness x+1 show x+1==x by \
     arithmetic end";
    "theorem recursiveAgain(n:Nat):n>0 proof induct n do case zero do show n>0 by arithmetic end \
     case successor do induct n do case zero do show n>0 by arithmetic end case successor do show \
     n>0 by induction end end end end end";
    "theorem cycle(n:Nat):false proof case n==0 do show false by cycle(n) else show false by \
     cycle(n) end end";
    "theorem needsInduction(n:Nat):sum(iota(n))+3>=2*n proof show sum(iota(n))+3>=2*n by \
     arithmetic end";
    "theorem wrongPoint(n:Nat):sum(iota(n))+1>=n proof induct n do case zero do show \
     sum(iota(n))+1>=n by arithmetic end case successor do show sum(iota(n-1))+1>=n-1 by induction \
     end end end";
    "theorem finite(x:I64):x==x proof witness x show x==x by arithmetic end";
    "theorem two[n:Nat](x:Array[Nat,n],k:Nat):k>0 implies k==0 proof assume k>0 induct k do case zero do \
     show k==0 by arithmetic end case successor do show k==0 by induction end end end";
    "theorem falseZero(n:Nat):n>0 proof induct n do case zero do show n>0 by arithmetic end case \
     successor do show n>0 by arithmetic end end end";
    "theorem falseSuccessor(n:Nat):n==0 proof induct n do case zero do show n==0 by arithmetic end \
     case successor do show n==0 by induction end end end";
    "theorem leak(n:Nat):n==0 proof induct n do case zero do have false by arithmetic show n==0 by \
     arithmetic end case successor do show n==0 by arithmetic end end end";
    "theorem dependent(n:Nat):n>0 implies n==0 proof assume n>0 induct n do case zero do show n==0 \
     by arithmetic end case successor do show n==0 by induction end end end";
    "theorem circular(n:Nat):false proof induct n do case zero do show false by induction end case \
     successor do show false by induction end end end";
    "theorem onlyOneBranch(x:Integer):x>=0 proof case x>=0 do show x>=0 by arithmetic else show \
     x>=0 by arithmetic end end";
    "theorem branchLeak(x:Integer):false proof case x>0 do have x>0 by arithmetic show false by \
     arithmetic else show x>0 by arithmetic end end";
    "theorem undefined(x:Integer):x==x proof case 1/0>0 do show x==x by reflexivity else show x==x \
     by reflexivity end end";
    "theorem missing():exists i in iota(0). true proof witness 0 show true by arithmetic end";
    "theorem bound(n:Nat):exists i in iota(n). i<n proof witness n show n<n by arithmetic end";
    "theorem domain():exists i in [3,7]. i>0 proof witness 1/0 show true by arithmetic end";
    "theorem missingGoal(n:Nat):exists i in iota(n). i>0 proof witness 0 end";
    "theorem noExistential(n:Nat):n>=0 proof witness n show n>=0 by arithmetic end";
    "theorem noLeak(n:Nat):n==0 proof case n==0 do show n==0 by arithmetic else end show n==0 by \
     induction end";
    "theorem blocked(n:Nat):sum(iota(n))+1>=n proof induct n do case zero do show \
     sum(iota(n))+1>=n by arithmetic end case successor do end end end";
  ]

let rejected =
  [
    "theorem bad(x:Integer):x==x proof induct x do case zero do end case successor do end end end";
    "theorem bad(n:Nat):n==n proof induct missing do case zero do end case successor do end end end";
    "theorem bad(n:Nat):n==n proof case n do show true by arithmetic else show true by arithmetic \
     end end";
    "theorem bad(n:Nat):n==n proof case true do show true by arithmetic end end";
    "theorem bad(n:Nat):n==n proof induct n do case successor do end case zero do end end end";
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
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"rejected-induction.l" source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  let p, report = prove (read "../examples/inductive_proofs.l") in
  let record = Prove.json p report in
  ensure (Prove.replay p record) "induction replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.rule = Some Proof_rule.Natural_induction && not (List.mem "cvc5" e.dependencies))
       report.goals)
    "induction step inherited an unconditional solver dependency";
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> e.subject = "prefixTotal" && List.mem "cvc5" e.dependencies)
       report.goals)
    "arithmetic induction subgoal lost its solver dependency";
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> e.rule = Some Proof_rule.Induction_hypothesis)
       report.goals)
    "successor did not consume its induction hypothesis";
  let program = Prove.admit p in
  ensure
    (match Interpret.run program ~entry:"main" [] with
    | Ok value -> Interpret.display value = "10"
    | _ -> false)
    "inductive example interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true program ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim result = "10" && errors = "")
        "inductive example native");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "induction.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun path -> if Sys.file_exists path then Sys.remove path)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Induction export theorem bound(n:Nat):sum(iota(n))+1>=n proof induct n do case \
             zero do show sum(iota(n))+1>=n by arithmetic end case successor do show \
             sum(iota(n))+1>=n by induction end end end";
          write application
            "import \"induction.l\" as I theorem client(n:Nat):sum(iota(n))+1>=n proof show \
             sum(iota(n))+1>=n by I::bound(n) end";
          let p = L_language.Modules.load ~file:application |> Elaborate.check in
          let report = Prove.run p in
          ensure (Prove.success report) "imported inductive theorem";
          ensure (Prove.replay p (Prove.json p report)) "module induction replay"));
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-18" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay p old)) "pre-induction replay accepted";
  with_file ".l" (fun source ->
      write source
        "theorem falseBase(n:Nat):n>0 proof induct n do case zero do show n>0 by arithmetic end \
         case successor do show n>0 by induction end end end fun main() => (r:Nat)do return 7 \
         end";
      let status, _, _ = execute "../bin/main.exe" [ "prove"; source ] in
      ensure (status = Unix.WEXITED 1) "CLI accepted a false induction base";
      with_file "" (fun output ->
          let status, _, _ =
            execute "../bin/main.exe"
              [ "build"; source; "--runtime"; "../runtime/l_runtime.h"; "-o"; output ]
          in
          ensure (status = Unix.WEXITED 1) "normal build accepted false induction";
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
          ensure (status = Unix.WEXITED 0) "development build rejected deferred induction"));
  let model =
    checked
      "fun prefix(n:Nat) => (r:Nat)do return sum(iota(n))end fun \
       selected(n:Nat,k:Nat) => (r:Bool)do return k<n implies exists i in iota(n). i==k end"
    |> Prove.admit
  in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  for n = 0 to 24 do
    let expected =
      let sum = ref 0 in
      for i = 0 to n - 1 do
        sum := !sum + i
      done;
      !sum
    in
    ensure (expected + 3 >= 2 * n) "independently derived induction target";
    ensure
      (match Interpret.run model ~entry:"prefix" [ nat n ] with
      | Ok (Interpret.Num (_, actual)) -> Z.equal actual (Z.of_int expected)
      | _ -> false)
      "independent prefix-sum model";
    for k = 0 to n + 1 do
      ensure
        (match Interpret.run model ~entry:"selected" [ nat n; nat k ] with
        | Ok (Interpret.Bool true) -> true
        | _ -> false)
        "witness zero, last, and outside-boundary model"
    done
  done;
  Printf.printf "%d induction, case-scope, witness, domain, and native checks passed\n" !checks
