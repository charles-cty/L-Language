open L_language
open Harness

let checked = parse_and_check ~file:"protocol.l"
let source name = read ("effect_protocols/" ^ name ^ ".l")

let invalid name text =
  let program = checked text in
  ensure (not (Prove.success (Prove.run program))) ("false proof: " ^ name)

let mandatory name text =
  let program = checked text in
  ensure (rejects (fun () -> Prove.admit program)) ("admitted: " ^ name)

let good name text result =
  let program = checked text in
  let report = Prove.run program in
  ensure (Prove.success report) ("proof: " ^ name);
  ensure (Prove.replay program (Prove.json program report)) ("replay: " ^ name);
  let admitted = Prove.admit program in
  ensure (interpreted admitted = Ok result && native admitted = Ok result) ("execution: " ^ name)

let () =
  List.iter
    (fun name -> invalid name (source name))
    [
      "forward";
      "state_alias";
      "unknown_force";
      "opaque";
      "latent_cycle";
      "nested_req";
      "nested_trap";
      "opaque_req";
      "shape";
      "shape_assignment";
    ];
  List.iter
    (fun name -> mandatory name (source name))
    [
      "opaque";
      "latent_cycle";
      "nested_req";
      "nested_trap";
      "opaque_req";
      "shape";
      "shape_assignment";
    ];
  let forward = checked (source "forward") in
  let report = Prove.run forward in
  ensure (not (Prove.replay forward (Prove.json forward report))) "false proof replayed";
  let rewrite = checked (source "rewrite") in
  ensure
    (rejects (fun () -> Prove.run rewrite) || not (Prove.success (Prove.run rewrite)))
    "a hidden exit became a rewrite theorem";
  good "nested_safe" (source "nested_safe") "1";
  good "answer_summary" (source "answer_summary") "22";
  good "answer_inline" (source "answer_inline") "22"

let () =
  good "state" (read "../examples/protocol_state.l") "7";
  let continuation answer suffix =
    {|effect Ask do get: () -> Nat end
      fun ask[e:Ask]() => (v:Nat) effects {e} do
        let x = perform e.get()
        return x
      end
      fun main() => (out:Nat) effects {} ensures out>=1 do
        return handle e:Ask |}
    ^ answer ^ {| in ask[e]() with
          return x=>1
          get()=>do let n=resume(5) |}
    ^ suffix ^ {| end
        end
      end|}
  in
  let condition = "ensures (a) a>=1" in
  let suffix = "assert n>=1 return n" in
  good "answer induction" (continuation condition suffix) "1";
  invalid "no continuation assumption without evidence" (continuation "" suffix);
  mandatory "answer after resume" (continuation condition "return 0");
  let counter initial clause =
    {|effect Counter state c:Nat do
        tick: () -> Nat resumes (unit,v) v==old(c) and c==old(c)+1
      end
      fun main() => (out:Nat) effects {} ensures out==1 do
        return handle h:Counter state n=|}
    ^ initial
    ^ {| invariant n<=2 ensures (v) v==1 and n==2
        in perform h.tick()+perform h.tick() with
          return x=>x
          tick()=>|}
    ^ clause ^ " end end"
  in
  good "state snapshots" (counter "0" "do let before=n n:=n+1 return resume(before) end") "1";
  mandatory "bad initial state" (counter "3" "1");
  mandatory "bad transition" (counter "0" "resume(n)");
  mandatory "broken invariant" (counter "0" "do n:=4 return 1 end");
  mandatory "discarded continuation" (counter "0" "0");
  let token body =
    {|effect Token state used:Bool do
        take: () -> Nat requires (u) not used resumes (u, v) used and v == 1 modifies {}
      end
      fun main() => (out:Nat) effects {} do
        return handle token:Token state taken=false ensures (v) taken
        in |}
    ^ body
    ^ {| with
          return x=>x
          take()=>do taken:=true return resume(1) end
        end
      end|}
  in
  good "single use" (token "perform token.take()") "1";
  mandatory "second request" (token "perform token.take()+perform token.take()");
  mandatory "invariant domain"
    "fun main() => (v:Nat) effects {} do return handle h:Reader[Nat] invariant 1/0==0 in 0 with \
     return x=>x get()=>resume(0) end end";
  let module Coverage = L_language.Vcgen.Coverage in
  let ledger = Coverage.start () in
  let request = Coverage.Request (1, "get") in
  Coverage.expect ledger request;
  Coverage.expect ledger request;
  Coverage.cover ledger request;
  let missing = ref [] in
  Coverage.check ledger (fun reason -> missing := reason :: !missing);
  ensure (List.length !missing = 1) "one proof covered two layers";
  Coverage.cover ledger request;
  Coverage.check ledger failwith;
  let reject text = ensure (rejects (fun () -> checked text)) text in
  reject (counter "0" "resume(true)");
  reject "effect E state n:Nat do get: () -> Nat resumes (n,v) n==v end";
  reject
    "effect E state n:Nat do get: () -> Nat end fun main() => (v:Nat) do return handle e:E in \
     perform e.get() with return x=>x get()=>resume(7) end end";
  reject
    "fun main() => (v:Nat) do return handle e:Reader[Nat] state n=0 in perform e.get() with return \
     x=>x get()=>resume(7) end end";
  reject
    "effect E state n:Nat do get: () -> Nat end fun main() => (v:Nat) do return handle e:E state \
     local=0 in local with return x=>x get()=>resume(local) end end";
  Printf.printf "%d effect contract, delayed computation and handler checks passed\n" !checks
