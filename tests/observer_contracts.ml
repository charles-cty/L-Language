open L_language
open Harness

let programs =
  [
    ( "roview",
      {|fun first(v:borrow mut MutSlice[Nat]) => (r:Nat) effects {} requires viewLength(v)>0 ensures r==v[0] do return v[0] end
fun main() => (r:Nat) ensures r==8 do buffer b:Nat capacity 2 do
   assert tryAppend(b,[1])
   borrow bufferView(b) as v do
     let n=first(v)
     fill(v,7)
     return n+first(v)
   end
end end
|},
      "8" );
    ( "ro",
      {|fun len(b:borrow mut Buffer[Nat]) => (r:Nat) effects {} ensures r==bufferLength(b) do return bufferLength(b) end
rewrite theorem law(b:borrow mut Buffer[Nat]):len(b)==bufferLength(b) proof show len(b)==bufferLength(b) by auto end
fun test(b:borrow mut Buffer[Nat]) requires len(b)>0 ensures len(b)==0 do bufferTruncate(b,0) end
fun main() => (r:Nat) ensures r==1 do buffer b:Nat capacity 2 do
   assert tryAppend(b,[1]) let n=len(b) assert bufferLength(b)==1 return n
end end
|},
      "1" );
    ( "total",
      {|fun use(f:fn(Nat)->Nat effects {},x:Nat) => (r:Nat) effects {} ensures r==f(x) do return f(x) end
rewrite theorem law(f:fn(Nat)->Nat effects {},x:Nat):use(f,x)==f(x) proof show use(f,x)==f(x) by auto end
fun each[n:Nat](f:fn(Nat)->Nat effects {},x:Array[Nat,n]) => (r:Array[Nat,n]) effects {} do return map(f,x) end
fun seven(x:Nat) => (r:Nat) effects {} do return 7 end
fun main() => (r:Bytes) do return each(seven,[1,2]) end
|},
      "[7,7]" );
    ( "existential result observation",
      {|fun range(n:Nat) => exists k:Nat. (r:Array[Nat,k])
          effects {} ensures k==n ensures r==iota(n) do return iota(n) end
        rewrite theorem rangeLaw(n:Nat):range(n)==iota(n)
          proof show range(n)==iota(n) by auto end
        fun main() => (r:Nat) ensures r==3 do return size(range(3)) end|},
      "3" );
    ( "existential call identity",
      {|fun range(n:Nat) => exists k:Nat. (r:Array[Nat,k])
          effects {} ensures k==n do return iota(n) end
        theorem same(n:Nat):range(n)==range(n)
          proof show range(n)==range(n) by auto end
        fun main() => (r:Nat) ensures r==3 do return size(range(3)) end|},
      "3" );
    ( "conditional arithmetic",
      {|fun pred(x:Nat) => (r:Nat) effects {} requires x>0 ensures r+1==x do return x-1 end
     rewrite theorem predLaw(x:Nat):x>0 implies pred(x)+1==x
       proof assume x>0 show pred(x)+1==x by auto end
     fun main() => (r:Nat) ensures r==4 do return pred(5) end|},
      "4" );
    ( "conditional definition",
      {|fun pred(x:Nat) => (r:Nat) effects {} requires x>0 do return x-1 end
     rewrite theorem predLaw(x:Nat):x>0 implies pred(x)==x-1
       proof assume x>0 show pred(x)==x-1 by auto end
     fun main() => (r:Nat) ensures r==4 do return pred(5) end|},
      "4" );
    ( "loop contract",
      {|fun count(n:Nat) => (r:Nat) effects {} ensures r==n do
       var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i+1 end return i
     end
     rewrite theorem countLaw(n:Nat):count(n)==n proof show count(n)==n by auto end
     fun main() => (r:Nat) ensures r==4 do return count(4) end|},
      "4" );
    ( "recursive contract",
      {|fun descend(n:Nat) => (r:Nat) effects {} ensures r==0 do
       if n==0 then return 0 else return descend(n-1) end
     end
     rewrite theorem descendLaw(n:Nat):descend(n)==0 proof show descend(n)==0 by auto end
     fun main() => (r:Nat) ensures r==0 do return descend(4) end|},
      "0" );
    ( "recursive definition induction",
      {|fun down(n:Nat) => (r:Nat) effects {} do
       if n==0 then return 0 else return down(n-1) end
     end
     rewrite theorem downLaw(n:Nat):down(n)==0 proof induct n by auto end
     fun main() => (r:Nat) ensures r==0 do return down(4) end|},
      "0" );
    ( "conditional shaped observation",
      {|fun first[n:Nat](xs:Array[Nat,n]) => (r:Nat)
       effects {} requires n>0 ensures r==xs[0] do return xs[0] end
     rewrite theorem firstLaw[n:Nat](xs:Array[Nat,n]):n>0 implies first(xs)==xs[0]
       proof assume n>0 show first(xs)==xs[0] by auto end
     fun main() => (r:Nat) ensures r==4 do return first([4,7]) end|},
      "4" );
    ( "generic conditioned observation",
      {|fun count[A,n:Nat](xs:Array[A,n]) => (r:Nat)
       effects {} requires n>0 ensures r==n do
       var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i+1 end return i
     end
     rewrite theorem countLaw[A,n:Nat](xs:Array[A,n]):n>0 implies count(xs)==n
       proof assume n>0 show count(xs)==n by auto end
     fun main() => (r:Nat) ensures r==2 do return count([true,false]) end|},
      "2" );
    ( "theorem then function then theorem",
      {|theorem same(n:Nat):n==n proof show n==n by auto end
     fun count(n:Nat) => (r:Nat) effects {} ensures r==n do
       have n==n by same(n)
       var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i+1 end return i
     end
     rewrite theorem countLaw(n:Nat):count(n)==n proof show count(n)==n by auto end
     fun main() => (r:Nat) ensures r==4 do return count(4) end|},
      "4" );
    ( "bounded conditional domains",
      {|fun get[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat)
       effects {} requires i<n ensures r==xs[i] do return xs[i] end
     theorem getLaw[n:Nat](xs:Array[Nat,n]):forall i in iota(n). get(xs,i)==xs[i]
       proof show forall i in iota(n). get(xs,i)==xs[i] by auto end
     fun main() => (r:Nat) ensures r==7 do return get([4,7],1) end|},
      "7" );
    ( "local resources have a pure interface",
      {|fun local(n:Nat) => (r:Nat) effects {} ensures r==n do
       buffer b:Nat capacity 1 do assert tryAppend(b,[n]) return bufferValues(b)[0] end
     end
     rewrite theorem localLaw(n:Nat):local(n)==n proof show local(n)==n by auto end
     fun main() => (r:Nat) ensures r==4 do return local(4) end|},
      "4" );
  ]

let invalid =
  [
    {|fun use(f:fn(Nat)->Nat effects {},x:Nat) => (r:Nat) effects {} do return f(x) end
fun circular(x:Nat) => (r:Nat) effects {} do return use(fun(y:Nat)=>circular(y),x) end
fun main() => (r:Nat) do return circular(3) end
|};
    {|fun use(f:fn(Nat)->Nat effects {}) => (r:Nat) effects {} do return f(0) end
 fun main() => (r:Nat) do return use(fun(x:Nat)=>7/x) end|};
    {|fun use(f:fn(Nat)->Nat effects {}) => (r:Nat) effects {} do return f(0) end
 fun forward(f:fn(Nat)->Nat) => (r:Nat) do return use(f) end|};
    {|fun sizeOf(f:fn(Bytes)->Nat effects {}) => (r:Nat) effects {} do return f([0]) end
 fun main() => (r:Nat) do return sizeOf(fun(x:Array[Nat,2])=>size(x)) end|};
    {|fun clear(b:borrow mut Buffer[Nat]) => (r:Nat) effects {} do bufferTruncate(b,0) return 0 end
 fun bad(b:borrow mut Buffer[Nat]) ensures clear(b)==0 do end|};
    {|fun clear(b:borrow mut Buffer[Nat]) => (r:Nat) effects {} do
   borrow bufferView(b) as v do fill(v,0) end return 0 end
 fun bad(b:borrow mut Buffer[Nat]) ensures clear(b)==0 do end|};
    {|fun first(v:borrow mut MutSlice[Nat]) => (r:Nat) effects {} requires viewLength(v)>0 ensures r==v[0] do return v[0] end
 fun bad(v:borrow mut MutSlice[Nat]) requires viewLength(v)>0 requires first(v)==1
  ensures first(v)==1 do fill(v,7) end|};
    {|fun len(b:borrow mut Buffer[Nat]) => (r:Nat) effects {} ensures r==bufferLength(b) do return bufferLength(b) end
 fun bad(b:borrow mut Buffer[Nat]) requires len(b)==1 ensures len(b)==1 do bufferTruncate(b,0) end|};
    {|fun pred(x:Nat) => (r:Nat) effects {} requires x>0 do return x-1 end
    rewrite theorem bad(x:Nat):pred(x)==x-1 proof show pred(x)==x-1 by auto end|};
    {|fun crash(x:Nat) => (r:Nat) effects {} do return x/0 end
    rewrite theorem bad(x:Nat):crash(x)==0 proof show crash(x)==0 by auto end|};
    {|fun forever(n:Nat) => (r:Nat) effects {} do return forever(n) end
    rewrite theorem bad(n:Nat):forever(n)==0 proof show forever(n)==0 by auto end|};
    {|fun wrong(n:Nat) => (r:Nat) effects {} ensures r>n do return n end
    theorem bad(n:Nat):wrong(n)>n proof show wrong(n)>n by auto end|};
    {|fun wrong(n:Nat) => (r:Nat) effects {} ensures r>n do
      have wrong(n)>n by circular(n) return n
    end
    theorem circular(n:Nat):wrong(n)>n proof show wrong(n)>n by auto end|};
    {|fun domain(n:Nat) => (r:Nat) effects {} requires n/n==1 do return n end
    rewrite theorem bad(n:Nat):domain(n)==n proof show domain(n)==n by auto end|};
    {|fun domain(n:Nat) => (r:Nat) effects {} requires false ensures r==7 do return n end
    rewrite theorem bad(n:Nat):domain(n)==7 proof show domain(n)==7 by auto end|};
    {|fun get[n:Nat](xs:Array[Nat,n],i:Nat) => (r:Nat)
      effects {} requires i<n ensures r==xs[i] do return xs[i] end
    theorem bad[n:Nat](xs:Array[Nat,n]):forall i in iota(n+1). get(xs,i)==xs[i]
      proof show forall i in iota(n+1). get(xs,i)==xs[i] by auto end|};
    {|fun positive(n:Nat) => (r:Nat) effects {} requires n>0 ensures r==n do return n end
    rewrite theorem law(n:Nat):n>0 implies positive(n)==n
      proof assume n>0 show positive(n)==n by auto end
    fun main() => (r:Nat) do return positive(0) end|};
  ]

let () =
  List.iter
    (fun (label, source, expected) ->
      let p = parse_and_check source in
      let report = Prove.run p in
      ensure (Prove.success report) (label ^ ": " ^ Yojson.Basic.to_string (Prove.json p report));
      ensure (Prove.replay p (Prove.json p report)) (label ^ " replay");
      ensure
        (List.exists
           (fun (e : Prove.evidence) -> String.starts_with ~prefix:"independent observer:" e.goal)
           report.goals)
        (label ^ " has independent contract evidence");
      let p = Prove.admit p in
      expect ~label (fun () -> interpreted p) (Ok expected);
      expect ~label (fun () -> native p) (Ok expected))
    programs;
  List.iteri
    (fun index source ->
      let rejected =
        try
          let p = parse_and_check source in
          (not (Prove.success (Prove.run p))) || rejects (fun () -> Prove.admit p)
        with Diagnostic.Error _ -> true
      in
      ensure rejected (Printf.sprintf "invalid observer %d" index))
    invalid;
  let poisoned =
    parse_and_check
      {|fun crash(n:Nat) => (r:Nat) effects {} do return n/0 end
      fun wrapper(n:Nat) => (r:Nat) effects {} ensures r==n do crash(n) return n end
      theorem noEvidence(n:Nat):wrapper(n)==n
        proof show wrapper(n)==n by auto end|}
  in
  let blocked =
    try
      let report = Prove.run poisoned in
      List.exists
        (fun (e : Prove.evidence) -> e.subject = "noEvidence" && not (Prove.proved e))
        report.goals
    with Diagnostic.Error _ -> true
  in
  ensure blocked "an observer cannot hide a failed transitive totality dependency";
  let generic =
    parse_and_check
      {|fun count[A,n:Nat](xs:Array[A,n]) => (r:Nat) effects {} requires n>0 ensures r==n do
        var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i+1 end return i
      end
      rewrite theorem countLaw[A,n:Nat](xs:Array[A,n]):n>0 implies count(xs)==n
        proof assume n>0 show count(xs)==n by auto end
      fun symbolic[n:Nat](xs:Array[Bool,n]) requires n>0 ensures count(xs)==n do end
      fun concrete() ensures count([true,false])==2 do end
      fun naturals() ensures count([1,2])==2 do end|}
  in
  let report = Prove.run generic in
  ensure (Prove.success report) "generic rewrite instantiates types and dimensions";
  List.iter
    (fun subject ->
      ensure
        (List.exists
           (fun (e : Prove.evidence) ->
             e.subject = subject && List.mem "theorem:countLaw" e.dependencies)
           report.goals)
        (subject ^ " uses the generic checked rule"))
    [ "symbolic"; "concrete"; "naturals" ];
  with_file ".l" (fun library ->
      with_file ".l" (fun client ->
          let source body =
            {|module Counter
              signature fun count(n:Nat) => (r:Nat) effects {} requires n>0 ensures r==n end
              fun count(n:Nat) => (r:Nat) effects {} do |}
            ^ body
            ^ {| end
              export rewrite theorem countLaw(n:Nat):n>0 implies count(n)==n
                proof assume n>0 show count(n)==n by auto end|}
          in
          write library
            (source "var i:Nat=0 while i<n invariant i<=n decreases n-i do i:=i+1 end return i");
          write client
            (Printf.sprintf
               {|import %S as C
              fun main() => (r:Nat) ensures r==4 do return C::count(4) end|}
               (Filename.basename library));
          let load () = L_language.Modules.load ~file:client |> Elaborate.check in
          let cache = Prove.Proof_cache.create () in
          let p = load () in
          let report = Prove.run_incremental cache p in
          ensure (Prove.success report) "imported conditional loop observer";
          ensure (Prove.replay p (Prove.json p report)) "imported observer replay";
          ensure (Prove.success (Prove.run_incremental cache p)) "cached observer evidence";
          let admitted = Prove.admit p in
          expect (fun () -> interpreted admitted) (Ok "4");
          expect (fun () -> native admitted) (Ok "4");
          write library (source "return n+1");
          let rejected =
            try not (Prove.success (Prove.run_incremental cache (load ())))
            with Diagnostic.Error _ -> true
          in
          ensure rejected "changed implementation reused an established observer contract"));
  Printf.printf "%d conditional, recursive, generic, and contract dependency checks passed\n"
    !checks
