open L_language
open Harness

let checked = parse_and_check ~file:"references.l"
let pair = "record Pair do left:Nat,right:Nat end "

let cases =
  [
    ( pair
      ^ "fun bump(x:borrow mut Nat) do x:=x+1 end fun read(x:borrow Nat) => (r:Nat) do return x \
         end fun main() => (r:(Pair,Pair,Nat)) do var p=Pair{left=3,right=7} let saved=p \
         bump(p.left) return (p,saved,read(p.right)) end",
      Ok "(Pair{left=4,right=7},Pair{left=3,right=7},7)" );
    ( pair
      ^ "fun edit(a:borrow mut Nat,b:borrow mut Nat) do a:=11 b:=13 end fun main() => (r:Pair) do \
         var p=Pair{left=3,right=7} edit(p.left,p.right) return p end",
      Ok "Pair{left=11,right=13}" );
    ( "fun edit(a:borrow mut Nat,b:borrow mut Nat) do a:=11 b:=13 end fun main() => \
       (r:Array[Nat,2]) do var xs:Array[Nat,2]=[3,7] edit(xs[0],xs[1]) return xs end",
      Ok "[11,13]" );
    ( "fun bump(x:borrow mut Nat) do x:=x+1 end fun main() => (r:(Nat,Nat)) do var \
       p:(Nat,Nat)=(3,7) bump(p.1) return p end",
      Ok "(3,8)" );
    ( "record Box do values:Array[Nat,2] end fun bump(x:borrow mut Nat) do x:=x+1 end fun main() \
       => (r:Box) do var box=Box{values=[3,7]} bump(box.values[1]) return box end",
      Ok "Box{values=[3,8]}" );
    ( "fun bump(x:borrow mut Nat) do x:=x+1 end fun main() => (r:Array[Nat,2,2]) do var \
       xs:Array[Nat,2,2]=reshape([2,2],[3,7,11,13]) bump(xs[(1,0)]) return xs end",
      Ok "reshape([2,2],[3,7,12,13])" );
    ( pair
      ^ "fun apply(f:fn(borrow mut Nat)->(),x:borrow mut Pair) do f(x.left) end fun main() => \
         (r:Pair) do var p=Pair{left=3,right=7} apply(fun(x:borrow mut Nat)=>do x:=11 end,p) \
         return p end",
      Ok "Pair{left=11,right=7}" );
    ( pair
      ^ "fun read(x:borrow Nat) => (r:Nat) do return x end fun main() => (r:Nat) do let \
         p=Pair{left=3,right=7} let f:fn(borrow Nat)->Nat=read return f(p.left) end",
      Ok "3" );
    ( "fun forward(f:fn(borrow affine fn()->Nat)->Nat,x:borrow affine fn()->Nat) => (r:Nat) do \
       return f(x) end fun main() => (r:Nat) do let value:affine fn()->Nat=fun()=>40 let \
       reader:fn(borrow affine fn()->Nat)->Nat=fun(x:borrow affine fn()->Nat)=>2 return \
       forward(reader,value)+value() end",
      Ok "42" );
    ( "fun main() => (r:Nat) do let value:Array[affine fn()->Nat,1]=[fun()=>40] let \
       reader=fun(xs:borrow Array[affine fn()->Nat,1])=>size(xs) return reader(value)+value[0]() \
       end",
      Ok "41" );
    ( "record Task do count:Nat,run:affine fn()->Nat end fun main() => (r:Nat) do let \
       task=Task{count=2,run=fun()=>40} let reader=fun(x:borrow Task)=>x.count return \
       reader(task)+task.run() end",
      Ok "42" );
    ( "fun read(x:borrow affine fn()->Nat) => (r:Nat) do return 2 end fun main() => (r:Nat) do let \
       value:affine fn()->Nat=fun()=>40 let reader:fn(borrow affine fn()->Nat)->Nat=read return \
       reader(value)+value() end",
      Ok "42" );
    ( pair
      ^ "fun owned(x:Pair) => (r:Pair) do var local=x local.left:=11 return local end fun main() \
         => (r:(Pair,Pair)) do let p=Pair{left=3,right=7} return (owned(p),p) end",
      Ok "(Pair{left=11,right=7},Pair{left=3,right=7})" );
    ( pair
      ^ "fun edit(x:borrow mut Pair,snapshot:Pair) => (r:Nat) do x.left:=11 return snapshot.left \
         end fun main() => (r:Nat) do var p=Pair{left=3,right=7} return edit(p,p) end",
      Ok "3" );
    ( pair
      ^ "fun edit(snapshot:Pair,x:borrow mut Pair) => (r:Nat) do x.left:=11 return snapshot.left \
         end fun main() => (r:Nat) do var p=Pair{left=3,right=7} return edit(p,p) end",
      Ok "3" );
    ( pair
      ^ "fun main() => (r:Nat) do var p=Pair{left=3,right=7} let edit=fun(x:borrow mut Pair, \
         snapshot:Pair)=>do x.left:=11 return snapshot.left end return edit(p,p) end",
      Ok "3" );
    ( pair
      ^ "record Box do p:Pair end fun edit(x:borrow mut Nat,snapshot:Box) => (r:Nat) do x:=11 \
         return snapshot.p.left end fun main() => (r:Nat) do var box=Box{p=Pair{left=3,right=7}} \
         return edit(box.p.left,box) end",
      Ok "3" );
    ( "fun abort[e:Fail[Nat]](x:borrow mut Nat) => (r:Nat) effects {e} do x:=11 return perform \
       e.fail(7) end fun main() => (r:(Array[Nat,2],Nat)) do var xs:Array[Nat,2]=[3,5] let \
       code=handle e:Fail[Nat] in abort[e](xs[1]) with return x=>x fail(code)=>code end return \
       (xs,code) end",
      Ok "([3,11],7)" );
    ( "fun read(x:borrow Nat) => (r:Nat) do return x end fun main() => (r:Nat) do let \
       xs:Array[Nat,0]=[] return read(xs[0]) end",
      Error "BoundsError" );
    ( "fun write(x:borrow mut Nat,y:Nat) do x:=y end fun main() do var xs:Array[Nat,0]=[] \
       write(xs[0],1/0) end",
      Error "BoundsError" );
    ( "fun main() => (r:Array[Nat,2]) do var xs:Array[Nat,2]=[3,7] xs[1]:=11 return xs end",
      Ok "[3,11]" );
    ( "fun main() => (r:Array[Nat,2]) do var xs:Array[Nat,2]=[3,7] borrow mut xs[0] as a do \
       xs[1]:=11 a:=13 end return xs end",
      Ok "[13,11]" );
    ( "fun main() => (r:Nat) do var xs:Array[Nat,0]=[] xs[0]:=1/0 return 7 end",
      Error "DivisionByZero" );
    ( pair
      ^ "fun main() => (r:Pair) do var p=Pair{left=3,right=7} borrow p.left as a do p.right:=a+10 \
         end return p end",
      Ok "Pair{left=3,right=13}" );
    ( "fun main() => (r:Nat) do var x:Nat=3 borrow mut x as a do borrow mut a as b do borrow mut b \
       as c do c:=7 end end end return x end",
      Ok "7" );
    ( "fun main() => (r:fn()->Nat) do var x:Nat=3 borrow mut x as r do let saved=r return \
       fun()=>saved end end",
      Ok "<function>" );
    ( "fun bump(x:borrow mut Nat) do x:=x+1 end fun main() => (r:Nat) do var x:Nat=3 bump(x) \
       return x end",
      Ok "4" );
    ( "fun use(f:fn(borrow Nat,borrow Nat)->Nat,x:borrow Nat) => (r:Nat) do return f(x,x) end fun \
       main() => (r:Nat) do let value:Nat=3 let sum=fun(a:borrow Nat,b:borrow Nat)=>a+b return \
       use(sum,value) end",
      Ok "6" );
    ( "fun edit[n:Nat](xs:borrow mut Array[Nat,n]) do var i:Nat=0 while i<n do xs[i]:=xs[i]+1 \
       i:=i+1 end end fun main() => (r:Array[Nat,3]) do var xs:Array[Nat,3]=[3,7,11] edit(xs) \
       return xs end",
      Ok "[4,8,12]" );
    ( "fun bump(x:borrow mut Nat) do x:=x+1 end fun main() => (r:Nat) do var x:Nat=3 borrow mut x \
       as r do bump(r) end return x end",
      Ok "4" );
    ( pair
      ^ "fun main() => (r:(Pair,Pair)) do var p=Pair{left=3,right=7} let saved=p borrow mut p as r \
         do r.left:=r.right+10 borrow mut r.right as n do n:=n+1 end end return (p,saved) end",
      Ok "(Pair{left=17,right=8},Pair{left=3,right=7})" );
    ( pair
      ^ "fun edit(x:borrow mut Nat,y:borrow mut Nat) do x:=11 y:=13 end fun main() => (r:Pair) do \
         var p=Pair{left=3,right=7} borrow mut p.left as a do borrow mut p.right as b do edit(a,b) \
         end end return p end",
      Ok "Pair{left=11,right=13}" );
    ( "fun main() => (r:(Nat,Nat)) do var p:(Nat,Nat)=(3,7) p.0:=11 borrow mut p.1 as r do r:=13 \
       end return p end",
      Ok "(11,13)" );
    ( "fun main() => (r:(Array[Nat,3],Array[Nat,3])) do var xs:Array[Nat,3]=[3,7,11] let saved=xs \
       borrow mut xs as r do r[1]:=13 borrow mut r[2] as last do last:=17 end end return \
       (xs,saved) end",
      Ok "([3,13,17],[3,7,11])" );
    ( "record Box do values:Array[Nat,2] end fun main() => (r:Box) do var b=Box{values=[3,7]} \
       borrow mut b as r do r.values[1]:=13 end return b end",
      Ok "Box{values=[3,13]}" );
    ( "type Flag = Off | On(Nat) fun main() => (r:Flag) do var x:Flag=Off borrow mut x as r do \
       r:=On(7) end return x end",
      Ok "On(7)" );
    ( "fun main() => (r:Array[Nat,2]) do var xs:Array[Nat,2]=[3,7] borrow mut xs as r do return r \
       end end",
      Ok "[3,7]" );
    ( "fun main() => (r:Nat) do var x:Nat=3 borrow x as a do borrow x as b do return a+b+x end end \
       end",
      Ok "9" );
    ( "fun read(x:borrow Nat) => (r:Nat) do return x end fun main() => (r:Nat) do var x:Nat=3 \
       borrow mut x as a do return read(a) end end",
      Ok "3" );
    ( "fun set[T:Copy](x:borrow mut T,value:T) do x:=value end fun main() => (r:Array[Nat,2]) do \
       var x:Array[Nat,2]=[3,7] borrow mut x as r do set(r,[11,13]) end return x end",
      Ok "[11,13]" );
    ( "fun use(f:fn(borrow mut Nat)->(),x:borrow mut Nat) do f(x) end fun main() => (r:Nat) do var \
       x:Nat=3 let edit=fun(r:borrow mut Nat)=>do r:=r+1 end borrow mut x as r do use(edit,r) end \
       return x end",
      Ok "4" );
    ( "fun main() => (r:Nat) do var x:Nat=3 borrow mut x as r do let borrow edit=fun()=>do r:=r+1 \
       end edit() end return x end",
      Ok "4" );
    ( "fun main() => (r:Nat) do var x:Nat=3 borrow mut x as r do return handle c:Reader[Nat] in \
       perform c.get() with return n=>n get(k)=>k(do r:=r+1 return r end) end end end",
      Ok "4" );
    ( "fun abort[e:Fail[Nat]](x:borrow mut Nat) => (r:Nat) effects {e} do x:=7 return perform \
       e.fail(11) end fun main() => (r:(Nat,Nat)) do var x:Nat=3 let code=handle e:Fail[Nat] in do \
       borrow mut x as r do return abort[e](r) end end with return n=>n fail(code)=>code end \
       return (x,code) end",
      Ok "(7,11)" );
    ( "fun pass(x:borrow mut Nat) => (r:Nat) do return x end fun main() => (r:Nat) do var x:Nat=3 \
       borrow mut x as r do return pass(r) end end",
      Ok "3" );
    ( "fun main() => (r:Nat) do var xs:Array[Nat,0]=[] borrow mut xs[0] as r do return r end end",
      Error "BoundsError" );
  ]

let rejected =
  [
    "fun main(x:borrow Buffer[Nat]) do end";
    "fun main(x:borrow MutSlice[Nat]) do end";
    "fun main(x:borrow Store[Nat]) do end";
    "fun main() do let f=fun(x:borrow affine fn()->Nat)=>x() end";
    "fun main() do let f=fun(x:borrow affine fn()->Nat)=>x end";
    "record Task do run:affine fn()->Nat end fun main() do let f=fun(x:borrow Task)=>x.run end";
    "fun consume(x:borrow affine fn()->Nat,y:affine fn()->Nat) => (r:Nat) do return y() end fun \
     main() => (r:Nat) do let f:affine fn()->Nat=fun()=>7 return consume(f,f) end";
    "fun main() => (r:Nat) do let consume=fun(x:borrow affine fn()->Nat,y:affine fn()->Nat)=>y() \
     let f:affine fn()->Nat=fun()=>7 return consume(f,f) end";
    "fun main() => (r:Nat) do let f:affine fn()->Nat=fun()=>7 borrow f as r do return f() end end";
    "record Task do run:affine fn()->Nat end fun main() => (r:Nat) do let t=Task{run=fun()=>7} \
     borrow t as r do return t.run() end end";
    pair
    ^ "fun write(x:borrow mut Nat) do x:=7 end fun main() do let p=Pair{left=3,right=7} \
       write(p.left) end";
    pair
    ^ "fun edit(a:borrow mut Nat,b:borrow Nat) do a:=b end fun main() do var \
       p=Pair{left=3,right=7} edit(p.left,p.left) end";
    "fun edit(a:borrow mut Nat,b:borrow mut Nat) do end fun main() do var xs:Array[Nat,2]=[3,7] \
     edit(xs[0],xs[0]) end";
    "fun edit(a:borrow mut Nat,b:borrow mut Nat) do end fun main(i:Nat,j:Nat) do var \
     xs:Array[Nat,2]=[3,7] edit(xs[i],xs[j]) end";
    "fun write(x:borrow mut Nat) do end fun main() do var xs:Array[Nat,2]=[3,7] borrow xs[0] as r \
     do write(xs[0]) end end";
    "fun write(x:borrow mut Nat) do end fun main() do var xs:Array[Nat,2]=[3,7] borrow mutView(xs) \
     as r do write(xs[0]) end end";
    "record Box do n:Nat invariant n>0 end fun write(x:borrow mut Nat) do x:=0 end fun main() do \
     var b=Box{n=3} write(b.n) end";
    "fun main() do var xs:Array[Nat,2]=[3,7] borrow mut xs[0] as a do xs[0]:=11 end end";
    "fun main() do var xs:Array[Nat,2]=[3,7] borrow mutView(xs) as v do borrow mut xs[0] as r do \
     r:=11 end end end";
    "fun main() do var xs:Array[Nat,2]=[3,7] borrow mutView(xs) as v do xs[0]:=11 end end";
    "fun main() do var xs:Array[Nat,2]=[3,7] borrow xs[0] as r do borrow mutView(xs) as v do \
     v[0]:=11 end end end";
    "fun main() do var xs:Array[Nat,2]=[3,7] borrow xs[0] as r do borrow splitMutChecked(xs,1) as \
     (a,b) do a[0]:=11 end end end";
    "fun main() do let x:Nat=3 borrow mut x as r do r:=7 end end";
    "fun main() do var x:Nat=3 borrow x as r do r:=7 end end";
    "fun main() do var x:Nat=3 borrow x as r do x:=7 end end";
    pair
    ^ "fun main() do var p=Pair{left=3,right=7} borrow mut p as r do borrow r.left as a do \
       r:=Pair{left=7,right=11} end end end";
    pair ^ "fun main() do var p=Pair{left=3,right=7} let f=fun()=>do p.left:=11 end end";
    "fun main() do var x:Nat=3 borrow x as r do borrow mut x as w do end end end";
    "fun main() do var x:Nat=3 borrow mut x as r do x:=7 end end";
    "fun main() do var x:Nat=3 borrow mut x as r do let n=x end end";
    "fun bad(x:borrow mut Nat) => (r:borrow mut Nat) do return x end";
    "fun main() do var x:Nat=3 borrow mut x as r do let f=fun()=>r end end";
    "fun main() => (r:fn()->Nat) do var x:Nat=3 borrow mut x as r do return fun()=>r end end";
    "fun main() do var x:Nat=3 borrow mut x as r do let borrow f=fun()=>r let copy=f end end";
    "fun main() do var x:Nat=3 borrow mut x as r do end r:=7 end";
    "fun edit(a:borrow mut Nat,b:borrow mut Nat) do a:=7 b:=11 end fun main() do var x:Nat=3 \
     borrow mut x as r do edit(r,r) end end";
    "fun edit(a:borrow mut Nat,b:borrow mut Nat) do a:=7 b:=11 end fun main() do var x:Nat=3 \
     edit(x,x) end";
    "fun edit(a:borrow mut Nat,b:borrow Nat) do a:=b end fun main() do var x:Nat=3 edit(x,x) end";
    "record Bad do reference:borrow mut Nat end fun main() do end";
    pair
    ^ "fun main() do var p=Pair{left=3,right=7} borrow mut p.left as r do borrow mut p.left as s \
       do end end end";
    "fun main() do var xs:Array[Nat,2]=[3,7] var i:Nat=0 var j:Nat=1 borrow mut xs[i] as a do \
     borrow mut xs[j] as b do end end end";
    "record Box do n:Nat invariant n>0 end fun main() do var b=Box{n=3} borrow mut b.n as r do \
     r:=0 end end";
  ]

let () =
  List.iteri
    (fun i (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (_, message) ->
          failwith (Printf.sprintf "reference case %d: %s\n%s" i message source)
      in
      expect
        ~label:(Printf.sprintf "reference interpreter %d" i)
        (fun () -> interpreted program)
        expected;
      expect ~label:(Printf.sprintf "reference native %d" i) (fun () -> native program) expected)
    cases;
  List.iteri
    (fun i source ->
      ensure
        (rejects (fun () -> checked source |> Prove.admit))
        (Printf.sprintf "reference rejection %d" i))
    rejected;
  let verified =
    checked
      "fun bump(x:borrow mut Nat) requires x<100 ensures x==old(x)+1 do x:=x+1 end fun main() => \
       (r:Nat) ensures r==4 do var x:Nat=3 borrow mut x as r do bump(r) end return x end"
    |> proved
  in
  expected_native ~expected:(Ok "4") verified;
  with_file ".l" (fun library ->
      with_file ".l" (fun client ->
          write library
            "module Edit signature fun bump(x:borrow mut Nat) end fun bump(x:borrow mut Nat) do \
             x:=x+1 end";
          write client
            (Printf.sprintf
               "import %S as E fun main() => (r:Nat) do var x:Nat=3 E::bump(x) return x end"
               (Filename.basename library));
          let program = L_language.Modules.load ~file:client |> Elaborate.check |> Prove.admit in
          expected_interpreted ~expected:(Ok "4") program;
          expected_native ~expected:(Ok "4") program));
  let safe =
    checked
      "fun set[n:Nat](xs:borrow mut Array[Nat,n],i:Nat) effects {} requires i<n do borrow mut \
       xs[i] as r do r:=7 end end fun main() do end"
  in
  ensure (Prove.success (Prove.run safe)) "bounded element reference safety";
  let bounded_call =
    checked
      "fun write(x:borrow mut Nat) effects {} do x:=7 end fun set[n:Nat](xs:borrow mut \
       Array[Nat,n],i:Nat) effects {} requires i<n do write(xs[i]) end fun main() do end"
  in
  ensure (Prove.success (Prove.run bounded_call)) "bounded direct element argument safety";
  let projected_contract =
    checked
      (pair
     ^ "fun bump(x:borrow mut Nat) effects {} requires x<100 ensures x==old(x)+1 do x:=x+1 end fun \
        main() => (r:Pair) ensures r.left==4 and r.right==7 do var p=Pair{left=3,right=7} \
        bump(p.left) return p end")
    |> proved
  in
  expected_native ~expected:(Ok "Pair{left=4,right=7}") projected_contract;
  let read_contract =
    checked
      "fun read(x:borrow Nat) => (r:Nat) effects {} ensures r==x do return x end fun f(x:borrow \
       Nat) => (r:Nat) effects {} requires read(x)<100 ensures r==read(x)+1 do return x+1 end fun \
       main() => (r:Nat) effects {} ensures r==4 do let x:Nat=3 return f(x) end"
    |> proved
  in
  expected_interpreted ~expected:(Ok "4") read_contract;
  expected_native ~expected:(Ok "4") read_contract;
  let reads_have_values =
    checked
      "fun read(x:borrow Nat) => (r:Nat) effects {} ensures r==x do return x end fun main() => \
       (r:Nat) ensures r==10 do var x:Nat=3 let before=read(x) x:=7 return before+read(x) end"
    |> proved
  in
  expected_native ~expected:(Ok "10") reads_have_values;
  let siblings =
    pair
    ^ "fun main() => (r:Pair) ensures r.left==11 and r.right==13 do var p=Pair{left=3,right=7} \
       borrow mut p.left as a do borrow mut p.right as b do b:=13 end a:=11 end return p end"
    |> checked |> proved
  in
  expected_interpreted ~expected:(Ok "Pair{left=11,right=13}") siblings;
  expected_native ~expected:(Ok "Pair{left=11,right=13}") siblings;
  List.iter
    (fun source ->
      ensure
        (not (Prove.success (Prove.run (checked source))))
        "reference state or bounds cannot use stale facts")
    [
      "fun read(x:borrow Nat) => (r:Nat) effects {} ensures r==x do return x end fun main() => \
       (r:Nat) ensures r==3 do var x:Nat=3 let before=read(x) x:=7 return read(x) end";
      "fun write(x:borrow mut Nat) effects {} do x:=7 end fun bad[n:Nat](xs:borrow mut \
       Array[Nat,n],i:Nat) effects {} do write(xs[i]) end fun main() do end";
      pair
      ^ "fun change(x:borrow mut Nat) do x:=11 end fun main() => (r:Nat) ensures r==3 do var \
         p=Pair{left=3,right=7} change(p.left) return p.left end";
      pair
      ^ "fun main() => (r:Nat) ensures r==7 do var p=Pair{left=3,right=7} borrow mut p.left as a \
         do borrow mut p.right as b do b:=13 end a:=11 end return p.right end";
      "fun bad[n:Nat](xs:borrow mut Array[Nat,n],i:Nat) effects {} do borrow mut xs[i] as r do \
       r:=7 end end fun main() do end";
      "fun main() => (r:Nat) ensures r==3 do var x:Nat=3 borrow mut x as r do var i:Nat=0 while \
       i<1 do r:=7 i:=i+1 end end return x end";
      "fun change(x:borrow mut Nat) do x:=7 end fun main() => (r:Nat) ensures r==3 do var x:Nat=3 \
       change(x) return x end";
      "fun main() => (r:Nat) ensures r==3 do var x:Nat=3 var i:Nat=0 while i<1 do borrow mut x as \
       r do r:=7 end i:=i+1 end return x end";
    ];
  let program =
    checked
      "fun bump(target:borrow mut Nat) do target:=target+1 end fun main() => (r:Nat) do var \
       value:Nat=3 bump(value) return value end"
  in
  let projection = Facts.project program in
  let symbol category name =
    (List.find
       (fun (s : Facts.symbol) -> s.category = category && s.name = name)
       projection.symbols)
      .id
  in
  let directory = Temp.file "reference-facts-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun f -> Sys.remove (Filename.concat directory f)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () ->
      Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
      let rows = read (Filename.concat directory "MayWrite.csv") |> String.split_on_char '\n' in
      ensure
        (List.mem
           (Printf.sprintf "%d\t%d" (symbol "function" "main") (symbol "binding" "value"))
           rows)
        "value-reference write did not reach the caller's location");
  Printf.printf
    "%d value-reference, downward-call, snapshot, alias, escape, and native checks passed\n" !checks
