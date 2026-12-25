open L_language
open Harness

let limits = { Interpret.steps = 20_000_000; elements = 20_000_000 }

let cases =
  [
    ( "borrowed tail",
      "fun walk(xs:borrow mut MutSlice[Nat],n:Nat) => (r:Nat) do if n==0 then return xs[0] else borrow \
       splitMut(xs,0) as (left,right) do return walk(right,n-1) end end end fun main() => (r:Nat) \
       do var xs:Bytes=[7] borrow splitMut(xs,0) as (left,right) do return walk(right,100000) end \
       end",
      "7" );
    ( "buffer tail",
      "fun walk(n:Nat) => (r:Nat) do if n==0 then return 7 else buffer b:Nat capacity 0 do return \
       walk(n-1) end end end fun main() => (r:Nat) do return walk(100000) end",
      "7" );
    ( "deferred suffix",
      "fun walk(n:Nat) => (r:Bytes) do if n==0 then return [] else return concat(walk(n-1),[n]) \
       end end fun main() => (r:Bool) do return walk(1000)==iota(1000)+1 end",
      "true" );
    ( "unselected result shape",
      "fun walk[n:Nat](xs:Array[Nat,n],count:Nat) => (r:Result[Array[Nat,n],Nat]) do if count==0 \
       then return Err(7) else return walk(drop(1,xs),count-1) end end fun main() => \
       (r:Result[Bytes,Nat]) do return walk([3,7],2) end",
      "Err(7)" );
    ( "nested shape tail",
      "fun walk[n:Nat](xs:Array[Array[Nat,2],n],count:Nat) => (r:Array[Array[Nat,2],n]) do if \
       count==0 then return xs else return walk(xs,count-1) end end fun main() => \
       (r:Array[Array[Nat,2],1]) do return walk([[3,7]],100000) end",
      "[[3,7]]" );
    ( "shape tail",
      "fun walk[n:Nat](xs:Array[Nat,n],count:Nat) => (r:Array[Nat,n]) do if count==0 then return \
       xs else return walk(xs,count-1) end end fun main() => (r:Bytes) do return \
       walk([3,7],100000) end",
      "[3,7]" );
    ( "suffix order",
      "fun walk(n:Nat) => (r:Bytes) do if n==0 then return [] else let suffix=[n] return \
       concat(walk(n-1),suffix) end end fun main() => (r:Bool) do return walk(1000)==iota(1000)+1 \
       end",
      "true" );
    ( "direct",
      "fun walk(n:Nat,acc:Nat) => (r:Nat) do if n==0 then return acc else return walk(n-1,acc+1) \
       end end fun main() => (r:Nat) do return walk(100000,0) end",
      "100000" );
    ( "mutual",
      "fun even(n:Nat) => (r:Bool) do return if n==0 then true else odd(n-1) end end fun \
       odd(n:Nat) => (r:Bool) do return if n==0 then false else even(n-1) end end fun main() => \
       (r:Bool) do return even(100000) end",
      "true" );
    ( "indirect",
      "fun walk(n:Nat) => (r:Nat) do let f=fun(x:Nat)=>walk(x) return if n==0 then 7 else f(n-1) \
       end end fun main() => (r:Nat) do return walk(100000) end",
      "7" );
    ( "resumption",
      "effect Ask do ask:() -> Nat end fun walk[e:Ask](n:Nat,acc:Nat) => (r:Nat) effects {e} do if \
       n==0 then return acc else let v=perform e.ask() return walk[e](n-1,acc+v) end end fun \
       main() => (r:Nat) do return handle e:Ask in walk[e](100000,0) with return x=>x ask(k)=>do \
       let v:Nat=1 let result=k(v) return result end end end",
      "100000" );
    ( "cons order",
      "fun walk(n:Nat) => (r:Bytes) do if n==0 then return [] else return concat([n],walk(n-1)) \
       end end fun main() => (r:Bool) do return walk(1000)==reverse(iota(1000)+1) end",
      "true" );
  ]

let constructors =
  [
    ("nested", "", "Result[(Nat,Array[Nat,1]),String]", "Ok((3,[leaf()]))", "Ok((3,[7]))");
    ("tuple", "", "(Nat,Nat)", "(3,leaf())", "(3,7)");
    ("array", "", "Array[Nat,2]", "[3,leaf()]", "[3,7]");
    ("record", "record Box do a:Nat,b:Nat end ", "Box", "Box{a=3,b=leaf()}", "Box{a=3,b=7}");
    ("result", "", "Result[Nat,String]", "Ok(leaf())", "Ok(7)");
    ("sum", "type Packet=Packet(Nat) ", "Packet", "Packet(leaf())", "Packet(7)");
  ]

let () =
  List.iter
    (fun (name, source, wanted) ->
      let p = parse_and_check ~file:(name ^ ".l") source |> Prove.admit in
      expect ~label:(name ^ " interpreter") (fun () -> interpreted ~limits p) (Ok wanted);
      expect ~label:(name ^ " native bounded memory")
        (fun () -> native ~limits ~sanitize:false ~address_space:67_108_864 ~stack:2_097_152 p)
        (Ok wanted))
    cases;
  List.iter
    (fun (name, declarations, typ, body, wanted) ->
      let p =
        parse_and_check
          (declarations ^ "fun leaf() => (r:Nat) do return 7 end fun main() => (r:" ^ typ
         ^ ") do return " ^ body ^ " end")
        |> Prove.admit
      in
      expect ~label:(name ^ " interpreter constructor") (fun () -> interpreted p) (Ok wanted);
      expect ~label:(name ^ " native constructor") (fun () -> native p) (Ok wanted);
      with_file ".c" (fun path ->
          Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:path (Lower.lower p ~entry:"main");
          ensure
            (let text = read path in
             let marker = "LMBuild *build=lm_prepare_aggregate" in
             let rec has n =
               n + String.length marker <= String.length text
               && (String.sub text n (String.length marker) = marker || has (n + 1))
             in
             has 0)
            (name ^ " constructor did not eliminate caller")))
    constructors;
  let p =
    parse_and_check
      "record Box[n:Nat] do data:Array[Nat,n] end fun leaf() => (r:Array[Nat,2]) do return [3,7] \
       end fun main() => (r:Box[2]) do return Box{data=leaf()} end"
    |> Prove.admit
  in
  expect ~label:"record witness interpreter" (fun () -> interpreted p) (Ok "Box{data=[3,7]}");
  expect ~label:"record witness native" (fun () -> native p) (Ok "Box{data=[3,7]}");
  with_file ".c" (fun path ->
      Emit_c.write ~runtime:"../runtime/l_runtime.h" ~output:path (Lower.lower p ~entry:"main");
      let text = read path in

      let marker = "LMBuild *build=lm_prepare_aggregate" in
      let rec has n =
        n + String.length marker <= String.length text
        && (String.sub text n (String.length marker) = marker || has (n + 1))
      in
      ensure (has 0) "stored shape constructor did not eliminate caller");
  let p =
    parse_and_check
      "fun walk(n:Nat) => (r:Bytes) do if n==0 then return [] else return concat([n],walk(n-1)) \
       end end fun main() => (r:Bytes) do return walk(4) end"
    |> Prove.admit
  in
  for elements = 0 to 15 do
    let limits = { limits with elements } in
    let expected = if elements < 14 then Error "ResourceExhausted" else Ok "[4,3,2,1]" in
    expect ~label:"cons interpreter budget" (fun () -> interpreted ~limits p) expected;
    expect ~label:"cons native budget" (fun () -> native ~limits p) expected
  done;
  Printf.printf "%d proper tail checks passed\n" !checks
