open L_language
open Harness

let run source value =
  let program = parse_and_check source in
  let admitted = proved program in
  expected_interpreted ~expected:(Ok value) admitted;
  expected_native ~expected:(Ok value) admitted

let () =
  run
    {|type Choice = Empty | Selected(Nat)
      fun pick(choice:Choice) => (r:Nat)
          effects {} ensures r==(match choice with Empty=>0 Selected(n)=>n+2 end)
      do
          match choice with
              Empty => do let noop=do end 0 end
              Selected(n) => do
                  let step=n+1
                  step+1
              end
          end
      end
      fun main() => (r:Nat) effects {} ensures r==9 do
          let v=pick(Selected(7))
          if v>0 then v else pick(Empty) end
      end|}
    "9";

  run
    {|fun pair(a:Nat,b:Nat) => (r:Nat) effects {} ensures r==10*a+b do 10*a+b end
      fun main() => (r:(Nat,Nat)) effects {} ensures r==(13,3) do
          var x:Nat=0
          let p=pair(do x:=x+1 x end,do x:=x+2 x end)
          let ignored=if false then do x:=100 end end
          let ok=true or do x:=200 false end;
          (p,x)
      end|}
    "(13,3)";

  run
    {|fun main() => (r:Nat) effects {} ensures r==10 do
          var outer:Nat=0
          let x:Nat=do
              let inner:Nat=do return 3 end
              outer:=inner
              if outer==3 then return 7 end
              outer:=42
              0
          end
          outer+x
      end|}
    "10";

  run
    {|fun main() => (r:Nat) effects {} ensures r==4 do
          var count:Nat=0
          let ignored=while count<4 invariant count<=4 decreases 4-count do
              let step=do count:=count+1 end
          end
          count
      end|}
    "4";

  run
    {|fun main() => (r:Array[Nat,2]) effects {} ensures r==[7,2] do
          let result:Array[Nat,2]=do
              region scratch do
                  return [7,2]
              end
          end
          result
      end|}
    "[7,2]";

  run
    {|fun main() => (r:(Array[Nat,2],Nat)) effects {} ensures r==([9,5],12) do
          var xs:Array[Nat,2]=[3,5]
          let answer:Nat=handle stop:Fail[Nat] in
              borrow splitMut(xs,1) as (a,b) do
                  viewWrite(a,0,9)
                  perform stop.fail(3)
              end
          with
              return n=>n
              fail(n)=>xs[0]+n
          end;
          (xs,answer)
      end|}
    "([9,5],12)";

  run
    {|fun main() => (r:(Array[Nat,2],Nat)) effects {} ensures r==([9,5],9) do
          var xs:Array[Nat,2]=[3,5]
          let answer:Nat=borrow splitMut(xs,1) as (a,b) do
              viewWrite(a,0,9)
              a[0]
          end;
          (xs,answer)
      end|}
    "([9,5],9)";

  run
    {|fun main() => (r:(Array[Nat,2],Nat)) effects {} ensures r==([9,5],12) do
          var xs:Array[Nat,2]=[3,5]
          let answer:Nat=handle stop:Fail[Nat] in
              handle reader:Reader[Nat] in
                  borrow splitMut(xs,1) as (a,b) do
                      viewWrite(a,0,9)
                      perform reader.get()
                  end
              with
                  return n=>n
                  get() =>resume(perform stop.fail(3))
              end
          with
              return n=>n
              fail(n)=>xs[0]+n
          end;
          (xs,answer)
      end|}
    "([9,5],12)";

  run
    {|fun main() => (r:Nat) ensures r==15 do
          let y:Nat=7
          let f=fun(x:Nat)=>do var z=x z:=z+y z end
          f(8)
      end|}
    "15";

  run
    {|fun main() => (r:Nat) effects {} ensures r==15 do
          do
              let increment=fun(x:Nat)=>x+7
              increment(8)
          end
      end|}
    "15";

  run
    {|fun positive(n:Nat) => (r:Nat) effects {} requires n>0 ensures r==n do n end
      fun main() => (r:Nat) effects {} ensures r==5 do
          if true then do
              positive(5)
          end else do
              have false by auto
              positive(0)
          end end
      end|}
    "5";

  run
    {|fun main() => (r:Nat)
          effects {} requires do let n:Nat=1 n>0 end
          ensures r==(do let n:Nat=2 if n==2 then n+3 else 0 end end)
      do 5 end|}
    "5";

  run
    {|fun pack() => exists length:Nat. (r:Array[Nat,length]) ensures length==2 do [4,7] end
      fun main() => (r:Nat) ensures r==2 do
          let values=do let unpack (n,items)=pack() items end
          size(values)
      end|}
    "2";

  run
    {|signature SERVICE do
          fun next(n:Nat) => (r:Nat)
              effects {} ensures r==(do let local=n+1 local end)
          end
      end
      module Service : SERVICE do
          fun next(input:Nat) => (result:Nat) effects {} do
              do let local=input+1 local end
          end
      end
      fun main() => (r:Nat) effects {} ensures r==9 do Service::next(8) end|}
    "9";

  run
    {|fun read(cut:Nat) => (r:Nat) effects {} ensures r==(if cut<2 then cut else 0 end) do
          var xs:Array[Nat,2]=[0,0]
          if cut<2 then do
              let result=borrow splitMut(xs,cut) as (a,b) do viewLength(a) end
              result
          end else 0 end
      end
      fun main() => (r:Nat) effects {} ensures r==1 do read(1) end|}
    "1";

  List.iter
    (fun source -> ensure (rejects (fun () -> parse_and_check source)) source)
    [
      "fun main() => (r:Nat) do let x=do let inside:Nat=1 inside end inside end";
      "fun main() => (r:Nat) do return if true then 7 end end";
      "fun main(flag:Bool) => (r:Nat) do return do if flag then return 3 end end end";
      "fun main() => (r:Nat) ensures r==(do var n:Nat=1 n end) do 1 end";
      "fun main() do var xs:Array[Nat,1]=[0] let view=borrow splitMut(xs,1) as (a,b) do a end end";
      {|fun main() => (r:Nat) do
          var xs:Array[Nat,2]=[3,5]
          handle reader:Reader[Nat] in
              borrow splitMut(xs,1) as (a,b) do perform reader.get() end
          with return n=>n get() =>resume(xs[0]) end
        end|};
    ];

  let requires_positive = "fun positive(n:Nat) => (r:Nat) requires n>0 do n end " in
  let rejected source =
    let program = parse_and_check source in
    ensure (rejects (fun () -> Prove.admit program)) source
  in
  rejected
    (requires_positive ^ "fun main() => (r:Nat) do var n:Nat=1 let x=do n:=0 end positive(n) end");
  rejected (requires_positive ^ "fun main() => (r:Nat) do let x=do positive(0) end x end");
  rejected
    {|fun next(a:(),b:Nat) => (r:Nat) do b end
      fun main() => (r:Nat) do
          var xs:Array[Nat,2]=[0,0]
          var cut:Nat=0
          assert cut==0
          next(do cut:=3 end,borrow splitMut(xs,cut) as (a,b) do viewLength(a) end)
      end|};
  let bad_domain =
    parse_and_check "fun main() => (r:Nat) effects {} ensures r==(do let unused:Nat=1/0 2 end) do 2 end"
  in
  ensure (not (Prove.success (Prove.run bad_domain))) "discarded binding still needs its domain";
  let proof =
    parse_and_check
      "fun main() => (r:Nat) effects {} ensures r==(do let n:Nat=3 n+1 end) do do let n:Nat=2 n+2 end \
       end"
  in
  ensure (Prove.replay proof (Prove.json proof (Prove.run proof))) "replay block proof";
  let wrong_shape =
    parse_and_check "fun main() => (r:Array[Nat,2]) do do compress([true,false],[3,4]) end end"
    |> Prove.admit
  in
  expected_interpreted ~expected:(Error "ShapeMismatch") wrong_shape;
  expected_native ~expected:(Error "ShapeMismatch") wrong_shape;
  Printf.printf "%d value-block, control, proof, and sanitized native checks passed\n" !checks
