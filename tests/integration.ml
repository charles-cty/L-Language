open L_language
open Harness

let count = ref 0

let check condition message =
  incr count;
  if not condition then failwith message

let source text = Elaborate.parse_and_check ~file:"test.l" text

let run text =
  let p = source text in
  Interpret.run (Prove.admit p) ~entry:"main" []

let check_result actual expected =
  match actual with
  | Ok value ->
      check
        (Interpret.display value = expected)
        ("expected " ^ expected ^ ", got " ^ Interpret.display value)
  | Error (failure : Interpret.failure) ->
      failwith ("unexpected runtime failure: " ^ failure.message)

let result text expected = check_result (run text) expected

let positive_sort =
  lazy
    (let program = Modules.load ~file:"../examples/positive_sorted.l" |> Elaborate.check in
     Prove.Admission.check program)

let rejected text =
  try
    ignore (run text);
    failwith "expected static rejection"
  with Diagnostic.Error _ -> incr count

let fails text expected =
  match run text with
  | Error failure -> check (String.starts_with ~prefix:expected failure.message) failure.message
  | Ok _ -> failwith "expected runtime failure"

let () =
  result "fun main() => (r: I64) do return 10-3-1 end" "6";
  result "fun main() => (r: I64) do return 2+3*4 end" "14";
  result "fun main() => (r: Bool) do return false and (1/0 == 0) end" "false";
  result "fun main() => (r: Bool) do return true or (1/0 == 0) end" "true";
  result "fun main() => (r: I64) do return if false then 1/0 else 7 end end" "7";
  result "fun main() => (r: I64) do return sum([]) end" "0";
  result "fun main() => (r: Bool) do return all([]) end" "true";
  result "fun main() => (r: Bool) do return [1,2] == [1,3] end" "false";
  result "fun main() => (r: Bool) do return [1,2] == [1,2,3] end" "false";
  result "fun main() => (r: Array[Bool,2]) do return rank(eq,(0,0))([1,2],[1,3]) end" "[true,false]";
  result "fun main() => (r: I64) do return foldl(sub,0,[1,2]) end" "-3";
  result "fun main() => (r: I64) do return foldr(sub,0,[1,2]) end" "-1";
  result "fun main() => (r: I64) do return -9223372036854775808 end" "-9223372036854775808";
  result "fun main() do return () end" "()";
  result "fun main() => (r:Array[(),2]) do return [(),()] end" "[(),()]";
  result
    "record Block[n:Nat] do data:Array[Nat,n] end fun \
     first[n:Nat](block:Block[n],blocks:Array[Block[n],1]) => (r:Array[Nat,n]) do return \
     blocks[0].data end fun main() => (r:Array[Nat,2]) do let block:Block[2]=Block{data=[3,7]} \
     return first(block,[block]) end"
    "[3,7]";
  rejected "fun main() => (r:I64[1]) do return [7] end";
  rejected "fun main() => (r:I64[]) do return reshape([],[7]) end";
  rejected "fun main() => (r:()[1]) do return [()] end";
  rejected "fn main() do end";
  rejected "fun main() returns (r:I64) do return 7 end";
  rejected "fun main() do let f=fn()=>7 end";
  rejected "fun main() => (r:!) do return () end";
  rejected "fun main() => (r:!) do end";
  rejected "fun main() do let f:fn(Nat) -> Nat=fun(x:!)=>7 end";
  rejected "fun main(f:Nat -> Nat) do end";
  rejected "fun main(f:() -> Nat) do end";
  rejected "fun main(f:fn() -> Nat) => (r:Nat) do return f(()) end";
  rejected "fun main(f:fn(()) -> Nat) => (r:Nat) do return f() end";
  result "fun main() => (r:I64) do let p=(2,5) return p.1-p.0 end" "3";
  result "fun main() => (r:Result[I64,I64]) do return Ok(7) end" "Ok(7)";
  result "fun main() => (r:String) do return \"L语言\\n\" end" "\"L语言\\n\"";
  rejected "fun main() => (r:Bytes) effects {} do return perform files.read(\"input\") end";
  rejected
    "fun read() => (r:Bytes) effects {files,div,trap} do return perform files.read(\"input\") end \
     fun main() => (r:Bytes) effects {} do return read() end";
  result
    "fun main() => (r:Bool) do let a:Result[I64,I64]=Ok(7) let b:Result[I64,I64]=Err(7) return \
     a==b end"
    "false";
  result
    "fun main() => (r:Array[I64,2]) do let a:Array[I64,2,0]=reshape([2,0],[]) return \
     rank(sum,1)(a) end"
    "[0,0]";
  result
    "fun main() => (r:Array[I64,0]) do let a:Array[I64,0,3]=reshape([0,3],[]) return \
     rank(sum,1)(a) end"
    "[]";
  result "fun main() => (r:I64) do let a:Array[I64,2,2]=reshape([2,2],[1,2,3,4]) return a[1,0] end"
    "3";
  result "fun main() => (r:I64) do let a:Array[I64]=reshape([],[7]) return a[] end" "7";
  fails "fun main() => (r: I64) do return 9223372036854775807+1 end" "Overflow";
  fails "fun main() => (r: I64) do return -9223372036854775808 / -1 end" "Overflow";
  fails "fun main() => (r: I64) do let x: Array[I64,0]=[] return x[0] end" "BoundsError";
  fails "fun main() => (r: I64) do return minimum([]) end" "BoundsError";
  fails "fun main() => (r:Array[I64,2]) do let n:Nat=2 let a:Array[I64,n]=[1] return a end"
    "ShapeMismatch";
  fails
    "fun main() => (r:Array[I64,2]) do var a:Array[I64,2]=[1,2] a:=compress([true,false],a) return \
     a end"
    "ShapeMismatch";
  fails "fun main() => (r:Array[I64,2]) do return compress([true,false],[1,2]) end" "ShapeMismatch";
  result "fun main() => (r: I64) do return foldr(add,0,[9223372036854775807,1,-1]) end"
    "9223372036854775807";
  fails "fun main() => (r: I64) do return foldl(add,0,[9223372036854775807,1,-1]) end" "Overflow";
  rejected "fun main() => (r: I64) do let x=1 x := 2 return x end";
  rejected "fun main() => (r: I64) do return missing end";
  rejected "fun main() => (r: Bool) do return 1<2<3 end";
  rejected "fun main() => (r: I64) do let x=1 return α end";
  rejected
    "fun main() => (r:I64) do var a=[1] borrow splitMut(a,1) as (l,r) do let b=a end return 0 end";
  rejected
    "fun main() => (r:I64) do var a=[1] borrow splitMut(a,2) as (l,r) do fill(l,0) end return 0 end";
  rejected
    "fun main() => (r:I64) do var a=[1] borrow splitMut(a,1) as (l,r) do let b=l end return 0 end";
  rejected
    "fun first[n: Nat](x:Array[I64,n]) => (r:I64) requires n>0 do return x[0] end fun main() => \
     (r:I64) do return first([]) end";
  List.iter
    (fun (path, expected) ->
      let program = Modules.load ~file:path |> Elaborate.check |> Prove.admit in
      check_result (Interpret.run program ~entry:"main" []) expected)
    [
      ("../examples/positive_sum.l", "6");
      ("../examples/local_sum.l", "6");
      ("../examples/balance.l", "4");
      ("../examples/split_mut.l", "[0,6,7]");
      ("../examples/forest.l", "[0,0,0,3,3]");
      ("../examples/handlers.l", "-7");
      ("../examples/row_totals.l", "[5,0]");
    ];
  let sorted, _ = Lazy.force positive_sort in
  check_result (Interpret.run sorted ~entry:"main" []) "[2,3,3]";
  result
    "fun positives[n:Nat](x:Array[I64,n]) => exists k:Nat.(r:Array[I64,k]) do return \
     compress(x>0,x) end fun main() => (r:Nat) do let unpack (k,r)=positives([1,-1,2]) return k \
     end"
    "2";
  rejected "fun main() => (r:I64) do var x:I64=1 let f=fun(y:I64)=>x+y return f(2) end";
  result "fun main() => (r:I64) do let map=fun(x:I64)=>x+1 return map(2) end" "3";
  result
    "fun apply(f:fn(Integer) -> Integer,x:Integer) => (r:Integer) do return f(x) end fun main() => \
     (r:Integer) do return apply(fun(x:Integer)=>x+1,2) end"
    "3";
  result "fun main() => (r:Integer) do return (fun(x:Integer)=>x+1)(2) end" "3";
  let correct = source "fun twice(x:Integer) => (r:Integer) ensures r==2*x do return x+x end" in
  check (Prove.success (Prove.run correct)) "linear arithmetic proof";
  let framed = source (read "../examples/clear_prefix.l") in
  let layout = source (read "../examples/array_layout.l") in
  check (Prove.success (Prove.run layout)) "double transpose must preserve array values and shape";
  check (Prove.success (Prove.run framed)) "split fill frame proof";
  result (read "../examples/clear_prefix.l") "[0,6,7]";
  let wrong_frame =
    source
      "fun clear[n:Nat](x:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<=n ensures \
       drop(k,r)==drop(k,x) do var a=x borrow splitMut(a,k) as (l,r) do fill(r,0) end return a end"
  in
  check
    (not (Prove.success (Prove.run wrong_frame)))
    "write to the suffix incorrectly preserved its value";
  let modular =
    source
      "fun next(x:Integer) => (r:Integer) requires x>=0 ensures r>=1 do return x+1 end fun \
       caller(x:Integer) => (r:Integer) requires x>=0 ensures r>=1 do return next(x) end"
  in
  check (Prove.success (Prove.run modular)) "established callee postcondition was not available";
  let unproved =
    source
      "fun next(x:Integer) => (r:Integer) requires x>=0 ensures r>=1 do return x end fun \
       caller(x:Integer) => (r:Integer) requires x>=0 ensures r>=1 do return next(x) end"
  in
  check (not (Prove.success (Prove.run unproved))) "an unproved contract was exported to its caller";
  let wrong = source "fun twice(x:Integer) => (r:Integer) ensures r==2*x+1 do return x+x end" in
  check (not (Prove.success (Prove.run wrong))) "wrong contract was proved";
  let dimensions =
    source
      "fun length[n:Nat](x:Array[I64,n]) => (r:Nat) do return n end fun main() => (r:Bool) ensures \
       r==true do return length([1])==length([1,2]) end"
  in
  check (not (Prove.success (Prove.run dimensions))) "dimension instances were conflated";
  let effects =
    source
      "fun pick(x:I64) => (r:I64) do return handle config:Reader[I64] in perform config.get() with \
       return value=>value get() =>resume(x) end end fun main() => (r:Bool) ensures r==true do \
       return pick(1)==pick(2) end"
  in
  check (not (Prove.success (Prove.run effects))) "unsupported effect results were conflated";
  let undefined = source "fun unchanged(x:I64) => (r:I64) ensures x+1>x do return x end" in
  check (not (Prove.success (Prove.run undefined))) "overflowing contract expression was proved";
  let undefined =
    source
      "fun unchanged[n:Nat](x:Array[Integer,n]) => (r:Array[Integer,n]) ensures \
       take(n+1,x)==take(n+1,x) do return x end"
  in
  check
    (not (Prove.success (Prove.run undefined)))
    "out-of-range contract slice was proved by reflexivity";
  (* Check that each negative example fails on execution safety itself. *)
  List.iter
    (fun text ->
      let report = Prove.run (source text) in
      check
        (List.exists
           (fun goal -> Prove.goal_kind goal = "runtime_check" && not (Prove.proved goal))
           report.goals)
        ("missing runtime check: " ^ text))
    [
      "fun inc(x:I64) => (r:I64) effects {} ensures r>x do return x+1 end";
      "fun main() => (r:I64) effects {} do return minimum([]) end";
      "fun main() => (r:I64) effects {} do return foldl(add,0,[9223372036854775807,1,-1]) end";
      "fun main() effects {} do var a:Array[I64,2]=[1,2] a:=compress([true,false],a) end";
      "fun inc(x:I64) => (r:I64) ensures r>x do return x+1 end fun main() => (r:I64) effects {} do \
       return inc(9223372036854775807) end";
      "fun main() => (r:I64) effects {} ensures r==7 do let a:Array[I64,1]=[7] let b=a[1] return 7 \
       end";
      "fun main() effects {} do var n:Nat=0 n:=n-1 end";
      "fun main() => (r:I64) effects {} do return -9223372036854775808 / -1 end";
      "fun main() => (r:I64) effects {} do return 1/0 end";
      "fun main() => (r:I64) effects {} do return sum([-1,9223372036854775807,1]) end";
      "fun main() => (r:I64) effects {} do return product([0,9223372036854775807,2]) end";
      "fun main() => (r:Array[I64,3]) effects {} do return sums([9223372036854775807,1,-1]) end";
      "fun main() => (r:Array[I64,1]) effects {} do return [9223372036854775807]+1 end";
      "fun main() effects {} do let x:Array[I64,2]=take(1,[1,2]) end";
      "fun main() effects {} do buffer b:Nat capacity 1 do bufferTruncate(b,1) end end";
      "fun main() effects {} do buffer b:Nat capacity 1 do borrow splitMutChecked(b,1) as (a,c) do \
       fill(a,7) end end end";
      "fun main() effects {} do buffer b:Nat capacity 1 do borrow bufferView(b) as v do \
       viewWrite(v,0,7) end end end";
      "fun f[e:Fail[I64]]() => (r:I64) effects { e } on e.fail(x) ensures true do return perform \
       e.fail(9223372036854775807+1) end";
      "fun main() effects {} do var i:Nat=0 while i<1 invariant i<=1 decreases 1-i do let \
       a:Array[I64,1]=[7] let b=a[i+1] i:=i+1 end end";
      "fun f[n:Nat](a:Array[I64,n],b:Array[I64,n])do end fun main() effects {} do \
       f(take(1,[1,2]),[1,2]) end";
      "fun main() effects {} do let a:Array[I64,1]=[7] let b=if false then 1 else a[1] end end";
      "fun main() => (r:I64) effects {} do return 9223372036854775807+1-1 end";
      "fun main() => (r:Array[I64,2]) effects {} do return compress([true,false],[1,2]) end";
    ];
  List.iter
    (fun text -> check (Prove.success (Prove.run (source text))) ("unproved: " ^ text))
    [
      "fun inc(x:I64) => (r:I64) ensures r>x do return x+1 end";
      "fun inc(x:I64) => (r:I64) effects {} requires x<9223372036854775807 ensures r>x do return \
       x+1 end";
      "fun f[n:Nat](a:Array[I64,n],i:Nat) => (r:I64) effects {} do if i<n then return a[i] else \
       return 0 end end";
      "fun f(x:I64,y:I64) => (r:I64) effects {} requires y!=0 requires y!=-1 do return x/y end";
      "fun main() => (r:I64) effects {} do return sum([9223372036854775807,1,-1]) end";
      "fun main() => (r:I64) effects {} do return foldr(add,0,[9223372036854775807,1,-1]) end";
      "fun main() => (r:Bool) effects {} do return true or (1/0==0) end";
      "fun f[e:Fail[I64]]() => (r:I64) effects { e } ensures false on e.fail(x) ensures x==1 do \
       return perform e.fail(1) end";
      "fun main() effects {} do buffer b:Nat capacity 1 do bufferTruncate(b,0) end end";
      "fun main() effects {} do buffer b:Nat capacity 1 do borrow splitMutChecked(b,0) as (a,c) do \
       fill(a,7) end end end";
      "fun main() effects {} do let x:Array[I64,1]=take(1,[1,2]) end";
      "fun f[n:Nat](a:Array[I64,n],b:Array[I64,n])do end fun main() effects {} do \
       f(take(2,[1,2]),[1,2]) end";
    ];
  let counted =
    source
      "fun count(n:Nat) => (r:Nat) effects {} ensures r==n do var i:Nat=0 while i<n invariant i<=n \
       decreases n-i do i:=i+1 end return i end"
  in
  check (Prove.success (Prove.run counted)) "counted loop proof failed";
  let wrong_loop =
    source
      "fun count(n:Nat) => (r:Nat) effects {} ensures r==n do var i:Nat=0 while i<n invariant i<=n \
       decreases n-i do i:=i+2 end return i end"
  in
  check (not (Prove.success (Prove.run wrong_loop))) "wrong loop invariant was proved";
  let proof = Prove.run correct in
  check (Prove.replay correct (Prove.json correct proof)) "proof did not replay";
  check (not (Prove.replay wrong (Prove.json correct proof))) "changed source reused a proof";
  let theorem = source (read "../stdlib/array_laws.l") in
  check (Prove.success (Prove.run theorem)) "array calc theorem failed";
  result (read "../examples/decimal_digits.l") "2026";
  result (read "../examples/result.l") "-1";
  let sorted, report = Lazy.force positive_sort in
  check (Prove.success (Lazy.force report)) "positive sorting contracts";
  let directory = Temp.file "l-facts-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun f -> Sys.remove (Filename.concat directory f)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () ->
      Facts.run ~rules:"../analysis/analysis.dl" ~directory (Prove.Admission.checked sorted);
      let facts = read (Filename.concat directory "Call.csv") in
      check (String.trim facts <> "") "Souffle call facts");
  let native_run admitted expected =
    let output = Temp.file "l-native-test-" "" in
    Fun.protect
      ~finally:(fun () -> Sys.remove output)
      (fun () ->
        Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output admitted ~entry:"main";
        let channel = Unix.open_process_args_in output [| output |] in
        let actual = input_line channel in
        let status = Unix.close_process_in channel in
        check (status = Unix.WEXITED 0 && actual = expected) ("native result: " ^ actual))
  in
  native_run sorted "[2,3,3]";
  let native text expected = native_run (Prove.admit (source text)) expected in
  native (read "../examples/row_totals_i64.l") "[5,0]";
  native
    "fun main() => (r:Array[I64,3,2]) do let a:Array[I64,2,3]=reshape([2,3],[1,2,3,4,5,6]) return \
     transpose(a) end"
    "reshape([3,2],[1,4,2,5,3,6])";
  native
    "fun main() => (r:Array[I64,3,1,2]) do let a:Array[I64,2,3,1]=reshape([2,3,1],[1,2,3,4,5,6]) \
     return permuteAxes([1,2,0],a) end"
    "reshape([3,1,2],[1,4,2,5,3,6])";
  native "fun main() => (r:Array[I64]) do return transpose(reshape([],[7])) end" "reshape([],[7])";
  native
    "fun main() => (r:Array[I64,3,0]) do let a:Array[I64,0,3]=reshape([0,3],[]) return \
     transpose(a) end"
    "reshape([3,0],[])";
  native
    "fun main() => (r:Array[Bool,2,2]) do let a:Array[I64,2,2]=reshape([2,2],[1,-1,0,3]) return \
     rank(boolNot,0)(a>0) end"
    "reshape([2,2],[false,true,true,false])";
  native "fun main() => (r:Array[I64,3]) do return sums([2,-4,5]) end" "[2,-2,3]";
  native
    "fun main() => (r:Array[I64,2]) do let a:Array[I64,2,0]=reshape([2,0],[]) return \
     rank(sum,1)(a) end"
    "[0,0]";
  native
    "fun main() => (r:Array[I64,0]) do let a:Array[I64,0,3]=reshape([0,3],[]) return \
     rank(sum,1)(a) end"
    "[]";
  native "fun main() => (r:Array[I64,2,2]) do return reshape([2,2],[1,2,3,4])+1 end"
    "reshape([2,2],[2,3,4,5])";
  native "fun main() => (r:I64) do let a:Array[I64,2,2]=reshape([2,2],[1,2,3,4]) return a[1,0] end"
    "3";
  native "fun main() => (r:I64) do let a:Array[I64]=reshape([],[7]) return a[] end" "7";
  native
    "fun main() => (r:Array[I64,2,2]) do let a:Array[I64,2,2,1]=reshape([2,2,1],[1,2,3,4]) return \
     rank(sum,1)(a) end"
    "reshape([2,2],[1,2,3,4])";
  native
    "fun main() => (r:Bool) do let a:Array[I64,0,3]=reshape([0,3],[]) let \
     b:Array[I64,3,0]=reshape([3,0],[]) return a==b end"
    "false";
  native "fun main() => (r:Array[Nat,0]) do let a:Array[I64]=reshape([],[7]) return shape(a) end"
    "[]";
  native
    "fun copy(a:Array[I64,2,2]) => (r:Array[I64,2,2]) do return a end fun main() => \
     (r:Array[I64,2,2]) do return copy(reshape([2,2],[1,2,3,4])) end"
    "reshape([2,2],[1,2,3,4])";
  native (read "../examples/split_mut.l") "[0,6,7]";
  native (read "../examples/clear_prefix.l") "[0,6,7]";
  native (read "../examples/forest.l") "[0,0,0,3,3]";
  native (read "../examples/handlers.l") "-7";
  native (read "../examples/decimal_digits.l") "2026";
  native (read "../examples/result.l") "-1";
  native "fun main() => (r:String) do return \"L语言\\n\" end" "\"L语言\\n\"";
  native "fun main() => (r:(I64,Array[I64,2])) do return (7,[1,2]) end" "(7,[1,2])";
  native "fun main() => (r:I64) do let p=(2,5) return p.1-p.0 end" "3";
  native "fun main() => (r:I64) do return (fun(x:I64)=>x+1)(2) end" "3";
  native "fun main() => (r: I64) do return foldr(sub,0,[1,2]) end" "-1";
  native "fun main() => (r: I64) do return sum([]) end" "0";
  native
    "fun main() => (r: I64) do var i:Nat=0 var s:I64=0 while i<5 do s:=s+2 i:=i+1 end return s end"
    "10";
  native "fun main() => (r: Bool) do return false and (1/0==0) end" "false";
  Printf.printf "%d integration checks passed\n" !count
