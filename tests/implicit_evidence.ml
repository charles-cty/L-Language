open L_language
open Harness

let execute ?file expected src =
  let program = parse_and_check ?file src |> Prove.admit in
  ensure (interpreted program = Ok expected) ("interpreting " ^ src);
  ensure (native program = Ok expected) ("compiling " ^ src)

let reject src = ensure (rejects (fun () -> parse_and_check src)) src
let twice = "fun twice[T:Add](x:T) => (r:T) do return x+x end "

let reader =
  "fun ask[e:Effect]() => (r:Nat) effects {|e} where e:Reader[Nat] do return perform Reader.get() \
   end "

let family = "implicit signature Value[T] do fun value(x:T) => (r:Nat) end end "

let instance m v =
  "implicit module " ^ m ^ " : Value[Nat] do fun value(x:Nat) => (r:Nat) do return " ^ v
  ^ " end end "

let get = "fun get[T:Value](x:T) => (r:Nat) do return Value.value(x) end "

let safe =
  "fun safe[e:Effect](f:fn()->Nat effects {|e}) => (n:Nat) effects {|e} where e: !Reader[Nat] do \
   return f() end "

let () =
  execute "12" (twice ^ "fun main() => (r:Nat) do return twice(6) end");
  execute "6"
    (twice
   ^ {|
 record Box[A] do value:A end
 implicit module B[T:Add] : Add[Box[T]] do
   fun add(x:Box[T], y:Box[T]) => (r:Box[T]) do return Box{value=x.value+y.value} end
 end
 fun main() => (r:Nat) do let x:Box[Nat]=Box{value=3} return twice(x).value end|}
    );
  execute "17"
    (reader
   ^ "fun main() => (r:Nat) do return handle c:Reader[Nat] in ask() with return x=>x \
      get()=>resume(17) end end");
  execute "5" (safe ^ "fun main() => (r:Nat) do return safe(fun()=>5) end");
  execute "(6,[1,2,3],[3,4,6])"
    {|
 import "../stdlib/ordering.l" as Ordering
 fun foo[T:Add+FromInteger+Ord,n:Nat](xs:Array[T,n]) => (r:(T,Array[T,n],Array[T,n]))
 requires lawfulOrder(xs) do
   return (sum(xs),Ordering::sort(xs),sums(xs))
 end
 fun main() => (r:(Nat,Array[Nat,3],Array[Nat,3])) do return foo([3,1,2]) end|};
  let both = family ^ instance "A" "x" ^ instance "B" "x+1" ^ get in
  execute "8" (both ^ "fun main() => (r:Nat) do let n:Nat=7 return get[B](n) end");
  reject (both ^ "fun main() => (r:Nat) do let n:Nat=7 return get(n) end");
  reject
    (safe
   ^ "fun main() => (n:Nat) do return handle c:Reader[Nat] in safe(fun()=>perform c.get()) with \
      return x=>x get()=>resume(1) end end");
  reject
    (safe
   ^ "fun forward[r:Effect](f:fn()->Nat effects {|r}) => (n:Nat) effects {|r} do return safe(f) end"
    );
  reject (reader ^ "fun main() => (r:Nat) do return ask() end");
  reject "fun f[T:Add+!Add](x:T) do end";
  reject "fun f[T](x:T) => (r:T) do return x+x end";
  reject "fun f[T:!Add](x:T) do end fun main() do f(3) end";
  reject "fun f[T:!Add](x:T) do end fun g[T](x:T) do f(x) end";
  reject "fun f[T](x:T) where T:Reader[Nat] do end";
  reject "fun f[e:Effect]() where e:Add do end";
  reject "fun f[F,T](x:F[T]) do end";
  reject
    (family
   ^ "implicit module Wrong : Value[Nat] do fun value(x:Bool) => (r:Nat) do return 5 end end")

let () =
  execute "[4,8]" (twice ^ "fun main() => (r:Array[Nat,2]) do return twice([2,4]) end");
  execute "17"
    {|
    fun read[A,r:Effect](x:A) => (n:A) effects {|r} where r:Reader[A] do
      return perform Reader.get()
    end
    fun main() => (n:Nat) do
      return handle a:Reader[Bool] in
        handle cfg:Reader[Nat] in read(3)
        with return x=>x get()=>resume(17) end
      with return x=>x get()=>resume(true) end
    end|};
  reject
    (reader
   ^ {|
    fun main() => (r:Nat) do
      return handle a:Reader[Nat] in
        handle b:Reader[Nat] in ask() with return x=>x get()=>resume(1) end
      with return x=>x get()=>resume(2) end
    end|}
    );
  ignore
    (parse_and_check
       (safe
      ^ "fun forward[r:Effect](f:fn()->Nat effects {|r}) => (n:Nat) effects {|r} where r: \
         !Reader[Nat] do return safe(f) end"));
  ignore
    (parse_and_check
       "fun f[T:!Add](x:T) do end fun g[T:!Add](x:T) do f(x) end fun main() do g(true) end");
  reject (family ^ instance "A" "x" ^ get ^ "fun main() => (r:Nat) do return get(7) end");
  reject "fun f[T:Eq](x:T) => (r:T) do return x+x end";
  reject "fun f[e:Effect, a:Reader[Nat]]() effects {|e} where e:a, e:!Reader[Nat] do end";
  reject "fun f[e:Effect]() where e:Reader[Nat] do let x=perform Reader.get() end";
  reject "fun f[e:Effect]() where e:Reader[Nat], e:!Reader[Nat] do end"

let () =
  let constrained =
    parse_and_check
      (reader
     ^ "fun main() => (r:Nat) do return handle c:Reader[Nat] in ask() with return x=>x \
        get()=>resume(7) end end")
  in
  ignore (Elaborate.check (Core.syntax constrained));
  let ask =
    List.find (fun (f : Core.function_decl) -> f.source.name = "ask") (Core.functions constrained)
  in
  ensure
    (List.exists (fun (b : Core.binding) -> List.mem b.name ask.source.effects) ask.instances)
    "the verifier must see the elaborated lower bound";
  let wrong =
    parse_and_check
      {|
    record Counter do v:Nat end
    implicit module TakeLeft : Add[Counter] do
      fun add(x:Counter,y:Counter) => (r:Counter) do return x end
    end
    fun main() => (r:Nat) ensures r==5 do
      let a:Counter=Counter{v=2}
      let b:Counter=Counter{v=3}
      return (a+b).v
    end|}
  in
  ensure (not (Prove.success (Prove.run wrong))) "custom addition inherited built-in laws";
  let cyclic =
    parse_and_check
      {|
    fun repeat(x:I64) => (r:I64) do return repeat(x) end
    implicit module Cyclic : Add[I64] do
      fun add(x:I64,y:I64) => (r:I64) do return repeat(x) end
    end
    fun main() => (r:I64) effects {trap} do
      return foldr(fun(x:I64,y:I64)=>add[Cyclic](x,y),0,[1,2])
    end|}
  in
  ensure
    (List.exists
       (fun (goal : Prove.evidence) ->
         goal.subject = "main" && goal.goal = "call graph termination" && not (Prove.proved goal))
       (Prove.run cyclic).goals)
    "a divergent dictionary method must fail the caller's termination check";
  with_file ".l" (fun path ->
      let client =
        Printf.sprintf
          {|import "%s" as I
      fun main() => (r:Nat) do let x:I::X=I::X{value=7} return (x+x).value end|}
          (Filename.basename path)
      in
      let provider export =
        Printf.sprintf
          {|
      module Impl
      export record X do value:Nat end
      %s implicit module PlusX : Add[X] do
        fun add(x:X,y:X) => (r:X) do return X{value=x.value+y.value} end
      end|}
          export
      in
      write path (provider "");
      let file = Filename.concat (Filename.dirname path) "client.l" in
      ensure (rejects (fun () -> parse_and_check ~file client)) "private implicit module escaped";
      write path (provider "export");
      execute ~file "14" client)

let () =
  let using instance =
    Printf.sprintf
      {|
      fun run[reader:Reader[Nat],r:Effect](cb:fn()->Nat effects {|r}) => (n:Nat)
          effects {|r} where r:!reader do return cb() end
      fun main() => (n:Nat) do
          return handle a:Reader[Nat] in
              handle b:Reader[Nat] in run[%s](fun()=>perform b.get())
              with return y=>y get()=>resume(9) end
          with return x=>x get()=>resume(18) end
      end|}
      instance
  in
  reject (using "b");
  execute "9" (using "a");
  execute "8"
    {|
    effect Ask do ask: () -> Nat end
    fun read[e:Effect]() => (r:Nat) effects {|e} where e:Ask do
        return perform Ask.ask()
    end
    fun main() => (r:Nat) do
        return handle a:Ask in
            handle b:Ask in read[a]() with return x=>x ask()=>resume(4) end
        with return x=>x ask()=>resume(8) end
    end|}

let () =
  execute "(2,[2,7],true,[false,true],[7,2,3],3,2)"
    {|
    import "../stdlib/ordering.l" as Ordering
    implicit module First : Add[Nat] do
      fun add(x:Nat,y:Nat) => (r:Nat) do return x end
    end
    implicit module Whole : Eq[Array[Nat,2]] do
      fun equal(x:Array[Nat,2],y:Array[Nat,2]) => (r:Bool) do return true end
    end
    implicit module SevenFirst : Ord[Nat] do
      fun lt(x:Nat,y:Nat) => (r:Bool) effects {} do return x==7 and y!=7 end
      fun le(x:Nat,y:Nat) => (r:Bool) effects {} do return x==7 or y!=7 end
      fun gt(x:Nat,y:Nat) => (r:Bool) effects {} do return y==7 and x!=7 end
      fun ge(x:Nat,y:Nat) => (r:Bool) effects {} do return y==7 or x!=7 end
    end
    fun main() => (r:(Nat,Array[Nat,2],Bool,Array[Bool,2],Array[Nat,3],Nat,Nat)) do
      let xs:Array[Nat,2]=[2,7]
      let ys:Array[Nat,2]=[0,7]
      let first=fun(x:Nat,y:Nat)=>add[First](x,y)
      return (add[First](2,3),rank(first,(0,0))(xs,3),eq[Whole](xs,ys),
              rank(eq,(0,0))(xs,ys),Ordering::sort[SevenFirst]([2,7,3]),max[SevenFirst](7,3),
              sum[First](xs))
    end|};
  reject "fun main() => (r:Array[I64,2]) do return max(0,[1,2]) end";
  execute "true"
    {|
    fun main() => (r:Bool) do
      let every:fn(Array[Bool,2])->Bool=all
      let flip:fn(Array[Bool,2])->Array[Bool,2] effects {}=reverse
      return every(flip([true,true]))
    end|}
