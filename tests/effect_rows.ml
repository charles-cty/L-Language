open L_language
open Harness

let apply =
  "fun apply[r:Effect](f:fn() -> Nat effects {|r}) => (out:Nat) effects {|r} do return f() end "

let closed =
  {|fun run[e:Reader[Nat]](f:fn()->Nat effects {e,div,trap}) => (out:Nat) effects {e,div,trap} do
      return f()
    end |}

let both =
  {|fun both[r:Effect](f:fn()->Nat effects {|r},g:fn()->Nat effects {|r})
        => (out:Nat) effects {|r} do return f()+g() end |}

let () =
  let apply =
    {|fun apply[r:Effect](f:fn(Nat)->Nat effects {|r}, x:Nat)
          => (out:Nat) effects {|r} where r: !div
      do return f(x) end
    |}
  in
  let good =
    apply
    ^ {|fun stop[e:Fail[Nat]](x:Nat) => (out:Nat) effects {e}
        do return perform e.fail(x) end
        fun main() => (out:Nat) effects {} do
          return handle e:Fail[Nat] in apply(fun(x:Nat)=>stop[e](x),7)
            with return value=>value fail(code)=>code end
        end|}
  in
  let checked source = parse_and_check ~file:"static-effects.l" source in
  let program = checked good in
  ensure (Prove.success (Prove.run program)) "effectful callback excludes div";
  let admitted = Prove.admit program in
  ensure (interpreted admitted = Ok "7" && native admitted = Ok "7") "effectful callback execution";
  let fail_check tail =
    ensure (rejects (fun () -> checked (apply ^ tail))) "callback with possible div was accepted"
  in
  fail_check
    {|fun forever(x:Nat) => (out:Nat) effects {div} do return forever(x) end
      fun main() => (out:Nat) do return apply(forever,0) end|};
  fail_check
    {|fun forward[s:Effect](f:fn(Nat)->Nat effects {|s}) => (out:Nat) effects {|s}
      do return apply(f,0) end|};
  let proof source = Prove.success (Prove.run (checked source)) in
  ensure
    (proof "fun f() => (out:Nat) effects {trap} do return 1/0 end")
    "a terminating calculation may declare trap";
  ensure
    (not (proof "fun f() => (out:Nat) effects {} do return 1/0 end"))
    "a trap was hidden from a closed effect row";
  ensure
    (not (proof "fun f[s:Effect](x:Nat) => (out:Nat) effects {|s} do return f(x) end"))
    "an open row hid unconditional recursion";
  ensure
    (proof
       {|fun identity(x:Nat) => (out:Nat) effects {} do return x end
         fun make() => (f:fn(Nat)->Nat effects {}) effects {} do return identity end
         fun main() => (out:Nat) effects {} do let f=make() return f(7) end|})
    "returned arrow lost its termination and safety guarantees";
  ensure
    (proof
       {|fun make() => (f:fn(Nat)->Nat effects {}) do
           return fun(x:Nat)=>if x==0 then 0 else 7/x end
         end|})
    "validated a safe returned closure over its entire domain";
  ensure
    (rejects (fun () ->
         checked {|fun make() => (f:fn(Nat)->Nat effects {}) do return fun(x:Nat)=>7/x end|}
         |> Prove.admit))
    "an uncalled returned closure hid its trap";
  ensure
    (proof {|fun forever(x:Nat) => (out:Nat) effects {div} do return forever(x) end|})
    "a safe computation can declare divergence"

let cases =
  [
    ( "saving a lambda keeps the inferred row open",
      {|fun use[e:Reader[I64]](f:fn()->I64 effects {e}) => (r:I64) effects {e} do return f() end
        fun main() => (r:(I64,I64)) do
          let f=fun()=>7
          return handle e:Reader[I64] in (use[e](fun()=>7),use[e](f))
          with return x=>x get()=>resume(0) end
        end|},
      "(7,7)" );
    ( "returned callback row",
      "fun id[r:Effect](f:fn() -> Nat effects {|r}) => (out:fn() -> Nat effects {|r}) do return f \
       end fun main() => (r:Nat) do return handle e:Reader[Nat] in id(fun()=>perform e.get())() \
       with return x=>x get()=>resume(7)+1 end end",
      "8" );
    ( "two instances shared row",
      both
      ^ "fun main() => (r:Nat) do return handle a:Reader[Nat] in handle b:Reader[Nat] in \
         both(fun()=>perform a.get(),fun()=>perform b.get()) with return x=>x get()=>resume(7)+1 \
         end with return x=>x get()=>resume(3)+2 end end",
      "13" );
    ("closed pure", apply ^ "fun main() => (r:Nat) do return apply(fun()=>7) end", "7");
    ( "open row",
      "effect Ask do ask:() -> Nat end " ^ apply
      ^ "fun main() => (r:Nat) do return handle e:Ask in apply(fun()=>perform e.ask())+2 with \
         return x=>x*3 ask()=>resume(5)+1 end end",
      "22" );
    ( "independent instantiation",
      "effect Ask do ask:() -> Nat end " ^ apply
      ^ "fun main() => (r:Nat) do return handle e:Ask in apply(fun()=>7)+apply(fun()=>perform \
         e.ask()) with return x=>x ask()=>resume(5)+1 end end",
      "13" );
    ( "shared row unification",
      "effect Ask do ask:() -> Nat end " ^ both
      ^ "fun main() => (r:Nat) do return handle e:Ask in both(fun()=>7,fun()=>perform e.ask()) \
         with return x=>x ask()=>resume(5)+1 end end",
      "13" );
    ( "local lambda and alias instantiate independently",
      closed ^ apply
      ^ {|fun main() => (out:Nat) do
          let n:Nat=4
          let f=fun()=>n
          let g=f
          return handle a:Reader[Nat] in
            handle b:Reader[Nat] in run[a](g)+run[b](g)+apply(g)+f()
            with return y=>y get()=>resume(8) end
          with return x=>x get()=>resume(9) end
        end|},
      "16" );
    ( "shared row retains captures in either order",
      both ^ closed
      ^ {|fun main() => (out:Nat) do
          return handle a:Reader[Nat] in handle b:Reader[Nat] in do
            let f=fun()=>perform a.get()
            let g=fun()=>perform b.get()
            return both(f,g)+both(g,f)+run[a](f)+run[b](g)
          end with return y=>y get()=>resume(5) end
          with return x=>x get()=>resume(2) end
        end|},
      "21" );
    ( "eta adapter for fixed pure parameter",
      closed
      ^ {|fun adapt[e:Reader[Nat]](f:fn()->Nat) => (n:Nat) effects {e,div,trap} do
          return run[e](fun()=>f())
        end
        fun main() => (n:Nat) do
          return handle a:Reader[Nat] in adapt[a](fun()=>9)
          with return x=>x get()=>resume(5) end
        end|},
      "9" );
    ( "closed and inferred rows can unify",
      both
      ^ {|fun main() => (out:Nat) do
          return handle a:Reader[Nat] in do
            let f:fn()->Nat effects {a}=fun()=>perform a.get()
            let n:Nat=3
            let g=fun()=>n
            return both(f,g)+both(g,f)
          end with return y=>y get()=>resume(4) end
        end|},
      "14" );
    ( "open row forwards rigid caller tail",
      both
      ^ {|fun forward[s:Effect](g:fn()->Nat effects {|s}) => (n:Nat) effects {|s} do
          let x:Nat=4
          let f=fun()=>x
          return both(f,g)
        end
        fun main() => (n:Nat) do
          return handle a:Reader[Nat] in forward(fun()=>perform a.get())
          with return x=>x get()=>resume(8) end
        end|},
      "12" );
    ( "nested callback result participates in shared row in either order",
      both
      ^ {|fun same[r:Effect](f:fn()->Nat effects {|r}) => (g:fn()->Nat effects {|r}) do
          return f
        end
        fun main() => (n:Nat) do
          return handle a:Reader[Nat] in do
            let f=fun()=>perform a.get()
            return both(same(fun()=>3),f)+both(f,same(fun()=>3))
          end with return x=>x get()=>resume(5) end
        end|},
      "16" );
    ( "generic callback has minimal footprint at borrow boundary",
      {|fun keep[A](f:A,b:borrow Buffer[Nat]) => (n:Nat) do return bufferLength(b) end
        fun main() => (n:Nat) do
          buffer b:Nat capacity 1 do return keep(fun(x:Nat)=>x,b) end
        end|},
      "0" );
    ( "abort in tuple and contextual callback",
      {|fun main() => (n:Nat) do
          return handle stop:Fail[Nat] in do
            let f:fn()->Nat effects {stop}=fun()=>perform stop.fail(7)
            let p:(Nat,Nat)=(perform stop.fail(4),f())
            return p.0
          end with return x=>x fail(v)=>v end
        end|},
      "4" );
    ( "declared forward call",
      "effect Ask do ask:() -> Nat end fun first[e:Ask]() => (r:Nat) effects {e} do return \
       second[e]() end fun second[service:Ask]() => (r:Nat) effects {service} do return perform \
       service.ask() end fun main() => (r:Nat) do return handle e:Ask in first[e]() with return \
       x=>x ask()=>resume(7)+1 end end",
      "8" );
    ( "explicit closed callback",
      "effect Ask do ask:() -> Nat end fun apply[e:Ask](f:fn() -> Nat effects {e}) => (r:Nat) \
       effects {e} do return f() end fun main() => (r:Nat) do return handle e:Ask in \
       apply[e](fun()=>perform e.ask()) with return x=>x ask()=>resume(7)+1 end end",
      "8" );
  ]

(* Require a type error, so broken syntax cannot make a negative case pass. *)
let incompatible =
  [
    ( "closed parameter",
      closed
      ^ {|fun test[e:Reader[Nat]](g:fn()->Nat) => (n:Nat) effects {e} do
                   return run[e](g) end|}
    );
    ( "closed return",
      {|fun test[e:Reader[Nat]](g:fn()->Nat) => (n:fn()->Nat effects {e}) do return g end|} );
    ( "nested arrow",
      {|fun test[e:Reader[Nat]](g:fn(fn()->Nat effects {e})->Nat)
         => (n:fn(fn()->Nat)->Nat) do return g end|}
    );
    ( "annotated alias",
      closed
      ^ {|fun test[e:Reader[Nat]]() => (n:Nat) effects {e} do
                   let f:fn()->Nat effects {}=fun()=>3 let g=f return run[e](g) end|}
    );
    ( "mutable binding",
      closed
      ^ {|fun test[e:Reader[Nat]](x:Nat) => (n:Nat) effects {e} do
                   var f=fun()=>x return run[e](f) end|}
    );
    ( "computed binding",
      closed
      ^ {|fun make() => (r:fn()->Nat) do return fun()=>1 end
                fun test[e:Reader[Nat]]() => (n:Nat) effects {e} do
                   let f=make() return run[e](f) end|}
    );
    ( "inconsistent shared closed rows",
      both
      ^ {|fun test[e:Reader[Nat]](f:fn()->Nat,g:fn()->Nat effects {e})
                 => (n:Nat) effects {e} do return both(f,g) end|}
    );
    ( "inconsistent shared closed rows reversed",
      both
      ^ {|fun test[e:Reader[Nat]](f:fn()->Nat,g:fn()->Nat effects {e})
                 => (n:Nat) effects {e} do return both(g,f) end|}
    );
  ]

let bad =
  [
    (* The recursive call aliases the formal instances, but the actual tail
       still mentions b. Remapping that tail to a would hide the effect. *)
    {|fun loop[a:Reader[Nat],b:Reader[Nat],r:Effect](n:Nat,f:fn()->Nat effects {|r})
         => (v:Nat) effects {a|r} do
         return if n==0 then f() else loop[a,a](n-1,fun()=>perform b.get()) end
       end|};
    closed
    ^ {|fun test[e:Reader[Nat],other:Reader[Nat]]() => (n:Nat) effects {e,other} do
                   let f=fun()=>perform other.get() return run[e](f) end|};
    {|fun test[r:Effect](f:fn()->Nat effects {|r}) => (n:fn()->Nat) do
        let g=fun()=>f() return g end|};
    {|fun test[e:Reader[Nat]](f:fn()->Nat effects {e}) => (n:Array[Nat,1]) effects {e} do
        return tabulate([1],fun(i:Nat)=>f()) end|};
    {|fun test[e:Reader[Nat]](f:fn()->Nat effects {e}) => (n:Array[Nat,1]) effects {e} do
        let g=fun(x:Nat)=>f() return rank(g,0)([1]) end|};
    {|fun test(f:fn()->!) => (n:fn()->Nat) do return f end|};
    {|fun test(f:fn(Nat)->Nat) => (n:fn(!)->Nat) do return f end|};
    "effect Ask do ask:() -> Nat end fun erase[A](x:A) => (r:A) do return x end fun main() => \
     (r:fn() -> Nat) do return handle e:Ask in erase(fun()=>perform e.ask()) with return x=>x \
     ask()=>resume(7) end end";
    "effect Ask do ask:() -> Nat end fun forget[e:Ask]() => (r:Nat) do return 1 end fun main() => \
     (r:fn() -> Nat) do return handle e:Ask in fun()=>forget[e]() with return x=>x \
     ask()=>resume(7) end end";
    "effect Ask do ask:() -> Nat end fun get[e:Ask]() => (r:Nat) effects {} do return perform \
     e.ask() end";
    "fun apply[r:Effect](f:fn() -> Nat effects {|r}) => (r:Nat) effects {} do return f() end";
    "fun apply(f:fn() -> Nat effects {|missing}) => (r:Nat) do return f() end";
    "effect Ask do ask:() -> Nat end fun main() => (r:fn() -> Nat) do return handle e:Ask in \
     fun()=>perform e.ask() with return x=>x ask()=>resume(7) end end";
    "effect Ask do ask:() -> Nat end fun pure(f:fn() -> Nat) => (r:Nat) do return f() end fun \
     main() => (r:Nat) do return handle e:Ask in pure(fun()=>perform e.ask()) with return x=>x \
     ask()=>resume(7) end end";
  ]

(* Compare both judgments against counts for two scoped labels with up to
   two layers each. Distinct rigid tails cannot be specialized to each other. *)
let check_equations () =
  let open Effect_row in
  let pairs xs = List.concat_map (fun x -> List.map (fun y -> (x, y)) xs) xs in
  let shapes = pairs [ 0; 1; 2 ] in
  let modes = [ `Closed; `Flexible; `Rigid ] in
  let labels (a, b) = List.init a (fun _ -> (1, "a")) @ List.init b (fun _ -> (2, "b")) in
  let row mode shape =
    let tail =
      match mode with
      | `Closed -> None
      | `Flexible -> (fresh "x").tail
      | `Rigid -> (fresh ~rigid:true "r").tail
    in
    make ?tail (labels shape)
  in
  let subset (a, b) (c, d) = a <= c && b <= d in
  let accepts f x y =
    try
      f x y;
      true
    with Mismatch _ -> false
  in
  List.iter
    (fun (a, b) ->
      let x = row `Flexible a in
      let y = make ?tail:x.tail (labels b) in
      ensure (accepts unify x y = (a = b)) "shared tail cannot absorb an extra layer";
      List.iter
        (fun (l, r) ->
          let x = row l a and y = row r b in
          let possible =
            match (l, r) with
            | `Closed, `Closed -> a = b
            | `Flexible, `Flexible -> true
            | `Flexible, _ -> subset a b
            | _, `Flexible -> subset b a
            | _ -> false
          in
          let description = to_string x ^ " versus " ^ to_string y in
          let permitted = accepts check_allowed x y in
          ensure
            (permitted = (l = `Closed && subset a b)
            && normalize x = x
            && normalize y = y
            && accepts unify x y = possible
            && ((not possible) || (normalize x = normalize y && accepts unify y x)))
            ("permission check or unification failed for " ^ description))
        (pairs modes))
    (pairs shapes)

let () =
  check_equations ();
  List.iter
    (fun (label, src) ->
      match parse_and_check src with
      | exception Diagnostic.Error (_, msg)
        when String.starts_with ~prefix:"different closed effect rows" msg ->
          incr checks
      | exception Diagnostic.Error (at, msg) -> failwith (label ^ ": " ^ Diagnostic.render (at, msg))
      | _ -> failwith (label ^ " accepted mismatched closed rows"))
    incompatible;
  let row = Effect_row.make [ (1, "e"); (1, "e") ] in
  ensure (List.length (Effect_row.remove 1 row).labels = 1) "handler removes one row layer";
  let r = Effect_row.fresh "r" in
  Effect_row.unify { r with labels = [ (1, "e") ] } (Effect_row.make [ (1, "e"); (1, "e") ]);
  ensure (List.length (Effect_row.normalize r).labels = 1) "duplicate row unification";
  List.iteri
    (fun i source ->
      ensure (rejects (fun () -> parse_and_check source)) (Printf.sprintf "row rejection %d" i))
    bad;
  List.iter
    (fun (name, source, expected) ->
      let checked =
        try parse_and_check ~file:(name ^ ".l") source
        with Diagnostic.Error (_, message) -> failwith (name ^ ": " ^ message)
      in
      let main =
        List.find
          (fun (fn : Core.function_decl) -> fn.source.name = "main")
          (Core.functions checked)
      in
      ensure
        (List.for_all
           (fun label -> Option.is_some (Effect_row.intrinsic_name label))
           main.source.effects
        && main.source.effect_tail = None)
        (name ^ " outward effect row");
      let admitted = Prove.admit checked in
      expect ~label:(name ^ " interpreter") (fun () -> interpreted admitted) (Ok expected);
      expect ~label:(name ^ " native") (fun () -> native admitted) (Ok expected))
    cases;
  List.iter
    (fun (name, source) ->
      let p = parse_and_check source in
      ensure (not (Prove.success (Prove.run p))) name)
    [
      ( "summarized non-tail handler transforms answer",
        "fun get[e:Reader[Nat]]() => (r:Nat) effects {e} do return perform e.get() end fun main() \
         => (r:Nat) ensures r==0 do return handle e:Reader[Nat] in get[e]() with return x=>0 \
         get()=>resume(5)+1 end end" );
      ( "effectful calls are not referentially transparent",
        apply
        ^ "fun main() => (r:Bool) ensures r do var count:Nat=0 return handle e:Reader[Nat] in do \
           let f=fun()=>perform e.get() return apply(f)==apply(f) end with return x=>x get()=>do \
           count:=count+1 return resume(count) end end end" );
      ( "opaque callback discard is not normal completion",
        apply
        ^ "fun main() => (r:Nat) ensures r==0 do return handle e:Reader[Nat] in do let \
           ignored=apply(fun()=>perform e.get()) return 0 end with return x=>x get()=>7 end end" );
      ( "opaque callback invalidates mutable state",
        apply
        ^ "fun main() => (r:Nat) ensures r==0 do var x:Nat=0 let ignored=handle e:Reader[Nat] in \
           apply(fun()=>perform e.get()) with return v=>v get()=>do x:=1 return resume(0) end end \
           return x end" );
    ];
  Printf.printf "%d effect row checks passed\n" !checks
