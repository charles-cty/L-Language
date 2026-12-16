open L_language
open Harness

let apply =
  "fun apply[r:Effect](f:fn() -> Nat effects {|r}) => (out:Nat) effects {|r} do return f() end "

let cases =
  [
    ( "returned callback row",
      "fun id[r:Effect](f:fn() -> Nat effects {|r}) => (out:fn() -> Nat effects {|r}) do return f \
       end fun main() => (r:Nat) do return handle e:Reader[Nat] in id(fun()=>perform e.get())() \
       with return x=>x get()=>resume(7)+1 end end",
      "8" );
    ( "two instances shared row",
      "fun both[r:Effect](f:fn() -> Nat effects {|r},g:fn() -> Nat effects {|r}) => (out:Nat) \
       effects {|r} do return f()+g() end fun main() => (r:Nat) do return handle a:Reader[Nat] in \
       handle b:Reader[Nat] in both(fun()=>perform a.get(),fun()=>perform b.get()) with return \
       x=>x get()=>resume(7)+1 end with return x=>x get()=>resume(3)+2 end end",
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
    ( "shared row widening",
      "effect Ask do ask:() -> Nat end fun both[r:Effect](f:fn() -> Nat effects {|r},g:fn() -> Nat \
       effects {|r}) => (out:Nat) effects {|r} do return f()+g() end fun main() => (r:Nat) do \
       return handle e:Ask in both(fun()=>7,fun()=>perform e.ask()) with return x=>x \
       ask()=>resume(5)+1 end end",
      "13" );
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

let bad =
  [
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

let () =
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
        (main.source.effects = [] && main.source.effect_tail = None)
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
