open L_language
open Harness

let checked = parse_and_check ~file:"generic-functions.l"
let describe = function Ok value -> value | Error failure -> failure
let identity = "fun identity[A](x:A) => (r:A) effects {} do return x end "
let apply = "fun apply[A,B](f:fn(A)->B,x:A) => (r:B) do return f(x) end "

let cases =
  [
    ( identity ^ apply
      ^ {|fun main() => (r:(Nat,I64,Bool)) do
          let f:fn(Nat)->Nat=identity
          let a=apply(identity,42)
          let b=apply(identity,true)
          return (apply(identity,f(3)),a,b)
        end|},
      Ok "(3,42,true)" );
    ( identity
      ^ {|fun main() => (r:Array[Nat,2]) do
          let xs:Array[Nat,2]=[7,9]
          let f:fn(Nat)->Nat=identity
          return map(f,map(identity,xs))
        end|},
      Ok "[7,9]" );
    ( identity ^ apply
      ^ {|record Box[A] do f:fn(A)->A end
        fun get[A]() => (r:fn(A)->A) do return identity end
        fun main() => (r:Nat) do
          let box:Box[Nat]=Box{f=identity}
          let a:fn(fn(Nat)->Nat,Nat)->Nat=apply
          let f:fn(Nat)->Nat=get()
          return a(box.f,f(7))
        end|},
      Ok "7" );
    ( apply
      ^ {|fun twice[A:Add](x:A) => (r:A) do return x+x end
        fun get[A:Add](x:A) => (r:fn(A)->A) do return twice end
        fun main() => (r:(Nat,I64)) do
          let n:Nat=5
          let doubled=apply(twice,21)
          return (get(n)(n),doubled)
        end|},
      Ok "(10,42)" );
    ( apply
      ^ {|fun flip[A,n:Nat](xs:Array[A,n]) => (r:Array[A,n]) do return reverse(xs) end
        fun main() => (r:Array[Nat,2]) do
          let f:fn(Array[Nat,2])->Array[Nat,2]=flip
          return apply(flip,f([7,9]))
        end|},
      Ok "[7,9]" );
    ( {|fun empty[A]() => (r:Array[A,0]) do return [] end
        fun main() => (r:Array[Nat,0]) do let f:fn()->Array[Nat,0]=empty return f() end|},
      Ok "[]" );
    ( {|fun arg0(x:Nat) => (r:Nat) do return x end
        fun main() => (r:Nat) do
          let original=arg0
          let arg0=fun(n:Nat)=>n+1
          let shadow:fn(Nat)->Nat=arg0
          return shadow(original(5))
        end|},
      Ok "6" );
    ( {|fun run[A,s:Effect](f:fn()->A effects {|s}) => (r:A) effects {|s} do return f() end
        fun main() => (r:Nat) do
          return handle e:Reader[Nat] in do
            let g:fn(fn()->Nat effects {e})->Nat effects {e}=run
            return g(fun()=>perform e.get())
          end with return x=>x get()=>resume(5) end
        end|},
      Ok "5" );
    ( {|fun len[A](b:borrow Buffer[A]) => (r:Nat) do return bufferLength(b) end
        fun main() => (r:Nat) do
          let f:fn(borrow Buffer[Nat])->Nat=len
          buffer b:Nat capacity 2 do assert tryAppend(b,[7,8]) return f(b) end
        end|},
      Ok "2" );
    ( identity
      ^ {|fun call[A](f:fn(A)->A effects {},x:A) => (r:A) do return f(x) end
        fun main() => (r:Nat) do return call(identity,3) end|},
      Ok "3" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Array[Nat,2]) do return \
       rank(identity,0)([3,7]) end",
      Ok "[3,7]" );
    ( "fun identity[A](x:A) => (r:A) do return x end record Box[A] do value:A end fun main() \
       => (r:Array[Box[Nat],2]) do let xs:Array[Box[Nat],2]=[Box{value=3},Box{value=7}] \
       return rank(identity,0)(xs) end",
      Ok "[Box{value=3},Box{value=7}]" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun use(n:Nat) => (r:Nat) do return \
       identity(n) end fun main() => (r:Nat) do return use(7) end",
      Ok "7" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:I64) do return \
       identity(7) end",
      Ok "7" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Nat) do return \
       identity(7) end",
      Ok "7" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:String) do return \
       identity(\"L\") end",
      Ok "\"L\"" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Bool) do return \
       identity(true) end",
      Ok "true" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:()) do return \
       identity(()) end",
      Ok "()" );
    ( "fun pair[A,B](x:A,y:B) => (r:(A,B)) do return (x,y) end fun main() => \
       (r:(Nat,String)) do return pair(7,\"L\") end",
      Ok "(7,\"L\")" );
    ( "fun choose[A](a:A,b:A,which:Bool) => (r:A) do return if which then a else b end end fun \
       main() => (r:Array[Nat,2]) do return choose([3,7],[11,13],false) end",
      Ok "[11,13]" );
    ( "fun choose[A](a:A,b:A,which:Bool) => (r:A) do return if which then a else b end end fun \
       main() => (r:Bytes) do return choose(iota(1),iota(3),false) end",
      Ok "[0,1,2]" );
    ( "record Box[A] do value:A end fun boxed[A](x:A) => (r:Box[A]) do return Box{value=x} end \
       fun unbox[A](b:Box[A]) => (r:A) do return b.value end fun main() => (r:Nat) do \
       return unbox(boxed(7)) end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fun some[A](x:A) => (r:Option[A]) do return Some(x) end \
       fun main() => (r:Option[Array[Nat,2]]) do return some([3,7]) end",
      Ok "Some([3,7])" );
    ( "type Option[A] = None | Some(A) fun empty[A]() => (r:Option[A]) do return None end fun \
       main() => (r:Option[Nat]) do return empty() end",
      Ok "None" );
    ( "fun first[A,n:Nat](x:Array[A,n]) => (r:A) requires n>0 do return x[0] end fun main() \
       => (r:I64) do return first([3,7]) end",
      Ok "3" );
    ( "fun reverseCopy[A,n:Nat](x:Array[A,n]) => (r:Array[A,n]) do return reverse(x) end fun \
       main() => (r:Array[Nat,2]) do return reverseCopy([3,7]) end",
      Ok "[7,3]" );
    ( "fun reverseCopy[A,n:Nat](x:Array[A,n]) => (r:Array[A,n]) do return reverse(x) end \
       record Box[A] do value:A end fun main() => (r:Array[Box[Nat],2]) do return \
       reverseCopy([Box{value=3},Box{value=7}]) end",
      Ok "[Box{value=7},Box{value=3}]" );
    ( "fun append[A,n:Nat,m:Nat](x:Array[A,n],y:Array[A,m]) => exists k:Nat. (r:Array[A,k]) do \
       return concat(x,y) end fun main() => (r:Array[Nat,3]) do return append([3,7],[11]) end",
      Ok "[3,7,11]" );
    ( "fun singleton[A](x:A) => (r:Array[A,1]) do return [x] end fun main() => \
       (r:Array[Array[Nat,2],1]) do return singleton([3,7]) end",
      Ok "[[3,7]]" );
    ( "fun apply[A,B](f:fn(A) -> B,x:A) => (r:B) do return f(x) end fun main() => (r:I64) do \
       return apply(fun(x:I64)=>7-x,3) end",
      Ok "4" );
    ( "fun make[A](x:A) => (r:fn() -> A) do return fun()=>x end fun main() => (r:Array[Nat,2]) do \
       region local do let f:fn() -> Array[Nat,2]=make([3,7]) return f() end end",
      Ok "[3,7]" );
    ( "fun constant[A,B](x:A) => (r:fn(B) -> A) do return fun(y:B)=>x end fun main() => (r:Nat) \
       do let f:fn(I64) -> Nat=constant(7) return f(11) end",
      Ok "7" );
    ( "fun identity[A](x:A) => (r:A) do let y:A=x return y end fun main() => (r:I64) do \
       return identity(7) end",
      Ok "7" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:(Nat,Bool)) do let \
       a:Nat=identity(7) let b:Bool=identity(true) return (a,b) end",
      Ok "(7,true)" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun twice[A](x:A) => (r:A) do return \
       identity(identity(x)) end fun main() => (r:Array[Nat,2]) do return twice([3,7]) end",
      Ok "[3,7]" );
    ( "fun descend[A](x:A,n:Nat) => (r:A) do if n==0 then return x else return descend(x,n-1) \
       end end fun main() => (r:Array[Nat,2]) do return descend([3,7],7) end",
      Ok "[3,7]" );
    ( "fun identity[A](x:A) => (r:A) do region local do return x end end fun main() => \
       (r:Array[Nat,2]) do return identity([3,7]) end",
      Ok "[3,7]" );
    ( "record Box[A] do value:A end fun identity[A](x:A) => (r:A) do return x end fun main() \
       => (r:Nat) do let b:Box[Nat]=identity(Box{value=7}) return b.value end",
      Ok "7" );
    ( "fun use[A](f:fn(A) -> Nat,x:A) => (r:Nat) do return f(x) end fun main() => (r:Nat) do \
       let f=fun(x:Array[Nat,2])=>size(x) return use(f,compress([true,true,true,false],[3,7,11,13])) end",
      Error "ShapeMismatch" );
    ( "fun use[A](f:fn(Nat) -> A) => (r:A) do return f(0) end fun main() => (r:Array[Nat,2]) do \
       return use(fun(i:Nat)=>compress([true,false],[3,7])) end",
      Error "ShapeMismatch" );
    ( "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Array[Nat,2]) do return \
       identity(compress([true,false],[3,7])) end",
      Error "ShapeMismatch" );
    ( "fun use[A](f:fn(A) -> Nat,x:A) => (r:Nat) do return f(x) end fun main() => (r:Nat) do \
       let f=fun(x:Array[Nat,2])=>size(x) return use(f,compress([true,true,false],[3,7,11])) end",
      Ok "2" );
    ( "fun empty[A]() => (r:Array[A,0]) do return [] end fun main() => (r:Array[String,0]) \
       do return empty() end",
      Ok "[]" );
    ( "fun make[A,n:Nat](xs:Array[A,n]) => (r:fn(Nat) -> A) do return fun(i:Nat)=>xs[i] end fun \
       main() => (r:String) do region local do let f=make([\"L\",\"array\"]) return f(1) end \
       end",
      Ok "\"array\"" );
    ( "fun choose[A](x:A,y:A) => (r:A) do return x end fun main() => (r:I64) do return \
       choose(1/0,9223372036854775807+1) end",
      Error "DivisionByZero" );
    ( "fun choose[A](x:A,y:A) => (r:A) do return x end fun main() => (r:Array[Nat,2]) do return \
       choose(compress([true,false],[3,7]),[1/0,11]) end",
      Error "DivisionByZero" );
  ]

let rejected =
  [
    identity ^ "fun main() => (r:Nat) do let f=identity return f(3) end";
    identity ^ "fun main() => (r:Nat) do let f:fn(Bool)->Nat=identity return f(true) end";
    identity ^ "fun main() => (r:Nat) do let f:fn(Nat,Nat)->Nat=identity return f(1,2) end";
    identity ^ "fun main() => (r:Bool) do let f:fn(Nat)->Nat=identity return f(true) end";
    identity ^ "fun bad[e:Reader[Nat]]() => (r:fn(Nat)->Nat effects {e}) do return identity end";
    "fun f(x:Nat) => (r:Nat) do return x end fun bad() => (r:fn(!)->Nat) do return f end";
    "fun f() => (r:!) do return f() end fun bad() => (r:fn()->Nat) do return f end";
    {|fun bad[A](v:A) => (r:A) requires false do return v end
      fun main() => (r:Nat) do let f:fn(Nat)->Nat=bad return f(4) end|};
    {|fun partial[A](x:A) => (r:A) do return x end
      fun main() => (r:Array[Nat,1]) do
        let f:fn(Nat)->Nat=partial let xs:Array[Nat,1]=[3] return map(f,xs)
      end|};
    {|fun plus[A:Add](x:A) => (r:A) do return x+x end
      fun bad() => (r:fn(Bool)->Bool) do return plus end|};
    {|fun read[e:Reader[Nat]]() => (r:Nat) effects {e} do return perform e.get() end
      fun bad() => (r:fn()->Nat) do return read end|};
    {|fun flip[A,n:Nat](x:Array[A,n]) => (r:Array[A,n]) do return x end
      fun bad() => (r:fn(Array[Nat,2])->Array[Nat,3]) do return flip end|};
    "fun wrong[A](x:A) => (r:A) do return 7 end fun main() => (r:()) do return () end";
    "fun wrong[A](x:A) => (r:A) do return x+1 end fun main() => (r:()) do return () end";
    "fun wrong[A](x:A) => (r:Bool) do return x==x end fun main() => (r:()) do return () \
     end";
    "fun wrong[A](x:A) => (r:Nat) do return size(x) end fun main() => (r:()) do return \
     () end";
    "fun first[A,n:Nat](x:Array[A,n]) => (r:A) requires n>0 do return x[0] end fun main() \
     => (r:Nat) do return first([]) end";
    "fun choose[A](x:A,y:A) => (r:A) do return x end fun main() => (r:Nat) do return \
     choose(7,true) end";
    "fun unused[A]() => (r:Nat) do return 7 end fun main() => (r:Nat) do return unused() \
     end";
    "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:()) do let \
     x=identity([]) return () end";
    "fun identity[A,A](x:A) => (r:A) do return x end";
    "fun identity[n:Nat,A](x:A) => (r:A) do return x end";
    "fun identity[Nat](x:Nat) => (r:Nat) do return x end";
    "fun identity[A](x:B) => (r:A) do return x end";
    "fun use[A](f:fn(A) -> Nat,x:A) => (r:Nat) do return f(x) end fun main() => (r:Nat) do let \
     f=fun(x:Array[Nat,2])=>size(x) return use(f,[3,7,11]) end";
    "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:()) do var \
     values:Array[Nat,2]=[3,7] borrow splitMut(values,1) as (left,right) do let escaped=identity(left) \
     end return () end";
    "fun wrong[A,B](a:A,b:B) => (r:A) do return b end";
    "fun wrong[A](a:A) => (r:A) do return wrong([a]) end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "generic function case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "generic function interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual)
        (Printf.sprintf "generic function native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (rejects (fun () -> checked source |> Prove.admit))
        (Printf.sprintf "generic function rejection %d" index))
    rejected;
  ensure
    (try
       ignore
         (checked
            "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:()) do var \
             values:Array[Nat,2]=[3,7] borrow splitMut(values,1) as (left,right) do let \
             escaped=identity(left) end return () end");
       false
     with Diagnostic.Error (_, message) ->
       message = "type argument cannot contain resource permissions")
    "generic SCI test must reach type-argument permission checking";
  let proof =
    checked
      "fun count[A,n:Nat](xs:Array[A,n]) => (r:Nat) requires n>0 ensures r==n do return \
       size(xs) end fun main() => (r:Nat) ensures r==3 do return count([true,false,true]) end"
  in
  ignore (Prove.admit proof);
  let results = Prove.run proof in
  ensure (Prove.success results) "generic array dimension contract";
  let report = Prove.json proof results in
  ensure (Prove.replay proof report) "generic function proof replay";
  let stale =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-10" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "old generic call rules replayed";
  let wrong =
    checked
      "fun count[A,n:Nat](xs:Array[A,n]) => (r:Nat) ensures r==n do return 0 end fun main() \
       => (r:Nat) ensures r==3 do return count([true,false,true]) end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "unproved generic contract was exported";
  let undefined_spec =
    checked
      "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Nat) ensures \
       identity(1/0)==7 do return 7 end"
  in
  ensure (not (Prove.success (Prove.run undefined_spec))) "generic call lost specification domain";
  let budget =
    checked
      "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Array[Nat,2]) do return \
       identity([3,7]) end"
    |> Prove.admit
  in
  for elements = 0 to 3 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 2 then Error "ResourceExhausted" else Ok "[3,7]" in
    ensure (matches expected (interpreted ~limits budget)) "generic interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "generic native allocation boundary"
  done;
  let integers =
    checked
      "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:Integer) do return \
       identity(7) end"
    |> Prove.admit
  in
  ensure (matches (Ok "7") (interpreted integers)) "generic interpreter Integer";
  ensure
    (try
       ignore (Lower.lower integers ~entry:"main");
       false
     with Diagnostic.Error (_, message) ->
       String.starts_with ~prefix:"native Integer execution is unsupported" message)
    "generic instantiation bypassed native Integer restriction";
  let model =
    checked
      "fun choose[A](x:A,y:A,which:Bool) => (r:A) do return if which then x else y end end fun \
       copy[A,n:Nat](xs:Array[A,n]) => (r:Array[A,n]) do return reverse(xs) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x47464e; 2026; 12; 10 |] in
  for sample = 0 to 299 do
    let size = sample mod 11 in
    let scalar n =
      if sample mod 2 = 0 then Interpret.Bool (n mod 3 = 0)
      else Interpret.Num (Syntax.I64, Z.of_int n)
    in
    let xs = Array.init size (fun _ -> scalar (Random.State.int random 201 - 100))
    and ys = Array.init size (fun _ -> scalar (Random.State.int random 201 - 100)) in
    let which = sample mod 3 <> 0 in
    let verify entry arguments expected =
      let actual = Interpret.run model ~entry arguments in
      ensure
        (match actual with Ok value -> Interpret.equal value expected | Error _ -> false)
        ("independent generic value model: " ^ entry)
    in
    verify "choose"
      [ Interpret.Vector xs; Interpret.Vector ys; Interpret.Bool which ]
      (Interpret.Vector (if which then xs else ys));
    verify "copy" [ Interpret.Vector xs ]
      (Interpret.Vector (Array.init size (fun i -> xs.(size - 1 - i))))
  done;
  with_file ".l" (fun file ->
      write file
        "fun identity[A](x:A) => (r:A) do return x end fun main() => (r:()) do return () \
         end";
      let status, output, errors =
        execute "../bin/main.exe" [ "run"; file; "--entry"; "identity"; "--arg"; "[3,7]" ]
      in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "[3,7]" && errors = "")
        ("CLI generic function: " ^ errors));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "generic.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Generic signature fun identity[A](x:A) => (r:A) end signature fun \
             count[A,n:Nat](xs:Array[A,n]) => (r:Nat) requires n>0 ensures r==n end fun \
             identity[B](value:B) => (result:B) do return value end fun \
             count[B,m:Nat](values:Array[B,m]) => (result:Nat) do return size(values) end";
          write application
            "import \"generic.l\" as G fun main() => (r:Nat) ensures r==3 do let \
             f:fn(Bool)->Bool=G::identity let \
             xs:Array[Bool,3]=rank(G::identity,0)([true,false,true]) return \
             G::count([f(true),false,true]) end";
          let load () = L_language.Modules.load ~file:application |> Elaborate.check in
          let program = load () in
          let results = Prove.run program in
          ensure (Prove.success results)
            ("alpha-renamed generic module contracts: "
            ^ Yojson.Basic.to_string (Prove.json program results));
          let report = Prove.json program (Prove.run program) in
          ensure (Prove.replay program report) "generic module proof replay";
          let admitted = Prove.admit program in
          ensure (matches (Ok "3") (interpreted admitted)) "generic module interpreter";
          ensure (matches (Ok "3") (native admitted)) "generic module native";
          let status, output, errors =
            execute "../bin/main.exe"
              [ "run"; application; "--entry"; "G::identity"; "--arg"; "[3,7]" ]
          in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "[3,7]" && errors = "")
            ("generic module CLI adapter: " ^ errors);
          write library (read library ^ "\n// Changed generic source invalidates evidence.\n");
          ensure (not (Prove.replay (load ()) report)) "generic module stale report accepted";
          List.iter
            (fun source ->
              write library source;
              ensure
                (rejects (fun () -> load ()))
                "generic module mismatched signature accepted")
            [
              "module Generic signature fun identity[A](x:A) => (r:A) end fun identity(x:Nat) \
               => (r:Nat) do return x end";
              "module Generic signature fun identity[A,B](x:A,y:B) => (r:A) end fun \
               identity[X,Y](a:X,b:Y) => (r:Y) do return b end";
              "module Generic signature fun identity[A,A](x:A) => (r:A) end fun \
               identity[B](x:B) => (r:B) do return x end";
              "module Generic record Hidden do value:Nat end signature fun identity[A](x:Hidden) \
               => (r:A) end fun identity[A](x:Hidden) => (r:A) do return 7 end";
            ]));
  Printf.printf "%d generic function, inference, parametric checking, and native checks passed\n"
    !checks
