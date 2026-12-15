open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ( "fun make[n:Nat](x:Array[Nat,n]) => (r:fn(Array[Nat,n]) -> I64) do return fun(y:Array[Nat,n])=>7 end fun \
       use(f:fn(Bytes) -> I64) => (r:I64) do return f([3,7]) end fun main() => (r:I64) do \
       return use(make([1,2])) end",
      Ok "7" );
    ( "fun make[n:Nat](x:Array[Nat,n]) => (r:fn(Array[Nat,n]) -> I64) do return fun(y:Array[Nat,n])=>7 end fun \
       use(f:fn(Bytes) -> I64) => (r:I64) do return f([3,7]) end fun main() => (r:I64) do \
       return use(make([1,2,3])) end",
      Error "ShapeMismatch" );
    ( "fun use(f:fn(Bytes) -> Nat) => (r:Array[Nat,0]) do let x:Array[Nat,0,3]=reshape([0,3],[]) return \
       rank(f,1)(x) end fun main() => (r:Array[Nat,0]) do let f=fun(x:Array[Nat,2])=>size(x) return use(f) \
       end",
      Ok "[]" );
    ( "fun main() => (r:Nat) do let f=fun(n:Nat)=>iota(n) let unpack(k,values)=f(3) return k end",
      Ok "3" );
    ( "fun use(f:fn(Nat) -> Array[Nat,2]) => (r:Array[Nat,2,2]) do return rank(f,0)([2,2]) end fun main() \
       => (r:Array[Nat,2,2]) do let f=fun(n:Nat)=>iota(n) return use(f) end",
      Ok "reshape([2,2],[0,1,0,1])" );
    ( "fun use(f:fn(Nat) -> Array[Nat,2]) => (r:Array[Nat,2,2]) do return rank(f,0)([2,3]) end fun main() \
       => (r:Array[Nat,2,2]) do let f=fun(n:Nat)=>iota(n) return use(f) end",
      Error "ShapeMismatch" );
    ( "fun use(f:fn(Bytes) -> Nat) => (r:Nat) do return f([3,7,11]) end fun main() => (r:Nat) \
       do let f=fun(x:Array[Nat,2])=>size(x) return use(f) end",
      Error "ShapeMismatch" );
    ( "fun make() => (r:fn(I64) -> Bytes) do return fun(x:I64)=>iota(1) end fun use(f:fn(I64) -> Array[Nat,2]) \
       => (r:Nat) do return size(f(0)) end fun main() => (r:Nat) do return use(make()) \
       end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:I64) do var a:Array[I64,2]=[3,7] let captured=a let f=fun(i:Nat)=>captured[i] \
       borrow splitMut(a,1) as (left,right) do fill(left,99) end return f(0) end",
      Ok "3" );
    ( "fun make[n:Nat](x:Array[I64,n]) => (r:fn(I64) -> Nat) do return fun(value:I64)=>n end fun main() \
       => (r:Nat) do return make([3,7,11])(0) end",
      Ok "3" );
    ( "fun main() => (r:I64) do var f:fn(I64) -> I64=fun(x:I64)=>x var i:Nat=0 while i<8 do let \
       previous=f f:=fun(x:I64)=>previous(x)+1 i:=i+1 end return f(7) end",
      Ok "15" );
    ( "fun main() => (r:I64) do let attempt:Result[(I64,fn(I64) -> \
       I64),String]=Ok((3,fun(x:I64)=>x+7)) return match attempt with Ok(pair)=>pair.1(pair.0) \
       Err(reason)=>0 end end",
      Ok "10" );
    ("fun main() => (r:Array[Nat,3]) do let f=fun(n:Nat)=>iota(n) return f(3) end", Ok "[0,1,2]");
    ( "fun main() => (r:Nat) do let make=fun(n:Nat)=>fun(x:Array[I64,n])=>size(x) let f=make(2) return \
       f([3,7]) end",
      Ok "2" );
    ( "fun main() => (r:Nat) do let make=fun(n:Nat)=>fun(x:Array[I64,n])=>size(x) let f=make(2) return \
       f([3,7,11]) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Array[I64,2]) do let make=fun(n:Nat)=>fun(x:Array[I64,n])=>x let f=make(2) return \
       f([3,7]) end",
      Ok "[3,7]" );
    ("fun main() => (r:I64) do let f=fun(x:I64)=>7-x return f(2) end", Ok "5");
    ( "fun make(x:I64) => (r:fn(I64) -> I64) do return fun(y:I64)=>x-y end fun main() => \
       (r:I64) do return make(7)(2) end",
      Ok "5" );
    ( "fun make(x:I64) => (r:fn(I64) -> fn(I64) -> I64) do return fun(y:I64)=>fun(z:I64)=>x-y*z end fun \
       main() => (r:I64) do return make(20)(3)(4) end",
      Ok "8" );
    ( "fun make() => (r:fn(Nat) -> I64) do region work do let x=[3,7,11] return fun(i:Nat)=>x[i] \
       end end fun main() => (r:I64) do return make()(1) end",
      Ok "7" );
    ( "fun make[n:Nat](x:Array[I64,n]) => (r:fn(Nat) -> I64) do return fun(i:Nat)=>x[i] end fun main() \
       => (r:I64) do return make([3,7,11])(2) end",
      Ok "11" );
    ( "fun make[n:Nat](x:Array[I64,n]) => (r:fn(Nat) -> Array[I64,n]) do return fun(i:Nat)=>x end fun main() \
       => (r:Array[I64,3]) do return make([3,7,11])(0) end",
      Ok "[3,7,11]" );
    ( "fun make() => (r:fn(()) -> String) do let text=\"L language\" return \
       fun(unit:())=>text end fun main() => (r:String) do return make()(()) end",
      Ok "\"L language\"" );
    ( "fun make() => (r:fn(Nat) -> Array[I64,2,2]) do let x=reshape([2,2],[3,7,11,13]) return \
       fun(i:Nat)=>x end fun main() => (r:Array[I64,2,2]) do return make()(0) end",
      Ok "reshape([2,2],[3,7,11,13])" );
    ( "fun main() => (r:I64) do var f:fn(I64) -> I64=fun(x:I64)=>x region work do let amount:I64=7 \
       f:=fun(x:I64)=>amount-x end return f(2) end",
      Ok "5" );
    ( "fun main() => (r:I64) do var a:Array[I64,2]=[3,7] let captured=a let f=fun(i:Nat)=>captured[i] \
       a:=[11,13] return f(1) end",
      Ok "7" );
    ( "fun main() => (r:I64) do let f=if false then fun(x:I64)=>x+1 else fun(x:I64)=>x-2 end \
       return f(7) end",
      Ok "5" );
    ( "fun main() => (r:I64) do let fs=(fun(x:I64)=>x+1,fun(x:I64)=>x-2) return fs.0(3)-fs.1(7) \
       end",
      Ok "-1" );
    ( "fun main() => (r:I64) do let attempt:Result[fn(I64) -> I64,String]=Ok(fun(x:I64)=>x+3) \
       return match attempt with Ok(f)=>f(7) Err(reason)=>0 end end",
      Ok "10" );
    ( "fun main() => (r:I64) do let p=(fun(x:I64)=>fun(y:I64)=>x-y,7) let f=p.0(p.1) return f(2) \
       end",
      Ok "5" );
    ( "fun apply(f:fn(I64) -> I64,x:I64) => (r:I64) do return f(x) end fun main() => (r:I64) \
       do let amount:I64=7 return apply(fun(x:I64)=>amount-x,2) end",
      Ok "5" );
    ( "fun make() => (r:fn() -> I64) do return fun()=>7 end fun main() => (r:I64) do return \
       make()() end",
      Ok "7" );
    ( "fun make() => (r:fn(I64) -> I64) do let x:I64=1/0 return fun(y:I64)=>x+y end fun main() \
       => (r:I64) do return make()(9223372036854775807+1) end",
      Error "DivisionByZero" );
    ( "fun make() => (r:fn(Nat) -> I64) do let x=[3,7] return fun(i:Nat)=>x[i] end fun main() \
       => (r:I64) do return make()(2) end",
      Error "BoundsError" );
    ( "fun main() => (r:Nat) do let f=fun(x:Array[I64,2])=>size(x) let x=compress([true,false],[3,7]) \
       return f(x) end",
      Error "ShapeMismatch" );
    ( "fun main() => (r:Nat) do let f=fun(x:Nat)=>x-1 return f(0) end",
      Error "DomainError: negative Nat" );
    ( "fun main() => (r:fn(I64) -> I64) do let amount:I64=7 return fun(x:I64)=>amount-x end",
      Ok "<function>" );
    ( "fun main() => (r:Array[I64,3]) do let amount:I64=7 let f=fun(x:I64)=>amount-x return \
       rank(f,0)([3,7,11]) end",
      Ok "[4,0,-4]" );
    ( "fun transform(f:fn(Array[I64,3]) -> Array[I64,3],x:Array[I64,2,3]) => (r:Array[I64,2,3]) do return rank(f,1)(x) end \
       fun main() => (r:Array[I64,2,3]) do let offset:I64=1 return \
       transform(fun(row:Array[I64,3])=>row+offset,reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[2,4,10,3,6,11])" );
    ( "fun main() => (r:Array[Nat,4]) do let offset:Nat=7 let f=fun(i:Nat)=>offset-i return \
       tabulate([4],f) end",
      Ok "[7,6,5,4]" );
    ( "fun main() => (r:Array[Nat,2,2]) do let f=fun(i:(Nat,Nat))=>i.0*10+i.1 return \
       tabulate([2,2],f) end",
      Ok "reshape([2,2],[0,1,10,11])" );
    ( "fun main() => (r:I64) do let f=fun(acc:I64,x:I64)=>acc-x return foldl(f,0,[1,2,3]) end",
      Ok "-6" );
    ( "fun main() => (r:I64) do let f=fun(x:I64,acc:I64)=>x-acc return foldr(f,0,[1,2,3]) end",
      Ok "2" );
    ( "fun main() => (r:Array[I64,4]) do let f=fun(acc:I64,x:I64)=>acc-x return scanl(f,0,[1,2,3]) end",
      Ok "[0,-1,-3,-6]" );
    ( "fun main() => (r:I64) do let f=fun(acc:I64,x:I64)=>acc/x return foldl(f,12,[2,0]) end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Array[I64,3]) do let f=fun(i:Nat)=>10/0 return tabulate([3],f) end",
      Error "DivisionByZero" );
    ( "fun main() => (r:Nat) do let f=fun(acc:Array[I64,2],x:I64)=>compress([true,false],acc) return \
       size(foldl(f,[3,7],[1])) end",
      Error "ShapeMismatch" );
    ( "fun descend(x:Nat) => (r:Nat) do if x==0 then return x else return descend(x-1) end end \
       fun main() => (r:Nat) do return descend(126) end",
      Ok "0" );
    ( "fun even(x:Nat) => (r:Bool) do if x==0 then return true else return odd(x-1) end end fun \
       odd(x:Nat) => (r:Bool) do if x==0 then return false else return even(x-1) end end fun \
       main() => (r:Bool) do return even(31) end",
      Ok "false" );
    ( "fun descend(x:Nat) => (r:Nat) do let again=fun(n:Nat)=>descend(n) if x==0 then return 7 \
       else return again(x-1) end end fun main() => (r:Nat) do return descend(20) end",
      Ok "7" );
  ]

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let with_file suffix action =
  let path = Temp.file "l-closure-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let native ?(limits = Interpret.default_limits) ?stack admitted =
  with_file "" (fun executable ->
      with_file ".stdout" (fun output ->
          with_file ".stderr" (fun errors ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
                ~limits admitted ~entry:"main";
              let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
              let status =
                Fun.protect
                  ~finally:(fun () ->
                    Unix.close stdout;
                    Unix.close stderr)
                  (fun () ->
                    let command, args =
                      match stack with
                      | None -> (executable, [| executable |])
                      | Some bytes ->
                          ( "prlimit",
                            [|
                              "prlimit";
                              Printf.sprintf "--stack=%d:%d" bytes bytes;
                              "--";
                              executable;
                            |] )
                    in
                    let pid = Unix.create_process command args Unix.stdin stdout stderr in
                    snd (Unix.waitpid [] pid))
              in
              match status with
              | Unix.WEXITED 0 when read errors = "" -> Ok (String.trim (read output))
              | Unix.WEXITED 2 when read output = "" -> Error (String.trim (read errors))
              | _ -> failwith ("native closure failure: " ^ read errors))))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let checked text = Elaborate.parse_and_check ~file:"closures.l" text |> Prove.admit

let () =
  List.iteri
    (fun index (text, expected) ->
      let admitted =
        try checked text
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "closure case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual =
        match Interpret.run admitted ~entry:"main" [] with
        | Ok v -> Ok (Interpret.display v)
        | Error f -> Error f.message
      in
      let describe = function Ok v -> v | Error e -> e in
      ensure (matches expected actual)
        (Printf.sprintf "closure interpreter case %d: %s" index (describe actual));
      let actual = native admitted in
      ensure (matches expected actual)
        (Printf.sprintf "closure native case %d: %s" index (describe actual)))
    cases;
  let deep =
    checked
      "fun descend(x:Nat) => (r:Nat) do if x==0 then return x else return descend(x-1) end end \
       fun main() => (r:Nat) do return descend(127) end"
  in
  ensure
    (matches (Error "ResourceExhausted: native call depth") (native deep))
    "native recursion crossed its stack budget";
  let indirect =
    checked
      "fun descend(x:Nat) => (r:Nat) do let again=fun(n:Nat)=>descend(n) if x==0 then return 7 \
       else return again(x-1) end end fun main() => (r:Nat) do return descend(200) end"
  in
  ensure
    (matches (Error "ResourceExhausted: native call depth") (native indirect))
    "indirect recursion crossed its stack budget";
  let nested =
    checked
      "fun main() => (r:I64) do var f:fn(I64) -> I64=fun(x:I64)=>x var i:Nat=0 while i<40 do let \
       previous=f f:=fun(x:I64)=>previous(x) i:=i+1 end return f(7) end"
  in
  (match Interpret.run nested ~entry:"main" [] with
  | Ok v -> ensure (Interpret.display v = "7") "reference closure chain"
  | Error f -> failwith f.message);
  ensure
    (matches (Error "ResourceExhausted: value nesting") (native nested))
    "dynamic capture depth exceeded the native copy bound";
  let simple = checked "fun main() => (r:I64) do let f=fun(x:I64)=>x+1 return f(2) end" in
  ensure
    (matches (Error "ResourceExhausted: native stack budget") (native ~stack:1_048_576 simple))
    "native startup accepted an insufficient stack";
  let temporary =
    checked "fun main() => (r:Nat) do let x=iota(20) let f=fun(i:Nat)=>x[i] return f(0) end"
  in
  ensure
    (matches (Error "ResourceExhausted")
       (native ~limits:{ Interpret.steps = 10000; elements = 19 } temporary))
    "closure setup bypassed input allocation limits";
  let repeated =
    checked
      "fun make(a:I64,b:I64) => (r:fn(I64) -> I64) do return fun(x:I64)=>a*x+b end fun main() \
       => (r:I64) do var i:I64=0 var result:I64=0 while i<32 do let left=make(i,i-2) let \
       right=make(i+1,3) result:=result+left(i+7)-right(i-4) i:=i+1 end return result end"
  in
  let expected =
    List.init 32 Fun.id
    |> List.fold_left (fun sum i -> sum + ((i * (i + 7)) + (i - 2)) - (((i + 1) * (i - 4)) + 3)) 0
    |> string_of_int
  in
  ensure (native repeated = Ok expected) "repeated code identity lost distinct capture environments";
  (match Interpret.run repeated ~entry:"main" [] with
  | Ok value ->
      ensure (Interpret.display value = expected) "closure model disagrees with exact host formula"
  | Error failure -> failwith failure.message);
  List.iter
    (fun text ->
      let program = Elaborate.parse_and_check ~file:"higher-order-total.l" text in
      ensure
        (not (Prove.success (Prove.run program)))
        "unknown or recursive callback received a termination proof")
    [
      "total fun invoke(f:fn(I64) -> I64,x:I64) => (r:I64) do return f(x) end";
      "total fun lifted(f:fn(I64) -> I64,x:Array[I64,3]) => (r:Array[I64,3]) do return rank(f,0)(x) end";
      "fun loop(x:I64) => (r:I64) do return loop(x) end total fun invoke() => (r:I64) do \
       return (fun(x:I64)=>loop(x))(1) end";
    ];
  List.iter
    (fun text ->
      let program = Elaborate.parse_and_check ~file:"finite-closure-total.l" text in
      ensure
        (Prove.success (Prove.run program))
        "finite literal application or closure creation lost termination")
    [
      "total fun invoke() => (r:I64) do return (fun(x:I64)=>x+1)(2) end";
      "fun loop(x:I64) => (r:I64) do return loop(x) end total fun make() => (r:fn(I64) -> I64) \
       do return fun(x:I64)=>loop(x) end";
    ];
  Printf.printf
    "%d native-closure, captured-lifetime, higher-order, and bounded-recursion checks passed\n"
    !checks
