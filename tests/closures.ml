open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let cases =
  [
    ( "fn make[n:Nat](x:Nat[n]) returns (r:Nat[n] -> I64) do return fn(y:Nat[n])=>7 end fn \
       use(f:Bytes -> I64) returns (r:I64) do return f([3,7]) end fn main() returns (r:I64) do \
       return use(make([1,2])) end",
      Ok "7" );
    ( "fn make[n:Nat](x:Nat[n]) returns (r:Nat[n] -> I64) do return fn(y:Nat[n])=>7 end fn \
       use(f:Bytes -> I64) returns (r:I64) do return f([3,7]) end fn main() returns (r:I64) do \
       return use(make([1,2,3])) end",
      Error "ShapeMismatch" );
    ( "fn use(f:Bytes -> Nat) returns (r:Nat[0]) do let x:Nat[0,3]=reshape([0,3],[]) return \
       rank(f,1)(x) end fn main() returns (r:Nat[0]) do let f=fn(x:Nat[2])=>size(x) return use(f) \
       end",
      Ok "[]" );
    ( "fn main() returns (r:Nat) do let f=fn(n:Nat)=>iota(n) let unpack(k,values)=f(3) return k end",
      Ok "3" );
    ( "fn use(f:Nat -> Nat[2]) returns (r:Nat[2,2]) do return rank(f,0)([2,2]) end fn main() \
       returns (r:Nat[2,2]) do let f=fn(n:Nat)=>iota(n) return use(f) end",
      Ok "reshape([2,2],[0,1,0,1])" );
    ( "fn use(f:Nat -> Nat[2]) returns (r:Nat[2,2]) do return rank(f,0)([2,3]) end fn main() \
       returns (r:Nat[2,2]) do let f=fn(n:Nat)=>iota(n) return use(f) end",
      Error "ShapeMismatch" );
    ( "fn use(f:Bytes -> Nat) returns (r:Nat) do return f([3,7,11]) end fn main() returns (r:Nat) \
       do let f=fn(x:Nat[2])=>size(x) return use(f) end",
      Error "ShapeMismatch" );
    ( "fn make() returns (r:I64 -> Bytes) do return fn(x:I64)=>iota(1) end fn use(f:I64 -> Nat[2]) \
       returns (r:Nat) do return size(f(0)) end fn main() returns (r:Nat) do return use(make()) \
       end",
      Error "ShapeMismatch" );
    ( "fn main() returns (r:I64) do var a:I64[2]=[3,7] let captured=a let f=fn(i:Nat)=>captured[i] \
       borrow splitMut(a,1) as (left,right) do fill(left,99) end return f(0) end",
      Ok "3" );
    ( "fn make[n:Nat](x:I64[n]) returns (r:I64 -> Nat) do return fn(value:I64)=>n end fn main() \
       returns (r:Nat) do return make([3,7,11])(0) end",
      Ok "3" );
    ( "fn main() returns (r:I64) do var f:I64 -> I64=fn(x:I64)=>x var i:Nat=0 while i<8 do let \
       previous=f f:=fn(x:I64)=>previous(x)+1 i:=i+1 end return f(7) end",
      Ok "15" );
    ( "fn main() returns (r:I64) do let attempt:Result[(I64,I64 -> \
       I64),String]=Ok((3,fn(x:I64)=>x+7)) return match attempt with Ok(pair)=>pair.1(pair.0) \
       Err(reason)=>0 end end",
      Ok "10" );
    ("fn main() returns (r:Nat[3]) do let f=fn(n:Nat)=>iota(n) return f(3) end", Ok "[0,1,2]");
    ( "fn main() returns (r:Nat) do let make=fn(n:Nat)=>fn(x:I64[n])=>size(x) let f=make(2) return \
       f([3,7]) end",
      Ok "2" );
    ( "fn main() returns (r:Nat) do let make=fn(n:Nat)=>fn(x:I64[n])=>size(x) let f=make(2) return \
       f([3,7,11]) end",
      Error "ShapeMismatch" );
    ( "fn main() returns (r:I64[2]) do let make=fn(n:Nat)=>fn(x:I64[n])=>x let f=make(2) return \
       f([3,7]) end",
      Ok "[3,7]" );
    ("fn main() returns (r:I64) do let f=fn(x:I64)=>7-x return f(2) end", Ok "5");
    ( "fn make(x:I64) returns (r:I64 -> I64) do return fn(y:I64)=>x-y end fn main() returns \
       (r:I64) do return make(7)(2) end",
      Ok "5" );
    ( "fn make(x:I64) returns (r:I64 -> I64 -> I64) do return fn(y:I64)=>fn(z:I64)=>x-y*z end fn \
       main() returns (r:I64) do return make(20)(3)(4) end",
      Ok "8" );
    ( "fn make() returns (r:Nat -> I64) do region work do let x=[3,7,11] return fn(i:Nat)=>x[i] \
       end end fn main() returns (r:I64) do return make()(1) end",
      Ok "7" );
    ( "fn make[n:Nat](x:I64[n]) returns (r:Nat -> I64) do return fn(i:Nat)=>x[i] end fn main() \
       returns (r:I64) do return make([3,7,11])(2) end",
      Ok "11" );
    ( "fn make[n:Nat](x:I64[n]) returns (r:Nat -> I64[n]) do return fn(i:Nat)=>x end fn main() \
       returns (r:I64[3]) do return make([3,7,11])(0) end",
      Ok "[3,7,11]" );
    ( "fn make() returns (r:(Unit) -> String) do let text=\"L language\" return \
       fn(unit:Unit)=>text end fn main() returns (r:String) do return make()(()) end",
      Ok "\"L language\"" );
    ( "fn make() returns (r:Nat -> I64[2,2]) do let x=reshape([2,2],[3,7,11,13]) return \
       fn(i:Nat)=>x end fn main() returns (r:I64[2,2]) do return make()(0) end",
      Ok "reshape([2,2],[3,7,11,13])" );
    ( "fn main() returns (r:I64) do var f:I64 -> I64=fn(x:I64)=>x region work do let amount:I64=7 \
       f:=fn(x:I64)=>amount-x end return f(2) end",
      Ok "5" );
    ( "fn main() returns (r:I64) do var a:I64[2]=[3,7] let captured=a let f=fn(i:Nat)=>captured[i] \
       a:=[11,13] return f(1) end",
      Ok "7" );
    ( "fn main() returns (r:I64) do let f=if false then fn(x:I64)=>x+1 else fn(x:I64)=>x-2 end \
       return f(7) end",
      Ok "5" );
    ( "fn main() returns (r:I64) do let fs=(fn(x:I64)=>x+1,fn(x:I64)=>x-2) return fs.0(3)-fs.1(7) \
       end",
      Ok "-1" );
    ( "fn main() returns (r:I64) do let attempt:Result[I64 -> I64,String]=Ok(fn(x:I64)=>x+3) \
       return match attempt with Ok(f)=>f(7) Err(reason)=>0 end end",
      Ok "10" );
    ( "fn main() returns (r:I64) do let p=(fn(x:I64)=>fn(y:I64)=>x-y,7) let f=p.0(p.1) return f(2) \
       end",
      Ok "5" );
    ( "fn apply(f:I64 -> I64,x:I64) returns (r:I64) do return f(x) end fn main() returns (r:I64) \
       do let amount:I64=7 return apply(fn(x:I64)=>amount-x,2) end",
      Ok "5" );
    ( "fn make() returns (r:() -> I64) do return fn()=>7 end fn main() returns (r:I64) do return \
       make()() end",
      Ok "7" );
    ( "fn make() returns (r:I64 -> I64) do let x:I64=1/0 return fn(y:I64)=>x+y end fn main() \
       returns (r:I64) do return make()(9223372036854775807+1) end",
      Error "DivisionByZero" );
    ( "fn make() returns (r:Nat -> I64) do let x=[3,7] return fn(i:Nat)=>x[i] end fn main() \
       returns (r:I64) do return make()(2) end",
      Error "BoundsError" );
    ( "fn main() returns (r:Nat) do let f=fn(x:I64[2])=>size(x) let x=compress([true,false],[3,7]) \
       return f(x) end",
      Error "ShapeMismatch" );
    ( "fn main() returns (r:Nat) do let f=fn(x:Nat)=>x-1 return f(0) end",
      Error "DomainError: negative Nat" );
    ( "fn main() returns (r:I64 -> I64) do let amount:I64=7 return fn(x:I64)=>amount-x end",
      Ok "<function>" );
    ( "fn main() returns (r:I64[3]) do let amount:I64=7 let f=fn(x:I64)=>amount-x return \
       rank(f,0)([3,7,11]) end",
      Ok "[4,0,-4]" );
    ( "fn transform(f:I64[3] -> I64[3],x:I64[2,3]) returns (r:I64[2,3]) do return rank(f,1)(x) end \
       fn main() returns (r:I64[2,3]) do let offset:I64=1 return \
       transform(fn(row:I64[3])=>row+offset,reshape([2,3],[1,3,9,2,5,10])) end",
      Ok "reshape([2,3],[2,4,10,3,6,11])" );
    ( "fn main() returns (r:Nat[4]) do let offset:Nat=7 let f=fn(i:Nat)=>offset-i return \
       tabulate([4],f) end",
      Ok "[7,6,5,4]" );
    ( "fn main() returns (r:Nat[2,2]) do let f=fn(i:(Nat,Nat))=>i.0*10+i.1 return \
       tabulate([2,2],f) end",
      Ok "reshape([2,2],[0,1,10,11])" );
    ( "fn main() returns (r:I64) do let f=fn(acc:I64,x:I64)=>acc-x return foldl(f,0,[1,2,3]) end",
      Ok "-6" );
    ( "fn main() returns (r:I64) do let f=fn(x:I64,acc:I64)=>x-acc return foldr(f,0,[1,2,3]) end",
      Ok "2" );
    ( "fn main() returns (r:I64[4]) do let f=fn(acc:I64,x:I64)=>acc-x return scanl(f,0,[1,2,3]) end",
      Ok "[0,-1,-3,-6]" );
    ( "fn main() returns (r:I64) do let f=fn(acc:I64,x:I64)=>acc/x return foldl(f,12,[2,0]) end",
      Error "DivisionByZero" );
    ( "fn main() returns (r:I64[3]) do let f=fn(i:Nat)=>10/0 return tabulate([3],f) end",
      Error "DivisionByZero" );
    ( "fn main() returns (r:Nat) do let f=fn(acc:I64[2],x:I64)=>compress([true,false],acc) return \
       size(foldl(f,[3,7],[1])) end",
      Error "ShapeMismatch" );
    ( "fn descend(x:Nat) returns (r:Nat) do if x==0 then return x else return descend(x-1) end end \
       fn main() returns (r:Nat) do return descend(126) end",
      Ok "0" );
    ( "fn even(x:Nat) returns (r:Bool) do if x==0 then return true else return odd(x-1) end end fn \
       odd(x:Nat) returns (r:Bool) do if x==0 then return false else return even(x-1) end end fn \
       main() returns (r:Bool) do return even(31) end",
      Ok "false" );
    ( "fn descend(x:Nat) returns (r:Nat) do let again=fn(n:Nat)=>descend(n) if x==0 then return 7 \
       else return again(x-1) end end fn main() returns (r:Nat) do return descend(20) end",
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
      "fn descend(x:Nat) returns (r:Nat) do if x==0 then return x else return descend(x-1) end end \
       fn main() returns (r:Nat) do return descend(127) end"
  in
  ensure
    (matches (Error "ResourceExhausted: native call depth") (native deep))
    "native recursion crossed its stack budget";
  let indirect =
    checked
      "fn descend(x:Nat) returns (r:Nat) do let again=fn(n:Nat)=>descend(n) if x==0 then return 7 \
       else return again(x-1) end end fn main() returns (r:Nat) do return descend(200) end"
  in
  ensure
    (matches (Error "ResourceExhausted: native call depth") (native indirect))
    "indirect recursion crossed its stack budget";
  let nested =
    checked
      "fn main() returns (r:I64) do var f:I64 -> I64=fn(x:I64)=>x var i:Nat=0 while i<40 do let \
       previous=f f:=fn(x:I64)=>previous(x) i:=i+1 end return f(7) end"
  in
  (match Interpret.run nested ~entry:"main" [] with
  | Ok v -> ensure (Interpret.display v = "7") "reference closure chain"
  | Error f -> failwith f.message);
  ensure
    (matches (Error "ResourceExhausted: value nesting") (native nested))
    "dynamic capture depth exceeded the native copy bound";
  let simple = checked "fn main() returns (r:I64) do let f=fn(x:I64)=>x+1 return f(2) end" in
  ensure
    (matches (Error "ResourceExhausted: native stack budget") (native ~stack:1_048_576 simple))
    "native startup accepted an insufficient stack";
  let temporary =
    checked "fn main() returns (r:Nat) do let x=iota(20) let f=fn(i:Nat)=>x[i] return f(0) end"
  in
  ensure
    (matches (Error "ResourceExhausted")
       (native ~limits:{ Interpret.steps = 10000; elements = 19 } temporary))
    "closure setup bypassed input allocation limits";
  let repeated =
    checked
      "fn make(a:I64,b:I64) returns (r:I64 -> I64) do return fn(x:I64)=>a*x+b end fn main() \
       returns (r:I64) do var i:I64=0 var result:I64=0 while i<32 do let left=make(i,i-2) let \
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
      "total fn invoke(f:I64 -> I64,x:I64) returns (r:I64) do return f(x) end";
      "total fn lifted(f:I64 -> I64,x:I64[3]) returns (r:I64[3]) do return rank(f,0)(x) end";
      "fn loop(x:I64) returns (r:I64) do return loop(x) end total fn invoke() returns (r:I64) do \
       return (fn(x:I64)=>loop(x))(1) end";
    ];
  List.iter
    (fun text ->
      let program = Elaborate.parse_and_check ~file:"finite-closure-total.l" text in
      ensure
        (Prove.success (Prove.run program))
        "finite literal application or closure creation lost termination")
    [
      "total fn invoke() returns (r:I64) do return (fn(x:I64)=>x+1)(2) end";
      "fn loop(x:I64) returns (r:I64) do return loop(x) end total fn make() returns (r:I64 -> I64) \
       do return fn(x:I64)=>loop(x) end";
    ];
  Printf.printf
    "%d native-closure, captured-lifetime, higher-order, and bounded-recursion checks passed\n"
    !checks
