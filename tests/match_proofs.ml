open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"match-proofs.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-match-proofs-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close stdout;
                Unix.close stderr)
              (fun () ->
                let pid =
                  Unix.create_process executable
                    (Array.of_list (executable :: arguments))
                    Unix.stdin stdout stderr
                in
                snd (Unix.waitpid [] pid))
          in
          (status, String.trim (read output), String.trim (read errors))))

let native program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true program
        ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, out, "" -> Ok out
      | Unix.WEXITED 2, "", err -> Error err
      | _, out, err -> failwith ("native match proof: " ^ out ^ err))

let interpreted program =
  match Interpret.run program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error error -> Error error.message

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let good =
  [
    "fn loop() returns (r:Nat) ensures r==3 do buffer b:Nat capacity 3 do var i:Nat=0 while i<3 \
     invariant i<=3 invariant bufferCapacity(b)==3 invariant bufferLength(b)==i do let \
     input:Result[Nat,Nat]=Ok(i) assert match input with Ok(n)=>tryAppend(b,[n]) Err(n)=>false end \
     i:=i+1 end return bufferLength(b) end end";
    "type Option[A]=None | Some(A) theorem nonnegative(x:Option[Nat]):match x with None=>true \
     Some(n)=>n>=0 end proof show match x with Some(value)=>value>=0 None=>true end by arithmetic \
     end fn use(x:Option[Nat]) returns (r:Nat) do have match x with Some(value)=>value>=0 \
     None=>true end by nonnegative(x) have match x with Some(value)=>value>=0 None=>true end by \
     nonnegative return 0 end";
    "fn positive(n:Nat) returns (r:Nat) requires n>0 do return n end fn main() returns (r:Nat) do \
     let x:Result[Nat,Nat]=Ok(7) return match x with Ok(n)=>n Err(n)=>positive(0) end end";
    "type Either[A,B]=Left(A) | Right(B) fn identity[A,B](x:Either[A,B]) returns (r:Either[A,B]) \
     do return match x with Right(v)=>Right(v) Left(v)=>Left(v) end end";
    "type Input=Good(Nat) | Bad(String) fn observe(x:Input) returns (r:Nat) requires match x with \
     Good(n)=>n>0 Bad(message)=>true end ensures r>0 do return match x with Good(n)=>n \
     Bad(message)=>3 end end";
    "theorem resultCases(x:Result[I64,String]):(match x with Ok(n)=>n Err(s)=>7 end)==(match x \
     with Err(other)=>7 Ok(value)=>value end) proof show (match x with Err(other)=>7 \
     Ok(value)=>value end)==(match x with Ok(n)=>n Err(s)=>7 end) by reflexivity end";
    "type Kind=Zero | Row(Nat[2]) theorem shape(x:Kind):(match x with Zero=>true Row(xs)=>xs[0]>=0 \
     end) proof show (match x with Zero=>true Row(data)=>data[0]>=0 end) by arithmetic end";
    "type Kind=Zero | Row(Nat[2]) fn quantifier(xs:Array[Kind,2]) returns (r:Nat) ensures forall i \
     in iota(2). match xs[i] with Row(row)=>row[1]>=0 Zero=>true end do return 0 end";
    "fn constant(x:Result[Nat,Nat]) returns (r:Nat) ensures (match x with Err(v)=>0 Ok(v)=>0 \
     end)==0 do return 0 end";
    "type Option[A]=None | Some(A) fn value(x:Option[Nat]) returns (r:Nat) ensures r==(match x \
     with None=>7 Some(value)=>value end) do return match x with Some(value)=>value None=>7 end \
     end";
    "fn value(x:Result[Nat,String]) returns (r:Nat) ensures r==(match x with Ok(value)=>value \
     Err(reason)=>7 end) do return match x with Err(reason)=>7 Ok(value)=>value end end";
    "type Option[A]=None | Some(A) fn keep(x:Option[Nat]) returns (r:Option[Nat]) ensures r==x do \
     return match x with Some(value)=>Some(value) None=>None end end";
    "fn keep(x:Result[Nat,String]) returns (r:Result[Nat,String]) ensures r==x do return match x \
     with Ok(value)=>Ok(value) Err(reason)=>Err(reason) end end";
    "type Option[A]=None | Some(A) theorem cases(x:Option[I64]): (match x with None=>7 \
     Some(value)=>value end)==(match x with Some(n)=>n None=>7 end) proof show (match x with \
     Some(other)=>other None=>7 end)==(match x with None=>7 Some(v)=>v end) by reflexivity end";
    "fn index(x:Result[Nat[2],String]) returns (r:Nat) ensures r==(match x with \
     Ok(values)=>values[1] Err(reason)=>9 end) do return match x with Err(reason)=>9 \
     Ok(values)=>values[1] end end";
    "type Option[A]=None | Some(A) fn shape[n:Nat](shapeSource:Nat[n],x:Option[Nat[n]]) returns \
     (r:Nat) ensures r==(match x with None=>0 Some(row)=>n end) do return match x with \
     Some(values)=>size(values) None=>0 end end";
    "type Option[A]=None | Some(A) fn oldValue(x:Option[Nat]) returns (r:Nat) ensures r==(match \
     old(x) with None=>11 Some(value)=>value end) do return match x with None=>11 \
     Some(value)=>value end end";
    "type Option[A]=None | Some(A) fn nested(x:Option[Result[Nat,String]]) returns (r:Nat) ensures \
     r==(match x with None=>19 Some(result)=>match result with Ok(n)=>n Err(reason)=>7 end end) do \
     return match x with Some(result)=>match result with Err(message)=>7 Ok(value)=>value end \
     None=>19 end end";
    "fn positive(n:Nat) returns (r:Nat) requires n>0 ensures r==n do return n end type Input=Zero \
     | Value(Nat) fn choose(x:Input) returns (r:Nat) requires match x with Zero=>true \
     Value(n)=>n>0 end ensures r==(match x with Zero=>0 Value(n)=>n end) do return match x with \
     Value(n)=>positive(n) Zero=>0 end end";
    "type Request=Keep | Put(Nat) fn update(b:borrow Buffer[Nat],request:Request) returns (r:Bool) \
     requires bufferLength(b)<bufferCapacity(b) ensures match request with Keep=>not r and \
     bufferValues(b)==old(bufferValues(b)) Put(value)=>r and \
     bufferValues(b)==concat(old(bufferValues(b)),[value]) end do return match request with \
     Put(n)=>tryAppend(b,[n]) Keep=>false end end";
    "fn write(view:borrow MutSlice[Nat],i:Nat,n:Nat) requires i<viewLength(view) ensures \
     values(view)==update(old(values(view)),i,n) do viewWrite(view,i,n) end type Request=Keep | \
     Put(Nat) fn use(view:borrow MutSlice[Nat],request:Request) requires viewLength(view)>0 \
     ensures match request with Keep=>values(view)==old(values(view)) \
     Put(n)=>values(view)==update(old(values(view)),0,n) end do match request with Keep=>() \
     Put(n)=>write(view,0,n) end end";
    "type Request=Good(Nat) | Bad(Nat) fn fail[e:Fail[Nat]](request:Request) returns (r:Nat) \
     effects {e} ensures match request with Good(n)=>r==n Bad(n)=>false end fails error:Nat \
     ensures match request with Bad(n)=>error==n Good(n)=>false end do return match request with \
     Good(n)=>n Bad(n)=>perform e.fail(n) end end";
    "type Option[A]=None | Some(A) fn theoremUse(x:Option[Nat]) returns (r:Nat) ensures r==0 do \
     have (match x with Some(n)=>n None=>0 end)==(match x with None=>0 Some(value)=>value end) by \
     reflexivity return 0 end";
    "fn first(x:Result[Nat[0],Nat]) returns (r:Nat) ensures r==(match x with Ok(row)=>0 Err(n)=>n \
     end) do return match x with Ok(row)=>0 Err(n)=>n end end";
  ]

let bad =
  [
    "type Input=First(Nat) | Second(Nat) theorem bad(x:Input):(match x with First(n)=>n \
     Second(n)=>n+1 end)==(match x with First(m)=>m+1 Second(m)=>m end) proof show (match x with \
     Second(a)=>a First(a)=>a+1 end)==(match x with First(b)=>b Second(b)=>b+1 end) by reflexivity \
     end";
    "type Option[A]=None | Some(A) fn wrong(x:Option[Nat]) returns (r:Nat) ensures r==7 do return \
     match x with None=>7 Some(value)=>value end end";
    "fn wrong(x:Result[Nat,String]) returns (r:Nat) ensures r==7 do return match x with \
     Err(reason)=>7 Ok(value)=>value end end";
    "type Option[A]=None | Some(A) theorem wrong(x:Option[I64]): (match x with None=>7 Some(n)=>n \
     end)==7 proof show (match x with None=>7 Some(n)=>n end)==7 by reflexivity end";
    "type Choice=Left(Nat) | Right(Nat) fn wrong(x:Choice) returns (r:Choice) ensures r==x do \
     return match x with Left(n)=>Right(n) Right(n)=>Left(n) end end";
    "fn wrong(x:Result[Nat,String]) returns (r:Result[Nat,String]) ensures r==x do return match x \
     with Ok(n)=>Ok(n+1) Err(message)=>Err(message) end end";
    "fn domain(x:Result[Nat[0],String]) returns (r:Nat) ensures (match x with \
     Ok(values)=>values[0] Err(message)=>0 end)==0 do return 0 end";
    "type Option[A]=None | Some(A) fn domain(x:Option[Bytes]) returns (r:Nat) ensures (match x \
     with Some(row)=>row[0]-row[0] None=>0 end)==0 do return 0 end";
    "fn payload(x:Result[Nat,Nat]) returns (r:Nat) ensures (match x with Ok(value)=>1/0 \
     Err(value)=>0 end)==0 do return 0 end";
    "fn stale(b:borrow Buffer[Nat],x:Result[Nat,Nat]) ensures \
     bufferValues(b)==old(bufferValues(b)) do match x with Ok(n)=>tryAppend(b,[n]) Err(n)=>false \
     end end";
    "type Request=Keep | Put(Nat) fn stale(b:borrow Buffer[Nat],request:Request) ensures \
     bufferValues(b)==old(bufferValues(b)) do match request with Keep=>false \
     Put(n)=>tryAppend(b,[n]) end end";
    "type Request=Good(Nat) | Bad(Nat) fn fail[e:Fail[Nat]](request:Request) returns (r:Nat) \
     effects {e} fails error:Nat ensures false do return match request with Good(n)=>n \
     Bad(n)=>perform e.fail(n) end end";
  ]

let unsafe =
  [
    "fn positive(n:Nat) returns (r:Nat) requires n>0 do return n end fn use(x:Result[Nat,Nat]) \
     returns (r:Nat) requires match x with Ok(n)=>n>0 Err(n)=>true end do return match x with \
     Ok(n)=>positive(n) Err(n)=>positive(n) end end";
    "fn positive(n:Nat) returns (r:Nat) requires n>0 do return n end type Input=Zero | Value(Nat) \
     fn choose(x:Input) returns (r:Nat) do return match x with Value(n)=>positive(n) Zero=>0 end \
     end";
    "fn put(view:borrow MutSlice[Nat],i:Nat,n:Nat) requires i<viewLength(view) do \
     viewWrite(view,i,n) end fn use(view:borrow MutSlice[Nat],x:Result[Nat,Nat]) do match x with \
     Ok(n)=>put(view,0,n) Err(n)=>() end end";
    "type Choice=A | B fn main(x:Choice) do have (match x with A=>true B=>false end) by \
     reflexivity end";
  ]

let executions =
  [
    ( "fn main() returns (r:Nat) ensures r==7 do let x:Result[Nat,String]=Ok(7) return match x \
       with Err(reason)=>1/0 Ok(value)=>value end end",
      Ok "7" );
    ( "type Option[A]=None | Some(A) fn main() returns (r:Nat) ensures r==7 do let \
       x:Option[Nat]=None return match x with Some(n)=>1/0 None=>7 end end",
      Ok "7" );
    ( "type Input=Missing | Value(Nat) fn main() returns (r:Nat) ensures r==9 do return handle \
       errors:Fail[Nat] in match Value(7) with Missing=>1 Value(n)=>perform errors.fail(n+2) end \
       with return value=>0 fail(error)=>error end end",
      Ok "9" );
    ( "fn main() returns (r:Nat) do let x:Result[Nat,Nat]=Ok(3/0) return match x with Ok(n)=>7 \
       Err(n)=>7 end end",
      Error "DivisionByZero" );
    ( "fn abort[e:Fail[Nat]]() returns (r:Result[Nat,Nat]) effects {e} ensures false fails \
       error:Nat ensures error==7 do return perform e.fail(7) end fn main() returns (r:Nat) \
       ensures r==7 do return handle errors:Fail[Nat] in match abort[errors]() with Ok(n)=>1/0 \
       Err(n)=>1/0 end with return value=>0 fail(error)=>error end end",
      Ok "7" );
    ( "fn make(n:Nat) returns (r:Result[Nat[2],Nat]) do region scratch do return Ok([n,3]) end end \
       fn main() returns (r:Nat) do region caller do return match make(17) with \
       Ok(row)=>row[0]-row[1] Err(n)=>n end end end",
      Ok "14" );
    ( "type Request=Keep | Put(Nat) fn main() returns (r:Bytes) ensures r==[3,7] do buffer b:Nat \
       capacity 2 do let a:Request=Put(3) let c:Result[Nat,Nat]=Ok(7) assert match a with \
       Keep=>false Put(n)=>tryAppend(b,[n]) end assert match c with Err(n)=>false \
       Ok(n)=>tryAppend(b,[n]) end return bufferValues(b) end end",
      Ok "[3,7]" );
    ( "fn main() returns (r:Nat) ensures r==3 do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[1,2,3]) return handle config:Reader[Result[Nat,String]] in match perform \
       config.get() with Ok(n)=>n Err(reason)=>0 end with return value=>value get() resume \
       k=>resume k(Ok(bufferLength(b))) end end end",
      Ok "3" );
  ]

let () =
  List.iteri
    (fun index source ->
      let program =
        try checked source
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "match positive source %d: %s" index (Diagnostic.render (at, message)))
      in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "match proof positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report)));
      ignore (Prove.admit program))
    good;
  List.iteri
    (fun index source ->
      let program =
        try checked source
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "match negative source %d: %s" index (Diagnostic.render (at, message)))
      in
      ensure
        (not (Prove.success (Prove.run program)))
        (Printf.sprintf "proved invalid match %d" index))
    bad;
  List.iteri
    (fun index source ->
      try
        ignore (checked source |> Prove.admit);
        failwith (Printf.sprintf "admitted unsafe match %d" index)
      with Diagnostic.Error _ -> incr checks)
    unsafe;
  let example = read "../examples/match_proofs.l" |> checked in
  ensure (Prove.success (Prove.run example)) "match proof example";
  let report = Prove.json example (Prove.run example) in
  ensure (Prove.replay example report) "match proof replay";
  let stale =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-22" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example stale)) "old match proof record replayed";
  let program = Prove.admit example in
  ensure (matches (Ok "[7,19]") (interpreted program)) "match proof example interpreter";
  ensure (matches (Ok "[7,19]") (native program)) "match proof example native";
  List.iteri
    (fun index (source, expected) ->
      let program = checked source |> Prove.admit in
      ensure
        (matches expected (interpreted program))
        (Printf.sprintf "match interpreter execution %d" index);
      ensure (matches expected (native program)) (Printf.sprintf "match native execution %d" index))
    executions;
  let model =
    checked
      "type Input=Missing | Difference(Nat,Nat) | Nested(Result[Nat,String]) fn decode(x:Input) \
       returns (r:Nat) ensures r==(match x with Missing=>17 Difference(pair)=>pair.0*3+pair.1 \
       Nested(result)=>match result with Ok(n)=>n*2+1 Err(reason)=>23 end end) do return match x \
       with Nested(result)=>match result with Err(message)=>23 Ok(value)=>value*2+1 end \
       Difference(pair)=>pair.0*3+pair.1 Missing=>17 end end fn main() returns (r:Nat[4]) do \
       return \
       [decode(Missing),decode(Difference(5,11)),decode(Nested(Ok(19))),decode(Nested(Err(\"error\")))] \
       end"
  in
  ensure (Prove.success (Prove.run model)) "independent nested match model proof";
  let model = Prove.admit model in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  let random = Random.State.make [| 0x4d415443; 0x485052 |] in
  for sample = 0 to 199 do
    let a = Random.State.int random 100 and b = Random.State.int random 100 in
    let payload, expected =
      match sample mod 4 with
      | 0 -> (Interpret.VariantValue ("Input", "Missing", None), 17)
      | 1 ->
          ( Interpret.VariantValue ("Input", "Difference", Some (Interpret.Tuple [ nat a; nat b ])),
            (a * 3) + b )
      | 2 ->
          ( Interpret.VariantValue ("Input", "Nested", Some (Interpret.ResultValue (true, nat a))),
            (a * 2) + 1 )
      | _ ->
          ( Interpret.VariantValue
              ("Input", "Nested", Some (Interpret.ResultValue (false, Interpret.Text "error"))),
            23 )
    in
    match Interpret.run model ~entry:"decode" [ payload ] with
    | Ok actual ->
        ensure (Interpret.equal actual (nat expected)) "independent nested tag/payload model"
    | Error error -> failwith error.message
  done;
  ensure (matches (Ok "[17,26,39,23]") (native model)) "nested model native";
  with_file ".l" (fun path ->
      write path
        "fn positive(n:Nat) returns (r:Nat) requires n>0 do return n end type Input=Zero | \
         Value(Nat) fn choose(x:Input) returns (r:Nat) do return match x with \
         Value(n)=>positive(n) Zero=>0 end end fn main() returns (r:Nat) do return \
         choose(Value(0)) end";
      List.iter
        (fun (command, options) ->
          let status, _, _ = execute "../bin/main.exe" (command :: path :: options) in
          ensure (status <> Unix.WEXITED 0) "unsafe match call accepted by CLI")
        [ ("check", []); ("run", []); ("run", [ "--development" ]); ("build", [ "--development" ]) ]);
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "option.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module M export type Input=Absent | Number(Nat) signature fn decode(x:Input) returns \
             (r:Nat) ensures r==(match x with Absent=>7 Number(n)=>n end) end fn \
             decode(value:Input) returns (result:Nat) do return match value with Number(n)=>n \
             Absent=>7 end end";
          write application
            "import \"option.l\" as M fn main() returns (r:Nat) ensures r==19 do return \
             M::decode(M::Number(19)) end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "opaque module match contract";
          let report = Prove.json program (Prove.run program) in
          ensure (Prove.replay program report) "module match proof replay";
          let program = Prove.admit program in
          ensure (matches (Ok "19") (interpreted program)) "module match interpreter";
          ensure (matches (Ok "19") (native program)) "module match native"));
  Printf.printf "%d match case, state, domain, admission, and native checks passed\n" !checks
