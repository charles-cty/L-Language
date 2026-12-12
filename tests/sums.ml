open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-sum-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let stderr = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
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
          (status, read output, read errors)))

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors -> failwith ("native sum execution: " ^ output ^ errors))

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error message -> message
let checked source = Elaborate.parse_and_check ~file:"sums.l" source

let cases =
  [
    ( "fn main() returns (r:I64) do let x:Result[I64,String]=Ok(7) return match x with \
       Err(reason)=>0 Ok(value)=>value end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn make[n:Nat](data:Nat[n]) returns (r:Option[Nat[n]] -> \
       I64) do return fn(p:Option[Nat[n]])=>7 end fn use(f:Option[Bytes] -> I64) returns (r:I64) \
       do return f(Some([3,7])) end fn main() returns (r:I64) do return use(make([3,7,11])) end",
      Error "ShapeMismatch" );
    ( "type Option[A] = None | Some(A) fn make[n:Nat](data:Nat[n]) returns (r:Option[Nat[n]] -> \
       I64) do return fn(p:Option[Nat[n]])=>7 end fn use(f:Option[Bytes] -> I64) returns (r:I64) \
       do return f(None) end fn main() returns (r:I64) do return use(make([3,7,11])) end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64]) do return handle \
       abort:Fail[I64] in Some(perform abort.fail(7)) with return value=>value fail(reason)=>None \
       end end",
      Ok "None" );
    ("type State = Idle | Busy | Stopped fn main() returns (r:State) do return Idle end", Ok "Idle");
    ( "type State = Idle | Busy | Stopped fn main() returns (r:I64) do return match Busy with \
       Stopped=>99 Idle=>3 Busy=>7 end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64]) do return Some(7) end",
      Ok "Some(7)" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[Nat]) do return None end",
      Ok "None" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[Unit]) do return Some(()) end",
      Ok "Some(())" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:I64) do let x:Option[I64]=None return \
       match x with None=>7 Some(value)=>value/0 end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:I64) do let x:Option[I64]=Some(7) \
       return match x with Some(value)=>value None=>1/0 end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:String) do let \
       x:Option[String]=Some(\"L\") return match x with None=>\"empty\" Some(value)=>value end end",
      Ok "\"L\"" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64[2]]) do return Some([3,7]) \
       end",
      Ok "Some([3,7])" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64[0,3]]) do return \
       Some(reshape([0,3],[])) end",
      Ok "Some(reshape([0,3],[]))" );
    ( "type Box[A] = Box(A) fn main() returns (r:Box[Box[I64]]) do return Box(Box(7)) end",
      Ok "Box(Box(7))" );
    ( "type Choice[A,B] = First(A) | Second(B) fn main() returns (r:Choice[I64,String]) do return \
       Second(\"L\") end",
      Ok "Second(\"L\")" );
    ( "type Pair = Pair(Nat,I64) fn main() returns (r:I64) do return match Pair(3,7) with \
       Pair(values)=>values.1 end end",
      Ok "7" );
    ( "type Wrap = Wrap() fn main() returns (r:Unit) do return match Wrap() with Wrap(unit)=>unit \
       end end",
      Ok "()" );
    ( "record Point do x:I64,y:I64 end type Option[A] = None | Some(A) fn main() returns (r:I64) \
       do let p:Option[Point]=Some(Point{y=7,x=3}) return match p with None=>0 \
       Some(point)=>point.y end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) record Row do selected:Option[Nat],pair:(Option[I64],I64) \
       end fn main() returns (r:Row) do return Row{selected=Some(3),pair=(None,7)} end",
      Ok "Row{selected=Some(3),pair=(None,7)}" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Result[Option[I64],String]) do return \
       Ok(Some(7)) end",
      Ok "Ok(Some(7))" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[Result[I64,String]]) do return \
       Some(Err(\"L\")) end",
      Ok "Some(Err(\"L\"))" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Bool) do let a:Option[I64]=None let \
       b:Option[I64]=Some(0) return a==b end",
      Ok "false" );
    ( "type Choice = First(I64) | Second(I64) fn main() returns (r:Bool) do return \
       First(7)==Second(7) end",
      Ok "false" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Bool) do let \
       a:Option[I64[2]]=Some([3,7]) let b:Option[I64[2]]=Some([3,7]) return a==b end",
      Ok "true" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64[2]]) do return \
       Some(compress([true,false],[3,7])) end",
      Error "ShapeMismatch" );
    ( "type Option[A] = None | Some(A) fn use(f:Option[Bytes] -> Nat) returns (r:Nat) do return \
       f(Some([3,7,11])) end fn main() returns (r:Nat) do let f:Option[Nat[2]] -> \
       Nat=fn(x:Option[Nat[2]])=>match x with None=>0 Some(row)=>size(row) end return use(f) end",
      Error "ShapeMismatch" );
    ( "type Option[A] = None | Some(A) fn use(f:Option[Bytes] -> Nat) returns (r:Nat) do return \
       f(None) end fn main() returns (r:Nat) do let f:Option[Nat[2]] -> \
       Nat=fn(x:Option[Nat[2]])=>match x with None=>0 Some(row)=>size(row) end return use(f) end",
      Ok "0" );
    ( "type Option[A] = None | Some(A) fn check[n:Nat](data:Nat[n],x:Option[Nat[n]]) returns \
       (r:Nat) do return n end fn main() returns (r:Nat) do return check([3,7],Some([11,13])) end",
      Ok "2" );
    ( "type Option[A] = None | Some(A) fn check[n:Nat](data:Nat[n],x:Option[Nat[n]]) returns \
       (r:Nat) do return n end fn main() returns (r:Nat) do return check([3,7],None) end",
      Ok "2" );
    ( "type Option[A] = None | Some(A) fn check[n:Nat](data:Nat[n],x:Option[Nat[n]]) returns \
       (r:Nat) do return n end fn main() returns (r:Nat) do return check([3,7],Some([11])) end",
      Error "ShapeMismatch" );
    ( "type Option[A] = None | Some(A) fn make() returns (r:Option[I64[2]]) do region local do \
       return Some([3,7]) end end fn main() returns (r:I64) do return match make() with \
       Some(row)=>row[1] None=>0 end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn make() returns (r:Option[Nat -> I64]) do region local do \
       let row=[3,7] return Some(fn(i:Nat)=>row[i]) end end fn main() returns (r:I64) do return \
       match make() with None=>0 Some(read)=>read(1) end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn make() returns (r:Nat -> Option[I64[2]]) do region local \
       do let x:Option[I64[2]]=Some([3,7]) return fn(i:Nat)=>x end end fn main() returns (r:I64) \
       do return match make()(0) with None=>0 Some(row)=>row[1] end end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:Option[I64]) do var x:Option[I64]=None \
       region local do x:=Some(7) end return x end",
      Ok "Some(7)" );
    ( "type Option[A] = None | Some(A) fn main() returns (r:I64) do let x:Option[I64]=Some(7) \
       return foldl(fn(acc:I64,n:I64)=>match x with None=>acc Some(value)=>acc+value-n \
       end,20,[3,7]) end",
      Ok "24" );
    ( "type State = Idle | Active(I64) fn main() returns (r:State) do return Active(1/0) end",
      Error "DivisionByZero" );
    ( "type State = Idle | Active(I64,I64) fn main() returns (r:State) do return \
       Active(1/0,9223372036854775807+1) end",
      Error "DivisionByZero" );
  ]

let rejected =
  [
    "type Option[A] = None | Some(A) fn main() returns (r:I64) do let x:Option[I64]=Some(7) return \
     match x with Some(v)=>v end end";
    "type State = Idle | Busy fn main() returns (r:I64) do return match Idle with Idle=>0 Idle=>1 \
     Busy=>2 end end";
    "type State = Idle | Busy fn main() returns (r:I64) do return match Idle with Idle=>0 Other=>1 \
     end end";
    "type State = Idle | Busy fn main() returns (r:I64) do return match Idle with \
     Idle(value)=>value Busy=>1 end end";
    "type State = Idle | Busy(I64) fn main() returns (r:I64) do return match Busy(7) with Idle=>0 \
     Busy=>1 end end";
    "type State = Idle fn main() returns (r:State) do return Idle(7) end";
    "type State = Active(I64) fn main() returns (r:State) do return Active end";
    "type State = Active(I64) fn main() returns (r:State) do return Active(true) end";
    "type Option[A] = None | Some(A) fn main() returns (r:Unit) do let x=Some(7) return () end";
    "type Option[A] = None | Some(A) fn main() returns (r:Option) do return None end";
    "type Option[A] = None | Some(A) fn main() returns (r:Option[3]) do return None end";
    "type Option[A] = None | Some(A) fn main() returns (r:Option[I64,String]) do return None end";
    "type Option[A,A] = None | Some(A) fn main() returns (r:Unit) do return () end";
    "type A = First | First fn main() returns (r:Unit) do return () end";
    "type A = Shared type B = Shared fn main() returns (r:Unit) do return () end";
    "type A = Used fn Used() returns (r:Unit) do return () end";
    "type A = A(B) type B = B(A) fn main() returns (r:Unit) do return () end";
    "type List[A] = Nil | Cons(A,List[A]) fn main() returns (r:Unit) do return () end";
    "type A = A(Unit -> A) fn main() returns (r:Unit) do return () end";
    "type A = First(Unknown) fn main() returns (r:Unit) do return () end";
    "type Result[A,E] = Success(A) | Failure(E) fn main() returns (r:Unit) do return () end";
    "type Option[A] = Ok(A) fn main() returns (r:Unit) do return () end";
    "type Option[I64] = Some(I64) fn main() returns (r:Unit) do return () end";
    "type Phantom[A] = Nothing fn use(x:Phantom[Nat]) returns (r:Unit) do return () end fn main() \
     returns (r:Unit) do let x:Phantom[I64]=Nothing return use(x) end";
    "type Option[A] = None | Some(A) fn main() returns (r:Bool) do let x:Option[I64 -> I64]=None \
     return x==x end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith (Printf.sprintf "sum case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted program in
      ensure (matches expected actual)
        (Printf.sprintf "sum interpreter %d: %s" index (describe actual));
      let actual = native program in
      ensure (matches expected actual) (Printf.sprintf "sum native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "sum rejection %d" index))
    rejected;
  let budget =
    checked
      "type Option[A] = None | Some(A) fn main() returns (r:Option[I64[2]]) do return Some([3,7]) \
       end"
    |> Prove.admit
  in
  for elements = 0 to 4 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 3 then Error "ResourceExhausted" else Ok "Some([3,7])" in
    ensure (matches expected (interpreted ~limits budget)) "sum interpreter allocation boundary";
    ensure (matches expected (native ~limits budget)) "sum native allocation boundary"
  done;
  let empty =
    checked "type Option[A] = None | Some(A) fn main() returns (r:Option[I64]) do return None end"
    |> Prove.admit
  in
  let zero = { Interpret.default_limits with elements = 0 } in
  ensure
    (matches (Ok "None") (interpreted ~limits:zero empty))
    "nullary interpreter constructor charged a payload";
  ensure
    (matches (Ok "None") (native ~limits:zero empty))
    "nullary native constructor accessed a payload";
  let proof =
    checked
      "type Option[A] = None | Some(A) fn seven() returns (r:Option[I64]) ensures match r with \
       None=>false Some(value)=>value==7 end do return Some(7) end total fn unwrap(x:Option[I64]) \
       returns (r:I64) do return match x with None=>0 Some(value)=>value end end"
  in
  ensure (Prove.success (Prove.run proof)) "sum constructor, match, and termination proofs";
  let report = Prove.json proof (Prove.run proof) in
  ensure (Prove.replay proof report) "sum proof replay";
  let old =
    match report with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (n, v) -> (n, if n = "rules_version" then `String "l-rules-6" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof old)) "old sum proof rules accepted";
  let wrong =
    checked
      "type Option[A] = None | Some(A) fn seven() returns (r:Option[I64]) ensures match r with \
       None=>true Some(value)=>value==8 end do return Some(7) end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "wrong sum payload contract proved";
  let domain =
    checked
      "type Pair = Pair(I64,I64) fn main() returns (r:I64) ensures (match Pair(3,1/0) with \
       Pair(values)=>values.0 end)==3 do return 3 end"
  in
  ensure (not (Prove.success (Prove.run domain))) "sum match erased a payload failure";
  let shape =
    checked
      "type Row = Row(I64[2]) fn main() returns (r:I64) ensures (match \
       Row(compress([true,false],[3,7])) with Row(values)=>3 end)==3 do return 3 end"
  in
  ensure (not (Prove.success (Prove.run shape))) "sum match erased a payload shape check";
  let primitive_name =
    checked
      "type State = sort | Idle fn main() returns (r:State) ensures (match r with sort=>true \
       Idle=>false end) do return sort end"
  in
  ensure
    (Prove.success (Prove.run primitive_name))
    "constructor identity was confused with a primitive";
  let theorem =
    checked
      "type State = Idle | Busy theorem identity(): Idle==Idle proof calc Idle ==Idle by \
       reflexivity end end"
  in
  ensure (Prove.success (Prove.run theorem)) "sum theorem retyping";
  let model =
    checked
      "type Choice[A,B] = Neither | Left(A) | Right(B) fn choose(x:Choice[I64,Nat[2]]) returns \
       (r:I64) do return match x with Neither=>17 Left(value)=>value Right(row)=>if row[0]<row[1] \
       then 3 else 7 end end end"
    |> Prove.admit
  in
  let facts = Facts.project (Prove.Admission.checked model) in
  ensure
    (List.exists
       (fun (f : Facts.fact) ->
         f.relation = "Node" && match f.fields with [ _; 23 ] -> true | _ -> false)
       facts.facts)
    "sum match missing from relational projection";
  let random = Random.State.make [| 0x53554d; 2026; 12; 10 |] in
  for sample = 0 to 399 do
    let x = Random.State.int random 51 and y = Random.State.int random 51 in
    let label, payload, expected =
      match sample mod 3 with
      | 0 -> ("Neither", None, 17)
      | 1 -> ("Left", Some (Interpret.Num (Syntax.I64, Z.of_int (x - y))), x - y)
      | _ ->
          ( "Right",
            Some
              (Interpret.Vector
                 [|
                   Interpret.Num (Syntax.Nat, Z.of_int x); Interpret.Num (Syntax.Nat, Z.of_int y);
                 |]),
            if x < y then 3 else 7 )
    in
    let actual =
      Interpret.run model ~entry:"choose" [ Interpret.VariantValue ("Choice", label, payload) ]
    in
    ensure
      (match actual with
      | Ok value -> Interpret.display value = string_of_int expected
      | _ -> false)
      "independent sum tag and payload model"
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "options.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Options export type Option[A] = None | Some(A) type Hidden = Secret signature \
             fn make(value:I64) returns (r:Option[I64]) ensures r==Some(value) end signature fn \
             identity(value:Option[I64]) returns (r:Option[I64]) ensures r==value end fn \
             make(value:I64) returns (r:Option[I64]) do return Some(value) end fn \
             identity(value:Option[I64]) returns (r:Option[I64]) do return value end export type \
             Key = Key(I64) signature fn shadow(Key:I64) returns (r:Option[Key]) end fn \
             shadow(value:I64) returns (r:Option[Key]) do return Some(Key(value)) end";
          write application
            "import \"options.l\" as O fn main() returns (r:O::Option[I64]) do return O::make(7) \
             end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure
            (Prove.success (Prove.run program))
            "public sum interface and opaque constructor contract";
          let admitted = Prove.admit program in
          ensure (matches (Ok "Options::Some(7)") (interpreted admitted)) "module sum identity";
          ensure (matches (Ok "Options::Some(7)") (native admitted)) "native module sum identity";
          List.iter
            (fun (argument, expected) ->
              let status, output, errors =
                execute "../bin/main.exe"
                  [ "run"; application; "--entry"; "O::identity"; "--arg"; argument ]
              in
              ensure
                (status = Unix.WEXITED 0 && String.trim output = expected && errors = "")
                ("CLI generic sum adapter: " ^ errors))
            [ ("O::Some(7)", "Options::Some(7)"); ("O::None", "Options::None") ];
          let status, output, errors =
            execute "../bin/main.exe" [ "run"; application; "--entry"; "O::shadow"; "--arg"; "7" ]
          in
          ensure
            (status = Unix.WEXITED 0
            && String.trim output = "Options::Some(Options::Key(7))"
            && errors = "")
            ("type argument namespace and interface binder renaming: " ^ errors);
          write application
            "import \"options.l\" as O fn main() returns (r:I64) do return match O::make(7) with \
             O::None=>0 O::Some(value)=>value end end";
          let matched =
            L_language.Modules.load ~file:application |> Elaborate.check |> Prove.admit
          in
          ensure (matches (Ok "7") (interpreted matched)) "qualified constructor patterns";
          ensure (matches (Ok "7") (native matched)) "native qualified constructor patterns";
          write application
            "import \"options.l\" as O fn main() returns (r:O::Hidden) do return O::Secret end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "imported private sum was visible";
          write library "module Options type Hidden = Secret export type Public = Expose(Hidden)";
          write application "import \"options.l\" as O fn main() returns (r:Unit) do return () end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application);
               false
             with Diagnostic.Error _ -> true)
            "private type leaked through an exported sum"));
  Printf.printf "%d generic sum, exhaustive match, lifetime, and sanitized native checks passed\n"
    !checks
