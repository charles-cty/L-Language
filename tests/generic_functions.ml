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
  let path = Temp.file "l-generic-fn-" suffix in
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

let checked source = Elaborate.parse_and_check ~file:"generic-functions.l" source

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error failure -> Error failure.message

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, output, "" -> Ok (String.trim output)
      | Unix.WEXITED 2, "", errors -> Error (String.trim errors)
      | _, output, errors -> failwith ("native generic function: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let describe = function Ok value -> value | Error failure -> failure

let cases =
  [
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Nat[2]) do return \
       rank(identity,0)([3,7]) end",
      Ok "[3,7]" );
    ( "fn identity[A](x:A) returns (r:A) do return x end record Box[A] do value:A end fn main() \
       returns (r:Array[Box[Nat],2]) do let xs:Array[Box[Nat],2]=[Box{value=3},Box{value=7}] \
       return rank(identity,0)(xs) end",
      Ok "[Box{value=3},Box{value=7}]" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn use(n:Nat) returns (r:Nat) do return \
       identity(n) end fn main() returns (r:Nat) do return use(7) end",
      Ok "7" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:I64) do return \
       identity(7) end",
      Ok "7" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Nat) do return \
       identity(7) end",
      Ok "7" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:String) do return \
       identity(\"L\") end",
      Ok "\"L\"" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Bool) do return \
       identity(true) end",
      Ok "true" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Unit) do return \
       identity(()) end",
      Ok "()" );
    ( "fn pair[A,B](x:A,y:B) returns (r:(A,B)) do return (x,y) end fn main() returns \
       (r:(Nat,String)) do return pair(7,\"L\") end",
      Ok "(7,\"L\")" );
    ( "fn choose[A](a:A,b:A,which:Bool) returns (r:A) do return if which then a else b end end fn \
       main() returns (r:Nat[2]) do return choose([3,7],[11,13],false) end",
      Ok "[11,13]" );
    ( "fn choose[A](a:A,b:A,which:Bool) returns (r:A) do return if which then a else b end end fn \
       main() returns (r:Bytes) do return choose(iota(1),iota(3),false) end",
      Ok "[0,1,2]" );
    ( "record Box[A] do value:A end fn boxed[A](x:A) returns (r:Box[A]) do return Box{value=x} end \
       fn unbox[A](b:Box[A]) returns (r:A) do return b.value end fn main() returns (r:Nat) do \
       return unbox(boxed(7)) end",
      Ok "7" );
    ( "type Option[A] = None | Some(A) fn some[A](x:A) returns (r:Option[A]) do return Some(x) end \
       fn main() returns (r:Option[Nat[2]]) do return some([3,7]) end",
      Ok "Some([3,7])" );
    ( "type Option[A] = None | Some(A) fn empty[A]() returns (r:Option[A]) do return None end fn \
       main() returns (r:Option[Nat]) do return empty() end",
      Ok "None" );
    ( "fn first[A,n:Nat](x:Array[A,n]) returns (r:A) requires n>0 do return x[0] end fn main() \
       returns (r:I64) do return first([3,7]) end",
      Ok "3" );
    ( "fn reverseCopy[A,n:Nat](x:Array[A,n]) returns (r:Array[A,n]) do return reverse(x) end fn \
       main() returns (r:Nat[2]) do return reverseCopy([3,7]) end",
      Ok "[7,3]" );
    ( "fn reverseCopy[A,n:Nat](x:Array[A,n]) returns (r:Array[A,n]) do return reverse(x) end \
       record Box[A] do value:A end fn main() returns (r:Array[Box[Nat],2]) do return \
       reverseCopy([Box{value=3},Box{value=7}]) end",
      Ok "[Box{value=7},Box{value=3}]" );
    ( "fn append[A,n:Nat,m:Nat](x:Array[A,n],y:Array[A,m]) returns exists k:Nat. (r:Array[A,k]) do \
       return concat(x,y) end fn main() returns (r:Nat[3]) do return append([3,7],[11]) end",
      Ok "[3,7,11]" );
    ( "fn singleton[A](x:A) returns (r:Array[A,1]) do return [x] end fn main() returns \
       (r:Array[Nat[2],1]) do return singleton([3,7]) end",
      Ok "[[3,7]]" );
    ( "fn apply[A,B](f:A -> B,x:A) returns (r:B) do return f(x) end fn main() returns (r:I64) do \
       return apply(fn(x:I64)=>7-x,3) end",
      Ok "4" );
    ( "fn make[A](x:A) returns (r:() -> A) do return fn()=>x end fn main() returns (r:Nat[2]) do \
       region local do let f:() -> Nat[2]=make([3,7]) return f() end end",
      Ok "[3,7]" );
    ( "fn constant[A,B](x:A) returns (r:B -> A) do return fn(y:B)=>x end fn main() returns (r:Nat) \
       do let f:I64 -> Nat=constant(7) return f(11) end",
      Ok "7" );
    ( "fn identity[A](x:A) returns (r:A) do let y:A=x return y end fn main() returns (r:I64) do \
       return identity(7) end",
      Ok "7" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:(Nat,Bool)) do let \
       a:Nat=identity(7) let b:Bool=identity(true) return (a,b) end",
      Ok "(7,true)" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn twice[A](x:A) returns (r:A) do return \
       identity(identity(x)) end fn main() returns (r:Nat[2]) do return twice([3,7]) end",
      Ok "[3,7]" );
    ( "fn descend[A](x:A,n:Nat) returns (r:A) do if n==0 then return x else return descend(x,n-1) \
       end end fn main() returns (r:Nat[2]) do return descend([3,7],7) end",
      Ok "[3,7]" );
    ( "fn identity[A](x:A) returns (r:A) do region local do return x end end fn main() returns \
       (r:Nat[2]) do return identity([3,7]) end",
      Ok "[3,7]" );
    ( "record Box[A] do value:A end fn identity[A](x:A) returns (r:A) do return x end fn main() \
       returns (r:Nat) do let b:Box[Nat]=identity(Box{value=7}) return b.value end",
      Ok "7" );
    ( "fn use[A](f:A -> Nat,x:A) returns (r:Nat) do return f(x) end fn main() returns (r:Nat) do \
       let f=fn(x:Nat[2])=>size(x) return use(f,compress([true,true,true,false],[3,7,11,13])) end",
      Error "ShapeMismatch" );
    ( "fn use[A](f:Nat -> A) returns (r:A) do return f(0) end fn main() returns (r:Nat[2]) do \
       return use(fn(i:Nat)=>compress([true,false],[3,7])) end",
      Error "ShapeMismatch" );
    ( "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Nat[2]) do return \
       identity(compress([true,false],[3,7])) end",
      Error "ShapeMismatch" );
    ( "fn use[A](f:A -> Nat,x:A) returns (r:Nat) do return f(x) end fn main() returns (r:Nat) do \
       let f=fn(x:Nat[2])=>size(x) return use(f,compress([true,true,false],[3,7,11])) end",
      Ok "2" );
    ( "fn empty[A]() returns (r:Array[A,0]) do return [] end fn main() returns (r:Array[String,0]) \
       do return empty() end",
      Ok "[]" );
    ( "fn make[A,n:Nat](xs:Array[A,n]) returns (r:Nat -> A) do return fn(i:Nat)=>xs[i] end fn \
       main() returns (r:String) do region local do let f=make([\"L\",\"array\"]) return f(1) end \
       end",
      Ok "\"array\"" );
    ( "fn choose[A](x:A,y:A) returns (r:A) do return x end fn main() returns (r:I64) do return \
       choose(1/0,9223372036854775807+1) end",
      Error "DivisionByZero" );
    ( "fn choose[A](x:A,y:A) returns (r:A) do return x end fn main() returns (r:Nat[2]) do return \
       choose(compress([true,false],[3,7]),[1/0,11]) end",
      Error "DivisionByZero" );
  ]

let rejected =
  [
    "fn wrong[A](x:A) returns (r:A) do return 7 end fn main() returns (r:Unit) do return () end";
    "fn wrong[A](x:A) returns (r:A) do return x+1 end fn main() returns (r:Unit) do return () end";
    "fn wrong[A](x:A) returns (r:Bool) do return x==x end fn main() returns (r:Unit) do return () \
     end";
    "fn wrong[A](x:A) returns (r:Nat) do return size(x) end fn main() returns (r:Unit) do return \
     () end";
    "fn first[A,n:Nat](x:Array[A,n]) returns (r:A) requires n>0 do return x[0] end fn main() \
     returns (r:Nat) do return first([]) end";
    "fn choose[A](x:A,y:A) returns (r:A) do return x end fn main() returns (r:Nat) do return \
     choose(7,true) end";
    "fn unused[A]() returns (r:Nat) do return 7 end fn main() returns (r:Nat) do return unused() \
     end";
    "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Unit) do let \
     x=identity([]) return () end";
    "fn identity[A,A](x:A) returns (r:A) do return x end";
    "fn identity[n:Nat,A](x:A) returns (r:A) do return x end";
    "fn identity[Nat](x:Nat) returns (r:Nat) do return x end";
    "fn identity[A](x:B) returns (r:A) do return x end";
    "fn use[A](f:A -> Nat,x:A) returns (r:Nat) do return f(x) end fn main() returns (r:Nat) do let \
     f=fn(x:Nat[2])=>size(x) return use(f,[3,7,11]) end";
    "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Unit) do var \
     values:Nat[2]=[3,7] borrow splitMut(values,1) as (left,right) do let escaped=identity(left) \
     end return () end";
    "fn wrong[A,B](a:A,b:B) returns (r:A) do return b end";
    "fn wrong[A](a:A) returns (r:A) do return wrong([a]) end";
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
        (try
           ignore (checked source |> Prove.admit);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "generic function rejection %d" index))
    rejected;
  ensure
    (try
       ignore
         (checked
            "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Unit) do var \
             values:Nat[2]=[3,7] borrow splitMut(values,1) as (left,right) do let \
             escaped=identity(left) end return () end");
       false
     with Diagnostic.Error (_, message) ->
       message = "type argument cannot contain resource permissions")
    "generic SCI test must reach type-argument permission checking";
  let proof =
    checked
      "fn count[A,n:Nat](xs:Array[A,n]) returns (r:Nat) requires n>0 ensures r==n do return \
       size(xs) end fn main() returns (r:Nat) ensures r==3 do return count([true,false,true]) end"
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
      "fn count[A,n:Nat](xs:Array[A,n]) returns (r:Nat) ensures r==n do return 0 end fn main() \
       returns (r:Nat) ensures r==3 do return count([true,false,true]) end"
  in
  ensure (not (Prove.success (Prove.run wrong))) "unproved generic contract was exported";
  let undefined_spec =
    checked
      "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Nat) ensures \
       identity(1/0)==7 do return 7 end"
  in
  ensure (not (Prove.success (Prove.run undefined_spec))) "generic call lost specification domain";
  let budget =
    checked
      "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Nat[2]) do return \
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
      "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Integer) do return \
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
      "fn choose[A](x:A,y:A,which:Bool) returns (r:A) do return if which then x else y end end fn \
       copy[A,n:Nat](xs:Array[A,n]) returns (r:Array[A,n]) do return reverse(xs) end"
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
        "fn identity[A](x:A) returns (r:A) do return x end fn main() returns (r:Unit) do return () \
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
            "module Generic signature fn identity[A](x:A) returns (r:A) end signature fn \
             count[A,n:Nat](xs:Array[A,n]) returns (r:Nat) requires n>0 ensures r==n end fn \
             identity[B](value:B) returns (result:B) do return value end fn \
             count[B,m:Nat](values:Array[B,m]) returns (result:Nat) do return size(values) end";
          write application
            "import \"generic.l\" as G fn main() returns (r:Nat) ensures r==3 do let \
             xs:Array[Bool,3]=rank(G::identity,0)([true,false,true]) return \
             G::count([true,false,true]) end";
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
                (try
                   ignore (load ());
                   false
                 with Diagnostic.Error _ -> true)
                "generic module mismatched signature accepted")
            [
              "module Generic signature fn identity[A](x:A) returns (r:A) end fn identity(x:Nat) \
               returns (r:Nat) do return x end";
              "module Generic signature fn identity[A,B](x:A,y:B) returns (r:A) end fn \
               identity[X,Y](a:X,b:Y) returns (r:Y) do return b end";
              "module Generic signature fn identity[A,A](x:A) returns (r:A) end fn \
               identity[B](x:B) returns (r:B) do return x end";
              "module Generic record Hidden do value:Nat end signature fn identity[A](x:Hidden) \
               returns (r:A) end fn identity[A](x:Hidden) returns (r:A) do return 7 end";
            ]));
  Printf.printf "%d generic function, inference, parametric checking, and native checks passed\n"
    !checks
