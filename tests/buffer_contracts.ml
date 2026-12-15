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
  let path = Temp.file "l-buffer-contract-" suffix in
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

let checked source = Elaborate.parse_and_check ~file:"buffer-contracts.l" source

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
      | _, output, errors -> failwith ("native buffer views: " ^ output ^ errors))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let proved =
  [
    ( "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 3 do return bufferLength(b) \
       end end",
      Ok "0" );
    ( "fun main() => (r:Array[Nat,3]) ensures r==[3,7,11] do buffer b:Nat capacity 4 do assert \
       tryAppend(b,[3,7]) assert tryAppend(b,[11]) return bufferValues(b) end end",
      Ok "[3,7,11]" );
    ( "fun main() => (r:Array[Nat,2]) ensures r==[3,7] do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) assert not tryAppend(b,[11]) assert bufferLength(b)==2 return \
       bufferValues(b) end end",
      Ok "[3,7]" );
    ( "fun main() => (r:(Nat,Nat)) ensures r==(2,7) do buffer b:Nat capacity 2 do let \
       ok=tryAppend(b,[3,7]) bufferReserve(b,7) assert bufferLength(b)<=bufferCapacity(b) return \
       (bufferLength(b),bufferCapacity(b)) end end",
      Ok "(2,7)" );
    ( "fun main() => (r:(Nat,Nat)) ensures r==(2,3) do buffer b:Nat capacity 3 do let \
       ok=tryAppend(b,[3,7]) bufferReserve(b,1) return (bufferLength(b),bufferCapacity(b)) end end",
      Ok "(2,3)" );
    ( "fun main() => (r:Array[Nat,3]) ensures r==[17,19,23] do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,11]) borrow bufferView(b) as view do borrow splitMutChecked(view,2) as \
       (left,right) do borrow splitMutChecked(left,1) as (a,c) do fill(a,17) fill(c,19) \
       viewWrite(right,0,23) end end end return bufferValues(b) end end",
      Ok "[17,19,23]" );
    ( "fun main() => (r:(Bool,Nat)) ensures r==(false,0) do buffer b:Nat capacity 3 do let \
       ok=false and tryAppend(b,[3]) return (ok,bufferLength(b)) end end",
      Ok "(false,0)" );
    ( "fun main() => (r:(Bool,Nat)) ensures r==(true,0) do buffer b:Nat capacity 3 do let \
       ok=true or tryAppend(b,[3]) return (ok,bufferLength(b)) end end",
      Ok "(true,0)" );
    ( "fun main() => (r:(Bool,Nat)) ensures r==(true,1) do buffer b:Nat capacity 3 do let \
       ok=true and tryAppend(b,[3]) return (ok,bufferLength(b)) end end",
      Ok "(true,1)" );
    ( "fun main() => (r:(Nat,Bool,Nat)) ensures r==(0,true,2) do buffer b:Nat capacity 3 do \
       return (bufferLength(b),tryAppend(b,[3,7]),bufferLength(b)) end end",
      Ok "(0,true,2)" );
    ( "fun main() => (r:(Array[Nat,1],Array[Nat,2])) ensures r==([3],[3,7]) do buffer b:Nat capacity 3 do \
       let first=tryAppend(b,[3]) let saved=bufferValues(b) let second=tryAppend(b,[7]) return \
       (saved,bufferValues(b)) end end",
      Ok "([3],[3,7])" );
    ( "fun main() => (r:Nat) ensures r==7 do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) borrow bufferView(b) as view do assert view[0]==3 viewWrite(view,0,11) \
       assert view[0]==11 return view[1] end end end",
      Ok "7" );
    ( "fun main() => (r:Nat) ensures r==3 do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7]) borrow bufferView(b) as view do let saved=values(view) fill(view,11) \
       return saved[0] end end end",
      Ok "3" );
    ( "fun main() => (r:Bool) ensures r do buffer b:Nat capacity 2 do let \
       ok=tryAppend(b,[3,7]) return ok end end",
      Ok "true" );
    ( "fun main() => (r:Nat) ensures r==2 do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) assert not tryAppend(b,[11]) return bufferLength(b) end end",
      Ok "2" );
    ( "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 0 do assert tryAppend(b,[]) \
       return bufferLength(b) end end",
      Ok "0" );
  ]

let parametric =
  [
    "fun clear[n:Nat](xs:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<=n ensures \
     drop(k,r)==drop(k,xs) do buffer b:I64 capacity n do assert tryAppend(b,xs) borrow \
     splitMutChecked(b,k) as (left,right) do fill(left,0) end return bufferValues(b) end end";
    "fun copy[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n]) ensures r==xs do buffer b:I64 capacity n do \
     assert tryAppend(b,xs) return bufferValues(b) end end";
    "fun capacity[n:Nat](xs:Array[Nat,n]) => (r:Nat) ensures r==n do buffer b:Nat capacity n do \
     assert tryAppend(b,xs) return bufferCapacity(b) end end";
    "fun choose[n:Nat](xs:Array[Nat,n],capacity:Nat) => (r:Bool) ensures r==(n<=capacity) do buffer \
     b:Nat capacity capacity do return tryAppend(b,xs) end end";
    "fun length[n:Nat](xs:Array[Nat,n],capacity:Nat) => (r:Nat) ensures r<=capacity do buffer b:Nat \
     capacity capacity do let accepted=tryAppend(b,xs) return bufferLength(b) end end";
    "fun reserve[n:Nat](xs:Array[Nat,n],capacity:Nat) => (r:Nat) ensures r>=n ensures r>=capacity do \
     buffer b:Nat capacity n do assert tryAppend(b,xs) bufferReserve(b,capacity) return \
     bufferCapacity(b) end end";
    "fun snap[n:Nat](xs:Array[Nat,n]) => (r:Array[Nat,n]) ensures r==xs do buffer b:Nat capacity n do \
     assert tryAppend(b,xs) let saved=bufferValues(b) borrow bufferView(b) as view do \
     fill(view,11) end return saved end end";
    "fun length() => (r:Nat) ensures r==3 do buffer b:Nat capacity 3 do var i:Nat=0 while i<3 \
     invariant i<=3 invariant bufferLength(b)==i invariant bufferCapacity(b)==3 do assert \
     tryAppend(b,[7]) i:=i+1 end return bufferLength(b) end end";
  ]

let unproved =
  [
    "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 2 do let \
     before=bufferLength(b) let ok=tryAppend(b,[7]) assert bufferLength(b)==before return 0 end \
     end";
    "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 2 do let ok=tryAppend(b,[3]) \
     let changed=handle c:Reader[Bool] in perform c.get() with return x=>x get() resume k=>resume \
     k(tryAppend(b,[7])) end return bufferLength(b) end end";
    "type Option[A]=None | Some(A) fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity \
     2 do let input:Option[Nat]=Some(7) let ignored=match input with None=>false \
     Some(value)=>tryAppend(b,[value]) end return bufferLength(b) end end";
    "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 2 do let ok=tryAppend(b,[3]) \
     return bufferLength(b) end end";
    "fun main() => (r:Nat) ensures r==3 do buffer b:Nat capacity 2 do let \
     ok=tryAppend(b,[3,7,11]) return bufferLength(b) end end";
    "fun main() => (r:Array[Nat,2]) ensures r==[3,7] do buffer b:Nat capacity 2 do assert \
     tryAppend(b,[3,7]) borrow bufferView(b) as view do fill(view,11) end return bufferValues(b) \
     end end";
    "fun main() => (r:Nat) ensures r==0 do buffer b:Nat capacity 3 do var i:Nat=0 while i<2 do \
     let ok=tryAppend(b,[7]) i:=i+1 end return bufferLength(b) end end";
    "fun main() => (r:Nat) do buffer b:Nat capacity 2 do assert tryAppend(b,[1/0]) return 7 \
     end end";
    "fun main() => (r:Nat) do buffer b:Nat capacity 0 do assert bufferLength(b)==(1/0) return \
     7 end end";
    "fun main() => (r:Nat) do buffer b:Nat capacity 0 do borrow bufferView(b) as view do \
     assert view[0]==7 end return 7 end end";
    "fun main() => (r:Nat) do buffer b:Nat capacity 0 do assert tryAppend(b,[7]) return 7 end \
     end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let p = checked source in
      let report = Prove.run p in
      ensure (Prove.success report)
        (Printf.sprintf "buffer proof %d: %s" index (Yojson.Basic.to_string (Prove.json p report)));
      let p = Prove.admit p in
      ensure (matches expected (interpreted p)) (Printf.sprintf "buffer proof interpreter %d" index);
      ensure (matches expected (native p)) (Printf.sprintf "buffer proof native %d" index))
    proved;
  List.iteri
    (fun index source ->
      let p = checked source in
      let report = Prove.run p in
      ensure (Prove.success report)
        (Printf.sprintf "parametric buffer proof %d: %s" index
           (Yojson.Basic.to_string (Prove.json p report))))
    parametric;
  List.iteri
    (fun index source ->
      let p = checked source in
      ensure (not (Prove.success (Prove.run p))) (Printf.sprintf "wrong buffer proof %d" index))
    unproved;
  let replay = checked (List.hd parametric) in
  let evidence = Prove.json replay (Prove.run replay) in
  ensure (Prove.replay replay evidence) "buffer state evidence replay";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) -> List.mem "trusted buffer state rules" goal.dependencies)
       (Prove.run replay).goals)
    "buffer proof omitted its trusted state transition dependency";
  let stale =
    match evidence with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-13" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay replay stale)) "old state proof semantics replayed";
  let changed =
    checked
      "fun clear[n:Nat](xs:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<=n ensures \
       drop(k,r)==drop(k,xs) do buffer b:I64 capacity n do assert tryAppend(b,xs) borrow \
       splitMutChecked(b,k) as (left,right) do fill(left,11) end return bufferValues(b) end end"
  in
  ensure (not (Prove.replay changed evidence)) "changed buffer source reused proof evidence";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "copy.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Copy signature fun copy[n:Nat](xs:Array[Nat,n]) => (r:Array[Nat,n]) ensures r==xs end \
             fun copy[m:Nat](input:Array[Nat,m]) => (result:Array[Nat,m]) do buffer b:Nat capacity m do \
             assert tryAppend(b,input) return bufferValues(b) end end";
          write application
            "import \"copy.l\" as C fun main() => (r:Array[Nat,2]) ensures r==[3,7] do return \
             C::copy([3,7]) end";
          let load () = L_language.Modules.load ~file:application |> Elaborate.check in
          let p = load () in
          ensure
            (Prove.success (Prove.run p))
            "exported buffer contract failed modular verification";
          ensure
            (matches (Ok "[3,7]") (native (Prove.admit p)))
            "modular buffer contract native execution";
          write library
            "module Copy signature fun copy[n:Nat](xs:Array[Nat,n]) => (r:Array[Nat,n]) ensures r==xs end \
             fun copy[m:Nat](input:Array[Nat,m]) => (result:Array[Nat,m]) do buffer b:Nat capacity m do \
             assert tryAppend(b,input) borrow bufferView(b) as view do fill(view,11) end return \
             bufferValues(b) end end";
          ensure
            (not (Prove.success (Prove.run (load ()))))
            "false exported buffer contract became a caller assumption"));
  let model =
    checked
      "fun append[n:Nat](xs:Array[I64,n],capacity:Nat) => (r:(Bool,Nat,Nat,Bytes)) ensures \
       r.1<=capacity ensures r.2>=capacity do buffer b:I64 capacity capacity do let \
       accepted=tryAppend(b,xs) let length=bufferLength(b) bufferReserve(b,capacity+1) return \
       (accepted,length,bufferCapacity(b),iota(length)) end end"
  in
  ensure (Prove.success (Prove.run model)) "structured buffer state model contracts";
  let admitted = Prove.admit model in
  let random = Random.State.make [| 0x425546; 2026; 12; 10 |] in
  for sample = 0 to 399 do
    let n = sample mod 13 and capacity = Random.State.int random 15 in
    let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
    let values =
      Interpret.Vector (Array.init n (fun i -> Interpret.Num (Syntax.I64, Z.of_int ((3 * i) - 7))))
    in
    let expected_length = if n <= capacity then n else 0 in
    let expected =
      Interpret.Tuple
        [
          Interpret.Bool (n <= capacity);
          nat expected_length;
          nat (capacity + 1);
          Interpret.Vector (Array.init expected_length nat);
        ]
    in
    ensure
      (match Interpret.run admitted ~entry:"append" [ values; nat capacity ] with
      | Ok actual -> Interpret.equal actual expected
      | Error _ -> false)
      "independent state transition model"
  done;
  with_file ".l" (fun file ->
      write file (read "../examples/buffer_contracts.l");
      let status, _, errors = execute "../bin/main.exe" [ "prove"; file ] in
      ensure (status = Unix.WEXITED 0) ("CLI buffer proof: " ^ errors);
      with_file "" (fun executable ->
          let status, _, errors =
            execute "../bin/main.exe"
              [
                "build"; file; "--runtime"; "../runtime/l_runtime.h"; "--sanitize"; "-o"; executable;
              ]
          in
          ensure (status = Unix.WEXITED 0) ("normal CLI buffer proof build: " ^ errors);
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "[17,19,19,23]" && errors = "")
            "normal native buffer proof example"));
  Printf.printf "%d buffer-state, append-branch, snapshot, loop, and native checks passed\n" !checks
