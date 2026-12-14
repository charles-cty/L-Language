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
  let path = Temp.file "l-borrowed-param-" suffix in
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

let checked source = Elaborate.parse_and_check ~file:"borrowed-parameters.l" source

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

let describe = function Ok value -> value | Error message -> message

let cases =
  [
    ( "fn fail[e:Fail[Nat]](b:borrow Buffer[Nat]) returns (r:Nat) effects {e} do borrow \
       bufferView(b) as view do fill(view,17) return perform e.fail(7) end end fn main() returns \
       (r:Nat[3]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) let code=handle \
       e:Fail[Nat] in fail[e](b) with return x=>x fail(code)=>(bufferReserve(b,5),code).1 end \
       assert tryAppend(b,[code]) return bufferValues(b) end end",
      Ok "[17,17,7]" );
    ( "fn write(view:borrow MutSlice[Nat]) do fill(view,11) end fn main() returns (r:Nat[2]) do \
       var xs:Nat[2]=[3,7] let snapshot=xs borrow splitMut(xs,0) as (left,right) do write(right) \
       end assert snapshot==[3,7] return xs end",
      Ok "[11,11]" );
    ( "fn read[c:Reader[Nat]](view:borrow MutSlice[Nat]) returns (r:Nat) effects {c} do return \
       view[0]+perform c.get() end fn main() returns (r:Nat) do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) borrow splitMutChecked(b,1) as (left,right) do return handle \
       c:Reader[Nat] in read[c](left) with return x=>x get() resume k=>resume k(right[0]) end end \
       end end",
      Ok "10" );
    ( "fn clear(view:borrow MutSlice[Nat]) do fill(view,0) end fn main() returns (r:Nat[0]) do \
       buffer b:Nat capacity 0 do borrow bufferView(b) as view do clear(view) end return \
       bufferValues(b) end end",
      Ok "[]" );
    ( "fn clear(xs:borrow MutSlice[Nat]) do fill(xs,0) end fn main() returns (r:Nat[3]) do var \
       xs:Nat[3]=[3,7,11] borrow splitMut(xs,1) as (left,right) do clear(left) end return xs end",
      Ok "[0,7,11]" );
    ( "fn put(xs:borrow MutSlice[Nat],i:Nat,x:Nat) do viewWrite(xs,i,x) end fn main() returns \
       (r:Nat[3]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11]) borrow bufferView(b) \
       as view do put(view,1,17) end return bufferValues(b) end end",
      Ok "[3,17,11]" );
    ( "fn pair(left:borrow MutSlice[Nat],right:borrow MutSlice[Nat]) do fill(left,17) \
       fill(right,19) end fn main() returns (r:Nat[3]) do var xs:Nat[3]=[3,7,11] borrow \
       splitMut(xs,1) as (left,right) do pair(left,right) end return xs end",
      Ok "[17,19,19]" );
    ( "fn pair(left:borrow MutSlice[Nat],right:borrow MutSlice[Nat]) do fill(left,17) \
       fill(right,19) end fn main() returns (r:Nat[4]) do buffer b:Nat capacity 4 do assert \
       tryAppend(b,[3,7,11,13]) borrow splitMutChecked(b,3) as (left,right) do borrow \
       splitMutChecked(left,1) as (a,c) do pair(a,right) fill(c,23) end end return bufferValues(b) \
       end end",
      Ok "[17,23,23,19]" );
    ( "fn grow(b:borrow Buffer[Nat]) do bufferReserve(b,5) assert tryAppend(b,[11]) end fn main() \
       returns (r:Nat[3]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) region work do \
       grow(b) end return bufferValues(b) end end",
      Ok "[3,7,11]" );
    ( "fn grow(b:borrow Buffer[Nat]) do bufferReserve(b,5) assert tryAppend(b,[11]) end fn \
       forward(b:borrow Buffer[Nat]) do grow(b) end fn main() returns (r:Nat[3]) do buffer b:Nat \
       capacity 2 do assert tryAppend(b,[3,7]) forward(b) return bufferValues(b) end end",
      Ok "[3,7,11]" );
    ( "fn append(b:borrow Buffer[Nat],n:Nat) do if n>0 then assert tryAppend(b,[n]) append(b,n-1) \
       end end fn main() returns (r:Nat[4]) do buffer b:Nat capacity 4 do append(b,4) return \
       bufferValues(b) end end",
      Ok "[4,3,2,1]" );
    ( "fn clear(xs:borrow MutSlice[Nat],n:Nat) do if n>0 then viewWrite(xs,n-1,11) clear(xs,n-1) \
       end end fn main() returns (r:Nat[3]) do buffer b:Nat capacity 3 do assert \
       tryAppend(b,[3,7,13]) borrow bufferView(b) as view do clear(view,3) end return \
       bufferValues(b) end end",
      Ok "[11,11,11]" );
    ( "fn edit(xs:borrow MutSlice[Nat]) do borrow splitMutChecked(xs,1) as (left,right) do \
       fill(left,17) fill(right,19) end end fn main() returns (r:Nat[3]) do buffer b:Nat capacity \
       3 do assert tryAppend(b,[3,7,11]) borrow bufferView(b) as view do edit(view) end return \
       bufferValues(b) end end",
      Ok "[17,19,19]" );
    ( "fn edit(b:borrow Buffer[Nat]) do borrow bufferView(b) as view do viewWrite(view,1,17) end \
       bufferReserve(b,5) end fn main() returns (r:Nat[3]) do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) edit(b) assert tryAppend(b,[19]) return bufferValues(b) end end",
      Ok "[3,17,19]" );
    ( "fn move(a:borrow Buffer[Nat],b:borrow Buffer[Nat]) do assert tryAppend(b,bufferValues(a)) \
       end fn main() returns (r:Nat[2]) do buffer a:Nat capacity 2 do buffer b:Nat capacity 2 do \
       assert tryAppend(a,[3,7]) move(a,b) return bufferValues(b) end end end",
      Ok "[3,7]" );
    ( "fn stop[e:Fail[Nat]](b:borrow Buffer[Nat]) returns (r:Nat) effects {e} do \
       bufferReserve(b,5) borrow bufferView(b) as view do fill(view,17) return perform e.fail(7) \
       end end fn main() returns (r:Nat[3]) do buffer b:Nat capacity 2 do assert \
       tryAppend(b,[3,7]) let code=handle e:Fail[Nat] in stop[e](b) with return x=>x \
       fail(code)=>code end assert tryAppend(b,[code]) return bufferValues(b) end end",
      Ok "[17,17,7]" );
    ( "fn stop[e:Fail[Nat]](view:borrow MutSlice[Nat]) returns (r:Nat) effects {e} do borrow \
       splitMutChecked(view,1) as (left,right) do fill(left,17) return perform e.fail(7) end end \
       fn main() returns (r:Nat[3]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11]) \
       borrow bufferView(b) as view do let code=handle e:Fail[Nat] in stop[e](view) with return \
       x=>x fail(code)=>code end viewWrite(view,1,code) end return bufferValues(b) end end",
      Ok "[17,7,11]" );
    ( "fn read[c:Reader[Nat]](view:borrow MutSlice[Nat]) returns (r:Nat) effects {c} do return \
       view[0]+perform c.get() end fn main() returns (r:Nat) do buffer b:Nat capacity 1 do assert \
       tryAppend(b,[3]) borrow bufferView(b) as view do return handle c:Reader[Nat] in \
       read[c](view) with return x=>x get() resume k=>resume k(7) end end end end",
      Ok "10" );
    ( "fn snap(b:borrow Buffer[Nat]) returns (r:Bytes) do return bufferValues(b) end fn main() \
       returns (r:Nat[2]) do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7]) let \
       saved=snap(b) borrow bufferView(b) as view do fill(view,11) end return saved end end",
      Ok "[3,7]" );
    ( "fn closure(b:borrow Buffer[Nat]) returns (r:Nat) do let x=handle c:Reader[Nat] in perform \
       c.get() with return x=>x get() resume k=>resume k((bufferReserve(b,5),bufferCapacity(b)).1) \
       end return x end fn main() returns (r:Nat) do buffer b:Nat capacity 0 do return closure(b) \
       end end",
      Ok "5" );
    ( "fn first(view:borrow MutSlice[Nat]) returns (r:Nat) do return view[0] end fn main() returns \
       (r:Nat) do buffer b:Nat capacity 2 do borrow bufferView(b) as view do return first(view) \
       end end end",
      Error "BoundsError" );
    ( "fn write(view:borrow MutSlice[Nat]) do viewWrite(view,1,7) end fn main() do buffer b:Nat \
       capacity 1 do assert tryAppend(b,[3]) borrow bufferView(b) as view do write(view) end end \
       end",
      Error "BoundsError" );
    ( "fn read(view:borrow MutSlice[Bool]) returns (r:Bool) do return view[0] end fn main() \
       returns (r:Bool) do buffer b:Bool capacity 1 do assert tryAppend(b,[true]) borrow \
       bufferView(b) as view do return read(view) end end end",
      Ok "true" );
    ( "fn consume(view:borrow MutSlice[Nat],value:Nat) returns (r:Nat) do return view[0]+value end \
       fn main() returns (r:Nat) do buffer b:Nat capacity 1 do assert tryAppend(b,[3]) let \
       value:Nat=7 borrow bufferView(b) as view do return consume(view,(fill(view,11),value).1) \
       end end end",
      Ok "18" );
  ]

let rejected =
  [
    "fn use(a:borrow Buffer[Nat],b:borrow Buffer[Nat]) do return () end fn main() do buffer b:Nat \
     capacity 1 do let result=rank(use,(0,0))(b,b) end end";
    "fn clear(view:borrow MutSlice[Nat]) do fill(view,0) end fn main() do buffer b:Nat capacity 1 \
     do borrow bufferView(b) as view do let result=rank(clear,0)(view) end end end";
    "fn pair(a:borrow Buffer[Nat],b:borrow Buffer[Nat]) do return () end fn main() do buffer b:Nat \
     capacity 1 do pair(b,b) end end";
    "fn pair(a:borrow MutSlice[Nat],b:borrow MutSlice[Nat]) do return () end fn main() do buffer \
     b:Nat capacity 1 do borrow bufferView(b) as view do pair(view,view) end end end";
    "fn pair(a:borrow Buffer[Nat],b:borrow MutSlice[Nat]) do return () end fn main() do buffer \
     b:Nat capacity 1 do borrow bufferView(b) as view do pair(b,view) end end end";
    "fn leak(b:borrow Buffer[Nat]) returns (r:borrow Buffer[Nat]) do return b end";
    "fn leak(b:borrow Buffer[Nat]) do let copy=b end";
    "fn leak(view:borrow MutSlice[Nat]) do let f=fn()=>view[0] end";
    "fn leak(view:borrow MutSlice[Nat]) returns (r:(borrow MutSlice[Nat],Nat)) do return (view,7) \
     end";
    "fn wrong(b:Array[borrow Buffer[Nat],1]) do return () end";
    "fn wrong(f:(borrow Buffer[Nat]) -> Nat) do return () end";
    "fn wrong(b:borrow Buffer[String]) do return () end";
    "fn wrong(b:borrow Buffer[Array[Nat,2]]) do return () end";
    "fn wrong(b:borrow State[Nat]) do return () end";
    "fn use(view:borrow MutSlice[Nat]) do fill(view,7) end fn main() do var xs:Nat[2]=[3,7] \
     use(xs) end";
    "fn use(b:borrow Buffer[Nat]) do return () end fn main() do buffer b:I64 capacity 1 do use(b) \
     end end";
    "fn use(b:borrow Buffer[Nat]) returns (r:Nat) do return bufferLength(b) end fn main() do \
     buffer b:Nat capacity 1 do while false invariant use(b)==0 do end end end";
    "fn use[c:Reader[Nat]](view:borrow MutSlice[Nat]) returns (r:Nat) effects {c} do return \
     perform c.get() end fn main() returns (r:Nat) do buffer b:Nat capacity 1 do assert \
     tryAppend(b,[3]) borrow bufferView(b) as view do return handle c:Reader[Nat] in use[c](view) \
     with return x=>x get() resume k=>resume k(view[0]) end end end end";
    "fn use[c:Reader[Nat]](b:borrow Buffer[Nat]) returns (r:Nat) effects {c} do return perform \
     c.get() end fn main() returns (r:Nat) do buffer b:Nat capacity 1 do return handle \
     c:Reader[Nat] in use[c](b) with return x=>x get() resume k=>resume k(bufferLength(b)) end end \
     end";
    "fn use[c:Reader[Nat]](b:borrow Buffer[Nat]) returns (r:Nat) effects {c} do return perform \
     c.get() end fn forward[c:Reader[Nat]](b:borrow Buffer[Nat]) returns (r:Nat) effects {c} do \
     return use[c](b) end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let p =
        try checked source |> Prove.admit
        with Diagnostic.Error (at, message) ->
          failwith
            (Printf.sprintf "borrow parameter case %d: %s" index (Diagnostic.render (at, message)))
      in
      let actual = interpreted p in
      ensure (matches expected actual)
        (Printf.sprintf "borrow interpreter %d: %s" index (describe actual));
      let actual = native p in
      ensure (matches expected actual)
        (Printf.sprintf "borrow native %d: %s" index (describe actual)))
    cases;
  List.iteri
    (fun index source ->
      ensure
        (try
           ignore (checked source |> Prove.admit);
           false
         with Diagnostic.Error _ -> true)
        (Printf.sprintf "borrow parameter rejection %d" index))
    rejected;
  let model =
    checked
      "fn edit(view:borrow MutSlice[I64],i:Nat,value:I64) returns (r:I64) do let before=view[i] \
       viewWrite(view,i,value) return before end fn append(b:borrow Buffer[I64],xs:I64[2]) returns \
       (r:Bool) do return tryAppend(b,xs) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x42525257; 2026; 12; 10 |] in
  for sample = 0 to 399 do
    let length = sample mod 11 and lo = Random.State.int random 4 in
    let index = Random.State.int random (length + 1) in
    let integer n = Interpret.Num (Syntax.I64, Z.of_int n)
    and nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
    let storage = Array.init (lo + length + 3) (fun i -> integer ((3 * i) - 7)) in
    let view = Interpret.Slice { storage; lo; hi = lo + length; resource = 1; active = true } in
    let result = Interpret.run model ~entry:"edit" [ view; nat index; integer 23 ] in
    ensure
      (match result with
      | Ok before -> index < length && Interpret.equal before (integer ((3 * (lo + index)) - 7))
      | Error e -> index = length && e.message = "BoundsError")
      "independent relative borrowed index model";
    ensure
      (Array.to_list
         (Array.mapi
            (fun i value ->
              Interpret.equal value
                (integer (if index < length && i = lo + index then 23 else (3 * i) - 7)))
            storage)
      |> List.for_all Fun.id)
      "borrowed mutation escaped the relative interval";
    let capacity = sample mod 9 in
    let used = Random.State.int random (capacity + 1) in
    let data =
      Array.init capacity (fun i -> if i < used then integer (i - 5) else Interpret.Unit)
    in
    let owned : Interpret.buffer = { data; used; active = true; borrowed = false } in
    let accepted = capacity - used >= 2 in
    let actual =
      Interpret.run model ~entry:"append"
        [ Interpret.Buffer owned; Interpret.Vector [| integer 17; integer 23 |] ]
    in
    ensure
      (match actual with Ok (Interpret.Bool result) -> result = accepted | _ -> false)
      "independent borrowed append capacity model";
    ensure
      (owned.active && (not owned.borrowed)
      && (owned.used = if accepted then used + 2 else used)
      && Array.to_list
           (Array.mapi
              (fun i value ->
                Interpret.equal value
                  (if i < used then integer (i - 5)
                   else if accepted && i = used then integer 17
                   else if accepted && i = used + 1 then integer 23
                   else Interpret.Unit))
              owned.data)
         |> List.for_all Fun.id)
      "borrowed append changed unpublished or rejected storage"
  done;
  let pair =
    checked "fn use(a:borrow MutSlice[Nat],b:borrow MutSlice[Nat]) do fill(a,7) fill(b,11) end"
    |> Prove.admit
  in
  let storage = Array.init 3 (fun n -> Interpret.Num (Syntax.Nat, Z.of_int n)) in
  let view lo hi = Interpret.Slice { storage; lo; hi; resource = 1; active = true } in
  ensure
    (match Interpret.run pair ~entry:"use" [ view 0 2; view 1 3 ] with
    | Error e -> String.starts_with ~prefix:"BorrowConflict" e.message
    | _ -> false)
    "host adapter admitted overlapping mutable slices";
  let buffers =
    checked "fn use(a:borrow Buffer[Nat],b:borrow Buffer[Nat]) do return () end" |> Prove.admit
  in
  let owned =
    Interpret.Buffer
      { data = Array.make 2 Interpret.Unit; used = 0; active = true; borrowed = false }
  in
  ensure
    (match Interpret.run buffers ~entry:"use" [ owned; owned ] with
    | Error e -> String.starts_with ~prefix:"BorrowConflict" e.message
    | _ -> false)
    "host adapter admitted duplicate exclusive buffer";
  let native_integer =
    checked "fn use(xs:borrow MutSlice[Integer]) do fill(xs,0) end fn main() do return () end"
    |> Prove.admit
  in
  ensure
    (try
       ignore (Lower.lower native_integer ~entry:"main");
       false
     with Diagnostic.Error (_, message) ->
       String.starts_with ~prefix:"native Integer execution is unsupported" message)
    "unused Integer slice parameter bypassed native type restriction";
  let growth =
    checked
      "fn grow(b:borrow Buffer[Nat]) do bufferReserve(b,5) assert tryAppend(b,[11]) end fn main() \
       returns (r:Nat[3]) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) grow(b) return \
       bufferValues(b) end end"
    |> Prove.admit
  in
  for elements = 12 to 14 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements < 13 then Error "ResourceExhausted" else Ok "[3,7,11]" in
    ensure
      (matches expected (interpreted ~limits growth))
      "borrowed buffer growth allocation boundary interpreter";
    ensure
      (matches expected (native ~limits growth))
      "borrowed buffer growth allocation boundary native"
  done;
  let proof =
    checked
      "fn count(view:borrow MutSlice[Nat]) returns (r:Nat) ensures r>=0 do return viewLength(view) \
       end fn capacity(b:borrow Buffer[Nat]) returns (r:Nat) ensures r>=0 do return \
       bufferCapacity(b) end"
  in
  let report = Prove.run proof in
  ensure (Prove.success report) "borrowed scalar observation proof";
  let evidence = Prove.json proof report in
  ensure (Prove.replay proof evidence) "borrowed interface proof replay";
  let stale =
    match evidence with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-14" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay proof stale)) "pre-borrow rules replayed";
  let wrong =
    checked
      "fn grow(b:borrow Buffer[Nat]) do let ok=tryAppend(b,[11]) end fn main() returns (r:Nat) \
       ensures r==0 do buffer b:Nat capacity 1 do grow(b) return bufferLength(b) end end"
  in
  ensure
    (not (Prove.success (Prove.run wrong)))
    "borrowed mutation preserved stale caller buffer facts";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "borrow.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun file -> if Sys.file_exists file then Sys.remove file)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          let write_library signature_contract body_contract =
            write library
              (Printf.sprintf
                 {|module Borrow
signature fn edit(view:borrow MutSlice[Nat]) end
signature fn grow(output:borrow Buffer[Nat]) %s end
fn edit(xs:borrow MutSlice[Nat]) do fill(xs,17) end
fn grow(target:borrow Buffer[Nat]) %s do
    bufferReserve(target,5)
    assert tryAppend(target,[19])
end|}
                 signature_contract body_contract)
          in
          write_library "" "";
          write application
            "import \"borrow.l\" as B fn main() returns (r:Nat[3]) do buffer output:Nat capacity 2 \
             do assert tryAppend(output,[3,7]) borrow bufferView(output) as view do B::edit(view) \
             end region work do B::grow(output) end return bufferValues(output) end end";
          let load () = L_language.Modules.load ~file:application |> Elaborate.check in
          let program = load () |> Prove.admit in
          ensure
            (matches (Ok "[17,17,19]") (interpreted program))
            "borrowed module renamed parameter interpreter";
          ensure
            (matches (Ok "[17,17,19]") (native program))
            "borrowed module renamed parameter native";
          let status, output, errors = execute "../bin/main.exe" [ "run"; application ] in
          ensure
            (status = Unix.WEXITED 1 && output = ""
            && String.starts_with
                 ~prefix:(library ^ ":7:12: assertion unproved: tryAppend(target, [19])")
                 errors)
            ("borrowed module assertion diagnostic: " ^ errors);
          (* Reserving five slots only guarantees room when fewer than five are in use. *)
          write_library "requires bufferLength(output)<5" "requires bufferLength(target)<5";
          let status, output, errors = execute "../bin/main.exe" [ "run"; application ] in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = "[17,17,19]" && errors = "")
            ("borrowed module CLI: " ^ errors);
          write library
            "module Borrow signature fn edit(view:borrow MutSlice[Nat]) end fn edit(view:borrow \
             MutSlice[I64]) do fill(view,0) end";
          ensure
            (try
               ignore (load ());
               false
             with Diagnostic.Error _ -> true)
            "borrowed interface scalar mismatch accepted"));
  with_file ".facts" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      Fun.protect
        ~finally:(fun () ->
          Array.iter
            (fun file -> Sys.remove (Filename.concat directory file))
            (Sys.readdir directory);
          Unix.rmdir directory)
        (fun () ->
          let program =
            checked
              "fn write(view:borrow MutSlice[Nat]) do borrow splitMutChecked(view,0) as (a,b) do \
               fill(b,17) end end fn read(view:borrow MutSlice[Nat]) returns (r:Nat) do return \
               view[0] end fn forward(view:borrow MutSlice[Nat]) do write(view) end fn main() \
               returns (r:Nat) do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow \
               splitMutChecked(b,1) as (left,right) do forward(left) return read(right) end end \
               end"
          in
          let projection = Facts.project program in
          let symbol category name =
            (List.find
               (fun (s : Facts.symbol) -> s.category = category && s.name = name)
               projection.symbols)
              .id
          in
          Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
          let rows relation =
            read (Filename.concat directory (relation ^ ".csv")) |> String.split_on_char '\n'
          in
          let actual relation fn resource =
            List.mem
              (Printf.sprintf "%d\t%d" (symbol "function" fn) (symbol "binding" resource))
              (rows relation)
          in
          ensure (actual "MayWrite" "main" "left") "borrowed formal write omitted actual slice";
          ensure (actual "MayRead" "main" "right") "borrowed formal read omitted actual slice";
          ensure
            (not (actual "MayWrite" "main" "right"))
            "borrowed write footprint spread across sibling"));
  with_file ".l" (fun file ->
      write file "fn use(b:borrow Buffer[Nat]) returns (r:Nat) do return bufferLength(b) end";
      let status, _, errors = execute "../bin/main.exe" [ "run"; file; "--entry"; "use" ] in
      ensure
        (status = Unix.WEXITED 1
        && String.ends_with ~suffix:"entry borrowed resources must be supplied by an L owner\n"
             errors)
        "CLI borrowed entry was admitted");
  Printf.printf "%d borrowed-parameter, anti-alias, owner, unwind, and native checks passed\n"
    !checks
