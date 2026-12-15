open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"borrowed-contracts.l" source
  with Diagnostic.Error (_, message) as error ->
    Printf.eprintf "%s\n%s\n%!" message source;
    raise error

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-borrowed-contracts-" suffix in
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
          (status, read output, read errors)))

let good =
  [
    "fun reserve(b:borrow Buffer[Nat],n:Nat) ensures bufferValues(b)==old(bufferValues(b)) ensures \
     bufferCapacity(b)>=n ensures bufferCapacity(b)>=old(bufferCapacity(b)) do bufferReserve(b,n) \
     end";
    "fun append[n:Nat](b:borrow Buffer[Nat],xs:Array[Nat,n]) => (ok:Bool) ensures ok implies \
     bufferValues(b)==concat(old(bufferValues(b)),xs) ensures not ok implies \
     bufferValues(b)==old(bufferValues(b)) ensures bufferCapacity(b)==old(bufferCapacity(b)) do \
     return tryAppend(b,xs) end";
    "fun put(xs:borrow MutSlice[Nat],i:Nat,x:Nat) requires i<viewLength(xs) ensures \
     values(xs)==update(old(values(xs)),i,x) ensures viewLength(xs)==old(viewLength(xs)) do \
     viewWrite(xs,i,x) end";
    "fun observe(xs:borrow MutSlice[Nat],i:Nat) => (r:Nat) requires i<viewLength(xs) ensures \
     r==old(xs[i]) ensures values(xs)==old(values(xs)) do return xs[i] end";
    "fun snapshot(b:borrow Buffer[Nat]) => (r:Bytes) ensures r==old(bufferValues(b)) ensures \
     bufferValues(b)==old(bufferValues(b)) do return bufferValues(b) end";
    "fun keep(b:borrow Buffer[Nat]) ensures bufferValues(b)==old(bufferValues(b)) do end fun \
     forward(b:borrow Buffer[Nat]) ensures bufferValues(b)==old(bufferValues(b)) do keep(b) end";
    "fun set(xs:borrow MutSlice[Nat]) ensures values(xs)==update(old(values(xs)),0,17) requires \
     viewLength(xs)>0 do viewWrite(xs,0,17) end fun main() => (r:Array[Nat,3]) ensures r==[3,17,11] \
     do var xs:Array[Nat,3]=[3,7,11] borrow splitMut(xs,1) as (left,right) do set(right) assert \
     values(left)==[3] end return xs end";
    "fun change(b:borrow Buffer[Nat]) do let ok=tryAppend(b,[11]) end fun main() => (r:Array[Nat,1]) \
     ensures r==[7] do buffer a:Nat capacity 1 do buffer b:Nat capacity 1 do assert \
     tryAppend(a,[7]) change(b) return bufferValues(a) end end end";
    "fun change(xs:borrow MutSlice[Nat]) do fill(xs,17) end fun main() => (r:Array[Nat,1]) ensures \
     r==[3] do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow splitMutChecked(b,1) as \
     (left,right) do change(right) return values(left) end end end";
    "fun change(xs:borrow MutSlice[Nat]) do fill(xs,17) end fun frame[n:Nat](input:Array[Nat,n],k:Nat) \
     requires k<=n do buffer b:Nat capacity n do assert tryAppend(b,input) borrow \
     splitMutChecked(b,k) as (left,right) do let saved=values(left) change(right) assert \
     values(left)==saved end end end";
    "fun empty(xs:borrow MutSlice[Nat]) ensures values(xs)==old(values(xs)) requires \
     viewLength(xs)==0 do fill(xs,17) end";
    "fun append(b:borrow Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures \
     bufferLength(b)==old(bufferLength(b))+1 ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[11]) ensures \
     bufferCapacity(b)==old(bufferCapacity(b)) do assert tryAppend(b,[11]) end fun forward(b:borrow \
     Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[11]) ensures \
     bufferCapacity(b)==old(bufferCapacity(b)) do append(b) end fun main() => (r:Array[Nat,2]) \
     ensures r==[11,11] do buffer b:Nat capacity 2 do forward(b) forward(b) return bufferValues(b) \
     end end";
    "fun before(b:borrow Buffer[Nat]) => (r:Nat) ensures r==old(bufferLength(b)) ensures \
     bufferValues(b)==old(bufferValues(b)) ensures bufferCapacity(b)==old(bufferCapacity(b)) do \
     return bufferLength(b) end fun main() => (r:(Nat,Nat)) ensures r==(0,1) do buffer b:Nat \
     capacity 1 do return (before(b),(tryAppend(b,[7]),bufferLength(b)).1) end end";
    "fun first(xs:borrow MutSlice[Nat],ignored:Nat) => (r:Nat) requires viewLength(xs)>0 \
     ensures r==old(xs[0]) do return xs[0] end fun main() => (r:Nat) ensures r==17 do buffer \
     b:Nat capacity 1 do assert tryAppend(b,[3]) let ignored:Nat=0 borrow bufferView(b) as view do \
     return first(view,(viewWrite(view,0,17),ignored).1) end end end";
    "fun move(a:borrow Buffer[Nat],b:borrow Buffer[Nat]) requires \
     bufferLength(a)+bufferLength(b)<=bufferCapacity(b) ensures \
     bufferValues(a)==old(bufferValues(a)) ensures \
     bufferValues(b)==concat(old(bufferValues(b)),old(bufferValues(a))) do assert \
     tryAppend(b,bufferValues(a)) end fun main() => (r:(Array[Nat,2],Array[Nat,3])) ensures \
     r==([3,7],[11,3,7]) do buffer a:Nat capacity 2 do buffer b:Nat capacity 3 do assert \
     tryAppend(a,[3,7]) assert tryAppend(b,[11]) move(a,b) return \
     (bufferValues(a),bufferValues(b)) end end end";
    "fun swap(a:borrow MutSlice[Nat],b:borrow MutSlice[Nat]) requires viewLength(a)>0 requires \
     viewLength(b)>0 ensures values(a)==update(old(values(a)),0,old(b[0])) ensures \
     values(b)==update(old(values(b)),0,old(a[0])) do let x=a[0] let y=b[0] viewWrite(a,0,y) \
     viewWrite(b,0,x) end fun main() => (r:Array[Nat,3]) ensures r==[7,3,11] do var \
     xs:Array[Nat,3]=[3,7,11] borrow splitMut(xs,1) as (a,b) do swap(a,b) end return xs end";
    "fun nonempty(b:borrow Buffer[Nat]) requires bufferLength(b)>0 do end fun main() do buffer b:Nat \
     capacity 0 do if false then nonempty(b) end end end";
    "fun three(b:borrow Buffer[Nat]) requires bufferLength(b)==0 ensures bufferLength(b)==3 ensures \
     bufferCapacity(b)>=old(bufferCapacity(b)) do bufferReserve(b,3) var i:Nat=0 while i<3 \
     invariant i<=3 invariant bufferLength(b)==i invariant bufferCapacity(b)>=3 invariant \
     bufferCapacity(b)>=old(bufferCapacity(b)) do assert tryAppend(b,[7]) i:=i+1 end end";
  ]

let bad =
  [
    "fun wrong(b:borrow Buffer[Nat]) ensures bufferLength(b)==old(bufferLength(b)) requires \
     bufferLength(b)<bufferCapacity(b) do assert tryAppend(b,[7]) end";
    "fun wrong(b:borrow Buffer[Nat]) ensures bufferCapacity(b)==old(bufferCapacity(b)) requires \
     bufferCapacity(b)<7 do bufferReserve(b,7) end";
    "fun wrong(xs:borrow MutSlice[Nat]) ensures values(xs)==old(values(xs)) requires \
     viewLength(xs)>0 requires xs[0]!=17 do viewWrite(xs,0,17) end";
    "fun wrong(b:borrow Buffer[Nat]) ensures false do end";
    "fun wrong(xs:borrow MutSlice[Nat]) ensures old(xs[0])==old(xs[0]) do end";
    "fun wrong(xs:borrow MutSlice[Nat]) ensures size(update(old(values(xs)),viewLength(xs),7)) \
     ==viewLength(xs) do end";
    "fun wrong(b:borrow Buffer[Nat]) requires bufferLength(b)==0 ensures \
     old(bufferValues(b)[0])==old(bufferValues(b)[0]) do bufferReserve(b,1) assert \
     tryAppend(b,[7]) end";
    "fun wrong(xs:borrow MutSlice[Nat]) do let one=handle c:Reader[Nat] in perform c.get() with \
     return x=>x get() resume k=>resume k((fill(xs,17),viewLength(xs)).1) end let saved=values(xs) \
     let two=handle c:Reader[Nat] in perform c.get() with return x=>x get() resume k=>resume \
     k((fill(xs,19),viewLength(xs)).1) end assert values(xs)==saved end";
    "fun wrong(b:borrow Buffer[Nat]) ensures bufferLength(b)==0 do end fun main() => (r:Nat) \
     ensures r==0 do buffer b:Nat capacity 1 do assert tryAppend(b,[7]) wrong(b) return \
     bufferLength(b) end end";
    "fun change(b:borrow Buffer[Nat]) do let ok=tryAppend(b,[7]) end fun main() => (r:Nat) \
     ensures r==0 do buffer b:Nat capacity 1 do change(b) return bufferLength(b) end end";
    "fun change(xs:borrow MutSlice[Nat]) do fill(xs,17) end fun main() => (r:Array[Nat,1]) ensures \
     r==[7] do buffer b:Nat capacity 1 do assert tryAppend(b,[7]) borrow bufferView(b) as view do \
     change(view) end return bufferValues(b) end end";
    "fun wrong(b:borrow Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures \
     bufferLength(b)==old(bufferLength(b))+1 do assert tryAppend(b,[7]) end fun caller(b:borrow \
     Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures \
     bufferLength(b)==old(bufferLength(b)) do wrong(b) end";
  ]

let inadmissible =
  [
    "fun first(xs:borrow MutSlice[Nat]) => (r:Nat) requires viewLength(xs)>0 do return xs[0] \
     end fun main() => (r:Nat) do buffer b:Nat capacity 0 do borrow bufferView(b) as v do \
     return first(v) end end end";
    "fun empty(b:borrow Buffer[Nat]) requires bufferLength(b)==0 do end fun main() do buffer b:Nat \
     capacity 1 do assert bufferLength(b)==0 assert tryAppend(b,[7]) empty(b) end end";
    "fun append(b:borrow Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures \
     bufferValues(b)==concat(old(bufferValues(b)),[7]) ensures \
     bufferCapacity(b)==old(bufferCapacity(b)) do assert tryAppend(b,[7]) end fun main() do buffer \
     b:Nat capacity 1 do append(b) append(b) end end";
    "fun read(xs:borrow MutSlice[Nat]) requires xs[0]==xs[0] do end fun main() do buffer b:Nat \
     capacity 0 do borrow bufferView(b) as v do read(v) end end end";
    "fun empty(b:borrow Buffer[Nat]) requires bufferLength(b)==0 do end fun caller(b:borrow \
     Buffer[Nat]) requires bufferLength(b)==0 do bufferReserve(b,1) assert tryAppend(b,[7]) \
     empty(b) end";
    "fun put(xs:borrow MutSlice[Nat],i:Nat) requires i<viewLength(xs) do viewWrite(xs,i,7) end fun \
     main() do buffer b:Nat capacity 3 do assert tryAppend(b,[3,7,11]) borrow bufferView(b) as v \
     do put(v,3) end end end";
  ]

let () =
  List.iter
    (fun source ->
      let p = checked source in
      let report = Prove.run p in
      if not (Prove.success report) then
        List.iter
          (fun (e : Prove.evidence) ->
            if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
          report.goals;
      ensure (Prove.success report) source;
      ignore (Prove.admit p))
    good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Prove.admit (checked source));
           false
         with Diagnostic.Error _ -> true)
        ("state precondition admitted: " ^ source))
    inadmissible;
  ensure
    (try
       ignore
         (Elaborate.parse_and_check ~file:"specification-mutation.l"
            "fun bad(xs:borrow MutSlice[Nat]) ensures (fill(xs,17),true).1 do end");
       false
     with Diagnostic.Error (_, message) -> message = "view writes need an execution state")
    "fill accepted in a specification";
  with_file ".l" (fun source ->
      write source (List.nth inadmissible 2);
      with_file "" (fun executable ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"has an unproved precondition; execution rejected\n"
                     errors)
                "CLI state admission differs by command")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; executable ];
              [ "build"; source; "--development"; "-o"; executable ];
            ]));
  let example = checked (read "../examples/borrowed_contracts.l") in
  let report = Prove.run example in
  ensure (Prove.success report) "borrowed-contract example proof";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "borrowed-state replay";
  let stale_record =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-15" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example stale_record)) "old state rules replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         List.mem "contract:put" e.dependencies && List.mem "contract:appendOne" e.dependencies)
       report.goals)
    "state contract dependencies missing";
  let admitted = Prove.admit example in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "[3,17,11,23]"
    | _ -> false)
    "example interpreter";
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true admitted
        ~entry:"main";
      let status, output, errors = execute executable [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "[3,17,11,23]" && errors = "")
        "state contract native comparison");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "state.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun path -> if Sys.file_exists path then Sys.remove path)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module State signature fun add(b:borrow Buffer[Nat],x:Nat) requires \
             bufferLength(b)<bufferCapacity(b) ensures \
             bufferValues(b)==concat(old(bufferValues(b)),[x]) ensures \
             bufferCapacity(b)==old(bufferCapacity(b)) end fun add(output:borrow \
             Buffer[Nat],value:Nat) requires bufferLength(output)<bufferCapacity(output) ensures \
             bufferValues(output)==concat(old(bufferValues(output)),[value]) ensures \
             bufferCapacity(output)==old(bufferCapacity(output)) do assert \
             tryAppend(output,[value]) end";
          write application
            "import \"state.l\" as S fun main() => (r:Array[Nat,1]) ensures r==[7] do buffer b:Nat \
             capacity 1 do S::add(b,7) return bufferValues(b) end end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          let report = Prove.run program in
          ensure (Prove.success report) "renamed module state contracts";
          let record = Prove.json program report in
          ensure (Prove.replay program record) "module state replay";
          with_file "" (fun executable ->
              Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true
                (Prove.admit program) ~entry:"main";
              let status, output, errors = execute executable [] in
              ensure
                (status = Unix.WEXITED 0 && String.trim output = "[7]" && errors = "")
                "module state native result");
          write library
            "module State signature fun add(b:borrow Buffer[Nat],x:Nat) requires \
             bufferLength(b)<bufferCapacity(b) ensures \
             bufferValues(b)==concat(old(bufferValues(b)),[x]) ensures \
             bufferCapacity(b)==old(bufferCapacity(b)) end fun add(output:borrow \
             Buffer[Nat],value:Nat) requires bufferLength(output)<bufferCapacity(output) ensures \
             bufferValues(output)==concat(old(bufferValues(output)),[value]) ensures \
             bufferCapacity(output)==old(bufferCapacity(output)) do end";
          let changed = L_language.Modules.load ~file:application |> Elaborate.check in
          let changed_report = Prove.run changed in
          ensure
            (List.exists
               (fun (e : Prove.evidence) -> e.subject = "main" && not (Prove.proved e))
               changed_report.goals)
            "unproved exported resource contract reached caller";
          ensure (not (Prove.replay changed record)) "changed module state contract replayed"));
  let model =
    checked
      "fun put(xs:borrow MutSlice[Nat],i:Nat,x:Nat) requires i<viewLength(xs) ensures \
       values(xs)==update(old(values(xs)),i,x) do viewWrite(xs,i,x) end"
  in
  ensure (Prove.success (Prove.run model)) "independent update model contract";
  let admitted = Prove.admit model in
  let random = Random.State.make [| 2026; 12; 10; 83 |] in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  for _ = 1 to 120 do
    let n = 1 + Random.State.int random 9 in
    let lo = Random.State.int random n in
    let hi = lo + 1 + Random.State.int random (n - lo) in
    let index = Random.State.int random (hi - lo) in
    let input = Array.init n (fun i -> nat ((2 * i) + 3)) in
    let expected = Array.copy input in
    expected.(lo + index) <- nat 31;
    let slice = Interpret.Slice { storage = input; lo; hi; resource = 1; active = true } in
    ensure
      (match Interpret.run admitted ~entry:"put" [ slice; nat index; nat 31 ] with
      | Ok Interpret.Unit -> true
      | _ -> false)
      "independent slice model execution";
    ensure (Array.for_all2 Interpret.equal input expected) "relative write or frame mismatch"
  done;
  Printf.printf "%d borrowed-state contract, admission, frame, replay, and native checks passed\n"
    !checks
