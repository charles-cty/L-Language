open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"content-loops.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-content-loops-" suffix in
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

let interpreted ?(limits = Interpret.default_limits) program =
  match Interpret.run ~limits program ~entry:"main" [] with
  | Ok value -> Ok (Interpret.display value)
  | Error error -> Error error.message

let native ?(limits = Interpret.default_limits) program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true ~limits
        program ~entry:"main";
      match execute executable [] with
      | Unix.WEXITED 0, out, "" -> Ok out
      | Unix.WEXITED 2, "", err -> Error err
      | _, out, err -> failwith ("native content loop: " ^ out ^ err))

let matches expected actual =
  match (expected, actual) with
  | Ok a, Ok b -> a = b
  | Error prefix, Error message -> String.starts_with ~prefix message
  | _ -> false

let good =
  [
    "fun nested(x:Bytes,y:Bytes,n:Nat) => (r:Nat) requires (x==y and y==iota(n)) and n>0 \
     ensures r==n-1 do return x[n-1] end";
    "fun empty(x:Bytes) => (r:Nat) requires x==iota(0) ensures r==0 do return size(x) end";
    "fun partial[n:Nat](input:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<=n ensures \
     size(drop(k,input))==n-k do return input end";
    "fun frames[m:Nat,n:Nat](xs:Array[Nat,m,n],ys:Array[Nat,2,3]) => (r:Nat) requires xs==ys ensures m==2 \
     and n==3 do return m end";
    "fun chain(x:Bytes,y:Bytes,n:Nat) => (r:Bytes) requires x==y requires y==iota(n) ensures \
     r==iota(n) do return x end";
    "fun reversed(x:Bytes,y:Bytes,n:Nat) => (r:Bytes) requires iota(n)==y requires y==x \
     ensures r==iota(n) do return x end";
    "fun length(b:borrow Buffer[Nat],n:Nat) => (r:Nat) requires bufferValues(b)==iota(n) \
     ensures r==n do return bufferLength(b) end";
    "fun append(b:borrow Buffer[Nat],n:Nat) requires bufferValues(b)==iota(n) requires \
     n<bufferCapacity(b) ensures bufferValues(b)==iota(n+1) do assert tryAppend(b,[n]) end";
    "fun replace(b:borrow Buffer[Nat],n:Nat) requires bufferValues(b)==iota(n) ensures \
     bufferValues(b)==iota(n) do bufferReserve(b,n+1) end";
    "fun step[n:Nat](input:Array[Nat,n],k:Nat) => exists j:Nat. (r:Array[Nat,j]) requires k<=n ensures \
     j==k ensures r==take(k,input) do return take(k,input) end";
    "theorem extend(n:Nat):concat(iota(n),[n])==iota(n+1) proof show \
     concat(iota(n),[n])==iota(n+1) by reflexivity end";
    "theorem prefix[n:Nat](input:Array[I64,n],k:Nat):k<n implies \
     concat(take(k,input),[input[k]])==take(k+1,input) proof assume k<n show \
     concat(take(k,input),[input[k]])==take(k+1,input) by arithmetic end";
    "fun snapshots(n:Nat) => (r:Bytes) ensures r==iota(n) do buffer b:Nat capacity n do var \
     i:Nat=0 while i<n invariant i<=n invariant bufferCapacity(b)==n invariant \
     bufferValues(b)==iota(i) do let saved=bufferValues(b) assert saved==iota(i) assert \
     tryAppend(b,[i]) assert saved==iota(i) i:=i+1 end return bufferValues(b) end end";
    "fun throughMatch(n:Nat) => (r:Bytes) ensures r==iota(n) do buffer b:Nat capacity n do var \
     i:Nat=0 while i<n invariant i<=n invariant bufferCapacity(b)==n invariant \
     bufferValues(b)==iota(i) do let input:Result[Nat,Nat]=Ok(i) assert match input with \
     Ok(value)=>tryAppend(b,[value]) Err(value)=>false end i:=i+1 end return bufferValues(b) end \
     end";
    "fun fail[e:Fail[Nat]](n:Nat,b:borrow Buffer[Nat]) effects {e} requires \
     bufferValues(b)==iota(n) requires n<bufferCapacity(b) ensures false fails error:Nat ensures \
     bufferValues(b)==iota(n+1) and error==n do assert tryAppend(b,[n]) perform e.fail(n) end";
    "fun cycle(x:Bytes,y:Bytes) => (r:Bytes) requires x==y requires y==x ensures r==y do \
     return x end";
  ]

let bad =
  [
    "fun noPremise(x:Bytes,y:Bytes,n:Nat) => (r:Bytes) requires x==y or y==iota(n) ensures \
     r==iota(n) do return x end";
    "fun wrongPrefix[n:Nat](input:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<n ensures \
     concat(take(k,input),[input[0]])==take(k+1,input) do return input end";
    "fun unsafePrefix[n:Nat](input:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<=n ensures \
     concat(take(k,input),[input[k]])==take(k+1,input) do return input end";
    "fun shrink(b:borrow Buffer[Nat],n:Nat) requires bufferValues(b)==iota(n) ensures \
     bufferLength(b)==n+1 do bufferReserve(b,n+1) end";
    "fun wrong(n:Nat) => (r:Bytes) ensures r==iota(n) do buffer b:Nat capacity n do var \
     i:Nat=0 while i<n invariant i<=n invariant bufferCapacity(b)==n invariant \
     bufferValues(b)==iota(i) do assert tryAppend(b,[i+1]) i:=i+1 end return bufferValues(b) end \
     end";
    "fun wrong(n:Nat) => (r:Bytes) ensures r==iota(n) do buffer b:Nat capacity n do var \
     i:Nat=0 while i<n invariant i<=n invariant bufferCapacity(b)==n invariant \
     bufferValues(b)==iota(i) do assert tryAppend(b,[i]) i:=i+2 end return bufferValues(b) end end";
    "fun uninitialized(n:Nat) => (r:Bytes) ensures r==iota(n) do buffer b:Nat capacity n do \
     var i:Nat=1 while i<n invariant i<=n invariant bufferCapacity(b)==n invariant \
     bufferValues(b)==iota(i) do assert tryAppend(b,[i]) i:=i+1 end return bufferValues(b) end end";
    "fun stale(b:borrow Buffer[Nat],n:Nat) requires bufferValues(b)==iota(n) ensures \
     bufferValues(b)==iota(n) do tryAppend(b,[n]) end";
    "fun alias(x:Bytes,y:Bytes) => (r:Bytes) requires x==y requires y==x ensures r==[0] do \
     return x end";
    "fun conditional(x:Bytes,n:Nat) => (r:Bytes) requires n==0 implies x==iota(n) ensures \
     r==iota(n) do return x end";
    "fun domain(n:Nat) => (r:Bytes) ensures r==iota(n/0) do return iota(n) end";
    "fun bounds(x:Bytes) => (r:Nat) requires x==iota(0) ensures r==x[0]-x[0] do return 0 end";
    "fun oldState(b:borrow Buffer[Nat],n:Nat) requires bufferValues(b)==iota(n) requires \
     n<bufferCapacity(b) ensures old(bufferValues(b))==iota(n+1) do assert tryAppend(b,[n]) end";
    "fun wrongPrefix[n:Nat](input:Array[I64,n],k:Nat) => (r:Array[I64,n]) requires k<n ensures \
     concat(take(k,input),[input[k]+1])==take(k+1,input) do return input end";
  ]

let () =
  List.iteri
    (fun index source ->
      let program = checked source in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "content positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report))))
    good;
  List.iteri
    (fun index source ->
      let program = checked source in
      ensure
        (not (Prove.success (Prove.run program)))
        (Printf.sprintf "proved wrong content loop %d" index))
    bad;
  let example = read "../examples/content_loops.l" |> checked in
  let report = Prove.run example in
  ensure (Prove.success report) "content loops example proof";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "content loops proof replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-23" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example old)) "content loop old rules replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) -> List.mem "trusted array equality rules" e.dependencies)
       report.goals)
    "array equality proof dependency omitted";
  let admitted = Prove.admit example in
  ensure (matches (Ok "([0,1,2,3],[19,-7,23,5])") (interpreted admitted)) "content loop interpreter";
  ensure (matches (Ok "([0,1,2,3],[19,-7,23,5])") (native admitted)) "content loop sanitized native";
  List.iter
    (fun (source, expected) ->
      let program = checked source |> Prove.admit in
      ensure
        (matches (Ok expected) (interpreted program))
        "content loop empty/singleton interpreter";
      ensure (matches (Ok expected) (native program)) "content loop empty/singleton native")
    [
      ( "fun main() => (r:Bytes) do buffer output:Nat capacity 0 do var i:Nat=0 while i<0 \
         invariant i<=0 invariant bufferValues(output)==iota(i) invariant \
         bufferCapacity(output)==0 do assert tryAppend(output,[i]) i:=i+1 end return \
         bufferValues(output) end end",
        "[]" );
      ( "fun main() => (r:Bytes) do buffer output:Nat capacity 1 do var i:Nat=0 while i<1 \
         invariant i<=1 invariant bufferValues(output)==iota(i) invariant \
         bufferCapacity(output)==1 do assert tryAppend(output,[i]) i:=i+1 end return \
         bufferValues(output) end end",
        "[0]" );
    ];
  let budget =
    checked
      "fun main() => (r:Array[Nat,1]) do buffer output:Nat capacity 1 do var i:Nat=0 while i<1 \
       invariant i<=1 invariant bufferValues(output)==iota(i) invariant bufferCapacity(output)==1 \
       do assert tryAppend(output,[i]) i:=i+1 end return bufferValues(output) end end"
    |> Prove.admit
  in
  List.iter
    (fun elements ->
      let limits = { Interpret.default_limits with elements } in
      let expected = if elements = 2 then Error "ResourceExhausted" else Ok "[0]" in
      ensure
        (matches expected (interpreted ~limits budget))
        "content loop element budget interpreter";
      ensure (matches expected (native ~limits budget)) "content loop element budget native")
    [ 2; 3 ];
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n)
  and i64 n = Interpret.Num (Syntax.I64, Z.of_int n) in
  let random = Random.State.make [| 0x434f4e54; 0x454e54 |] in
  for n = 0 to 48 do
    let values = Array.init n (fun _ -> i64 (Random.State.int random 401 - 200)) in
    List.iter
      (fun (entry, args, expected) ->
        match Interpret.run admitted ~entry args with
        | Ok actual ->
            ensure (Interpret.equal actual expected) ("independent content model " ^ entry)
        | Error error -> failwith error.message)
      [
        ("sequence", [ nat n ], Interpret.Vector (Array.init n nat));
        ("copy", [ Interpret.Vector values ], Interpret.Vector values);
      ]
  done;
  let slices =
    checked
      "fun copySlice(xs:borrow MutSlice[Nat]) => exists k:Nat.(r:Array[Nat,k]) ensures \
       r==old(values(xs)) ensures values(xs)==old(values(xs)) do let n=viewLength(xs) buffer b:Nat \
       capacity n do var i:Nat=0 while i<n invariant i<=n invariant \
       bufferValues(b)==take(i,values(xs)) invariant values(xs)==old(values(xs)) invariant \
       bufferCapacity(b)==n do assert tryAppend(b,[xs[i]]) i:=i+1 end return bufferValues(b) end \
       end fun main() => (r:Array[Nat,3]) do var xs:Array[Nat,3]=[19,7,23] borrow splitMut(xs,0) as \
       (left,right) do return copySlice(right) end end"
  in
  ensure (Prove.success (Prove.run slices)) "borrowed slice content loop";
  let slices = Prove.admit slices in
  ensure (matches (Ok "[19,7,23]") (interpreted slices)) "borrowed slice loop interpreter";
  ensure (matches (Ok "[19,7,23]") (native slices)) "borrowed slice loop native";
  let unsafe =
    checked
      "fun main() do buffer b:Nat capacity 2 do var i:Nat=0 while i<2 invariant i<=2 invariant \
       bufferCapacity(b)==2 invariant bufferValues(b)==iota(i) do assert tryAppend(b,[i+1]) i:=i+1 \
       have bufferValues(b)==iota(i) by reflexivity end end end"
  in
  ensure
    (try
       ignore (Prove.admit unsafe);
       false
     with Diagnostic.Error _ -> true)
    "false content invariant admitted erased claim";
  with_file ".l" (fun path ->
      write path (read "../examples/content_loops.l");
      let status, _, _ = execute "../bin/main.exe" [ "check"; path ] in
      ensure (status = Unix.WEXITED 0) "content loop CLI admission");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "sequence.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module S signature fun sequence(n:Nat) => exists k:Nat.(r:Array[Nat,k]) ensures k==n \
             ensures r==iota(n) end fun sequence(count:Nat) => exists \
             length:Nat.(result:Array[Nat,length]) do buffer b:Nat capacity count do var i:Nat=0 while \
             i<count invariant i<=count invariant bufferCapacity(b)==count invariant \
             bufferValues(b)==iota(i) do assert tryAppend(b,[i]) i:=i+1 end return bufferValues(b) \
             end end";
          write application
            "import \"sequence.l\" as S fun main() => (r:Array[Nat,3]) ensures r==[0,1,2] do return \
             S::sequence(3) end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "opaque module content contract";
          let program = Prove.admit program in
          ensure (matches (Ok "[0,1,2]") (interpreted program)) "module content loop interpreter";
          ensure (matches (Ok "[0,1,2]") (native program)) "module content loop native"));
  Printf.printf "%d content-loop, array equality, state, model, and native checks passed\n" !checks
