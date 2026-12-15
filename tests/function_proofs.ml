open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"function-proofs.l" source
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
  let path = Temp.file "l-function-proof-" suffix in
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
    "fun reserve(b:borrow Buffer[Nat])ensures bufferValues(b)==old(bufferValues(b)) do var i:Nat=0 \
     while i<2 do bufferReserve(b,i) i:=i+1 end end";
    "fun sizeAfterAppend(b:borrow Buffer[Nat])ensures bufferCapacity(b)==old(bufferCapacity(b)) do \
     var i:Nat=0 while i<2 do let ok=tryAppend(b,[i]) i:=i+1 end end";
    "fun frame(b:borrow Buffer[Nat], other:borrow Buffer[Nat]) ensures \
     bufferValues(b)==old(bufferValues(b)) and bufferCapacity(b)==old(bufferCapacity(b)) do var \
     i:Nat=0 while i<3 do bufferReserve(other, i) i:=i+1 end end";
    "fun frame(s:borrow MutSlice[Nat]) ensures values(s)==old(values(s)) do var i:Nat=0 while i<2 \
     do i:=i+1 end end";
    "fun select[n:Nat,m:Nat](x:Array[I64,n], ids:Array[Nat,m]) => (r:Array[I64,m])ensures size(r)==m do return \
     x[ids] end";
    "fun need(i:Nat)requires i==1 do end fun main()do var i:Nat=0 while i<1 invariant i<=1 do i:=i+1 \
     end need(i) end";
    "fun checkOld(b:borrow Buffer[Nat])requires bufferLength(b)==0 do have \
     bufferLength(b)==old(bufferLength(b))by arithmetic end";
    "fun clear(xs:borrow MutSlice[Nat])ensures forall i in iota(viewLength(xs)). xs[i]==0 do \
     fill(xs,0) have forall i in iota(viewLength(xs)). xs[i]==0 by arithmetic end";
    "fun preserved() => (r:Nat)ensures r==3 do var i:Nat=0 while i<3 invariant i<=3 do have i<3 \
     by arithmetic i:=i+1 end return i end";
    "fun slice() => (r:Array[Nat,3])ensures r==[0,7,11]do var input:Array[Nat,3]=[3,7,11] have \
     size(input)>=1 by arithmetic borrow splitMut(input,1)as(left,right)do fill(left,0)end return \
     input end";
    "theorem same[n:Nat](x:Array[Nat,n]):x==x proof show x==x by reflexivity end fun snap(output:borrow \
     Buffer[Nat])ensures bufferValues(output)==old(bufferValues(output))do have \
     bufferValues(output)==bufferValues(output)by same(bufferValues(output))end";
    "theorem nonnegative(x:Nat):x>=0 proof show x>=0 by arithmetic end fun use(x:Nat) => \
     (r:Nat) ensures r>=0 do have x>=0 by nonnegative(x) return x end";
    "theorem bound(n:Nat):n+1>n proof show n+1>n by arithmetic end fun use(n:Nat) => (r:Nat) \
     ensures r>n do have n+1>n by bound return n+1 end";
    "theorem shape[n:Nat](x:Array[Nat,n]):size(x)==n proof show size(x)==n by arithmetic end fun \
     use[n:Nat](x:Array[Nat,n]) => (r:Nat) ensures r==n do have size(x)==n by shape(x) return \
     size(x) end";
    "theorem point[n:Nat](x:Array[Nat,n]):forall i in iota(n). x[i]>=0 proof show forall i in iota(n). \
     x[i]>=0 by arithmetic end fun use[n:Nat](x:Array[Nat,n],i:Nat) => (r:Nat) requires i<n ensures \
     r>=0 do have forall j in iota(n). x[j]>=0 by point(x) return x[i] end";
    "theorem ext[n:Nat](x:Array[Nat,n]):x+x==2*x proof show x+x==2*x by arithmetic end fun \
     use[n:Nat](x:Array[Nat,n]) => (r:Array[Nat,n]) ensures r==2*x do have x+x==2*x by ext(x) return 2*x \
     end";
    "theorem unchanged(x:Nat):x==x proof show x==x by reflexivity end fun use(x:Nat) => \
     (r:Nat) ensures r==x do let y=x have y==y by unchanged(y) return y end";
    "theorem nested(x:Nat):x>=0 proof show x>=0 by arithmetic end fun use(x:Nat) => (r:Nat) \
     ensures r>=0 do if x>0 then have x>=0 by nested(x) else have x>=0 by arithmetic end return x \
     end";
    "theorem unchangedArray[n:Nat](x:Array[Nat,n]):x==x proof show x==x by reflexivity end fun \
     use[n:Nat](x:Array[Nat,n]) => (r:Array[Nat,n]) ensures r==x do buffer b:Nat capacity n do assert \
     tryAppend(b,x) have x==x by unchangedArray(x) return bufferValues(b) end end";
    "theorem positive(x:Integer):x>=0 implies x+1>0 proof assume x>=0 show x+1>0 by arithmetic end \
     fun use(x:Integer) => (r:Bool) do have x>=0 implies x+1>0 by positive(x) return x>=0 \
     implies x+1>0 end";
  ]

let bad =
  [
    {|fun wrong(b:borrow Buffer[Nat]) ensures bufferCapacity(b)==old(bufferCapacity(b)) do
    var i:Nat=0
    while i<1 do
        let value:()=handle s:Reader[()] in perform s.get() with
            return x=>x
            get() resume k=>resume k(bufferReserve(b,10))
        end
        i:=i+1
    end
end
|};
    "fun wrong[n:Nat,m:Nat,k:Nat](x:Array[I64,n],ids:Array[Nat,m,k]) => (r:Array[I64,m,k])ensures \
     shape(r)==[k,m]do return x[ids] end";
    "fun wrong(s:borrow MutSlice[Nat])ensures values(s)==old(values(s))do borrow \
     splitMutChecked(s,1)as(a,b)do var i:Nat=0 while i<1 do fill(a,1) i:=i+1 end end end";
    "fun wrong() => (r:Array[Nat,3])ensures r==[2,3,5]do var xs:Array[Nat,3]=[2,3,5] borrow \
     splitMut(xs,1)as(a,b)do var i:Nat=0 while i<1 do fill(a,1) i:=i+1 end end return xs end";
    "fun wrong() => (r:Bool)ensures r do let xs:Array[I64,2]=[3,7] let a=map(fun(v:I64)=>true,xs) \
     return a[[0]]==a[[0,1]] end";
    "fun wrong(b:borrow Buffer[Nat])ensures bufferCapacity(b)==old(bufferCapacity(b)) do var \
     i:Nat=0 while i<1 do bufferReserve(b,10) i:=i+1 end end";
    "fun wrong(s:borrow MutSlice[Nat]) ensures values(s)==old(values(s)) do var i:Nat=0 while i<1 \
     do fill(s,3) i:=i+1 end end";
    "theorem wrong(x:Nat):x>0 proof show x>0 by arithmetic end fun use(x:Nat) do have x>0 by \
     wrong(x) end";
    "theorem wrong(x:Nat):x==x proof show x==x by reflexivity end fun use(x:Nat) ensures false do \
     have x==x by wrong(x) end";
    "theorem wrong[n:Nat](x:Array[Nat,n]):x+x==2*x proof show x+x==2*x by arithmetic end fun \
     use[n:Nat](x:Array[Nat,n],i:Nat) => (r:Nat) requires i<n do have x[i+1]==x[i+1] by wrong(x) \
     return x[i] end";
    "theorem wrong(x:Nat):x>=0 proof show x>=0 by arithmetic end fun use(x:Nat) do have x>=0 by \
     wrong(x) have false by arithmetic end";
    "theorem wrong(x:I64):x+1>x proof show x+1>x by arithmetic end fun use(x:I64) do have x+1>x by \
     wrong(x) end";
    "theorem wrong[n:Nat](x:Array[Nat,n]):forall i in iota(n). x[i]>=0 proof show forall i in iota(n). \
     x[i]>=0 by arithmetic end fun use[n:Nat](x:Array[Nat,n]) do have forall i in iota(n+1). x[i]==x[i] \
     by wrong(x) end";
    "theorem wrong(x:Nat):x==x proof show x==x by reflexivity end fun use(x:Nat) do have x+1==x by \
     wrong end";
  ]

let unsafe_proofs =
  [
    "fun need(i:Nat) => (ok:Bool)requires i==0 do return true end fun main()requires need(1)do end";
    "fun main()do var i:Nat=0 while i<1 invariant i==0 do i:=i+1 end have i==0 by arithmetic end";
    "fun main() do have false by arithmetic end";
    "fun main() do var n:Nat=0 have n==0 by arithmetic n:=1 have n==0 by arithmetic end";
    "fun main() do var n:Nat=0 while n<1 invariant false do have false by arithmetic n:=1 end end";
    "fun main() do buffer b:Nat capacity 1 do have bufferLength(b)==0 by arithmetic assert \
     tryAppend(b,[7]) have bufferLength(b)==0 by arithmetic end end";
    "fun main() do buffer b:Nat capacity 2 do assert tryAppend(b,[3,7]) borrow bufferView(b)as view \
     do have values(view)==[3,7] by arithmetic fill(view,17) have values(view)==[3,7] by \
     arithmetic end end end";
    "fun main() do buffer b:Nat capacity 0 do have bufferValues(b)[0]==bufferValues(b)[0] by \
     reflexivity end end";
    "theorem lie(x:Nat):x>0 proof show x>0 by arithmetic end fun main()do have 0>0 by lie(0)end";
    "theorem self(x:Nat):x>0 proof show x>0 by self(x) end fun main()do have 0>0 by self(0)end";
  ]

let rejected =
  [
    "theorem same[n:Nat](x:Array[Nat,n]):x==x proof show x==x by reflexivity end fun main()do have true \
     by same([true])end";
    "fun bad(a:Array[Nat,2,2]) => (r:Nat)do return a[[0],1]end";
    "fun main()do have true by absent end";
    "fun main()do have true by arithmetic() end";
    "fun main()do have 7 by arithmetic end";
    "fun main()do buffer b:Nat capacity 1 do have tryAppend(b,[7]) by arithmetic end end";
    "fun main()do have (perform f.fail(7))==7 by arithmetic end";
    "theorem same(x:Nat):x==x proof show x==x by reflexivity end fun main()do have true by \
     same(true)end";
    "theorem same(x:Nat):x==x proof show x==x by reflexivity end fun main()do have true by same()end";
  ]

let check_good source =
  let p = checked source in
  let report = Prove.run p in
  ensure (Prove.success report) source;
  ignore (Prove.admit p);
  p

let check_loop_diagnostics () =
  let diagnostic source =
    try
      ignore (Prove.admit (checked source));
      failwith "unproved induction admitted"
    with Diagnostic.Error (span, message) ->
      (span.line, List.map Filename.basename (String.split_on_char '\n' message))
  in
  let program init claim update =
    Printf.sprintf
      {|fun main() do
    var i:Nat=0
    var value:Integer=%d
    while i<1
        invariant i<=1
        invariant value>=0
    do
        %s
        value:=value%s
        i:=i+1
    end
end|}
      init claim update
  in
  let claim = "have i<1 by arithmetic" in
  let broken = program 0 claim "-1" in
  ensure
    (diagnostic broken
    = ( 6,
        [
          "loop invariant unproved after a loop iteration: (value >= 0)";
          "function-proofs.l:9:9: note: loop assignment: value := (value - 1)";
          "function-proofs.l:8:9: note: have claim depends on this invariant; execution rejected";
        ] ))
    "preservation should identify the invariant, related assignment and dependent claim";
  ensure
    (diagnostic (program (-1) claim "+1")
    = ( 6,
        [
          "loop invariant unproved on entry: (value >= 0)";
          "  instantiated: (-1 >= 0)";
          "function-proofs.l:8:9: note: have claim depends on this invariant; execution rejected";
        ] ))
    "initialization should not blame the body";
  ensure
    (diagnostic (program 0 "have false by arithmetic" "+1")
    = (8, [ "have claim is unproved; execution rejected" ]))
    "direct claim failure";
  let line, messages =
    diagnostic
      {|fun need(i:Nat) requires i<=2 do end
fun main() do
    var i:Nat=0
    while i<2
        invariant i<=2
    do
        need(i)
        i:=i+2
    end
end|}
  in
  ensure
    (line = 5
    && List.mem
         "function-proofs.l:7:9: note: call to need depends on this invariant; execution rejected"
         messages)
    "locally valid precondition blocked by induction";
  let line, _ =
    diagnostic
      {|fun main() do
    var i:Nat=0
    while i<2 invariant i<=2 do
        have i<2 by arithmetic
        var j:Nat=0
        while j<1
            invariant j==0
        do j:=1 end
        i:=i+1
    end
end|}
  in
  ensure (line = 7) "transitive dependency on nested induction";
  let line, messages =
    diagnostic
      {|fun main() do
    var i:Nat=0
    let x=[0]
    while i<1
        invariant x[i]==x[i]
    do
        have i<1 by arithmetic
        i:=i+1
    end
end|}
  in
  ensure
    (line = 5 && String.starts_with ~prefix:"loop invariant domain unproved" (List.hd messages))
    "invariant expression domain";
  with_file ".l" (fun path ->
      write path broken;
      List.iter
        (fun args ->
          let status, _, errors = execute "../bin/main.exe" args in
          ensure
            (status = Unix.WEXITED 1
            && String.starts_with
                 ~prefix:
                   ("error[E2201]: blocked\n" ^ path
                  ^ ":6:19: loop invariant unproved after a loop iteration")
                 errors)
            ("CLI invariant diagnostic: " ^ errors))
        [
          [ "check"; path ];
          [ "prove"; path ];
          [ "run"; path; "--development" ];
          [ "build"; path; "--development" ];
        ];
      write path (program 0 "" "-1");
      let status, _, errors = execute "../bin/main.exe" [ "prove"; path ] in
      ensure
        (status = Unix.WEXITED 1
        && String.starts_with ~prefix:(path ^ ":6:19: loop invariant unproved") errors)
        "ordinary functional proof should also report the invariant";
      write path
        {|record Counter do value:Nat end
fun main() => (r:Counter)
    ensures r.value==0
do return Counter{value=1} end|};
      let status, _, errors = execute "../bin/main.exe" [ "prove"; path ] in
      ensure
        (status = Unix.WEXITED 1
        && String.starts_with
             ~prefix:(path ^ ":3:13: postcondition unproved: (r.value == 0)")
             errors)
        ("postcondition location: " ^ errors))

let () =
  check_loop_diagnostics ();
  let () =
    let open Prove in
    let outer = V (-1, Core.Scalar Syntax.Nat) in
    let singleton = Op (`Vector, [ N Z.zero ]) in
    let claim =
      quantify_shape ~reserved:[ outer ] `Forall singleton [ N Z.one ] (fun i ->
          Op (`Equal, [ i; outer ]))
    in
    let holds n = Option.is_some (establish [] (substitute (IntMap.singleton (-1) (N n)) claim)) in
    ensure (holds Z.zero && not (holds Z.one)) "coordinate binder captured the outer value"
  in
  let program =
    check_good
      {|fun select[n:Nat,m:Nat,k:Nat](x:Array[I64,n],ids:Array[Nat,m,k]) => (r:Array[I64,m,k])
    ensures shape(r)==[m,k]
do
    return x[ids]
end
fun read(x:Array[I64,2,3]) => (r:I64) do return x[1,2] end
fun scalar(x:Array[I64,2]) => (r:I64) do return x[0] end
fun dynamic(x:Bytes,ids:Bytes) => (r:Bytes) do return x[ids] end
|}
  in
  let report = Prove.run program in
  let accesses =
    Prove.IntMap.bindings report.sorts
    |> List.filter_map (fun (_, (sort : Prove.source_sort)) ->
           Option.map (fun access -> (access, sort.result_type)) sort.access)
  in
  ensure
    (List.exists
       (function
         | ( Core.Index_array ([ Symbol (m, "m"); Symbol (k, "k") ] as ds),
             Core.Array (Scalar I64, shape) ) ->
             m <> k && ds = shape
         | _ -> false)
       accesses)
    "gather lost dependent shape";
  ensure
    (List.exists
       (function
         | Core.Index_array [ Dynamic i ], Core.Array (Scalar Nat, [ Dynamic j ]) -> i = j
         | _ -> false)
       accesses)
    "gather lost the existential dimension identity";
  ensure (List.mem (Core.Scalar_index, Core.Scalar Syntax.I64) accesses) "missing scalar index";
  ensure (List.mem (Core.Coordinate 2, Core.Scalar Syntax.I64) accesses) "missing coordinate";
  let record = Prove.json program report in
  let modified =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (function "source_sorts", _ -> ("source_sorts", `List []) | pair -> pair)
             fields)
    | _ -> assert false
  in
  ensure
    (Prove.replay program record && not (Prove.replay program modified))
    "replay ignored source types";
  let independent =
    checked
      "fun main()do have true by arithmetic var i:Nat=0 while i<1 invariant i==0 do i:=1 end end"
  in
  ignore (Prove.admit independent);
  ensure (not (Prove.success (Prove.run independent))) "invalid invariant exported a proof";
  List.iter (fun source -> ignore (check_good source)) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Prove.admit (checked source));
           false
         with Diagnostic.Error _ -> true)
        ("unproved have admitted: " ^ source))
    unsafe_proofs;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"rejected-have.l" source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  let p = check_good (read "../examples/function_proofs.l") in
  let report = Prove.run p in
  let record = Prove.json p report in
  ensure (Prove.replay p record) "function proof replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-19" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay p old)) "pre-function-proof rules replayed";
  let obligations =
    Yojson.Basic.Util.(record |> member "safety" |> member "static_obligations" |> to_list)
  in
  ensure
    (List.exists
       (fun obligation ->
         Yojson.Basic.Util.(obligation |> member "kind" |> to_string) = "erased have claim")
       obligations)
    "erased have omitted from admission report";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "bound" && String.starts_with ~prefix:"have by" e.goal)
       report.goals)
    "function have evidence";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.subject = "bound" && e.goal = "have by prefixBound"
         && List.mem "theorem:prefixBound" e.dependencies
         && List.mem "cvc5" e.dependencies)
       report.goals)
    "function proof transitive dependencies";
  let admitted = Prove.admit p in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "13"
    | _ -> false)
    "function proof interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim result = "13" && errors = "")
        "function proof native");
  with_file ".l" (fun source ->
      write source
        "theorem wrong(x:Nat):x>0 proof show x>0 by arithmetic end fun main() => (r:Nat)do \
         return 7 end";
      let status, _, _ = execute "../bin/main.exe" [ "prove"; source ] in
      ensure (status = Unix.WEXITED 1) "CLI unproved theorem";
      with_file "" (fun output ->
          let status, _, _ =
            execute "../bin/main.exe"
              [ "build"; source; "--runtime"; "../runtime/l_runtime.h"; "-o"; output ]
          in
          ensure (status = Unix.WEXITED 1) "normal build unproved function have";
          let status, _, _ =
            execute "../bin/main.exe"
              [
                "build";
                source;
                "--runtime";
                "../runtime/l_runtime.h";
                "--development";
                "-o";
                output;
              ]
          in
          ensure (status = Unix.WEXITED 0) "development function have"));
  with_file ".l" (fun source ->
      write source "fun main() => (r:Nat)do have false by arithmetic return 7 end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected\n" errors)
                "have static admission policy differs by command")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "lemmas.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter
            (fun path -> if Sys.file_exists path then Sys.remove path)
            [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Lemmas export theorem nonnegative(x:Nat):x>=0 proof show x>=0 by arithmetic end";
          write application
            "import \"lemmas.l\" as L fun use(x:Nat) => (r:Nat) ensures r>=0 do have x>=0 by \
             L::nonnegative(x) return x end fun main() => (r:Nat)do return use(7) end";
          let p = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run p)) "module function have";
          let record = Prove.json p (Prove.run p) in
          ensure (Prove.replay p record) "module function replay";
          write library
            "module Lemmas export theorem nonnegative(x:Nat):x>=0 proof have false by arithmetic \
             show x>=0 by arithmetic end";
          let changed = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure
            (try
               ignore (Prove.admit changed);
               false
             with Diagnostic.Error _ -> true)
            "failed imported theorem supplied function evidence"));
  let with_proof =
    check_good
      "fun main() => (r:Nat)do buffer b:Nat capacity 1 do have \
       bufferValues(b)==bufferValues(b)by reflexivity assert tryAppend(b,[7])return \
       bufferLength(b)end end"
    |> Prove.admit
  in
  let without_proof =
    checked
      "fun main() => (r:Nat)do buffer b:Nat capacity 1 do assert tryAppend(b,[7])return \
       bufferLength(b)end end"
    |> Prove.admit
  in
  for steps = 1 to 40 do
    let limits = { Interpret.steps; elements = 2 } in
    let outcome p =
      match Interpret.run ~limits p ~entry:"main" [] with
      | Ok value -> Ok (Interpret.display value)
      | Error failure -> Error failure.message
    in
    ensure
      (outcome with_proof = outcome without_proof)
      "have charged execution steps or snapshot allocation"
  done;
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true
        ~limits:{ Interpret.steps = 100; elements = 2 }
        with_proof ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim result = "1" && errors = "")
        "native have allocated a logical snapshot");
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
              "theorem yes(x:Nat):x>=0 proof show x>=0 by arithmetic end fun main() => (r:Nat)do \
               have 7>=0 by yes(7) return 7 end"
          in
          Facts.write directory program;
          ensure
            (String.trim (read (Filename.concat directory "DirectCall.facts")) = "")
            "ghost theorem application reached runtime facts"));
  let ghost_integer =
    check_good
      "theorem twice(x:Integer):x+x==2*x proof show x+x==2*x by arithmetic end fun \
       main() => (r:Nat)do have toInteger(7)+toInteger(7)==2*toInteger(7) by \
       twice(toInteger(7)) return 7 end"
    |> Prove.admit
  in
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true ghost_integer
        ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && String.trim result = "7" && errors = "")
        "logical Integer leaked into native lowering");
  let p =
    check_good
      "theorem twice(x:Nat):x+x==2*x proof show x+x==2*x by arithmetic end fun \
       twiceUse(x:Nat) => (r:Nat)do have x+x==2*x by twice(x) return x+x end"
    |> Prove.admit
  in
  for n = 0 to 100 do
    let input = Interpret.Num (Syntax.Nat, Z.of_int n) in
    ensure
      (match Interpret.run p ~entry:"twiceUse" [ input ] with
      | Ok (Interpret.Num (_, value)) -> Z.equal value (Z.of_int (2 * n))
      | _ -> false)
      "independent function-proof model"
  done;
  Printf.printf
    "%d function-body proof, static admission, module, replay, and native checks passed\n" !checks
