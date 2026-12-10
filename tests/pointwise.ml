open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"pointwise.l" source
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
  let path = Temp.file "l-pointwise-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let execute ?(arguments = []) executable =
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
    "fn range(n:Nat) ensures forall i in iota(n). i<n do end";
    "fn values[n:Nat](input:I64[n]) ensures forall value in input. value==value do end";
    "fn bits[n:Nat](input:Bool[n]) ensures forall bit in input. bit or not bit do end";
    "fn selected(n:Nat,k:Nat) requires k<n ensures exists i in iota(n). i==k do end";
    "fn inhabited(n:Nat) requires n>0 ensures exists i in iota(n). i<n do end";
    "fn absent(n:Nat) ensures not exists i in iota(n). i>=n do end";
    "fn nested(n:Nat,m:Nat) ensures forall i in iota(n). forall j in iota(m). i+j==j+i do end";
    "fn empty() ensures forall i in iota(0). false do end";
    "fn literals() ensures forall i in [3,7,11]. i>0 ensures exists bit in [false,true]. bit do end";
    "fn short() ensures exists i in [0,1]. i==0 or 1/(i-1)>0 do end";
    "fn short() ensures not forall i in [0,1]. i!=0 and 1/(i-1)>0 do end";
    "fn early(n:Nat) requires n>0 ensures exists i in iota(n). i==0 or \
     toInteger(1)/(toInteger(i)-toInteger(1))>0 do end";
    "fn projected[n:Nat](input:Nat[n]) ensures forall i in ((input,input).0). i==i do end";
    "fn shadow(i:Nat) ensures forall i in iota(2). old(i)==i do end";
    "fn nestedOld(n:Nat,m:Nat) ensures forall i in iota(n). forall i in iota(m). old(i)<m do end";
    "fn assumed[n:Nat](input:Bool[n]) requires all(input) ensures forall bit in input. bit do end";
    "fn boolMatrix[m:Nat,n:Nat](input:Nat[m,n]) ensures forall i in iota(m). forall j in iota(n). \
     eq(input,input)[i,j] do end";
    "fn scalar[n:Nat](input:I64[n],index:Nat) returns (r:I64) requires index<n requires forall i \
     in iota(n). input[i]>=0 ensures r>=0 do return input[index] end";
    "fn bound[n:Nat](input:I64[n]) requires forall i in iota(n). input[i]>=0 and input[i]<=10 \
     ensures input+input==2*input do end";
    "fn mathematical[n:Nat](x:Integer[n],y:Integer[n]) ensures (x+y)*2==x*2+y*2 do end";
    "fn mapped[n:Nat](x:Integer[n]) ensures map(fn(v:Integer)=>v*2,x)==x*2 do end";
    "fn fused[n:Nat](x:Integer[n]) ensures \
     map(fn(v:Integer)=>v*2,map(fn(v:Integer)=>v+1,x))==map(fn(v:Integer)=>(v+1)*2,x) do end";
    "fn natural[n:Nat](x:Nat[n]) ensures x*4==x+x+x+x do end";
    "fn matrix[m:Nat,n:Nat](x:Nat[m,n]) ensures x*2==x+x do end";
    "fn zero(x:Nat[]) ensures x*2==x+x do end";
    "fn shapes[n:Nat,m:Nat](x:Nat[n],y:Nat[m]) requires n==m ensures x+y==y+x do end";
    "fn oldValues(view:borrow MutSlice[Nat]) ensures forall i in iota(viewLength(view)). \
     old(view[i])==view[i] do end";
    "fn fillAll(view:borrow MutSlice[Nat]) ensures all(eq(values(view),17)) do fill(view,17) end";
    "fn booleans(view:borrow MutSlice[Bool]) ensures forall i in iota(viewLength(view)). view[i] \
     do fill(view,true) end";
    "fn grow(b:borrow Buffer[Nat]) requires bufferLength(b)<bufferCapacity(b) ensures forall i in \
     iota(old(bufferLength(b))). bufferValues(b)[i]==old(bufferValues(b)[i]) do assert \
     tryAppend(b,[7]) end";
    "fn changed[n:Nat](input:Nat[n],index:Nat,value:Nat) returns (r:Nat[n]) requires index<n \
     ensures forall i in iota(n). r[i]==(if i==index then value else input[i] end) do return \
     update(input,index,value) end";
    "fn prefix[n:Nat](input:Nat[n],cut:Nat) returns (r:Nat[n]) requires cut<=n ensures forall i in \
     iota(n). r[i]==(if i<cut then 0 else input[i] end) do buffer b:Nat capacity n do assert \
     tryAppend(b,input) borrow splitMutChecked(b,cut) as (left,right) do fill(left,0) end return \
     bufferValues(b) end end";
    "fn recurse(b:borrow Buffer[Nat],n:Nat) requires bufferLength(b)+n<=bufferCapacity(b) do if \
     n>0 then assert tryAppend(b,[n]) recurse(b,n-1) end end fn main() returns (r:Nat[3]) do \
     buffer b:Nat capacity 3 do recurse(b,3) return bufferValues(b) end end";
    "fn recurse(n:Nat) returns (r:Nat) requires n<=3 do if n>0 then return recurse(n-1) else \
     return 0 end end fn main() returns (r:Nat) do return recurse(3) end";
    "fn positive[n:Nat](input:I64[n],index:Nat) returns (r:I64) requires index<n requires forall i \
     in iota(n). input[i]>0 ensures r>0 do return input[index] end fn main() returns (r:I64) \
     ensures r>0 do return positive([3,7,11],2) end";
  ]

let bad =
  [
    "theorem wrong(x:I64): x==x proof calc x == (x+1)-(x+1)+x by arithmetic == x by arithmetic end \
     end";
    "theorem wrong(n:Nat): n==n proof calc n == n+(1/0)-(1/0) by arithmetic == n by arithmetic end \
     end";
    "fn wrong(n:Nat) ensures forall i in iota(n). i>0 do end";
    "fn wrong() ensures exists i in iota(0). true do end";
    "fn wrong() ensures forall i in [3,7]. i<7 do end";
    "fn wrong[n:Nat](x:I64[n]) ensures forall i in iota(n). x[n]==x[n] do end";
    "fn wrong[n:Nat](x:I64[n]) ensures forall i in iota(n+1). x[i]==x[i] do end";
    "fn wrong[n:Nat](x:I64[n]) ensures x+x==2*x do end";
    "fn wrong[n:Nat](x:Nat[n]) ensures x-(x+1)==0*x do end";
    "fn wrong[n:Nat](x:Integer[n]) ensures x*2==x*3 do end";
    "fn wrong[n:Nat,m:Nat](x:Nat[n],y:Nat[m]) ensures x+y==y+x do end";
    "fn wrong(x:Nat[0,2],y:Nat[0,3]) ensures x==y do end";
    "fn wrong[n:Nat](x:I64[n],index:Nat) returns (r:I64) requires index<n requires forall i in \
     iota(n). x[i]>=0 ensures r>0 do return x[index] end";
    "fn wrong(view:borrow MutSlice[Nat]) requires viewLength(view)>0 requires view[0]!=17 ensures \
     forall i in iota(viewLength(view)). old(view[i])==view[i] do fill(view,17) end";
    "fn wrong() ensures exists i in [0,1]. 1/i==0 do end";
    "fn wrong() ensures forall i in [1,0]. 1/i>0 do end";
    "fn wrong(x:Nat[1]) ensures size(update(x,1,7))==size(x) do end";
    "fn wrong[n:Nat](x:I64[n],k:Nat) requires k<n ensures (x[k]+1)-(x[k]+1)==0 do end";
    "fn wrong(b:borrow Buffer[Nat]) requires bufferLength(b)==0 requires bufferCapacity(b)>0 \
     ensures forall i in iota(bufferLength(b)). old(bufferValues(b)[i])==old(bufferValues(b)[i]) \
     do assert tryAppend(b,[7]) end";
  ]

let rejected_calls =
  [
    "fn read[n:Nat](x:I64[n],i:Nat) requires x[i]>=-9223372036854775808 do end fn main() do \
     read([7],1) end";
    "fn read[n:Nat](x:I64[n]) requires forall i in iota(n+1). x[i]==x[i] do end fn main() do \
     read([7]) end";
    "fn read[n:Nat](x:I64[n]) requires forall i in iota(n). x[i]>0 do end fn main() do \
     read([3,0,7]) end";
  ]

let check_report source =
  let p = checked source in
  let report = Prove.run p in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if e.status <> "proved" then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit p);
  p

let () =
  List.iter (fun source -> ignore (check_report source)) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Prove.admit (checked source));
           false
         with Diagnostic.Error _ -> true)
        ("undefined precondition admitted: " ^ source))
    rejected_calls;
  with_file ".l" (fun path ->
      write path (List.hd rejected_calls);
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute ~arguments "../bin/main.exe" in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"has an unproved precondition; execution rejected\n"
                     errors)
                "scalar precondition domain policy differs by command")
            [
              [ "check"; path ];
              [ "run"; path ];
              [ "build"; path; "-o"; output ];
              [ "build"; path; "--development"; "-o"; output ];
            ]));
  ensure
    (try
       ignore
         (Elaborate.parse_and_check ~file:"quantifier-scope.l"
            "fn bad(n:Nat) ensures (forall i in iota(n). i<n) and old(i)==0 do end");
       false
     with Diagnostic.Error _ -> true)
    "logical binder escaped its quantifier";
  let example = check_report (read "../examples/pointwise_proofs.l") in
  let report = Prove.run example in
  let evidence = Prove.json example report in
  ensure (Prove.replay example evidence) "pointwise replay";
  let stale =
    match evidence with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-16" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example stale)) "pre-pointwise rules replayed";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.rule = "array extensionality" && List.mem "cvc5" e.dependencies)
       report.goals)
    "extensional proof dependencies";
  let program = Prove.admit example in
  ensure
    (match Interpret.run program ~entry:"main" [] with
    | Ok value -> Interpret.display value = "[0,0,0]"
    | _ -> false)
    "example interpreter";
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true program
        ~entry:"main";
      let status, output, errors = execute executable in
      ensure
        (status = Unix.WEXITED 0 && String.trim output = "[0,0,0]" && errors = "")
        "pointwise native");
  List.iter
    (fun (source, expected) ->
      let p = check_report source |> Prove.admit in
      ensure
        (match Interpret.run p ~entry:"main" [] with
        | Ok value -> Interpret.display value = expected
        | _ -> false)
        "quantifier prefix interpreter";
      with_file "" (fun executable ->
          Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true p
            ~entry:"main";
          let status, output, errors = execute executable in
          ensure
            (status = Unix.WEXITED 0 && String.trim output = expected && errors = "")
            "quantifier prefix native"))
    [
      ( "fn main() returns (r:Bool) ensures r do return exists i in [0,1]. i==0 or 1/(i-1)>0 end",
        "true" );
      ( "fn main() returns (r:Bool) ensures not r do return forall i in [0,1]. i!=0 and 1/(i-1)>0 \
         end",
        "false" );
      ( "fn truth(view:borrow MutSlice[Bool]) ensures forall i in iota(viewLength(view)). view[i] \
         do fill(view,true) end fn main() returns (r:Bool[2]) ensures all(r) do buffer b:Bool \
         capacity 2 do assert tryAppend(b,[false,false]) borrow bufferView(b) as view do \
         truth(view) end return bufferValues(b) end end",
        "[true,true]" );
    ];
  let model =
    check_report
      "fn double[n:Nat](x:Nat[n]) returns (r:Nat[n]) ensures r==x+x do return 2*x end fn \
       quantified[n:Nat](x:Nat[n]) returns (r:(Bool,Bool)) do return (forall v in x. v>0,exists v \
       in x. v>0) end"
    |> Prove.admit
  in
  let random = Random.State.make [| 2026; 12; 10; 91 |] in
  for _ = 1 to 120 do
    let data = Array.init (Random.State.int random 9) (fun _ -> Random.State.int random 8) in
    let input =
      Interpret.Vector (Array.map (fun value -> Interpret.Num (Syntax.Nat, Z.of_int value)) data)
    in
    let expected =
      Interpret.Vector
        (Array.map (fun value -> Interpret.Num (Syntax.Nat, Z.of_int (2 * value))) data)
    in
    ensure
      (match Interpret.run model ~entry:"double" [ input ] with
      | Ok result -> Interpret.equal result expected
      | _ -> false)
      "independent linear array model";
    let expected =
      Interpret.Tuple
        [
          Interpret.Bool (Array.for_all (fun value -> value > 0) data);
          Interpret.Bool (Array.exists (fun value -> value > 0) data);
        ]
    in
    ensure
      (match Interpret.run model ~entry:"quantified" [ input ] with
      | Ok result -> Interpret.equal result expected
      | _ -> false)
      "independent bounded quantifier model"
  done;
  Printf.printf
    "%d pointwise array, bounded-quantifier, domain, recursive-call, and native checks passed\n"
    !checks
