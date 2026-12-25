open L_language
open Harness

let cases =
  [
    ( "returned buffer callback",
      {|fun use(f:fn(borrow mut Buffer[Nat])->(),b:borrow mut Buffer[Nat]) do f(b) end
       fun make() => (r:fn(borrow mut Buffer[Nat])->()) do
         return fun(b:borrow mut Buffer[Nat])=>do
           bufferReserve(b,4) bufferTruncate(b,0) assert tryAppend(b,[7,11])
         end
       end
       fun main() => (r:Bytes) do buffer b:Nat capacity 1 do
         use(make(),b) return bufferValues(b)
       end end|},
      "[7,11]" );
    ( "stored slice callback",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         let f=fun(v:borrow mut MutSlice[Nat])=>fill(v,11)
         borrow bufferView(b) as v do f(v) end
         return bufferValues(b)
       end end|},
      "[11,11]" );
    ( "slice tail call retains borrowed storage",
      {|fun apply(f:fn(borrow mut MutSlice[Nat])->(),v:borrow mut MutSlice[Nat]) do return f(v) end
       fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7]) borrow bufferView(b) as v do
           apply(fun(x:borrow mut MutSlice[Nat])=>fill(x,17),v)
         end return bufferValues(b)
       end end|},
      "[17,17]" );
    ( "record and generic callback",
      {|record Editor[A] do run:A end
       fun identity[A](x:A) => (r:A) do return x end
       fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         let e:Editor[fn(borrow mut Buffer[Nat])->()]=
           Editor{run=identity(fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0))}
         e.run(b) return bufferValues(b)
       end end|},
      "[]" );
    ( "two disjoint slice arguments",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 3 do
         assert tryAppend(b,[3,7,11])
         let f=fun(x:borrow mut MutSlice[Nat],y:borrow mut MutSlice[Nat])=>do fill(x,17) fill(y,19) end
         borrow splitMutChecked(b,1) as (left,right) do f(left,right) end
         return bufferValues(b)
       end end|},
      "[17,19,19]" );
    ( "resource snapshot result",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         let f=fun(x:borrow mut Buffer[Nat])=>bufferValues(x)
         let saved=f(b) bufferTruncate(b,0) return saved
       end end|},
      "[3,7]" );
    ( "mutable callback binding",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         var f:fn(borrow mut Buffer[Nat])->()=fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,1)
         f:=fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0)
         f(b) return bufferValues(b)
       end end|},
      "[]" );
    ( "handler resumes borrowed callback",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         let n=handle r:Reader[Nat] in do
           let f=fun(v:borrow mut MutSlice[Nat])=>do
             let n=perform r.get() fill(v,n) return n
           end
           borrow bufferView(b) as v do return f(v) end
         end with return x=>x get(k)=>k(23) end
         return bufferValues(b)
       end end|},
      "[23,23]" );
    ( "abortive cleanup in borrowed callback",
      {|fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
         assert tryAppend(b,[3,7])
         let n:Nat=handle e:Fail[Nat] in do
           let f=fun(x:borrow mut Buffer[Nat])=>do
             borrow bufferView(x) as v do fill(v,17) return perform e.fail(7) end
           end
           return f(b)
         end with return x=>0 fail(n)=>do bufferReserve(b,4) return n end end
         assert tryAppend(b,[n]) return bufferValues(b)
       end end|},
      "[17,17,7]" );
    ( "tail slice with local private array",
      {|fun make(f:fn(borrow mut MutSlice[Nat])->Nat) => (r:Nat) do
         var xs:Array[Nat,2]=[3,7]
         borrow splitMutChecked(xs,1) as (a,b) do return f(b) end
       end
       fun main() => (r:Nat) do return make(fun(v:borrow mut MutSlice[Nat])=>do
         viewWrite(v,0,19) return v[0]
       end) end|},
      "19" );
  ]

let rejected =
  [
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut Buffer[Nat],y:borrow mut Buffer[Nat])=>()
        f(b,b) end end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut MutSlice[Nat],y:borrow mut MutSlice[Nat])=>()
        borrow bufferView(b) as v do f(v,v) end end end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut Buffer[Nat])=>bufferLength(x)
        borrow bufferView(b) as v do f(b) end end end|};
    {|fun main() do let f=fun(x:borrow mut Buffer[Nat])=>x end|};
    {|fun main() do let f=fun(x:borrow mut Buffer[Nat])=>(x,0) end|};
    {|fun main() do let f=fun(x:borrow mut Buffer[Nat])=>fun()=>bufferLength(x) end|};
    {|fun bad(f:fn(borrow mut Buffer[Nat])->borrow mut Buffer[Nat]) do end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let n=handle r:Reader[Nat] in do
          let f=fun(x:borrow mut Buffer[Nat])=>perform r.get()
          return f(b)
        end with return x=>x get(k)=>k(bufferLength(b)) end
      end end|};
    {|fun forward[r:Reader[Nat]](f:fn(borrow mut Buffer[Nat])->Nat effects {r},b:borrow mut Buffer[Nat])
        effects {r} do f(b) end|};
    {|fun bad[|e](f:fn(borrow mut Buffer[Nat])->() effects {|e},b:borrow mut Buffer[Nat])
        effects {|e} do f(b) end|};
    {|fun bad(f:fn(borrow mut Buffer[Nat])->Nat,b:borrow mut Buffer[Nat])
        ensures f(b)==0 do end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut MutSlice[Nat])=>fill(x,7) f(b) end end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut Buffer[Nat])=>bufferLength(x) rank(f,0)(b) end end|};
    {|fun main() do buffer b:Nat capacity 1 do
        let f=fun(x:borrow mut Buffer[Nat],y:borrow mut Buffer[Nat])=>()
        let r=rank(f,(0,0)) r(b,b) end end|};
  ]

let () =
  List.iter
    (fun (label, source, expected) ->
      let program =
        try parse_and_check source |> Prove.admit
        with Diagnostic.Error (_, message) -> failwith (label ^ ": " ^ message)
      in
      expect ~label (fun () -> interpreted program) (Ok expected);
      expect ~label (fun () -> native program) (Ok expected))
    cases;
  List.iteri
    (fun i source ->
      ensure
        (rejects (fun () -> parse_and_check source |> Prove.admit))
        (Printf.sprintf "borrowed arrow rejection %d" i))
    rejected;
  List.iter
    (fun source ->
      let program = parse_and_check source in
      ensure (not (Prove.success (Prove.run program))) "borrowed arrow preserved stale state")
    [
      {|fun test(f:fn(borrow mut Buffer[Nat])->(),b:borrow mut Buffer[Nat])
          requires bufferLength(b)==1 ensures bufferLength(b)==1 do f(b) end|};
      {|fun test(b:borrow mut Buffer[Nat]) requires bufferLength(b)==1 ensures bufferLength(b)==1 do
          let f=fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0) f(b) end|};
      {|fun test(f:fn(borrow mut MutSlice[Nat])->(),v:borrow mut MutSlice[Nat])
          requires values(v)==[7] ensures values(v)==[7] do f(v) end|};
      {|fun test(f:fn(borrow mut Buffer[Nat])->(),b:borrow mut Buffer[Nat]) effects {} do f(b) end|};
    ];
  List.iter
    (fun source ->
      let program = parse_and_check source in
      let report = Prove.run program in
      if not (Prove.success report) then
        List.iter
          (fun (g : Prove.evidence) ->
            if not (Prove.proved g) then Printf.eprintf "%s: %s\n%!" g.subject g.goal)
          report.goals;
      ensure (Prove.success report) "borrowed arrow state proof")
    [
      {|fun test(b:borrow mut Buffer[Nat]) requires bufferLength(b)==1 ensures bufferLength(b)==0 do
          let f=fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0) f(b) end|};
      {|fun test(v:borrow mut MutSlice[Nat]) requires viewLength(v)==2 ensures values(v)==[17,17] do
          let f=fun(x:borrow mut MutSlice[Nat])=>fill(x,17) f(v) end|};
      {|fun test(f:fn(borrow mut Buffer[Nat])->(),a:borrow mut Buffer[Nat],b:borrow mut Buffer[Nat])
          requires bufferValues(b)==[3,7] ensures bufferValues(b)==[3,7] do f(a) end|};
      {|fun test(f:fn(borrow mut MutSlice[Nat])->(),b:borrow mut Buffer[Nat])
          requires bufferValues(b)==[3,7] ensures bufferValues(b)[1]==7 do
          borrow splitMutChecked(b,1) as (left,right) do f(left) end end|};
      {|fun test(b:borrow mut Buffer[Nat]) effects {} requires bufferLength(b)==1 ensures bufferLength(b)==0 do
          let f=fun(x:borrow mut Buffer[Nat])=>bufferTruncate(x,0) f(b) end|};
    ];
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
            parse_and_check
              {|fun main() => (r:Nat) do buffer b:Nat capacity 2 do
                assert tryAppend(b,[3,7])
                let edit=fun(v:borrow mut MutSlice[Nat])=>fill(v,17)
                borrow splitMutChecked(b,1) as (left,right) do edit(left) return right[0] end
              end end|}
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
          let write_to name =
            List.mem
              (Printf.sprintf "%d\t%d" (symbol "function" "main") (symbol "binding" name))
              (rows "MayWrite")
          in
          ensure (write_to "left") "lambda resource write did not reach its actual argument";
          ensure (not (write_to "right")) "lambda resource write spread to a disjoint sibling"));
  with_file ".l" (fun library ->
      with_file ".l" (fun client ->
          write library
            {|module Editors
          signature fun make() => (r:fn(borrow mut MutSlice[Nat])->()) end
          fun make() => (r:fn(borrow mut MutSlice[Nat])->()) do
            return fun(v:borrow mut MutSlice[Nat])=>fill(v,29)
          end|};
          write client
            (Printf.sprintf
               {|import %S as E
          fun forward(f:fn(borrow mut MutSlice[Nat])->(),v:borrow mut MutSlice[Nat]) do return f(v) end
          fun main() => (r:Bytes) do buffer b:Nat capacity 2 do
            assert tryAppend(b,[3,7]) borrow bufferView(b) as v do forward(E::make(),v) end
            return bufferValues(b)
          end end|}
               (Filename.basename library));
          let program = L_language.Modules.load ~file:client |> Elaborate.check |> Prove.admit in
          expect (fun () -> interpreted program) (Ok "[29,29]");
          expect (fun () -> native program) (Ok "[29,29]")));
  Printf.printf "%d borrowed arrow, alias, state, handler, and native checks passed\n" !checks
