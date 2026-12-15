open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"analysis.l" source

let tuples relation facts =
  List.filter_map
    (fun (row : Facts.fact) -> if row.relation = relation then Some row.fields else None)
    facts

let symbol projection category name =
  match
    List.find_opt
      (fun (symbol : Facts.symbol) -> symbol.category = category && symbol.name = name)
      projection.Facts.symbols
  with
  | Some symbol -> symbol.id
  | None -> failwith ("missing symbol " ^ category ^ ":" ^ name)

let analyze source action =
  let program = checked source in
  ignore (Prove.admit program);
  let projection = Facts.project program in
  let directory = Temp.file "l-analysis-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () ->
      Facts.run ~rules:"../analysis/analysis.dl" ~directory program;
      let derived relation =
        let channel = open_in (Filename.concat directory (relation ^ ".csv")) in
        Fun.protect
          ~finally:(fun () -> close_in channel)
          (fun () ->
            let rec read rows =
              match input_line channel with
              | line ->
                  let columns = String.split_on_char '\t' line |> List.map int_of_string in
                  read (columns :: rows)
              | exception End_of_file -> List.rev rows
            in
            read [])
      in
      action projection derived)

let returns projection owner =
  tuples "ReturnValue" projection.Facts.facts
  |> List.filter_map (function [ fn; value ] when fn = owner -> Some value | _ -> None)

let () =
  analyze "fun main() => (r:Array[I64,3]) do var a=[3,1,2] let order=grade(a) return a[order] end"
    (fun projection derived ->
      let owner = symbol projection "function" "main" in
      let results = returns projection owner in
      ensure
        (List.exists (fun value -> List.mem [ value ] (derived "Sorted")) results)
        "unchanged mutable snapshot should retain the grade/gather correspondence";
      ensure
        (List.length (tuples "ValueVersion" projection.facts) = 1)
        "mutable initialization must have one explicit version";
      ensure
        (tuples "Node" projection.facts <> [] && tuples "Use" projection.facts <> [])
        "node and binder tables must be populated");
  analyze
    "fun main() => (r:Array[I64,3]) do var a=[3,1,2] let order=grade(a) a:=[7,8,9] return a[order] \
     end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "an index permutation for the old array cannot establish ordering of a new array";
      let versions = tuples "ValueVersion" projection.facts in
      ensure (List.length versions = 2) "assignment must create a new state version");
  analyze
    "fun main(flag:Bool) => (r:Array[I64,2]) do var a=sort([2,1]) if flag then a:=[2,1] end return a \
     end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "may-flow at a branch join is not equality";
      ensure (derived "Sorted" <> []) "the initializer must establish sorting before the branch");
  analyze
    "fun main(n:Nat) => (r:Array[I64,2]) do var a=sort([2,1]) var i:Nat=0 while i<n do a:=[2,1] \
     i:=i+1 end return a end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "loop backedges cannot reuse a pre-loop sorting fact";
      ensure (derived "Sorted" <> []) "the initializer must establish sorting before the loop");
  analyze
    "fun leaf() => (r:Array[I64,1]) do var local=[1] borrow splitMut(local,1) as (left,right) do \
     fill(left,0) end return local end fun caller() => (r:Array[I64,1]) do var owned=[2] let \
     other=leaf() return owned end" (fun projection derived ->
      let leaf = symbol projection "function" "leaf" in
      let caller = symbol projection "function" "caller" in
      let local = symbol projection "binding" "local" in
      let owned = symbol projection "binding" "owned" in
      let left = symbol projection "binding" "left" in
      let right = symbol projection "binding" "right" in
      ensure (List.mem [ caller; leaf ] (derived "Call")) "direct call graph edge";
      let translated =
        List.find_map
          (function
            | [ fn; origin; instance ] when fn = caller && origin = local -> Some instance
            | _ -> None)
          (tuples "ResourceIn" projection.facts)
        |> Option.get
      in
      ensure
        (translated <> local && translated <> owned)
        "callee local storage needs a caller-relative identity";
      ensure
        (List.mem [ caller; translated ] (derived "MayWrite"))
        "callee writes must propagate through resource substitution";
      ensure
        (not (List.mem [ caller; local ] (derived "MayWrite")))
        "raw callee resource ID must not leak into the caller summary";
      ensure
        (not (List.mem [ left; right ] (derived "MayOverlap")))
        "split child footprints are disjoint";
      ensure
        (List.mem [ left; local ] (derived "MayOverlap"))
        "a child footprint overlaps its parent";
      ensure (derived "Ancestor" <> []) "borrow region nesting");
  analyze
    "fun main() => (r:Array[I64,2]) do var a=sort([2,1]) var b=[0] borrow splitMut(b,0) as (l,r) do \
     a:=[2,1] end return a end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      ensure (derived "Sorted" <> []) "sorting must be established before an unrelated borrow";
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "writes to outer locations inside a borrow must update their versions");
  analyze
    "fun read() => (r:Bytes) effects { files } do return perform files.read(\"input\") end fun \
     caller() => (r:Bytes) effects { files } do return read() end" (fun projection derived ->
      let caller = symbol projection "function" "caller" in
      ensure
        (List.mem [ caller; -1 ] (derived "MayRead"))
        "the external file capability must retain its shared identity across calls");
  analyze
    "fun read() => (r:Result[Bytes,String]) effects { files } do return perform \
     files.tryRead(\"input\") end fun write() => (r:Result[(),String]) effects { files } do \
     return perform files.tryWrite(\"output\",[1]) end" (fun projection derived ->
      let reader = symbol projection "function" "read" in
      let writer = symbol projection "function" "write" in
      ensure
        (List.mem [ reader; -1 ] (derived "MayRead"))
        "recoverable read lost its resource effect";
      ensure (not (List.mem [ reader; -1 ] (derived "MayWrite"))) "recoverable read became a write";
      ensure
        (List.mem [ writer; -1 ] (derived "MayWrite"))
        "recoverable write lost its resource effect");
  analyze
    "fun apply(f:fn(I64) -> I64,x:I64) => (r:I64) do return f(x) end fun caller() => (r:I64) \
     do let captured:I64=4 return apply(fun(x:I64)=>x+captured,2) end" (fun projection derived ->
      let owner = symbol projection "function" "apply" in
      let targets = derived "CallTarget" in
      ensure
        (List.exists
           (function
             | [ site; caller; target ] ->
                 caller = owner
                 && List.mem
                      { Facts.relation = "Closure"; fields = [ target; target ] }
                      projection.facts
                 && List.exists
                      (function [ same; 0; _ ] -> same = site | _ -> false)
                      (tuples "Actual" projection.facts)
             | _ -> false)
           targets)
        "higher-order actuals must resolve closure targets in the callee";
      ensure
        (List.mem [ owner ] (derived "UnknownEffect"))
        "an open function parameter must retain possible unknown targets";
      ensure
        (tuples "CaptureValue" projection.facts <> [])
        "closures must record free-value dependencies");
  analyze
    "fun descend(n:Nat) => (r:Nat) do if n==0 then return 0 else return descend(n-1) end end"
    (fun projection derived ->
      let owner = symbol projection "function" "descend" in
      ensure
        (List.mem [ owner; owner ] (derived "Call"))
        "recursive call closure must terminate on the finite function domain");
  analyze
    "fun main() => (r:I64) do return handle config:Reader[I64] in perform config.get() with \
     return value=>value get() resume k=>resume k(5) end end" (fun projection derived ->
      ensure
        (tuples "EffectRequest" projection.facts <> [])
        "handler body requests must be recorded";
      ensure
        (derived "MayRequest" = [])
        "a fresh handled instance cannot escape into the outward summary");
  analyze
    "fun make(x:I64) => (f:fn(I64) -> I64) do return fun(y:I64)=>x+y end fun main() => (r:I64) \
     do let f=make(3) return f(2) end" (fun projection derived ->
      let main = symbol projection "function" "main" in
      ensure
        (List.exists
           (function
             | [ _; owner; target ] ->
                 owner = main
                 && List.mem
                      { Facts.relation = "Closure"; fields = [ target; target ] }
                      projection.facts
             | _ -> false)
           (derived "CallTarget"))
        "returned closures must flow through call results to indirect calls");
  analyze
    "fun main() => (r:Array[I64,3]) do var a=sort([2,1,3]) region work do var local=[3,2,1] a:=local \
     end return a end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      let region = symbol projection "region" "work" in
      let local = symbol projection "binding" "local" in
      ensure
        (List.exists
           (function [ child; _ ] -> child = region | _ -> false)
           (tuples "RegionParent" projection.facts))
        "explicit region lost its lexical parent";
      ensure
        (List.mem [ local; region ] (tuples "ResourceRegion" projection.facts))
        "local storage lost its declared region";
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "region exit restored stale array facts");
  analyze
    "fun main() => (r:Array[I64,2]) do var a=sort([2,1]) var i:Nat=0 while i<1 do region iteration \
     do a:=[2,1] end i:=i+1 end return a end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      ensure
        (List.for_all
           (fun value -> not (List.mem [ value ] (derived "Sorted")))
           (returns projection owner))
        "loop summaries missed writes inside a region");
  analyze
    "fun main() => (r:Nat) do buffer output:I64 capacity 2 do let \
     success=tryAppend(output,[1]) region work do bufferReserve(output,4) end return \
     bufferLength(output) end end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      let buffer = symbol projection "binding" "output" in
      let region = symbol projection "region" "output.buffer" in
      ensure
        (List.mem [ buffer; region ] (tuples "ResourceRegion" projection.facts))
        "buffer lost its owning region";
      ensure
        (List.mem [ owner; buffer ] (derived "MayWrite"))
        "buffer mutation lost its resource summary";
      ensure
        (List.mem [ owner; buffer ] (derived "MayRead"))
        "buffer observation lost its resource summary");
  analyze
    "fun main() => (r:Array[Nat,3]) do let base:Nat=7 return tabulate([3],fun(i:Nat)=>base+i) end"
    (fun projection derived ->
      let owner = symbol projection "function" "main" in
      let calls = derived "CallTarget" in
      ensure
        (List.exists
           (function
             | [ site; caller; target ] ->
                 caller = owner
                 && List.mem
                      { Facts.relation = "Closure"; fields = [ target; target ] }
                      projection.facts
                 && List.exists
                      (function [ s; 0; _ ] -> s = site | _ -> false)
                      (tuples "Actual" projection.facts)
             | _ -> false)
           calls)
        "tabulate lost its callback target or coordinate argument";
      ensure
        (not (List.mem [ owner ] (derived "UnknownEffect")))
        "a known tabulate callback became an unknown effect");
  List.iter
    (fun operation ->
      analyze operation (fun projection derived ->
          let owner = symbol projection "function" "main" in
          ensure
            (List.for_all
               (fun value -> not (List.mem [ value ] (derived "Sorted")))
               (returns projection owner))
            "value update retained a stale ordering fact"))
    [
      "fun main() => (r:Array[I64,3]) do let a=sort([3,1,2]) return update(a,0,9) end";
      "fun main() => (r:Array[I64,3]) do let a=sort([3,1,2]) return scatter(a,[0],[9]) end";
    ];
  analyze
    "fun main() => (r:Array[I64,2]) do return rank(fun(row:Array[I64,3],offset:I64)=>sum(row)-offset,(1,0)) \
     (reshape([2,3],[1,3,9,2,5,10]),[2,3]) end" (fun projection derived ->
      let owner = symbol projection "function" "main" in
      let candidates =
        List.filter_map
          (function
            | [ site; caller; target ] when caller = owner -> Some (site, target) | _ -> None)
          (derived "CallTarget")
      in
      ensure
        (List.exists
           (fun (site, target) ->
             List.mem { Facts.relation = "Closure"; fields = [ target; target ] } projection.facts
             && List.exists
                  (function [ s; 0; _ ] -> s = site | _ -> false)
                  (tuples "Actual" projection.facts)
             && List.exists
                  (function [ s; 1; _ ] -> s = site | _ -> false)
                  (tuples "Actual" projection.facts))
           candidates)
        "rank projection lost cell arguments or callback identity";
      ensure
        (not (List.mem [ owner ] (derived "UnknownEffect")))
        "known rank callback became an unknown effect");
  analyze "fun transform(f:fn(I64) -> I64,x:Array[I64,3]) => (r:Array[I64,3]) do return rank(f,0)(x) end"
    (fun projection derived ->
      let owner = symbol projection "function" "transform" in
      ensure
        (List.mem [ owner ] (derived "UnknownEffect"))
        "open rank function parameter lost its unknown effects");
  analyze "fun make[n:Nat](x:Array[I64,n]) => (r:fn(Array[I64,n]) -> I64) do return fun(y:Array[I64,n])=>3 end"
    (fun projection _ ->
      let dimension = symbol projection "binding" "n" in
      let captures = tuples "CaptureValue" projection.facts in
      ensure
        (List.exists
           (function
             | [ closure; value ] ->
                 value = dimension
                 && List.mem
                      { Facts.relation = "Closure"; fields = [ closure; closure ] }
                      projection.facts
             | _ -> false)
           captures)
        "closure capture projection omitted a parameter-only dimension witness");
  let program = checked "fun main() => (r:I64) do return 7 end" in
  ensure
    (Facts.project program = Facts.project program)
    "projection must be deterministic for an unchanged checked snapshot";
  Printf.printf "%d relational analysis checks passed\n" !checks
