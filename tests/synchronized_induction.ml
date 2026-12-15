open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source =
  try Elaborate.parse_and_check ~file:"synchronized-induction.l" source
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
  let path = Temp.file "l-synchronized-induction-" suffix in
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

let good =
  [
    "theorem nested[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,n],zs:Array[Nat,m]):size(xs)+size(ys)+size(zs)==2*n+m \
     proof induct (xs,ys) do case empty do induct zs do case empty do show \
     size(xs)+size(ys)+size(zs)==2*n+m by arithmetic end case append do show \
     size(xs)+size(ys)+size(zs)==2*n+m by arithmetic end end end case append do show \
     size(xs)+size(ys)+size(zs)==2*n+m by arithmetic end end end";
    "theorem length[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):size(xs)==size(ys) proof induct (xs,ys) do case \
     empty do show size(xs)==size(ys) by arithmetic end case append do show size(xs)==size(ys) by \
     arithmetic end end end";
    "theorem separate[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,m]):n==m implies size(xs)==size(ys) proof \
     assume n==m induct (xs,ys) do case empty do show size(xs)==size(ys) by arithmetic end case \
     append do show size(xs)==size(ys) by arithmetic end end end";
    "theorem dynamic(xs:Bytes,ys:Bytes):size(xs)==size(ys) implies sum(xs)>=0 and sum(ys)>=0 proof \
     assume size(xs)==size(ys) induct (xs,ys) do case empty do show sum(xs)>=0 and sum(ys)>=0 by \
     arithmetic end case append do show sum(xs)>=0 and sum(ys)>=0 by induction end end end";
    "theorem mixed[n:Nat](xs:Array[Nat,n],ys:Bytes):n==size(ys) implies size(xs)==size(ys) proof assume \
     n==size(ys) induct (xs,ys) do case empty do show size(xs)==size(ys) by arithmetic end case \
     append do show size(xs)==size(ys) by arithmetic end end end";
    "theorem different[n:Nat](xs:Array[Nat,n],ys:Array[Bool,n]):size(xs)==size(ys) proof induct (xs,ys) do \
     case empty do show size(xs)==size(ys) by arithmetic end case append do show \
     size(xs)==size(ys) by arithmetic end end end";
    "theorem three[n:Nat](xs:Array[Nat,n],ys:Array[Bool,n],zs:Array[String,n]):size(xs)+size(ys)==2*size(zs) proof \
     induct (xs,ys,zs) do case empty do show size(xs)+size(ys)==2*size(zs) by arithmetic end case \
     append do show size(xs)+size(ys)==2*size(zs) by arithmetic end end end";
    "theorem reordered[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):size(xs)==size(ys) proof induct (ys,xs) do case \
     empty do show size(xs)==size(ys) by arithmetic end case append do show size(xs)==size(ys) by \
     arithmetic end end end";
    "theorem upper[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n]):(forall i in iota(n). xs[i]<=ys[i]) implies \
     sum(xs)<=sum(ys) proof assume forall i in iota(n). xs[i]<=ys[i] induct (xs,ys) do case empty \
     do show sum(xs)<=sum(ys) by arithmetic end case append do have \
     sum(take(n-1,xs))<=sum(take(n-1,ys)) by induction have xs[n-1]<=ys[n-1] by arithmetic show \
     sum(xs)<=sum(ys) by induction end end end";
    "theorem distinct[n:Nat,m:Nat](xs:Array[Integer,n],ys:Array[Integer,m]):n==m implies (forall i in iota(n). \
     xs[i]<=ys[i]) implies sum(xs)<=sum(ys) proof assume n==m assume forall i in iota(n). \
     xs[i]<=ys[i] induct (xs,ys) do case empty do show sum(xs)<=sum(ys) by arithmetic end case \
     append do have sum(take(n-1,xs))<=sum(take(m-1,ys)) by induction have xs[n-1]<=ys[m-1] by \
     arithmetic show sum(xs)<=sum(ys) by induction end end end";
    "theorem dynamicOrder(xs:Bytes,ys:Bytes):size(xs)==size(ys) implies (forall i in \
     iota(size(xs)). xs[i]<=ys[i]) implies sum(xs)<=sum(ys) proof assume size(xs)==size(ys) assume \
     forall i in iota(size(xs)). xs[i]<=ys[i] induct (xs,ys) do case empty do show \
     sum(xs)<=sum(ys) by arithmetic end case append do have \
     sum(take(size(xs)-1,xs))<=sum(take(size(ys)-1,ys)) by induction have \
     xs[size(xs)-1]<=ys[size(ys)-1] by arithmetic show sum(xs)<=sum(ys) by induction end end end";
    "theorem empty[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):n==0 implies sum(xs)==sum(ys) proof assume n==0 \
     induct (xs,ys) do case empty do show sum(xs)==sum(ys) by arithmetic end case append do end \
     end end";
    "fun generic[A,B,n:Nat](xs:Array[A,n],ys:Array[B,n]) do have size(xs)==size(ys) proof induct \
     (xs,ys) do case empty do show size(xs)==size(ys) by arithmetic end case append do show \
     size(xs)==size(ys) by arithmetic end end end end";
    "fun resource[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n],view:borrow MutSlice[Nat]) do have size(xs)==size(ys) \
     proof induct (xs,ys) do case empty do have viewLength(view)==viewLength(view) by reflexivity \
     show size(xs)==size(ys) by arithmetic end case append do show size(xs)==size(ys) by \
     arithmetic end end end end";
  ]

let bad =
  [
    "theorem noLength[n:Nat,m:Nat](x:Array[Nat,n],y:Array[Nat,m]): true proof induct (x,y) by auto end";
    "theorem dependent[n:Nat](x:Array[Nat,n],y:Array[Nat,n]): true proof induct x by auto end";
    "theorem third[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Bool,n],zs:Array[String,m]):true proof induct (xs,ys,zs)do \
     case empty do show true by reflexivity end case append do show true by reflexivity end end \
     end";
    "theorem predecessor[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n]):n>0 implies sum(xs)<=sum(ys) proof \
     assume n>0 induct (xs,ys) do case empty do end case append do have \
     sum(take(n-1,xs))<=sum(take(n-1,ys)) by induction show sum(xs)<=sum(ys) by induction end end \
     end";
    "theorem failed[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):true proof induct (xs,ys)do case empty do show \
     true by reflexivity end case append do have false by arithmetic show true by reflexivity end \
     end end";
    "theorem unrelated[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n]):sum(xs)==sum(ys) proof induct (xs,ys) \
     do case empty do show sum(xs)==sum(ys) by arithmetic end case append do have \
     sum(take(n-1,xs))==sum(take(n-1,ys)) by induction show sum(xs)==sum(ys) by induction end end \
     end";
    "theorem swapped[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n]):(forall i in iota(n). xs[i]<=ys[i]) \
     implies sum(ys)<=sum(xs) proof assume forall i in iota(n). xs[i]<=ys[i] induct (xs,ys) do \
     case empty do show sum(ys)<=sum(xs) by arithmetic end case append do have \
     sum(take(n-1,ys))<=sum(take(n-1,xs)) by induction have xs[n-1]<=ys[n-1] by arithmetic show \
     sum(ys)<=sum(xs) by induction end end end";
    "theorem distinct[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,m]):true proof induct (xs,ys) do case empty do \
     show true by reflexivity end case append do show true by reflexivity end end end";
    "theorem dynamic(xs:Bytes,ys:Bytes):true proof induct (xs,ys) do case empty do show true by \
     reflexivity end case append do show true by reflexivity end end end";
    "theorem guard[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,m],b:Bool):(b implies n==m) implies true proof \
     assume b implies n==m induct (xs,ys) do case empty do show true by reflexivity end case \
     append do show true by reflexivity end end end";
    "theorem omitted[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n],zs:Array[Nat,n]):true proof induct (xs,ys) do case empty \
     do show true by reflexivity end case append do show true by reflexivity end end end";
    "theorem nested[n:Nat](xs:Array[Array[Nat,n],n],ys:Array[Nat,n]):true proof induct (xs,ys) do case empty \
     do show true by reflexivity end case append do show true by reflexivity end end end";
    "theorem fixed(xs:Array[Nat,2],ys:Array[Nat,2]):true proof induct (xs,ys) do case empty do show true by \
     reflexivity end case append do show true by reflexivity end end end";
    "theorem repeated[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):true proof induct (xs,ys) do case empty do show \
     true by reflexivity end case append do induct (xs,ys) do case empty do end case append do end \
     end end end end";
    "theorem overflow[n:Nat](xs:Array[I64,n],ys:Array[I64,n]):sum(xs)==sum(xs) proof induct (xs,ys) do case \
     empty do show sum(xs)==sum(xs) by reflexivity end case append do show sum(xs)==sum(xs) by \
     reflexivity end end end";
    "theorem wrongDomain[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]):true proof induct (xs,ys) do case empty do \
     show true by reflexivity end case append do have xs[n]==ys[n] by arithmetic show true by \
     reflexivity end end end";
    "fun invalidLoop[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]) do var i:Nat=0 while i<1 invariant false do have \
     false proof induct (xs,ys) do case empty do show false by arithmetic end case append do show \
     false by arithmetic end end end i:=1 end end";
    "fun local[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]) do let extra:Array[Nat,n]=iota(n) have true proof induct \
     (xs,ys) do case empty do show true by reflexivity end case append do show true by reflexivity \
     end end end end";
    "fun forgotten[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n]) do have size(xs)==size(ys) proof induct (xs,ys) do \
     case empty do show size(xs)==size(ys) by arithmetic end case append do show \
     size(xs)==size(ys) by arithmetic end end end have n==0 by arithmetic end";
  ]

let rejected =
  [
    "theorem duplicate[n:Nat](xs:Array[Nat,n]):true proof induct (xs,xs) by auto end";
    "theorem empty():true proof induct () by auto end";
    "theorem mixed[n:Nat](xs:Array[Nat,n],k:Nat):true proof induct (xs,k) by auto end";
    "theorem bad(k:Integer):true proof induct k by auto end";
    "fun shadow(n:Nat) do let n:Nat=0 have true proof induct n by auto end end";
    "theorem duplicate[n:Nat](xs:Array[Nat,n]):true proof induct (xs,xs) do case empty do end case \
     append do end end end";
    "theorem absent[n:Nat](xs:Array[Nat,n]):true proof induct (xs,ys) do case empty do end case append \
     do end end end";
    "theorem scalar[n:Nat](xs:Array[Nat,n],y:Nat):true proof induct (xs,y) do case empty do end case \
     append do end end end";
    "theorem empty():true proof induct () do case empty do end case append do end end end";
    "theorem natural(n:Nat,m:Nat):true proof induct (n,m) do case zero do end case successor do \
     end end end";
    "fun shadow[n:Nat](xs:Array[Nat,n],ys:Array[Nat,n])do let ys:Nat=0 have true proof induct (xs,ys)do case \
     empty do end case append do end end end end";
    "fun resource(xs:borrow MutSlice[Nat],ys:borrow MutSlice[Nat])do have true proof induct \
     (xs,ys)do case empty do end case append do end end end end";
  ]

let good_program source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (e : Prove.evidence) ->
        if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
      report.goals;
  ensure (Prove.success report) source;
  ignore (Prove.admit program);
  program

let () =
  let model =
    Syntax.parse ~file:"synchronized-gap-model.l"
      "theorem gap[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n]): (forall i in iota(n). \
       ys[i]>=xs[i]+minimumGap) implies sum(ys)>=sum(xs)+perItemGap*toInteger(n) proof assume \
       forall i in iota(n). ys[i]>=xs[i]+minimumGap induct (xs,ys) do case empty do show \
       sum(ys)>=sum(xs)+perItemGap*toInteger(n) by arithmetic end case append do have \
       sum(take(n-1,ys))>=sum(take(n-1,xs))+perItemGap*toInteger(n-1) by induction have \
       ys[n-1]>=xs[n-1]+minimumGap by arithmetic show sum(ys)>=sum(xs)+perItemGap*toInteger(n) by \
       induction end end end"
  in
  let theorem = List.hd model.theorems in
  for gap = -2 to 2 do
    for required = -2 to 2 do
      let rec expression (source : Syntax.expr) =
        let node =
          match source.node with
          | Syntax.Name "minimumGap" -> Syntax.Number (Z.of_int gap)
          | Syntax.Name "perItemGap" -> Syntax.Number (Z.of_int required)
          | Syntax.Binary (op, a, b) -> Syntax.Binary (op, expression a, expression b)
          | Syntax.Unary (op, x) -> Syntax.Unary (op, expression x)
          | Syntax.Call (f, args) -> Syntax.Call (expression f, List.map expression args)
          | Syntax.Index (x, i) -> Syntax.Index (expression x, expression i)
          | Syntax.Quantify (q, n, d, p) -> Syntax.Quantify (q, n, expression d, expression p)
          | node -> node
        in
        { source with node }
      in
      let rec proof commands =
        List.map
          (function
            | Syntax.Assume claim -> Syntax.Assume (expression claim)
            | Syntax.Have (claim, r) -> Syntax.Have (expression claim, r)
            | Syntax.Show (claim, r) -> Syntax.Show (expression claim, r)
            | Syntax.Induct (names, Branches (kind, base, step), at) ->
                Syntax.Induct (names, Branches (kind, proof base, proof step), at)
            | _ -> assert false)
          commands
      in
      let instance =
        { theorem with proposition = expression theorem.proposition; proof = proof theorem.proof }
      in
      let automatic =
        List.map
          (function
            | Syntax.Induct (names, _, at) -> Syntax.Induct (names, Automatic, at)
            | command -> command)
          instance.proof
      in
      (* Each pair contributes at least gap. A one-element pair (0,gap)
         refutes a required per-element gap greater than gap. *)
      List.iter
        (fun proof ->
          let program = Elaborate.check { model with theorems = [ { instance with proof } ] } in
          ensure
            (Prove.success (Prove.run program) = (gap >= required))
            "synchronized induction differs from independent difference-sum model")
        [ instance.proof; automatic ]
    done
  done;
  List.iter (fun source -> ignore (good_program source)) good;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source;
      if Core.proofs program <> [] then
        ensure
          (try
             ignore (Prove.admit program);
             false
           with Diagnostic.Error _ -> true)
          ("unproved synchronized induction admitted: " ^ source))
    bad;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (Elaborate.parse_and_check ~file:"rejected-synchronized-induction.l" source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  with_file ".l" (fun source ->
      write source
        "fun wrong[n:Nat,m:Nat](xs:Array[Nat,n],ys:Array[Nat,m]) do have true proof induct (xs,ys) do case \
         empty do show true by reflexivity end case append do show true by reflexivity end end end \
         end";
      with_file "" (fun output ->
          List.iter
            (fun arguments ->
              let status, _, errors = execute "../bin/main.exe" arguments in
              ensure
                (status = Unix.WEXITED 1
                && String.ends_with ~suffix:"have claim is unproved; execution rejected" errors)
                "synchronized length admission")
            [
              [ "check"; source ];
              [ "run"; source ];
              [ "build"; source; "-o"; output ];
              [ "build"; source; "--development"; "-o"; output ];
            ]));
  let program = good_program (read "../examples/synchronized_induction.l") in
  let report = Prove.run program in
  let record = Prove.json program report in
  ensure (Prove.replay program record) "synchronized induction replay";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         e.goal = "induction on left, right" && List.mem "trusted vector induction" e.dependencies)
       report.goals)
    "synchronized induction evidence";
  let admitted = Prove.admit program in
  let rec vectors length =
    if length = 0 then [ [] ]
    else
      List.concat_map
        (fun tail -> List.map (fun value -> value :: tail) [ 0; 1; 4 ])
        (vectors (length - 1))
  in
  let inputs = List.concat_map vectors [ 0; 1; 2; 3 ] in
  let input values =
    Interpret.Vector
      (Array.of_list (List.map (fun value -> Interpret.Num (Syntax.Nat, Z.of_int value)) values))
  in
  List.iter
    (fun left ->
      List.iter
        (fun right ->
          let valid = List.length left = List.length right && List.for_all2 ( <= ) left right in
          let left_sum = List.fold_left ( + ) 0 left and right_sum = List.fold_left ( + ) 0 right in
          ensure
            (match Interpret.run admitted ~entry:"orderedTotals" [ input left; input right ] with
            | Ok (Interpret.Tuple [ Interpret.Num (_, a); Interpret.Num (_, b) ]) ->
                valid
                && Z.equal a (Z.of_int left_sum)
                && Z.equal b (Z.of_int right_sum)
                && left_sum <= right_sum
            | Error _ -> not valid
            | _ -> false)
            "independent paired-vector shape, order, and sum model")
        inputs)
    inputs;
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "(4,13)"
    | _ -> false)
    "synchronized induction interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, result, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && result = "(4,13)" && errors = "")
        "synchronized induction native");
  let stale =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (key, value) ->
               (key, if key = "rules_version" then `String "l-rules-37" else value))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program stale)) "pre-synchronized-induction report replayed";
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "lemmas.l"
      and main = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter (fun path -> if Sys.file_exists path then Sys.remove path) [ library; main ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Lemmas export theorem lengths[n:Nat](xs:Array[Nat,n],ys:Array[Bool,n]): size(xs)==size(ys) \
             proof induct (xs,ys)do case empty do show size(xs)==size(ys)by arithmetic end case \
             append do show size(xs)==size(ys)by arithmetic end end end";
          write main
            "import \"lemmas.l\" as L fun count[n:Nat](xs:Array[Nat,n],ys:Array[Bool,n]) => (r:Nat) ensures \
             r==size(ys) do have size(xs)==size(ys)by L::lengths(xs,ys) return size(xs)end fun \
             main() => (r:Nat)do return count([3,7],[true,false])end";
          let imported = L_language.Modules.load ~file:main |> Elaborate.check in
          let report = Prove.run imported in
          ensure (Prove.success report) "imported synchronized induction";
          let proof = Prove.json imported report in
          ensure (Prove.replay imported proof) "imported synchronized induction replay";
          ensure
            (List.exists
               (fun (e : Prove.evidence) ->
                 e.subject = "count"
                 && List.mem "trusted vector induction" e.dependencies
                 && List.mem "theorem:Lemmas::lengths" e.dependencies)
               report.goals)
            "synchronized induction dependencies lost through theorem import";
          write library
            "module Lemmas export theorem lengths[n:Nat](xs:Array[Nat,n],ys:Array[Bool,n]): \
             size(xs)==size(ys)proof induct (xs,ys)do case empty do show size(xs)==size(ys)by \
             arithmetic end case append do have false by arithmetic show size(xs)==size(ys)by \
             arithmetic end end end";
          let changed = L_language.Modules.load ~file:main |> Elaborate.check in
          ensure (not (Prove.replay changed proof)) "changed synchronized induction replayed";
          ensure
            (try
               ignore (Prove.admit changed);
               false
             with Diagnostic.Error _ -> true)
            "failed imported synchronized proof supplied erased evidence"));
  Printf.printf
    "%d synchronized vector induction, length, premise, state, replay, and native checks passed\n"
    !checks
