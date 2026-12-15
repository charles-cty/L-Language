open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"guarded-induction.l" source

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path source =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel source)

let with_file suffix action =
  let path = Temp.file "l-guarded-induction-" suffix in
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

let native program =
  with_file "" (fun executable ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output:executable ~sanitize:true program
        ~entry:"main";
      let status, out, err = execute executable [] in
      ensure (status = Unix.WEXITED 0 && err = "") ("native guarded induction: " ^ err);
      out)

let good =
  [
    "theorem nonnegative[n:Nat](xs:Array[Integer,n],k:Nat):(forall i in iota(n). xs[i]>=0) implies k<=n \
     implies sum(take(k,xs))>=0 proof assume forall i in iota(n). xs[i]>=0 assume k<=n induct k do \
     case zero do show sum(take(k,xs))>=0 by arithmetic end case successor do have \
     sum(take(k-1,xs))>=0 by induction have xs[k-1]>=0 by arithmetic show sum(take(k,xs))>=0 by \
     induction end end end";
    "theorem upper[n:Nat](xs:Array[Integer,n],k:Nat):(forall i in iota(n). xs[i]<=2) implies k<=n \
     implies sum(take(k,xs))<=2*toInteger(k) proof assume forall i in iota(n). xs[i]<=2 assume \
     k<=n induct k do case zero do show sum(take(k,xs))<=2*toInteger(k) by arithmetic end case \
     successor do have sum(take(k-1,xs))<=2*toInteger(k-1) by induction have xs[k-1]<=2 by \
     arithmetic show sum(take(k,xs))<=2*toInteger(k) by induction end end end";
    "theorem disjoint(n:Nat):n==0 or n>=2 implies sum(iota(n))+1>=n proof assume n==0 or n>=2 \
     induct n do case zero do show sum(iota(n))+1>=n by arithmetic end case successor do case n==2 \
     do show sum(iota(n))+1>=n by arithmetic else have sum(iota(n-1))+1>=n-1 by induction show \
     sum(iota(n))+1>=n by induction end end end end";
    "theorem impossible(n:Nat):n<0 implies false proof assume n<0 induct n do case zero do end \
     case successor do end end end";
    "theorem guarded(n:Nat):n<=7 implies sum(iota(n))+1>=n proof assume n<=7 induct n do case zero \
     do show sum(iota(n))+1>=n by arithmetic end case successor do have sum(iota(n-1))+1>=n-1 by \
     induction show sum(iota(n))+1>=n by induction end end end";
    "theorem fixed(n:Nat):n==0 implies n==0 proof assume n==0 induct n do case zero do show n==0 \
     by arithmetic end case successor do end end end";
    "theorem positive(n:Nat):n>0 implies sum(iota(n))+1>=n proof assume n>0 induct n do case zero \
     do end case successor do case n==1 do show sum(iota(n))+1>=n by arithmetic else have \
     sum(iota(n-1))+1>=n-1 by induction show sum(iota(n))+1>=n by induction end end end end";
    "theorem independent(n:Nat,b:Bool):b implies n<=5 implies sum(iota(n))+1>=n proof assume b \
     assume n<=5 induct n do case zero do show sum(iota(n))+1>=n by arithmetic end case successor \
     do have sum(iota(n-1))+1>=n-1 by induction show sum(iota(n))+1>=n by induction end end end";
    "theorem conjunct(n:Nat):n<=5 and n>=0 implies sum(iota(n))+1>=n proof assume n<=5 and n>=0 \
     induct n do case zero do show sum(iota(n))+1>=n by arithmetic end case successor do have \
     sum(iota(n-1))+1>=n-1 by induction show sum(iota(n))+1>=n by induction end end end";
    "theorem arrayLength[n:Nat](input:Array[Integer,n],k:Nat):k<=n implies size(take(k,input))==k proof \
     assume k<=n induct k do case zero do show size(take(k,input))==k by arithmetic end case \
     successor do show size(take(k,input))==k by arithmetic end end end";
    "theorem noLeak(n:Nat,m:Nat):n<=m implies sum(iota(n))+1>=n proof assume n<=m induct n do case \
     zero do show sum(iota(n))+1>=n by arithmetic end case successor do have sum(iota(n-1))+1>=n-1 \
     by induction show sum(iota(n))+1>=n by induction end end end";
    "theorem strengthened(n:Nat):sum(iota(n))+1>=n proof have n>=0 by arithmetic induct n do case \
     zero do show sum(iota(n))+1>=n by arithmetic end case successor do have sum(iota(n-1))+1>=n-1 \
     by induction show sum(iota(n))+1>=n by induction end end end";
  ]

let bad =
  [
    "theorem base(n:Nat): n>0 proof induct n by auto end";
    "theorem step(n:Nat): n==0 proof induct n by auto end";
    "theorem lost(n:Nat): n>0 implies sum(iota(n))>=n proof assume n>0 induct n by auto end";
    "theorem undefined(n:Nat): n/0==n/0 proof induct n by auto end";
    "fun invalid(n:Nat) do have n>0 proof induct n by auto end end";
    "theorem wrongNonnegative[n:Nat](xs:Array[Integer,n],k:Nat):(forall i in iota(n). xs[i]>=0) implies \
     k<=n implies sum(take(k,xs))>=toInteger(k) proof assume forall i in iota(n). xs[i]>=0 assume \
     k<=n induct k do case zero do show sum(take(k,xs))>=toInteger(k) by arithmetic end case \
     successor do have sum(take(k-1,xs))>=toInteger(k-1) by induction have xs[k-1]>=0 by \
     arithmetic show sum(take(k,xs))>=toInteger(k) by induction end end end";
    "theorem wrongSparse(n:Nat):n==0 or n>=2 implies n==0 proof assume n==0 or n>=2 induct n do \
     case zero do show n==0 by arithmetic end case successor do have n-1==0 by induction show n==0 \
     by induction end end end";
    "theorem noAntecedent[n:Nat](xs:Array[Integer,n],k:Nat):k<=n implies sum(take(k,xs))>=0 proof assume \
     k<=n induct k do case zero do show sum(take(k,xs))>=0 by arithmetic end case successor do \
     have sum(take(k-1,xs))>=0 by induction show sum(take(k,xs))>=0 by induction end end end";
    "theorem falseGuard(n:Nat):n>0 implies n>1 proof assume n>0 induct n do case zero do end case \
     successor do show n>1 by induction end end end";
    "theorem falseBound(n:Nat):n<=7 implies n==0 proof assume n<=7 induct n do case zero do show \
     n==0 by arithmetic end case successor do show n==0 by induction end end end";
    "theorem lostGuard(n:Nat):n>0 implies sum(iota(n))>=n proof assume n>0 induct n do case zero \
     do end case successor do have sum(iota(n-1))>=n-1 by induction show sum(iota(n))>=n by \
     induction end end end";
    "theorem wrongBase(n:Nat):n<=7 implies n>0 proof assume n<=7 induct n do case zero do show n>0 \
     by arithmetic end case successor do show n>0 by arithmetic end end end";
    "theorem assumed(n:Nat):n==1 implies n==0 proof assume n==1 induct n do case zero do end case \
     successor do have n-1==0 by induction show n==0 by induction end end end";
    "theorem circular(n:Nat):n<=5 implies false proof assume n<=5 induct n do case zero do show \
     false by induction end case successor do show false by induction end end end";
    "theorem missing(n:Nat):n<=5 implies sum(iota(n))+3>=2*n proof assume n<=5 induct n do case \
     zero do show false by arithmetic end case successor do end end end";
    "theorem recurse(n:Nat):n<=5 implies sum(iota(n))+1>=n proof assume n<=5 induct n do case zero \
     do show sum(iota(n))+1>=n by arithmetic end case successor do induct n do case zero do end \
     case successor do end end end end end";
    "theorem undefined(n:Nat):n<=5 implies n==n proof assume n<=5 induct n do case zero do show \
     n==n by reflexivity end case successor do have 1/0==1/0 by reflexivity show n==n by \
     reflexivity end end end";
    "theorem uncheckedFold[n:Nat](input:Array[I64,n],k:Nat):k<=n implies \
     sum(take(k,input))==sum(take(k,input)) proof assume k<=n induct k do case zero do show \
     sum(take(k,input))==sum(take(k,input)) by reflexivity end case successor do show \
     sum(take(k,input))==sum(take(k,input)) by reflexivity end end end";
  ]

let () =
  List.iteri
    (fun index source ->
      let program = checked source in
      let report = Prove.run program in
      ensure (Prove.success report)
        (Printf.sprintf "guarded induction positive %d: %s" index
           (Yojson.Basic.to_string (Prove.json program report))))
    good;
  List.iteri
    (fun index source ->
      ensure
        (not (Prove.success (Prove.run (checked source))))
        (Printf.sprintf "proved invalid guarded induction %d" index))
    bad;
  let example = checked (read "../examples/guarded_induction.l") in
  let report = Prove.run example in
  ensure (Prove.success report) "bounded prefix induction example";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "guarded induction replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-24" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example old)) "guarded induction old report accepted";
  ensure
    (List.exists
       (fun (e : Prove.evidence) ->
         match e.rule with
         | Some (Proof_rule.Chain steps) ->
             List.exists
               (function
                 | Proof_rule.Local_fact { source; premises = _ :: _; _ } ->
                     List.mem (Prove.Op (`InductionHypothesis, [ source ])) e.assumptions
                 | _ -> false)
               steps
         | _ -> false)
       report.goals)
    "guarded hypothesis not consumed";
  let program = Prove.admit example in
  ensure (native program = "10") "guarded induction sanitized native";
  ensure
    (match Interpret.run program ~entry:"main" [] with
    | Ok value -> Interpret.display value = "10"
    | _ -> false)
    "guarded induction interpreter";
  let model =
    checked
      "fun lower[n:Nat](xs:Array[Integer,n],k:Nat) => (r:Bool) do return ((forall i in iota(n). \
       xs[i]>=1) and k<=n) implies sum(take(k,xs))>=toInteger(k) end fun \
       upper[n:Nat](xs:Array[Integer,n],k:Nat) => (r:Bool) do return ((forall i in iota(n). \
       xs[i]<=2) and k<=n) implies sum(take(k,xs))<=2*toInteger(k) end fun \
       raw[n:Nat](xs:Array[Integer,n],k:Nat) => (r:Bool) requires k<=n do return \
       sum(take(k,xs))>=toInteger(k) end fun prefix[n:Nat](xs:Array[Integer,n],k:Nat) => (r:Integer) \
       requires k<=n do return sum(take(k,xs)) end fun main() => (r:Nat) do return 10 end"
    |> Prove.admit
  in
  let nat n = Interpret.Num (Syntax.Nat, Z.of_int n) in
  let integer n = Interpret.Num (Syntax.Integer, Z.of_int n) in
  let random = Random.State.make [| 0x47554152; 0x444544 |] in
  for n = 0 to 24 do
    let positive = Array.init n (fun _ -> 1 + Random.State.int random 9) in
    let bounded = Array.init n (fun _ -> Random.State.int random 13 - 10) in
    let mixed = Array.init n (fun _ -> Random.State.int random 21 - 10) in
    let prefix values k =
      let total = ref Z.zero in
      for i = 0 to k - 1 do
        total := Z.add !total (Z.of_int values.(i))
      done;
      !total
    in
    List.iter
      (fun (entry, values) ->
        for k = 0 to n + 1 do
          let expected =
            let element_premise =
              Array.for_all (fun value -> if entry = "lower" then value >= 1 else value <= 2) values
            in
            (not element_premise) || k > n
            ||
            if entry = "lower" then Z.geq (prefix values k) (Z.of_int k)
            else Z.leq (prefix values k) (Z.of_int (2 * k))
          in
          match
            Interpret.run model ~entry [ Interpret.Vector (Array.map integer values); nat k ]
          with
          | Ok (Interpret.Bool actual) ->
              ensure (actual = expected) ("independent guarded prefix model " ^ entry)
          | Ok _ -> failwith "guarded prefix returned non-Bool"
          | Error error -> failwith error.message
        done)
      [ ("lower", positive); ("upper", bounded); ("lower", mixed); ("upper", mixed) ];
    List.iter
      (fun values ->
        for k = 0 to n do
          match
            Interpret.run model ~entry:"prefix"
              [ Interpret.Vector (Array.map integer values); nat k ]
          with
          | Ok (Interpret.Num (Syntax.Integer, actual)) ->
              ensure (Z.equal actual (prefix values k)) "independent signed prefix sum"
          | Ok _ -> failwith "prefix model returned non-Integer"
          | Error error -> failwith error.message
        done)
      [ positive; bounded; mixed ]
  done;
  List.iter
    (fun (values, k, expected) ->
      match
        Interpret.run model ~entry:"raw"
          [ Interpret.Vector (Array.of_list (List.map integer values)); nat k ]
      with
      | Ok (Interpret.Bool actual) -> ensure (actual = expected) "independent false prefix boundary"
      | Ok _ -> failwith "false-prefix model type"
      | Error error -> failwith error.message)
    [ ([ 0 ], 0, true); ([ 0 ], 1, false); ([ -3; 7 ], 1, false); ([ -3; 7 ], 2, true) ];
  with_file ".l" (fun path ->
      write path (read "../examples/guarded_induction.l");
      let status, _, errors = execute "../bin/main.exe" [ "prove"; path ] in
      ensure (status = Unix.WEXITED 0 && errors = "") "guarded induction CLI proof");
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "guarded.l"
      and application = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          List.iter Sys.remove [ library; application ];
          Unix.rmdir directory)
        (fun () ->
          write library
            "module G export theorem bound(n:Nat):n<=7 implies sum(iota(n))+1>=n proof assume n<=7 \
             induct n do case zero do show sum(iota(n))+1>=n by arithmetic end case successor do \
             have sum(iota(n-1))+1>=n-1 by induction show sum(iota(n))+1>=n by induction end end \
             end";
          write application
            "import \"guarded.l\" as G theorem use(m:Nat):m<=7 implies sum(iota(m))+1>=m proof \
             show m<=7 implies sum(iota(m))+1>=m by G::bound(m) end fun main() => (r:Nat) do \
             have sum(iota(5))+1>=5 by G::bound(5) return 10 end";
          let program = L_language.Modules.load ~file:application |> Elaborate.check in
          ensure (Prove.success (Prove.run program)) "guarded module theorem";
          let report = Prove.json program (Prove.run program) in
          ensure (Prove.replay program report) "guarded module replay";
          ensure (native (Prove.admit program) = "10") "guarded module native proof erasure";
          write library
            "module G export theorem bound(n:Nat):n<=7 implies sum(iota(n))+1>=n proof assume n<=7 \
             induct n do case zero do show false by arithmetic end case successor do show false by \
             arithmetic end end end";
          ensure
            (try
               ignore (L_language.Modules.load ~file:application |> Elaborate.check |> Prove.admit);
               false
             with Diagnostic.Error _ -> true)
            "unproved guarded export admitted have"));
  Printf.printf "%d guarded induction, premise, array prefix, domain, and native checks passed\n"
    !checks
