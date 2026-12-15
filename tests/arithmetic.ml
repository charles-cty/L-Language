open L_language

let ensure condition message = if not condition then failwith message
let parse = Elaborate.parse_and_check ~file:"arithmetic.l"

let canonical_queries () =
  let open Prove in
  let num n = N (Z.of_int n) in
  let integer id = V (id, Core.Scalar Syntax.Integer) in
  let build offset swapped =
    let x = integer (offset + 1) and y = integer (offset + 2) and z = integer (offset + 3) in
    let data =
      V (offset + 4, Core.Array (Core.Scalar Syntax.Integer, [ Core.Known (Z.of_int 3) ]))
    in
    let read i = Op (`Index, [ data; num i ]) in
    let sum =
      if swapped then Op (`Plus, [ x; Op (`Plus, [ num 2; x ]) ])
      else Op (`Plus, [ Op (`Times, [ num 2; x ]); num 2 ])
    in
    let facts =
      [
        Op (`Le, [ z; read 2 ]);
        Op (`Le, [ read 2; num 4 ]);
        Op (`Le, [ y; z ]);
        Op (`Le, [ sum; y ]);
      ]
    in
    let facts =
      if swapped then
        Op (`And, [ Op (`Le, [ read 0; num 7 ]); Op (`Le, [ read 1; num 9 ]) ])
        :: Op (`Le, [ y; z ])
        :: List.rev facts
      else facts
    in
    let goal = if swapped then Op (`Ge, [ num 1; x ]) else Op (`Le, [ x; num 1 ]) in
    let problem, _, _ = Option.get (scalar_problem ~full:false facts goal) in
    ensure (List.length problem.facts = 4) "transitive relevance or duplicate facts";
    ensure (List.length problem.declarations = 4) "unused read declarations";
    Linear.script problem
  in
  let script = build 0 false in
  ensure
    (script = build 900 true)
    "variable names, assumption order or affine form changed the query";
  ensure (Smt.check script = Smt.Unsat) "transitively linked bound";
  let x = integer 0 and y = integer 1 in
  ensure
    (scalar_problem ~full:false [] (Op (`Lt, [ Op (`Times, [ x; y ]); num 4 ])) = None)
    "nonlinear multiplication passed the fragment boundary";
  ensure
    (scalar_problem ~full:false [] (Op (`Le, [ B false; x ])) = None)
    "Boolean arithmetic reached the solver";
  let unsupported = Op (`Equal, [ Op (`Times, [ x; y ]); num 0 ]) in
  let problem, omitted, _ =
    Option.get (scalar_problem ~full:false [ unsupported ] (Op (`Equal, [ x; num 0 ])))
  in
  ensure
    (omitted = 1 && Smt.check (Linear.script problem) = Smt.Sat)
    "unsupported premise used as a fact"

(* Enumerate the concrete integer interval independently of the verifier.
   Each generated affine function gets two tight and two off-by-one claims. *)
let interval_model () =
  let open Prove in
  let n k = N (Z.of_int k) in
  let x = V (1, Core.Scalar Syntax.Integer) in
  let random = Random.State.make [| 73; 192 |] in
  let before = Smt.query_count () in
  for _ = 1 to 150 do
    let low = Random.State.int random 17 - 8 in
    let width = Random.State.int random 9 in
    let a = Random.State.int random 17 - 8 and b = Random.State.int random 15 - 7 in
    let values = List.init (width + 1) (fun i -> (a * (low + i)) + b) in
    let minimum = List.fold_left min max_int values
    and maximum = List.fold_left max min_int values in
    let facts = [ Op (`Lt, [ n (low - 1); x ]); Op (`Lt, [ x; n (low + width + 1) ]) ] in
    let result = Op (`Plus, [ Op (`Times, [ n a; x ]); n b ]) in
    List.iter
      (fun (op, k, expected) ->
        let proved = Option.is_some (arithmetic ~local:true facts (Op (op, [ result; n k ]))) in
        ensure (proved = expected) "incorrect signed interval boundary")
      [ (`Le, maximum, true); (`Lt, maximum, false); (`Ge, minimum, true); (`Gt, minimum, false) ]
  done;
  ensure (Smt.query_count () = before) "local bounds invoked SMT"

let conditional_rewriting () =
  let p = parse (L_language.Modules.read "../examples/conditional_rewrite.l") in
  let report = Prove.run p in
  ensure (Prove.success report) "conditional arithmetic proof";
  let calls = List.filter (fun (r : Smt.request) -> List.hd r.purpose = "client") report.requests in
  let digest =
    match calls with
    | [ request ]
      when request.discharged && request.assumptions = 3
           && List.mem "rewrite cut premise 1" request.purpose ->
        request.digest
    | _ -> failwith "expected only the first rewrite premise to use SMT"
  in
  let client = List.find (fun (e : Prove.evidence) -> e.subject = "client") report.goals in
  ensure (List.mem "theorem:cut" client.dependencies) "residual SMT took priority over rewriting";
  ensure
    (match client.rule with
    | Some (Proof_rule.Chain (Rewrite { premises = [ (_, Linear_arithmetic id) ]; _ } :: _)) ->
        id = digest
    | _ -> false)
    "proof step lost its exact query";
  let json = Prove.json p report in
  ensure (Prove.replay p json) "arithmetic replay";
  let changed =
    match json with
    | `Assoc fields -> `Assoc (List.remove_assoc "smt_requests" fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay p changed)) "missing arithmetic trace replayed"

let local_fragment () =
  let p =
    parse
      {|
    fun local(x:Integer,y:Integer,n:Nat)
       requires x==y
       requires y>=3
       requires y<7
       ensures x>=3
       ensures y*2+1<=13
       ensures n>=0
       ensures 2*y==y+y
    do end
  |}
  in
  let report = Prove.run p in
  ensure (Prove.success report && report.requests = []) "internal reasoning bypassed";
  let p =
    parse
      {|
    fun guarded(x:Integer,b:Bool)
        requires b implies x>=7
        ensures x>=7
    do end
  |}
  in
  ensure (not (Prove.success (Prove.run p))) "assumption slicing dropped an implication guard";
  let audit =
    Audit.run (parse "fun inconsistent(x:Integer,y:Integer) requires y<0 requires y>0 do end")
  in
  ensure
    (match audit with
    | [ { Audit.status = Inconsistent; requests = [ r ]; _ } ] ->
        List.mem "entry feasibility" r.purpose
    | _ -> false)
    "entry audit discarded isolated constraints"

let () =
  canonical_queries ();
  interval_model ();
  conditional_rewriting ();
  local_fragment ();
  print_endline
    "Canonical queries, 600 signed interval boundaries, premise evidence and replay passed"
