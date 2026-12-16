open Logic_term
(** First-order, directed rewriting. A theory contains only established theorems. The simplifier has
    no knowledge of individual mathematical functions. *)

type rule = {
  name : string;
  lhs : expression;
  rhs : expression;
  guards : expression list;
  parameters : Core.binding list;
  dimensions : Core.binding list;
  dependencies : string list;
  permutative : bool;
}

module Index = Map.Make (struct
  type t = Proof_symbol.t * int

  let key = function `Call (symbol, -1, _), arity -> (`Call (symbol, -1, []), arity) | key -> key
  let compare a b = Stdlib.compare (key a) (key b)
end)

type theory = rule list Index.t

let empty = Index.empty

(* Do not cross logical binders or treat domain markers, execution events or
   private state descriptors as value constructors. *)
let value_head : Proof_symbol.t -> bool = function
  | `Forall | `Exists | `Old | `Apply | `RankCallback | `RankValue | `BufferCapacity | `BufferLength
  | `BufferReserve | `BufferTruncate | `BufferValues | `Fill | `TryAppend | `Values | `ViewLength
  | `ViewWrite | `Independent ->
      false
  | `Call (_, -1, _) -> true
  | #Operator.t
  | `Pointwise _ | `Index | `Tuple | `Vector | `Projection | `Record _ | `Variant | `Constructor _
  | `Nominal _ | `Text _ | `If ->
      true
  | _ -> false

let rec weight = function
  | Op (_, args) -> List.fold_left (fun n t -> n + weight t) 1 args
  | Closure (_, body) -> 1 + weight body
  | Gather (a, b) -> 1 + weight a + weight b
  | _ -> 1

let order a b =
  let by_size = compare (weight a) (weight b) in
  if by_size <> 0 then by_size else compare a b

let orient a b = if order a b < 0 then (b, a) else (a, b)

let rec variables set = function
  | V (id, _) -> IntSet.add id set
  | Op (_, args) -> List.fold_left variables set args
  | Gather (a, b) -> variables (variables set a) b
  | _ -> set

let rec first_order = function
  | N _ | B _ | V _ -> true
  | Op (op, args) -> value_head op && List.for_all first_order args
  | Gather (x, i) -> first_order x && first_order i
  | _ -> false

(* A quantified side condition is discharged as a whole, never matched
   under a binder. The caller alpha-renames it before instantiation. *)
let rec premise = function
  | Op ((`Forall | `Exists), [ V _; domain; body ]) -> first_order domain && premise body
  | p -> first_order p

let compile ~name ~parameters ~dimensions ~dependencies formula =
  let rec consequence = function
    | Op (op, V (id, _) :: args)
      when List.exists
             (fun (p : Core.binding) ->
               p.uid = id && match p.typ with Storage _ -> true | _ -> false)
             parameters -> (
        match op with
        | `BufferCapacity | `BufferLength | `BufferValues | `Values | `ViewLength | `ViewAt ->
            List.for_all consequence args
        | _ -> false)
    | Op (`Apply, V (id, _) :: args) ->
        List.exists (fun (p : Core.binding) -> p.total_callback && p.uid = id) parameters
        && List.for_all consequence args
    | Op (op, args) -> value_head op && List.for_all consequence args
    | Gather (a, i) -> consequence a && consequence i
    | t -> first_order t
  in
  let rec split guards = function
    | Op (`Implies, [ p; q ]) -> split (p :: guards) q
    | Op ((`Equal | `Iff), [ (Op (head, args) as lhs); rhs ]) ->
        let ids = variables IntSet.empty lhs in
        let bound (b : Core.binding) =
          IntSet.mem b.uid ids
          || (not b.total_callback)
             && (not (IntSet.mem b.uid (variables IntSet.empty rhs)))
             && List.exists
                  (function
                    | Op ((`Forall | `Exists), _) as g ->
                        IntSet.mem b.uid (variables IntSet.empty g)
                    | _ -> false)
                  guards
        in
        if
          not
            (first_order lhs && consequence rhs && List.for_all premise guards
           && List.for_all bound parameters)
        then None
        else
          let permutative =
            match rhs with
            | Op (other, values) ->
                other = head && List.sort compare args = List.sort compare values
            | _ -> false
          in
          Some
            ( (head, List.length args),
              {
                name;
                lhs;
                rhs;
                guards = List.rev guards;
                parameters;
                dimensions;
                dependencies;
                permutative;
              } )
    | _ -> None
  in
  split [] formula

let add (key, rule) theory =
  Index.update key (fun rules -> Some (rule :: Option.value ~default:[] rules)) theory

let rec match_term env pattern actual =
  match (pattern, actual) with
  | V (id, _), value -> (
      match IntMap.find_opt id env with
      | None -> Some (IntMap.add id value env)
      | Some previous when previous = value -> Some env
      | _ -> None)
  | Op (op, args), Op (other, values) when op = other && List.length args = List.length values ->
      List.fold_left2
        (fun env x y -> Option.bind env (fun env -> match_term env x y))
        (Some env) args values
  | Op (`Call (symbol, -1, _), args), Op (`Call (other, -1, _), values)
    when symbol = other && List.length args = List.length values ->
      List.fold_left2
        (fun env x y -> Option.bind env (fun env -> match_term env x y))
        (Some env) args values
  | Gather (x, i), Gather (y, j) -> Option.bind (match_term env x y) (fun env -> match_term env i j)
  | _ when pattern = actual -> Some env
  | _ -> None

(* ACL2-style free-variable matching. A fact is only a source of candidate
   substitutions. Every guard, including the trigger itself, is subsequently
   proved again. A locally bound variable may never escape a trigger. *)
let bind_free ~canonical ~facts ~parameters ~guards env =
  let missing env = List.filter (fun (p : Core.binding) -> not (IntMap.mem p.uid env)) parameters in
  if missing env = [] then [ env ]
  else
    let rec closed = function
      | Op (`Bound, _) | Closure _ | Unknown _ -> false
      | Op (_, args) -> List.for_all closed args
      | Gather (x, i) -> closed x && closed i
      | _ -> true
    in
    let budget = ref 256 in
    let facts = List.map canonical facts in
    let rec search env =
      match missing env with
      | [] -> [ env ]
      | p :: _ ->
          List.concat_map
            (fun guard ->
              let pattern = canonical guard in
              if not (IntSet.mem p.uid (variables IntSet.empty pattern)) then []
              else
                List.concat_map
                  (fun fact ->
                    if !budget = 0 then []
                    else (
                      decr budget;
                      match match_term env pattern fact with
                      | Some next
                        when IntMap.mem p.uid next && IntMap.for_all (fun _ -> closed) next ->
                          search next
                      | _ -> []))
                  facts)
            guards
    in
    search env

(* Eliminate a universally defined read at a particular coordinate. Keep
   this as a fallback so that an expanding definition cannot starve simpler
   proofs. The range premise is proved in the original context. *)
let eliminate_read ~prove ~range ~normalize ~facts goal =
  let rec find = function
    | Op (`Index, [ (V (_, Core.Array (_, [ _ ])) as array); index ]) as read -> (
        let use = function
          | Op
              ( `Forall,
                [
                  (V (id, Core.Scalar Syntax.Nat) as binder);
                  Op (`Iota, [ length ]);
                  Op (`Equal, [ Op (`Index, [ a; i ]); rhs ]);
                ] ) as source
            when array = a && i = binder && first_order rhs
                 && (not (IntSet.mem id (variables IntSet.empty a)))
                 && (not (IntSet.mem id (variables IntSet.empty length)))
                 && not
                      (IntSet.mem
                         (match a with V (uid, _) -> uid | _ -> assert false)
                         (variables IntSet.empty rhs)) ->
              let guard = range index length in
              let after = normalize (substitute (IntMap.singleton id index) rhs) in
              if after = read then None
              else
                Option.map
                  (fun proof ->
                    ( read,
                      after,
                      Proof_rule.Local_fact
                        {
                          source;
                          conclusion = Op (`Equal, [ read; after ]);
                          premises = [ (guard, proof) ];
                        } ))
                  (prove guard)
          | _ -> None
        in
        match List.find_map use facts with None -> find index | result -> result)
    | Op (head, args) when value_head head -> List.find_map find args
    | Gather (a, i) -> List.find_map find [ a; i ]
    | _ -> None
  in
  find goal

let rec collect f = function
  | [] -> Some []
  | x :: xs -> Option.bind (f x) (fun y -> Option.map (List.cons y) (collect f xs))

let relieve ~prove ~blocked label terms =
  let check (usage, term) =
    match prove usage term with
    | None ->
        blocked term;
        None
    | Some proof -> Some (term, proof)
  in
  collect check (List.mapi (fun i term -> (Printf.sprintf "%s %d" label (i + 1), term)) terms)

(* Shape constraints from matching are ordinary subgoals. In particular a
   repeated dimension cannot silently acquire the last argument's extent. *)
let apply ~canonical ~facts ~limit ~instantiate ~normalize ~prove ~blocked ~branch term rule =
  let ( let* ) = Option.bind in
  let* matched = match_term IntMap.empty rule.lhs term in
  bind_free ~canonical ~facts ~parameters:rule.parameters ~guards:rule.guards matched
  |> List.find_map (fun matched ->
         let* instance_of, shapes = instantiate rule matched term in
         let replace t = normalize (instance_of t) in
         let instance = instance_of rule.rhs in
         if weight instance > limit then None
         else
           let result = normalize instance in
           if
             result = term
             || (rule.permutative && order term result <= 0)
             || instance_of rule.lhs <> term
           then None
           else
             let label kind = Printf.sprintf "rewrite %s %s" rule.name kind in
             let* shapes = relieve ~prove ~blocked:ignore (label "shape") shapes in
             let blocked = if branch = [] then blocked else ignore in
             let* guards =
               relieve ~prove ~blocked (label "premise") (List.map replace rule.guards)
             in
             Some
               ( result,
                 Proof_rule.Rewrite
                   {
                     theorem = rule.name;
                     dependencies = rule.dependencies;
                     before = term;
                     after = result;
                     branch;
                     premises = shapes @ guards;
                   } ))

(* Local variables are rigid. Extract only consequences whose terms occur
   in the goal. A conclusion enters the context after all guards hold. *)
let local_fact ~prove ~blocked ~occurs ~sources facts =
  let relevant = function
    | Op ((`Equal | `Iff), [ a; b ]) -> occurs (fst (orient a b))
    | Op (#Operator.comparison, [ a; b ]) ->
        let operand = function N _ -> false | x -> occurs x in
        operand a || operand b
    | Op (`Not, [ p ]) -> occurs p
    | p -> occurs p
  in
  let rec clauses source guards = function
    | Op (`Implies, [ p; q ]) -> clauses source (p :: guards) q
    | Op (`And, [ p; q ]) -> clauses source guards p @ clauses source guards q
    | conclusion when guards <> [] && (not (List.mem conclusion facts)) && relevant conclusion ->
        [ (source, List.rev guards, conclusion) ]
    | _ -> []
  in
  let activate (source, guards, conclusion) =
    Option.map
      (fun premises -> (conclusion, Proof_rule.Local_fact { source; conclusion; premises }))
      (relieve ~prove ~blocked "local premise" guards)
  in
  List.find_map
    (fun source ->
      if List.mem source facts then List.find_map activate (clauses source [] source) else None)
    sources

let assumptions facts =
  List.filter_map
    (function
      | Op ((`Equal | `Iff), [ a; b ]) when a <> b -> Some (orient a b)
      | Op (`Not, [ p ]) -> Some (p, B false)
      | Op (op, _) as p when value_head op -> Some (p, B true)
      | V (_, Core.Scalar Syntax.Bool) as p -> Some (p, B true)
      | _ -> None)
    facts
  |> List.sort_uniq compare

(* The active chain stops inverse rules. The bounded number of successful
   replacements and the size limit also bound expanding rules. *)
let simplify ~canonical ~decide ~blocked ~fuel ~limit ~normalize ~instantiate ~prove ~rules ~facts
    goal =
  let steps = ref [] in
  let rec visit local known active term =
    if !fuel <= 0 || List.mem term active then term
    else
      let descend = visit local known active in
      (* Use an exact fact before reducing its arguments. A substitution
         in an argument can otherwise hide the whole left-hand side. *)
      let reduced =
        if List.mem_assoc term known then term
        else
          match term with
          | Op (`If, [ test; yes; no ]) -> (
              let test = descend test in
              let branch condition body =
                visit (condition :: local) (assumptions [ condition ] @ known) active body
              in
              let choose reason body =
                decr fuel;
                steps := reason :: !steps;
                descend body
              in
              let negative = Op (`Not, [ test ]) in
              match test with
              | B true -> descend yes
              | B false -> descend no
              | _ -> (
                  match decide local test with
                  | Some proof -> choose proof yes
                  | None -> (
                      match decide local negative with
                      | Some proof -> choose proof no
                      | None ->
                          if local = [] then blocked test;
                          let yes = branch test yes in
                          let no = branch negative no in
                          normalize (Op (`If, [ test; yes; no ])))))
          | Op (`Apply, callback :: args) ->
              normalize (Op (`Apply, callback :: List.map descend args))
          | Op (op, args) when value_head op -> normalize (Op (op, List.map descend args))
          | Gather (a, b) -> normalize (Gather (descend a, descend b))
          | _ -> term
      in
      let candidate =
        match List.assoc_opt reduced known with
        | Some result -> Some (result, Proof_rule.Contextual (reduced, result))
        | None -> (
            match reduced with
            | Op (head, args) when value_head head ->
                List.find_map
                  (apply ~canonical ~facts:(local @ facts) ~limit ~normalize ~instantiate ~blocked
                     ~prove:(prove local) ~branch:local reduced)
                  (rules (head, List.length args) reduced)
            | _ -> None)
      in
      match candidate with
      | Some (value, proof)
        when !fuel > 0 && value <> reduced && weight value <= limit && not (List.mem value active)
        ->
          decr fuel;
          steps := proof :: !steps;
          visit local known (reduced :: active) value
      | _ -> reduced
  in
  let result = visit [] (assumptions facts) [] goal in
  if result = goal || weight result > limit then None else Some (result, List.rev !steps)

let congruence prove a b =
  let arguments = function
    | Op (`Apply, callback :: args) -> Some (`Callback callback, args)
    | Op (op, args) when value_head op -> Some (`Operator op, args)
    | Gather (a, i) -> Some (`Gather, [ a; i ])
    | _ -> None
  in
  match (arguments a, arguments b) with
  | Some (f, xs), Some (g, ys) when f = g && List.length xs = List.length ys ->
      let pairs = List.combine xs ys in
      let subgoals = List.filter (fun (x, y) -> x <> y) pairs in
      if subgoals = [] then Some Proof_rule.Assumption
      else
        Option.map
          (fun proofs -> Proof_rule.Congruence proofs)
          (collect (fun (x, y) -> prove (Op (`Equal, [ x; y ]))) subgoals)
  | _ -> None

(* Cross-fertilize first-order hypotheses. Only replace proper subterms,
   using an oriented equality from another conjunct. Never descend into a
   binder or an opaque computation. *)
let fertilize ~normalize facts =
  let equalities =
    List.filter_map
      (function
        | Op (`Equal, [ a; b ]) when a <> b && first_order a && first_order b -> Some (orient a b)
        | _ -> None)
      facts
  in
  let rec reduce t =
    let reduced =
      match t with
      | Op (head, args) when value_head head -> normalize (Op (head, List.map reduce args))
      | Gather (a, i) -> normalize (Gather (reduce a, reduce i))
      | _ -> t
    in
    Option.value ~default:reduced (List.assoc_opt reduced equalities)
  in
  if equalities = [] then []
  else
    List.filter_map
      (function
        | Op (((`Equal | #Operator.comparison) as head), [ a; b ]) as fact when first_order fact ->
            let next = normalize (Op (head, [ reduce a; reduce b ])) in
            if next = B true || List.mem next facts then None
            else Some (next, Proof_rule.Contextual (fact, next))
        | _ -> None)
      facts
