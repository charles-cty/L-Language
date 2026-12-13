(* The scalar boundary of the verifier. All names and terms here belong to
   the quantifier-free integer and Boolean fragment. *)
open Smt_term

module Symbols = Set.Make (struct
  type t = symbol

  let compare = Stdlib.compare
end)

module Terms = Map.Make (struct
  type nonrec t = t

  let compare = Stdlib.compare
end)

type problem = { declarations : (symbol * Syntax.scalar) list; facts : t list; goal : t }

let rec symbols acc = function
  | Var id -> Symbols.add id acc
  | Int _ | Bool _ -> acc
  | Negate a | Not a -> symbols acc a
  | Binary (_, a, b) -> symbols (symbols acc a) b
  | If (c, a, b) -> symbols (symbols (symbols acc c) a) b

let rec rename f = function
  | Var id -> Var (f id)
  | (Int _ | Bool _) as t -> t
  | Negate t -> Negate (rename f t)
  | Not t -> Not (rename f t)
  | Binary (op, a, b) -> Binary (op, rename f a, rename f b)
  | If (c, a, b) -> If (rename f c, rename f a, rename f b)

exception Outside_fragment

(* Validate before cancellation. Even zero times an ill-sorted term cannot
   enter the trusted arithmetic path. *)
let boolean sort term =
  let require condition = if not condition then raise Outside_fragment in
  let rec is_bool = function
    | Bool _ -> true
    | Int _ -> false
    | Var id -> (
        match sort id with
        | Syntax.Bool -> true
        | Nat | I64 | Integer -> false
        | Unit | String -> raise Outside_fragment)
    | Negate a ->
        require (not (is_bool a));
        false
    | Not a ->
        require (is_bool a);
        true
    | If (c, a, b) ->
        require (is_bool c);
        let t = is_bool a in
        require (is_bool b = t);
        t
    | Binary (op, a, b) -> (
        let left = is_bool a in
        require (left = is_bool b);
        match op with
        | `Equal | `NotEqual -> true
        | `And | `Or | `Implies ->
            require left;
            true
        | #Operator.comparison ->
            require (not left);
            true
        | `Times ->
            require ((not left) && match (a, b) with Int _, _ | _, Int _ -> true | _ -> false);
            false
        | `Plus | `Minus ->
            require (not left);
            false)
  in
  try is_bool term with Outside_fragment -> false

(* Collect an affine combination. A conditional with normalized branches
   acts as one summand. *)
let rec normalize term =
  let rec collect coefficient (terms, constant) = function
    | Int n -> (terms, Z.add constant (Z.mul coefficient n))
    | Negate a -> collect (Z.neg coefficient) (terms, constant) a
    | Binary (((`Plus | `Minus) as op), a, b) ->
        let acc = collect coefficient (terms, constant) a in
        collect (if op = `Plus then coefficient else Z.neg coefficient) acc b
    | Binary (`Times, Int n, t) | Binary (`Times, t, Int n) ->
        collect (Z.mul coefficient n) (terms, constant) t
    | Binary (`Times, _, _) -> raise Outside_fragment
    | atom ->
        let add old = Some (Z.add coefficient (Option.value old ~default:Z.zero)) in
        (Terms.update (normalize atom) add terms, constant)
  in
  match term with
  | Negate _ | Binary ((`Plus | `Minus | `Times), _, _) ->
      let terms, constant = collect Z.one (Terms.empty, Z.zero) term in
      let append t = function None -> Some t | Some a -> Some (Binary (`Plus, a, t)) in
      let add t n acc =
        if Z.equal n Z.zero then acc
        else append (if Z.equal n Z.one then t else Binary (`Times, Int n, t)) acc
      in
      let sum = Terms.fold add terms None in
      if Z.equal constant Z.zero then Option.value ~default:(Int Z.zero) sum
      else Option.get (append (Int constant) sum)
  | Binary (op, a, b) -> (
      let a = normalize a and b = normalize b in
      match op with
      | `Gt -> Binary (`Lt, b, a)
      | `Ge -> Binary (`Le, b, a)
      | (`Equal | `NotEqual | `And | `Or) when compare a b > 0 -> Binary (op, b, a)
      | _ -> Binary (op, a, b))
  | Not a -> Not (normalize a)
  | If (c, a, b) -> If (normalize c, normalize a, normalize b)
  | Int _ | Bool _ | Var _ -> term

let rec conjuncts = function Binary (`And, a, b) -> conjuncts a @ conjuncts b | x -> [ x ]

(* Keep whole implications and disjunctions. Only top-level conjunctions
   can split. A closed goal can require a contradiction anywhere. *)
let relevant goal facts =
  let root = symbols Symbols.empty goal in
  if Symbols.is_empty root then facts
  else
    let rec visit seen selected pending =
      let connected, rest =
        List.partition
          (fun (_, ids) -> Symbols.is_empty ids || not (Symbols.disjoint seen ids))
          pending
      in
      match connected with
      | [] -> selected
      | _ ->
          let seen = List.fold_left (fun seen (_, ids) -> Symbols.union seen ids) seen connected in
          visit seen (List.rev_append (List.map fst connected) selected) rest
    in
    visit root [] (List.map (fun t -> (t, symbols Symbols.empty t)) facts)

let prepare ~full ~sort ~stable facts goal =
  let canonical term = normalize (rename stable term) in
  let goal = canonical goal in
  let facts = List.concat_map conjuncts facts |> List.map canonical in
  let facts = if full then facts else relevant goal facts in
  let used = List.fold_left symbols (symbols Symbols.empty goal) facts |> Symbols.elements in
  let names = List.mapi (fun i id -> (id, Binding i)) used in
  let compact t = rename (fun id -> List.assoc id names) t in
  let declarations = List.map (fun (id, name) -> (name, sort id)) names in
  { declarations; facts = List.map compact facts |> List.sort_uniq compare; goal = compact goal }

let script p = query p.declarations p.facts p.goal

(* Inclusive integer bounds. Only unconditional comparisons refine a bound. *)
type interval = { low : Z.t option; high : Z.t option }

let unknown = { low = None; high = None }
let exact n = { low = Some n; high = Some n }
let both f x y = Option.bind x (fun a -> Option.map (f a) y)
let merge f a b = match (a, b) with None, x | x, None -> x | Some x, Some y -> Some (f x y)
let intersect a b = { low = merge Z.max a.low b.low; high = merge Z.min a.high b.high }
let negate a = { low = Option.map Z.neg a.high; high = Option.map Z.neg a.low }

let proves p =
  let bounds = Hashtbl.create 16 in
  let get id = Option.value ~default:unknown (Hashtbl.find_opt bounds id) in
  let refine id range = Hashtbl.replace bounds id (intersect (get id) range) in
  List.iter
    (function
      | id, Syntax.Nat -> refine id { unknown with low = Some Z.zero }
      | id, I64 ->
          refine id
            { low = Some (Z.of_int64 Int64.min_int); high = Some (Z.of_int64 Int64.max_int) }
      | _ -> ())
    p.declarations;
  List.iter
    (function
      | Binary (`Equal, Int n, Var id) | Binary (`Equal, Var id, Int n) -> refine id (exact n)
      | Binary (((`Lt | `Le) as op), Int n, Var id) ->
          refine id { unknown with low = Some (if op = `Lt then Z.succ n else n) }
      | Binary (((`Lt | `Le) as op), Var id, Int n) ->
          refine id { unknown with high = Some (if op = `Lt then Z.pred n else n) }
      | _ -> ())
    p.facts;
  (* Copy bounds through asserted aliases. Each refinement selects an
     existing endpoint, so this cannot create a diverging chain of bounds. *)
  let aliases =
    List.filter_map (function Binary (`Equal, Var x, Var y) -> Some (x, y) | _ -> None) p.facts
  in
  let rec propagate () =
    let changed = ref false in
    List.iter
      (fun (x, y) ->
        let a = get x and b = get y in
        if a <> b then (
          changed := true;
          refine x b;
          refine y a))
      aliases;
    if !changed then propagate ()
  in
  propagate ();
  let rec range = function
    | Int n -> exact n
    | Var id -> get id
    | Binary (`Plus, a, b) ->
        let a = range a and b = range b in
        { low = both Z.add a.low b.low; high = both Z.add a.high b.high }
    | Binary (`Times, Int c, a) ->
        let x = range a in
        let scale = Option.map (Z.mul (Z.abs c)) in
        let x = if Z.sign c < 0 then negate x else x in
        { low = scale x.low; high = scale x.high }
    | _ -> unknown
  in
  let upper f a b = both f (range a).high (range b).low = Some true in
  let rec valid = function
    | Bool b -> b
    | x when List.mem x p.facts -> true
    | Not (Bool b) -> not b
    | Not (Binary (`Lt, a, b)) -> valid (Binary (`Le, b, a))
    | Not (Binary (`Le, a, b)) -> valid (Binary (`Lt, b, a))
    | Not (Binary (`Equal, a, b)) -> valid (Binary (`NotEqual, a, b))
    | Not (Binary (`NotEqual, a, b)) -> valid (Binary (`Equal, a, b))
    | Binary (`And, a, b) -> valid a && valid b
    | Binary (`Or, a, b) -> valid a || valid b
    | Binary (`Lt, a, b) -> upper Z.lt a b
    | Binary (`Le, a, b) -> a = b || upper Z.leq a b
    | Binary (`Equal, a, b) -> a = b || (upper Z.leq a b && upper Z.leq b a)
    | Binary (`NotEqual, a, b) ->
        upper Z.lt a b || upper Z.lt b a
        || List.mem (Binary (`NotEqual, b, a)) p.facts
        || List.mem (Binary (`Lt, a, b)) p.facts
        || List.mem (Binary (`Lt, b, a)) p.facts
    | _ -> false
  in
  valid p.goal || List.mem (Bool false) p.facts
  || Hashtbl.fold (fun _ r found -> found || both Z.gt r.low r.high = Some true) bounds false
