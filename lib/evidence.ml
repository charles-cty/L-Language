open Diagnostic

type 'a requirement = Has of 'a | Lacks of 'a
type 'a row = { members : 'a list; excluded : 'a list; closed : bool }

let prove at ~matches ~describe row requirement =
  let label = match requirement with Has l | Lacks l -> l in
  let present = List.exists (matches label) row.members in
  match requirement with
  | Has _ when present -> ()
  | Lacks _ when (not present) && (row.closed || List.mem label row.excluded) -> ()
  | Has _ -> error at "missing evidence for %s" (describe label)
  | Lacks _ -> error at "cannot establish lack of %s" (describe label)

let unique at goal = function
  | [] -> error at "missing implicit evidence for %s" goal
  | [ x ] -> x
  | _ -> error at "ambiguous implicit evidence for %s" goal

let method_slot subject label method_name = "$dict$" ^ subject ^ "$" ^ label ^ "$" ^ method_name

(* Environments are innermost first. Different names with the same protocol
   remain distinct candidates, even when their request types coincide. *)
let visible env =
  let seen = Hashtbl.create 8 in
  List.filter
    (fun (name, _) ->
      if Hashtbl.mem seen name then false
      else (
        Hashtbl.add seen name ();
        true))
    env
