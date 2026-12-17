open L_language

let debug_queries () =
  let seen = Hashtbl.create 32 in
  Smt.set_debug_script (fun script ->
      let digest = Certificate.query_digest script in
      if not (Hashtbl.mem seen digest) then (
        Hashtbl.add seen digest ();
        Printf.eprintf "SMT query %s\n%s\n%!" digest script))

let describe (goal : Prove.evidence) =
  match goal.origin with
  | None -> goal.goal
  | Some origin ->
      let prefix =
        match origin.site with
        | Prove.Entry -> "invariant on entry"
        | Preservation _ -> "invariant after iteration"
        | Postcondition -> "ensures"
        | Failure_postcondition -> "abortive exit"
        | Operation_boundary op -> "outgoing request of " ^ op
        | Operation_request op -> "request of " ^ op
        | Operation_response op -> "response of " ^ op
        | Assertion -> "assert"
        | Requirement _ -> "requires"
        | Evaluation -> "runtime check"
        | Handler_contract label | Missing_evidence label -> label
        | Closure_termination -> "termination of a closure"
        | Closure_safety -> "runtime check in a closure"
        | Proof_step "proof closes the theorem" -> "proof"
        | Proof_step label -> label
      in
      let prefix =
        if origin.domain && origin.site <> Evaluation then "domain of " ^ prefix else prefix
      in
      prefix ^ " " ^ Core.diagnostic_term origin.condition

let rec subgoals depth rule =
  let children =
    match rule with
    | Proof_rule.Subgoals (_, steps) | Chain steps | Congruence steps -> steps
    | Split branch -> [ branch.yes; branch.no ]
    | Rewrite step -> List.map snd step.premises
    | Local_fact step -> List.map snd step.premises
    | _ -> []
  in
  List.iter
    (fun child ->
      Printf.printf "%ssubgoal: %s\n" (String.make depth ' ') (Proof_rule.name child);
      subgoals (depth + 2) child)
    children

let print ~subject ~verbose ~debug (report : Prove.report) =
  let seen = Hashtbl.create 32 in
  let domains = ref 0 and failures = ref 0 in
  List.iter
    (fun (goal : Prove.evidence) ->
      let status = Diagnostic.outcome_name goal.outcome in
      let location =
        Option.map (fun (origin : Prove.obligation) -> origin.condition.span) goal.origin
      in
      let domain =
        Option.fold ~none:false ~some:(fun (source : Prove.obligation) -> source.domain) goal.origin
      in
      if domain then incr domains;
      if not (Prove.proved goal) then incr failures;
      let text = if debug then goal.goal else describe goal in
      let key = (goal.subject, location, text, status) in
      let detail =
        match goal.origin with
        | Some { site = Proof_step ("have" | "proof closes the theorem"); _ } -> domain
        | Some { site = Proof_step _; _ } -> true
        | _ -> domain
      in
      if verbose || ((not (detail && Prove.proved goal)) && not (Hashtbl.mem seen key)) then (
        Hashtbl.replace seen key ();
        Printf.printf "%s: %s: %s\n" (subject goal.subject) status text;
        if verbose then (
          Option.iter (fun span -> Printf.printf "  at %s\n" (Diagnostic.location span)) location;
          Printf.printf "  rule: %s\n" (Prove.rule_name goal);
          Option.iter (subgoals 4) goal.rule;
          if goal.dependencies <> [] then
            Printf.printf "  dependencies: %s\n" (String.concat ", " goal.dependencies));
        if debug then (
          Printf.printf "  normalized: %s\n"
            (Yojson.Basic.to_string (Prove.expression_json (Prove.normalize goal.proposition)));
          Option.iter
            (fun rule ->
              Printf.printf "  derivation: %s\n"
                (Yojson.Basic.to_string (Prove.derivation_json rule)))
            goal.rule)))
    report.goals;
  let runtime = List.filter (fun goal -> Prove.goal_kind goal = "runtime_check") report.goals in
  if runtime <> [] then
    Printf.printf "%d/%d runtime checks proved\n"
      (List.length (List.filter Prove.proved runtime))
      (List.length runtime);
  let count = List.length report.goals in
  Printf.printf "%d/%d obligations proved (%d domain checks, %d unproved)\n%!" (count - !failures)
    count !domains !failures

let show (diagnostic : Diagnostic.t) =
  let suffix =
    Printf.sprintf " [%s, %s]" diagnostic.code (Diagnostic.outcome_name diagnostic.outcome)
  in
  prerr_endline (Diagnostic.format { diagnostic with message = diagnostic.message ^ suffix });
  Option.iter prerr_endline (Diagnostic.excerpt diagnostic.primary)

let failures ~development program (report : Prove.report) =
  let failed = List.filter (fun goal -> not (Prove.proved goal)) report.goals in
  (if development then
     let count = List.length failed in
     Printf.eprintf
       "warning[W2001]: --development defers %d unproved proof obligation%s. Runtime guards remain \
        enabled.\n\
        %!"
       count
       (if count = 1 then "" else "s"));
  List.iter show (Prove.proof_diagnostics program report)

let scoped program entry (report : Prove.report) =
  let reachable = Core.reachable program ~entry in
  let keep (goal : Prove.evidence) =
    List.exists (fun fn -> fn.Core.source.name = goal.subject) reachable
  in
  { report with goals = List.filter keep report.goals }

let json scope admitted report =
  let body = Prove.admitted_json admitted report in
  match (scope, body) with
  | Some entry, `Assoc fields -> `Assoc (("reachable_from", `String entry) :: fields)
  | _ -> body
