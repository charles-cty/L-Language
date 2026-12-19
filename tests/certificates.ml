open L_language
open Harness

let rejected action message =
  let failed =
    try
      action ();
      false
    with Failure _ | Unix.Unix_error _ -> true
  in
  ensure failed message

let with_directory action =
  let rec cleanup path =
    if Sys.is_directory path then (
      Array.iter (fun name -> cleanup (Filename.concat path name)) (Sys.readdir path);
      Unix.rmdir path)
    else Sys.remove path
  in
  let directory = Temp.file "l-certificates-" "" in
  Sys.remove directory;
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists directory then cleanup directory)
    (fun () -> action directory)

let replace_file path contents action =
  let original = Certificate.read path in
  Fun.protect
    ~finally:(fun () -> Certificate.write path original)
    (fun () ->
      Certificate.write path contents;
      action ())

let linear =
  "(set-logic QF_LIA)\n\
   (declare-const x Int)\n\
   (declare-const y Int)\n\
   (assert (>= x 3))\n\
   (assert (>= y (+ x 2)))\n\
   (assert (not (>= y 5)))\n\
   (check-sat)"

let boundary =
  "(set-logic QF_LIA)\n\
   (declare-const x Int)\n\
   (assert (>= x 3))\n\
   (assert (not (>= x 4)))\n\
   (check-sat)"

let report = `Assoc [ ("certificate_checked", `Bool false); ("source", `String "test") ]
let replay directory scripts = ignore (Certificate.replay ~directory report scripts)

let checker_available () =
  try
    let status, _, _ = Certificate.execute (Certificate.checker ()) [ "--version" ] in
    status = Unix.WEXITED 0
  with Unix.Unix_error (Unix.ENOENT, _, _) -> false

let cli arguments = Certificate.execute ~timeout:180. "../bin/main.exe" arguments

let without_solver action =
  let previous = Sys.getenv_opt "L_CVC5" in
  Fun.protect
    ~finally:(fun () -> Unix.putenv "L_CVC5" (Option.value previous ~default:"cvc5"))
    (fun () ->
      Unix.putenv "L_CVC5" "/absent-cvc5-for-offline-test";
      action ())

(* Derive the adjacent-bound facts directly over integers, independently of
   cvc5's normalization and the production rewrite schemas. *)
let adjacent_bounds () =
  let scripts = ref [] in
  for x = -2 to 2 do
    for bound = -2 to 2 do
      let valid =
        (not (x >= bound)) = (bound >= x + 1)
        && x <= bound = not (x >= bound + 1)
        && x = bound = (x >= bound && x <= bound)
      in
      ensure valid "independent integer adjacency model";
      let script =
        Printf.sprintf
          "(set-logic QF_LIA)\n\
           (declare-const x Int)\n\
           (declare-const y Int)\n\
           (assert (= x %d))\n\
           (assert (= y %d))\n\
           (assert (not (and (= (not (>= x y)) (>= y (+ x 1)))\n\
           (= (<= x y) (not (>= x (+ y 1))))\n\
           (= (= x y) (and (>= x y) (<= x y))))))\n\
           (check-sat)"
          x bound
      in
      ensure (Smt.check script = Smt.Unsat) "integer adjacency encoding";
      scripts := script :: !scripts
    done
  done;
  List.rev !scripts

(* Use an ordinary branch in the host model. Both branches have asymmetric
   values, and the bound ranges across the selected value. *)
let conditional_models () =
  let scripts = ref [] in
  List.iter
    (fun condition ->
      List.iter
        (fun left ->
          List.iter
            (fun right ->
              List.iter
                (fun bound ->
                  let selected = if condition then left else right in
                  let opposite = if condition then right else left in
                  let result = selected >= bound in
                  let below = selected <= bound in
                  let script =
                    Printf.sprintf
                      "(set-logic QF_LIA)\n\
                       (declare-const p Bool)\n\
                       (declare-const x Int)\n\
                       (declare-const y Int)\n\
                       (declare-const bound Int)\n\
                       (assert (= p %b))\n\
                       (assert (= x %d))\n\
                       (assert (= y %d))\n\
                       (assert (= bound %d))\n\
                       (assert (not (and\n\
                       (= (ite p x y) %d)\n\
                       (= (ite (not p) x y) %d)\n\
                       (= (>= (ite p x y) bound) %b)\n\
                       (= (<= (ite p x y) bound) %b)\n\
                       (>= (ite (>= x y) x y) y)\n\
                       (= (ite p (= (ite p x y) x) (= (ite p x y) y)) true))))\n\
                       (check-sat)"
                      condition left right bound selected opposite result below
                  in
                  ensure (Smt.check script = Smt.Unsat) "conditional matches independent model";
                  (if left <> right then
                     let wrong_branch =
                       Printf.sprintf
                         "(set-logic QF_LIA)\n\
                          (declare-const p Bool)\n\
                          (assert (= p %b))\n\
                          (assert (not (= (ite p %d %d) %d)))\n\
                          (check-sat)"
                         condition left right opposite
                     in
                     ensure
                       (Smt.check wrong_branch = Smt.Sat)
                       "swapping asymmetric branches must have a countermodel");
                  scripts := script :: !scripts)
                [ -1; 0; 2 ])
            [ -2; 1; 3 ])
        [ -2; 1; 3 ])
    [ false; true ];
  List.rev !scripts

let () =
  Smt.begin_capture ();
  ensure (Smt.check linear = Smt.Unsat) "independent linear implication";
  ensure (Smt.check boundary = Smt.Sat) "adjacent bound has a countermodel at x=3";
  ensure (Smt.check linear = Smt.Unsat) "repeated query";
  ensure (Smt.captured_unsat () = [ linear ]) "only distinct unsat queries enter the bundle";
  Smt.end_capture ();
  with_directory (fun directory ->
      ensure (Certificate.export ~directory report [] = 0) "empty export";
      let open Yojson.Basic.Util in
      let manifest = Yojson.Basic.from_file (Filename.concat directory "manifest.json") in
      ensure
        (manifest |> member "certificate_checked" |> to_bool |> not)
        "zero queries must not claim a checked certificate";
      ensure (Certificate.replay ~directory report [] = 0) "empty replay");
  if not (checker_available ()) then (
    if Option.is_some (Sys.getenv_opt "L_CARCARA") then
      failwith "L_CARCARA was set, but the certificate checker is unavailable";
    Printf.printf "certificates: %d checks; SKIP external certificates (set L_CARCARA)\n" !checks)
  else
    let scripts = adjacent_bounds () in
    with_file ".l" (fun source ->
        write source
          {|fun client(x:Integer,y:Integer,z:Integer)
            requires x<=y
            requires y<=z
            requires z<=0
            ensures x<=0
          do end|};
        with_directory (fun directory ->
            let args = [ "prove"; source; "--proof-cache"; directory ] in
            let status, _, errors = cli args in
            ensure (status = Unix.WEXITED 0) ("cold SMT cache: " ^ errors);
            let status, _, errors = without_solver (fun () -> cli args) in
            ensure (status = Unix.WEXITED 0) ("offline checked cache: " ^ errors);
            let entries = Sys.readdir directory in
            ensure (Array.length entries > 0) "no cached SMT proofs";
            Array.iter
              (fun entry ->
                let proof =
                  Filename.concat (Filename.concat directory entry)
                    (Certificate.query_name 0 ".alethe")
                in
                Certificate.write proof "invalid")
              entries;
            let status, _, _ = without_solver (fun () -> cli args) in
            ensure (status <> Unix.WEXITED 0) "invalid cached proofs accepted offline";
            let status, _, errors = cli args in
            ensure (status = Unix.WEXITED 0) ("solver fallback: " ^ errors)));
    with_directory (fun directory ->
        ensure
          (Certificate.export ~directory report scripts = 25)
          "independently modeled integer boundaries must have checked proofs";
        replay directory scripts);
    let conditionals = conditional_models () in
    with_directory (fun directory ->
        ensure
          (Certificate.export ~directory report conditionals = 54)
          "both conditional branches must have checked certificates";
        replay directory conditionals);
    rejected
      (fun () -> ignore (Certificate.execute ~timeout:0.01 "/bin/sleep" [ "1" ]))
      "checker subprocess timeout must be enforced";
    with_directory (fun directory ->
        ensure (Certificate.export ~directory report [ linear ] = 1) "real linear Alethe proof";
        replay directory [ linear ];
        Smt.begin_capture ();
        Smt.use_certificates ~directory;
        Fun.protect
          ~finally:(fun () ->
            Smt.use_solver ();
            Smt.end_capture ())
          (fun () ->
            without_solver (fun () ->
                ensure (Smt.check linear = Smt.Unsat) "checked query must replay without cvc5";
                ensure
                  (match Smt.check boundary with Smt.Unknown _ -> true | _ -> false)
                  "an uncovered offline query must remain unknown");
            ensure
              (Smt.captured_unsat () = [ linear ])
              "offline capture must retain checked queries");
        let problem = Filename.concat directory "query-0001.smt2"
        and proof = Filename.concat directory "query-0001.alethe"
        and rules = Filename.concat directory "rewrites.rare"
        and manifest = Filename.concat directory "manifest.json" in
        replace_file problem boundary (fun () ->
            rejected (fun () -> replay directory [ linear ]) "changed query must be rejected";
            rejected
              (fun () -> Certificate.check ~directory 0)
              "checker must bind proof assumptions to the problem");
        replace_file proof "(step hole (cl) :rule hole)\n" (fun () ->
            rejected (fun () -> replay directory [ linear ]) "holey with exit zero must be rejected");
        replace_file proof "(step bad (cl) :rule refl)\n" (fun () ->
            rejected (fun () -> replay directory [ linear ]) "invalid inference must be rejected");
        replace_file proof "(step bad (cl) :rule unknown_rule)\n" (fun () ->
            rejected (fun () -> replay directory [ linear ]) "unknown rules must be rejected");
        let previous_checker = Sys.getenv_opt "L_CARCARA" in
        Fun.protect
          ~finally:(fun () ->
            Unix.putenv "L_CARCARA" (Option.value previous_checker ~default:"carcara"))
          (fun () ->
            Unix.putenv "L_CARCARA" "/bin/false";
            rejected (fun () -> replay directory [ linear ]) "nonzero checker exit must fail";
            Unix.putenv "L_CARCARA" (Filename.concat directory "absent-checker");
            rejected (fun () -> replay directory [ linear ]) "missing checker must fail");
        replace_file rules "" (fun () ->
            rejected (fun () -> replay directory [ linear ]) "changed rewrite schemas must fail");
        replace_file manifest "{}" (fun () ->
            rejected (fun () -> replay directory [ linear ]) "changed manifest must fail");
        let old_version =
          match Yojson.Basic.from_file manifest with
          | `Assoc fields ->
              `Assoc
                (("rewrite_rules_version", `String "l-smt-rewrites-1")
                :: List.remove_assoc "rewrite_rules_version" fields)
          | _ -> assert false
        in
        replace_file manifest (Yojson.Basic.to_string old_version) (fun () ->
            rejected (fun () -> replay directory [ linear ]) "old rewrite version must fail";
            rejected
              (fun () -> ignore (Certificate.load ~directory))
              "offline loading must reject an old rewrite version");
        rejected
          (fun () -> ignore (Certificate.replay ~directory (`String "changed source") [ linear ]))
          "changed source report must fail";
        rejected (fun () -> replay directory []) "removed query must fail";
        rejected (fun () -> replay directory [ linear; boundary ]) "added query must fail";
        replay directory [ linear ];
        rejected
          (fun () -> ignore (Certificate.export ~directory report [ linear ]))
          "export must not overwrite a bundle");
    with_directory (fun directory ->
        rejected
          (fun () -> ignore (Certificate.export ~directory report [ boundary ]))
          "a satisfiable query cannot acquire a certificate";
        let open Yojson.Basic.Util in
        let manifest = Yojson.Basic.from_file (Filename.concat directory "manifest.json") in
        ensure
          (manifest |> member "certificate_checked" |> to_bool |> not)
          "failed export must keep an unchecked manifest");
    List.iter
      (fun source ->
        with_directory (fun directory ->
            let status, output, errors = cli [ "prove"; source; "--certificates"; directory ] in
            ensure (status = Unix.WEXITED 0) ("CLI export " ^ source ^ ": " ^ errors ^ output);
            let status, _, errors =
              without_solver (fun () -> cli [ "replay"; source; "--certificates"; directory ])
            in
            ensure (status = Unix.WEXITED 0) ("CLI certificate replay " ^ source ^ ": " ^ errors);
            let open Yojson.Basic.Util in
            let manifest = Yojson.Basic.from_file (Filename.concat directory "manifest.json") in
            ensure
              (manifest |> member "certificate_checked" |> to_bool)
              ("CLI bundle must contain checked queries for " ^ source);
            let identifiers =
              manifest |> member "queries" |> to_list
              |> List.map (fun q -> q |> member "query" |> to_string)
              |> List.sort_uniq compare
            in
            let uses =
              manifest |> member "report" |> member "smt_requests" |> to_list
              |> List.filter_map (fun r ->
                     if r |> member "discharged" |> to_bool then
                       Some (r |> member "query" |> to_string)
                     else None)
              |> List.sort_uniq compare
            in
            ensure (identifiers = uses) ("certificate coverage of arithmetic trace for " ^ source);
            ensure
              (manifest |> member "report" |> member "certificate_checked" |> to_bool |> not)
              "SMT certificates must preserve the trusted L proof boundary"))
      [
        "../examples/conditional_rewrite.l";
        "../examples/local_sum.l";
        "../examples/callback_rank.l";
        "../examples/balance.l";
        "../examples/pointwise_proofs.l";
        "../examples/callback_contracts.l";
        "../stdlib/rewrite.l";
        "../examples/math_models.l";
        "../examples/borrowed_contracts.l";
        "../examples/failure_contracts.l";
        "../stdlib/reduction_laws.l";
        "../examples/positive_sum.l";
        "../examples/ordering.l";
        "../examples/extrema.l";
        "../examples/allocation_safety.l";
        "../examples/content_loops.l";
        "../examples/forest.l";
        "../examples/inductive_proofs.l";
        "../examples/synchronized_induction.l";
        "../examples/reversal.l";
        "../examples/generic_theorems.l";
      ];
    List.iter
      (fun source ->
        with_directory (fun directory ->
            let status, _, errors = cli [ "prove"; source; "--certificates"; directory ] in
            ensure (status = Unix.WEXITED 0) ("zero-query CLI export: " ^ errors);
            let status, _, errors =
              without_solver (fun () -> cli [ "replay"; source; "--certificates"; directory ])
            in
            ensure (status = Unix.WEXITED 0) ("zero-query CLI replay: " ^ errors);
            let open Yojson.Basic.Util in
            let manifest = Yojson.Basic.from_file (Filename.concat directory "manifest.json") in
            ensure
              (manifest |> member "report" |> member "smt_requests" |> to_list = [])
              ("unexpected solver requests for " ^ source);
            ensure
              (manifest |> member "certificate_checked" |> to_bool |> not)
              "a solver-free proof must retain unchecked certificate status"))
      [
        "../examples/callback_tabulation.l";
        "../examples/array_layout.l";
        "../examples/callback_folds.l";
      ];
    with_directory (fun directory ->
        let source = Temp.file "l-certificate-source-" ".l" in
        Fun.protect
          ~finally:(fun () -> Sys.remove source)
          (fun () ->
            Certificate.write source "fun bound(x:Integer)requires x>=3 ensures x>=2 do end";
            let status, _, errors = cli [ "prove"; source; "--certificates"; directory ] in
            ensure (status = Unix.WEXITED 0) ("CLI scalar export: " ^ errors);
            Certificate.write source "fun bound(x:Integer)requires x>=4 ensures x>=2 do end";
            let status, _, _ = cli [ "replay"; source; "--certificates"; directory ] in
            ensure (status = Unix.WEXITED 1) "stronger but changed source must not replay"));
    Printf.printf "certificates: %d checks with real cvc5/Carcara\n" !checks
