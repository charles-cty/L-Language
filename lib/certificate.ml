(* These rewrite schemas are part of the trusted certificate interface.
   Carcara checks their instances, not the validity of the schemas themselves. *)
let solver () = Option.value (Sys.getenv_opt "L_CVC5") ~default:"cvc5"
let rewrite_rules_version = "l-smt-rewrites-4"

let rewrites =
  {|(declare-rare-rule bool-double-not-elim ((p Bool))
  :args (p) :conclusion (= (not (not p)) p))
(declare-rare-rule arith-elim-gt ((x Int) (y Int))
  :args (x y) :conclusion (= (> x y) (not (>= y x))))
(declare-rare-rule arith-elim-lt ((x Int) (y Int))
  :args (x y) :conclusion (= (< x y) (not (>= x y))))
(declare-rare-rule arith-elim-leq ((x Int) (y Int))
  :args (x y) :conclusion (= (<= x y) (>= y x)))
(declare-rare-rule arith-leq-norm ((x Int) (y Int))
  :args (x y) :conclusion (= (<= x y) (not (>= x (+ y 1)))))
(declare-rare-rule arith-geq-tighten ((x Int) (y Int))
  :args (x y) :conclusion (= (not (>= x y)) (>= y (+ x 1))))
(declare-rare-rule arith-eq-elim-int ((x Int) (y Int))
  :args (x y) :conclusion (= (= x y) (and (>= x y) (<= x y))))
(declare-rare-rule arith-int-geq-tighten ((x Int) (c Real) (bound Int))
  :premises ((= (= (to_real (to_int c)) c) false) (= bound (+ (to_int c) 1)))
  :args (x c bound)
  :conclusion (= (>= (to_real x) c) (>= x bound)))
(declare-rare-rule ite-eq-branch ((@T Type) (p Bool) (x @T))
  :args (p x) :conclusion (= (ite p x x) x))
(declare-rare-rule eq-refl ((@T Type) (x @T))
  :args (x) :conclusion (= (= x x) true))
(declare-rare-rule eq-symm ((@T Type) (x @T) (y @T))
  :args (x y) :conclusion (= (= x y) (= y x)))
(declare-rare-rule ite-not-cond ((@T Type) (p Bool) (x @T) (y @T))
  :args (p x y) :conclusion (= (ite (not p) x y) (ite p y x)))
(declare-rare-rule ite-eq ((@T Type) (p Bool) (x @T) (y @T))
  :args (p x y)
  :conclusion (= (ite p (= (ite p x y) x) (= (ite p x y) y)) true))
(declare-rare-rule arith-geq-ite-lift ((p Bool) (x Int) (y Int) (bound Int))
  :args (p x y bound)
  :conclusion (= (>= (ite p x y) bound) (ite p (>= x bound) (>= y bound))))
(declare-rare-rule ite-then-true ((p Bool) (q Bool))
  :args (p q) :conclusion (= (ite p true q) (or p q)))
(declare-rare-rule arith-geq-norm1-int ((x Int) (y Int))
  :args (x y) :conclusion (= (>= x y) (>= (- x y) 0)))
(declare-rare-rule bool-eq-false ((p Bool))
  :args (p) :conclusion (= (= p false) (not p)))
(declare-rare-rule bool-eq-true ((p Bool))
  :args (p) :conclusion (= (= p true) p))
(declare-rare-rule eq-ite-lift ((@T Type) (p Bool) (x @T) (y @T) (value @T))
  :args (p x y value)
  :conclusion (= (= (ite p x y) value) (ite p (= x value) (= y value))))
(declare-rare-rule bool-impl-false1 ((p Bool))
  :args (p) :conclusion (= (=> p false) (not p)))
(declare-rare-rule arith-leq-ite-lift ((p Bool) (x Int) (y Int) (bound Int))
  :args (p x y bound)
  :conclusion (= (<= (ite p x y) bound) (ite p (<= x bound) (<= y bound))))
(declare-rare-rule arith-max-geq2 ((x Int) (y Int))
  :args (x y) :conclusion (= (>= (ite (>= x y) x y) y) true))
|}

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let write path contents =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel contents)

(* File-backed output avoids pipe deadlocks. Both tools have a wall-clock limit. *)
let execute ?(timeout = 10.) ?(poll = 0.02) ?on_timeout executable arguments =
  let output = Temp.file "l-certificate-" ".stdout"
  and errors = Temp.file "l-certificate-" ".stderr" in
  Fun.protect
    ~finally:(fun () ->
      Sys.remove output;
      Sys.remove errors)
    (fun () ->
      let out = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
      and err = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
      let pid =
        Fun.protect
          ~finally:(fun () ->
            Unix.close out;
            Unix.close err)
          (fun () ->
            Unix.create_process executable
              (Array.of_list (executable :: arguments))
              Unix.stdin out err)
      in
      let deadline = Unix.gettimeofday () +. timeout in
      let rec wait () =
        match Unix.waitpid [ Unix.WNOHANG ] pid with
        | 0, _ when Unix.gettimeofday () >= deadline -> (
            Unix.kill pid Sys.sigkill;
            ignore (Unix.waitpid [] pid);
            match on_timeout with
            | Some handler -> handler ()
            | None -> failwith (executable ^ " certificate operation timed out"))
        | 0, _ ->
            ignore (Unix.select [] [] [] poll);
            wait ()
        | _, status -> (status, read output, read errors)
      in
      wait ())

let checker () = Option.value (Sys.getenv_opt "L_CARCARA") ~default:"carcara"
let query_name index suffix = Printf.sprintf "query-%04d%s" (index + 1) suffix

let check ~directory index =
  let path name = Filename.concat directory name in
  let status, output, errors =
    execute (checker ())
      [
        "check";
        path (query_name index ".alethe");
        path (query_name index ".smt2");
        "--rare-file";
        path "rewrites.rare";
        "--no-color";
        "--log";
        "error";
      ]
  in
  if status <> Unix.WEXITED 0 || String.trim output <> "valid" then
    failwith
      (Printf.sprintf "SMT certificate %d was not checked: %s %s" (index + 1) (String.trim output)
         (String.trim errors))

let query_digest script = Digest.to_hex (Digest.string script)

let manifest report scripts checked =
  `Assoc
    [
      ("schema_version", `Int 1);
      ("rewrite_rules_version", `String rewrite_rules_version);
      ("scope", `String "captured unsat SMT queries; trusted integer rewrite schemas");
      ( "trusted_dependencies",
        `List
          (List.map
             (fun value -> `String value)
             [
               "L frontend and proof rules";
               "VC translation and scalar abstraction";
               "fixed RARE rewrite schemas";
               "Carcara checker";
             ]) );
      ("certificate_checked", `Bool (checked && scripts <> []));
      ("report", report);
      ( "queries",
        `List
          (List.mapi
             (fun index script ->
               `Assoc
                 [
                   ("query", `String (query_digest script));
                   ("problem", `String (query_name index ".smt2"));
                   ("proof", `String (query_name index ".alethe"));
                   ("certificate_checked", `Bool checked);
                 ])
             scripts) );
    ]

let export ~directory report scripts =
  (* A new directory prevents a failed export from reusing an old certificate. *)
  Unix.mkdir directory 0o700;
  let path name = Filename.concat directory name in
  let save checked =
    write (path "manifest.json")
      (Yojson.Basic.pretty_to_string (manifest report scripts checked) ^ "\n")
  in
  save false;
  write (path "rewrites.rare") rewrites;
  List.iteri
    (fun index script ->
      let problem = path (query_name index ".smt2") in
      write problem script;
      let input = Temp.file "l-certificate-" ".smt2" in
      Fun.protect
        ~finally:(fun () -> Sys.remove input)
        (fun () ->
          write input (script ^ "\n(get-proof)\n");
          let status, output, errors =
            execute (solver ())
              [
                "--lang=smt2";
                "--tlimit=2000";
                "--produce-proofs";
                "--proof-format-mode=alethe";
                "--proof-granularity=dsl-rewrite";
                input;
              ]
          in
          let proof =
            match String.index_opt output '\n' with
            | Some newline when status = Unix.WEXITED 0 && String.sub output 0 newline = "unsat" ->
                String.sub output (newline + 1) (String.length output - newline - 1)
            | _ -> failwith ("cvc5 did not produce an unsat certificate: " ^ output ^ errors)
          in
          write (path (query_name index ".alethe")) proof);
      check ~directory index)
    scripts;
  save true;
  List.length scripts

let validate ~directory report scripts =
  let path name = Filename.concat directory name in
  if Yojson.Basic.from_file (path "manifest.json") <> manifest report scripts true then
    failwith "certificate manifest does not match this source, rules, report, or query set";
  if read (path "rewrites.rare") <> rewrites then failwith "certificate rewrite schemas changed";
  List.iteri
    (fun index script ->
      if read (path (query_name index ".smt2")) <> script then
        failwith "certificate problem differs from the regenerated SMT query")
    scripts;
  List.length scripts

let replay ~directory report scripts =
  let count = validate ~directory report scripts in
  List.iteri (fun index _ -> check ~directory index) scripts;
  count

let load ~directory =
  let path name = Filename.concat directory name in
  let recorded = Yojson.Basic.from_file (path "manifest.json") in
  let report, count =
    let open Yojson.Basic.Util in
    try (recorded |> member "report", recorded |> member "queries" |> to_list |> List.length)
    with Type_error _ -> failwith "invalid SMT certificate manifest"
  in
  let scripts = List.init count (fun index -> read (path (query_name index ".smt2"))) in
  ignore (replay ~directory report scripts);
  scripts
