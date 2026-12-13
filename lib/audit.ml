open Core

type status = Inconsistent | Satisfiable | Undetermined

type entry = {
  subject : string;
  span : Diagnostic.span;
  status : status;
  reason : string;
  preconditions : string list;
  domain_obligations : int;
  omitted_assumptions : int;
  abstract_values : int;
  requests : Smt.request list;
}

let status_name = function
  | Inconsistent -> "inconsistent"
  | Satisfiable -> "satisfiable"
  | Undetermined -> "undetermined"

(* Satisfiability needs an exact source fragment. A scalar abstraction can
   refute a context, but its model need not correspond to an L input. *)
let rec exact_term term =
  match term.node with
  | Number _ | Boolean _ -> true
  | Variable { typ = Scalar (Syntax.Bool | Nat | I64 | Integer); _ } -> true
  | Unary ((`Minus | `Not), operand) -> exact_term operand
  | Binary
      ( ( `Plus | `Minus | `Times | `Equal | `NotEqual | `Lt | `Le | `Gt | `Ge | `And | `Or
        | `Implies | `Iff ),
        a,
        b ) ->
      exact_term a && exact_term b
  | Conditional (guard, yes, no) -> List.for_all exact_term [ guard; yes; no ]
  | Primitive ((`ToInteger | `Min | `Max), args) -> List.for_all exact_term args
  | _ -> false

let function_entry (fn : function_decl) =
  let dimensions =
    List.map (fun (b : binding) -> Prove.Op (`Dimension, [ Prove.V (b.uid, b.typ) ])) fn.dimensions
  in
  let requirements = List.map Prove.expression fn.requires in
  let domains =
    let rec collect context = function
      | [] -> []
      | term :: rest ->
          let obligations = Prove.domain_goals Prove.IntMap.empty context term in
          obligations @ collect ((Prove.expression term :: obligations) @ context) rest
    in
    collect dimensions fn.requires
  in
  let context = requirements @ domains @ dimensions in
  let exact =
    fn.instances = []
    && List.for_all
         (fun (b : binding) ->
           match b.typ with Scalar (Syntax.Bool | Nat | I64 | Integer) -> true | _ -> false)
         fn.parameters
    && List.for_all exact_term fn.requires
  in
  let answer, requests =
    Smt.trace (fun () ->
        Smt.with_purpose fn.source.name (fun () -> Prove.scalar_query context (Prove.B false)))
  in
  let status, reason, omitted_assumptions, abstract_values =
    match answer with
    | Some { answer = Smt.Unsat; omitted_assumptions; abstract_values } ->
        ( Inconsistent,
          "No input satisfies the encoded entry constraints and required expression domains.",
          omitted_assumptions,
          abstract_values )
    | Some { answer = Smt.Sat; omitted_assumptions; abstract_values }
      when exact && abstract_values = 0 && omitted_assumptions = List.length dimensions ->
        ( Satisfiable,
          "The supported scalar entry constraints have a model.",
          omitted_assumptions,
          abstract_values )
    | Some { answer = Smt.Sat; omitted_assumptions; abstract_values } ->
        ( Undetermined,
          "A scalar relaxation has a model; source input feasibility remains undetermined.",
          omitted_assumptions,
          abstract_values )
    | Some { answer = Smt.Unknown _; omitted_assumptions; abstract_values } ->
        ( Undetermined,
          "The scalar solver did not establish entry feasibility.",
          omitted_assumptions,
          abstract_values )
    | None ->
        ( Undetermined,
          "The entry constraints exceed the scalar query fragment.",
          List.length context,
          0 )
  in
  {
    subject = fn.source.name;
    requests;
    span = fn.source.span;
    status;
    reason;
    preconditions = List.map Core.term_string fn.requires;
    domain_obligations = List.length domains;
    omitted_assumptions;
    abstract_values;
  }

let run program = List.map function_entry (Core.functions program)
let success entries = List.for_all (fun entry -> entry.status <> Inconsistent) entries

let json program entries =
  `Assoc
    [
      ("schema_version", `Int 1);
      ("kind", `String "entry-feasibility-audit");
      ("rules_version", `String Prove.rules_version);
      ( "source_fingerprint",
        `String
          (Digest.to_hex
             (Digest.string (Marshal.to_string (Core.syntax program) [ Marshal.No_sharing ]))) );
      ("certificate_checked", `Bool false);
      ( "dependencies",
        `List
          (List.map
             (fun name -> `String name)
             [ "frontend"; "expression domain rules"; "VC encoder"; "cvc5" ]) );
      ( "entries",
        `List
          (List.map
             (fun entry ->
               `Assoc
                 [
                   ("subject", `String entry.subject);
                   ("smt_requests", `List (List.map Smt.request_json entry.requests));
                   ("status", `String (status_name entry.status));
                   ("reason", `String entry.reason);
                   ("file", `String entry.span.file);
                   ("line", `Int entry.span.line);
                   ("preconditions", `List (List.map (fun text -> `String text) entry.preconditions));
                   ("domain_obligations", `Int entry.domain_obligations);
                   ("omitted_assumptions", `Int entry.omitted_assumptions);
                   ("abstract_values", `Int entry.abstract_values);
                 ])
             entries) );
    ]
