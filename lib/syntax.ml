open Diagnostic

type scalar = Bool | Nat | I64 | Integer | Unit | String
type effect_row = { labels : string list; tail : string option }

let empty_row = { labels = []; tail = None }
let unspecified_row = { labels = [ "div"; "trap" ]; tail = None }

type expr = { node : expr_node; span : span }

and expr_node =
  | Number of Z.t
  | StringLiteral of string
  | Boolean of bool
  | Name of string
  | Vector of expr list
  | Tuple of expr list
  | Call of expr * expr list
  | TheoremApply of string * expr list  (** Internal elaboration of an explicit proof reference. *)
  | Index of expr * expr
  | Unary of Operator.unary * expr
  | Binary of Operator.binary * expr * expr
  | If of expr * expr * expr
  | Lambda of (string * typ option) list * expr
  | Quantify of Operator.quantifier * string * expr * expr
  | Old of expr
  | Resume of expr
  | Perform of string * string * expr list
  | Handle of
      string
      * string
      * typ list
      * handler_spec
      * expr
      * string
      * expr
      * (string * string option * expr) list
  | Projection of expr * int
  | Field of expr * string
  | RecordLiteral of string * (string * expr) list
  | Match of expr * (string * string option * expr) list
  | Block of stmt list

and handler_spec = {
  initial_state : (string * expr) option;
  handler_invariants : expr list;
  answer_condition : (string * expr) option;
}

and typ =
  | Scalar of scalar
  | Array of typ * expr list
  | Product of typ list
  | Result of typ * typ
  | Bytes
  | Never
  | Function of typ list * typ * effect_row
  | Ranked of typ * expr list
  | Named of string * type_argument list
  | Borrowed of string * typ

and type_argument = TypeArgument of typ | DimensionArgument of expr
and stmt = { statement : stmt_node; span : span }

and stmt_node =
  | Loan of string * expr
  | Let of bool * string * typ option * expr
  | Assign of string * expr
  | Return of expr
  | Assert of expr
  | HaveProof of expr * proof_reference
  | HaveBlock of expr * proof_command list
  | While of expr * expr list * expr option * stmt list
  | Branch of expr * stmt list * stmt list
  | Borrow of bool * string * expr * string * string * stmt list
  | BufferView of string * string * stmt list
  | Region of string * stmt list
  | Buffer of string * scalar * expr * stmt list
  | Unpack of string * string * expr
  | Eval of expr

and proof_reference = { lemma : string; arguments : expr list option; at : span }

and proof_step = {
  relation : Operator.binary;
  term : expr;
  reference : proof_reference;
  span : span;
}

and proof_command =
  | Calc of expr * proof_step list
  | Assume of expr
  | Have of expr * proof_reference
  | Subproof of expr * proof_command list
  | Show of expr * proof_reference
  | Cases of expr * proof_command list * proof_command list
  | Witness of expr
  | SuggestInduction of span
  | Generalize of string list * proof_command * span
  | Induct of string list * induction_body * span

and induction_body =
  | Automatic
  | Branches of induction_kind * proof_command list * proof_command list

and induction_kind = Natural | Vector_family

let induction_kind ~is_nat names = function
  | Branches (kind, _, _) -> kind
  | Automatic -> ( match names with [ name ] when is_nat name -> Natural | _ -> Vector_family)

let iter_branches f = function
  | Automatic -> ()
  | Branches (_, base, step) ->
      f base;
      f step

type bound = { subject : string; lacks : bool; label : typ }
type provider = { module_id : string; protocol : string; target : typ; method_name : string }

type function_decl = {
  bounds : bound list;
  provider : provider option;
  name : string;
  type_parameters : string list;
  instances : (string * typ) list;
  dimensions : string list;
  parameters : (string * typ) list;
  result : string;
  result_type : typ;
  witness : string option;
  requires : expr list;
  ensures : expr list;
  operation_conditions : (string * string * string * expr) list;
  body : stmt list;
  effects : string list;
  effect_tail : string option;
  row_parameters : string list;
  effects_explicit : bool;
  span : span;
}

let requires_check label fn =
  (fn.effects_explicit || fn.effect_tail <> None) && not (List.mem label fn.effects)

let excludes label fn =
  requires_check label fn
  &&
  match fn.effect_tail with
  | None -> true
  | Some tail ->
      List.exists (fun b -> b.subject = tail && b.lacks && b.label = Named (label, [])) fn.bounds

let promises_safe_termination fn = excludes "div" fn && excludes "trap" fn

type theorem = {
  theorem_name : string;
  rewrite : bool;
  type_parameters : string list;
  dimensions : string list;
  parameters : (string * typ) list;
  proposition : expr;
  proof : proof_command list;
  public_ : bool;
  span : span;
}

type record_decl = {
  record_name : string;
  record_types : string list;
  record_dimensions : string list;
  fields : (string * typ) list;
  invariants : expr list;
  public_ : bool;
  opaque_ : bool;
  at : span;
}

type sum_decl = {
  sum_name : string;
  type_parameters : string list;
  variants : (string * typ option) list;
  public_ : bool;
  opaque_ : bool;
  at : span;
}

type operation_footprint = Unspecified | Readonly | Request_storage

type effect_operation = {
  operation : string;
  request : typ;
  response : typ option;
  request_condition : (string * expr) option;
  response_condition : (string * string * expr) option;
  footprint : operation_footprint;
}

type effect_decl = {
  effect_name : string;
  parameters : string list;
  protocol_state : (string * scalar) option;
  operations : effect_operation list;
  public_ : bool;
  at : span;
}

type module_interface = {
  source_file : string;
  owner : string;
  ascription : string option;
  interface_hash : string;
  implementation_hash : string;
  imports_used : string list;
}

type protocol = {
  capability_name : string;
  parameter : string;
  methods : function_decl list;
  primitives : (scalar * string option) list;
  pointwise : bool;
  structural : bool;
}

type program = {
  protocols : protocol list;
  assumptions : (string * string) list;
  externals : string list;
  models : string list;
  abstract_types : string list;
  effect_declarations : effect_decl list;
  sums : sum_decl list;
  records : record_decl list;
  functions : function_decl list;
  theorems : theorem list;
  module_origins : (string * string) list;
  module_rules : (string * string list) list;
  module_exports : string list;
  module_aliases : (string * string) list;
  module_refinements : (string * string) list;
  module_interfaces : module_interface list;
  source_files : (string * string) list;
  prelude_digest : string;
}

type import = { path : string; alias : string; at : span; logical : bool }
type equation = { alias_name : string; binders : string list; target : typ; location : span }
type signature_ref = { path_name : string; sharing : (string * string) list; location : span }

type signature_item =
  | Abstract_type of string * string list * string list * span
  | Public_record of record_decl
  | Public_sum of sum_decl
  | Public_function of function_decl
  | Public_model of function_decl
  | Public_module of string * signature_ref
  | Nested of string * signature_item list
  | Manifest of equation
  | Public_theorem of theorem
  | Public_effect of effect_decl
  | Include of signature_ref

type module_signature = { signature_name : string; members : signature_item list; location : span }

type compilation_unit = {
  children : (string * compilation_unit) list;
  aliases : (string * string) list;
  includes : string list;
  equations : equation list;
  module_name : string option;
  constraint_ : signature_ref option;
  module_signatures : module_signature list;
  imports : import list;
  signatures : function_decl list;
  implementation : program;
}

let prelude_digest = Digest.to_hex (Digest.string Prelude_source.text)

let program ?(effects = []) ?(records = []) ?(sums = []) functions theorems =
  {
    protocols = [];
    assumptions = [];
    externals = [];
    models = [];
    abstract_types = [];
    effect_declarations = effects;
    sums;
    records;
    functions;
    theorems;
    module_origins = [];
    module_rules = [];
    module_exports = [];
    module_aliases = [];
    module_refinements = [];
    module_interfaces = [];
    source_files = [];
    prelude_digest;
  }

let expr span node = { node; span }

let dimension_expression at = function
  | DimensionArgument e -> e
  | TypeArgument (Named (name, [])) -> expr at (Name name)
  | TypeArgument (Scalar s) ->
      let name =
        match s with
        | Bool -> "Bool"
        | Nat -> "Nat"
        | I64 -> "I64"
        | Integer -> "Integer"
        | Unit -> error at "record argument must be a dimension"
        | String -> "String"
      in
      expr at (Name name)
  | TypeArgument Bytes -> expr at (Name "Bytes")
  | _ -> error at "record argument must be a dimension"

module Lexer = struct
  type kind = Word | Digits | Quoted of string | Symbol | Eof
  type token = { kind : kind; text : string; at : span }

  let scan ~file source =
    let length = String.length source in
    let is_letter = function 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false in
    let is_digit = function '0' .. '9' -> true | _ -> false in
    let rec loop pos line column acc =
      let at stop = { file; start = pos; stop; line; column } in
      if pos = length then List.rev ({ kind = Eof; text = "<eof>"; at = at pos } :: acc)
      else
        match source.[pos] with
        | ' ' | '\t' | '\r' -> loop (pos + 1) line (column + 1) acc
        | '\n' -> loop (pos + 1) (line + 1) 1 acc
        | '"' ->
            let buffer = Buffer.create 32 in
            let rec quoted stop =
              if stop >= length then error (at stop) "unterminated string literal";
              match source.[stop] with
              | '"' -> stop + 1
              | '\n' | '\r' -> error (at stop) "use an escaped newline inside a string"
              | '\\' ->
                  if stop + 1 >= length then error (at stop) "unterminated string escape";
                  let character =
                    match source.[stop + 1] with
                    | 'n' -> '\n'
                    | 'r' -> '\r'
                    | 't' -> '\t'
                    | '0' -> '\000'
                    | '\\' -> '\\'
                    | '"' -> '"'
                    | _ -> error (at (stop + 2)) "unsupported string escape"
                  in
                  Buffer.add_char buffer character;
                  quoted (stop + 2)
              | c ->
                  Buffer.add_char buffer c;
                  quoted (stop + 1)
            in
            let stop = quoted (pos + 1) in
            let token =
              {
                kind = Quoted (Buffer.contents buffer);
                text = String.sub source pos (stop - pos);
                at = at stop;
              }
            in
            loop stop line (column + stop - pos) (token :: acc)
        | '/' when pos + 1 < length && source.[pos + 1] = '/' ->
            let stop = ref (pos + 2) in
            while !stop < length && source.[!stop] <> '\n' do
              incr stop
            done;
            loop !stop line (column + !stop - pos) acc
        | c when is_letter c || is_digit c ->
            let stop = ref (pos + 1) in
            while
              !stop < length
              &&
              if is_digit c then is_digit source.[!stop]
              else is_letter source.[!stop] || is_digit source.[!stop]
            do
              incr stop
            done;
            let kind = if is_digit c then Digits else Word in
            let token = { kind; text = String.sub source pos (!stop - pos); at = at !stop } in
            loop !stop line (column + !stop - pos) (token :: acc)
        | c ->
            let two = if pos + 1 < length then String.sub source pos 2 else "" in
            let width =
              if List.mem two [ ":="; "=="; "<="; ">="; "->"; "=>"; "!="; "::" ] then 2 else 1
            in
            if
              width = 1
              && not
                   (List.mem c
                      [
                        '(';
                        ')';
                        '[';
                        ']';
                        '{';
                        '}';
                        ',';
                        ':';
                        '.';
                        '+';
                        '-';
                        '*';
                        '/';
                        '<';
                        '>';
                        '=';
                        '!';
                        ';';
                        '|';
                      ])
            then error (at (pos + 1)) "unsupported source character (ASCII identifiers required)";
            let token =
              { kind = Symbol; text = String.sub source pos width; at = at (pos + width) }
            in
            loop (pos + width) line (column + width) (token :: acc)
    in
    Array.of_list (loop 0 1 1 [])
end

type parser = { tokens : Lexer.token array; mutable position : int }

let current p = p.tokens.(p.position)
let peek p = (current p).text

let take p =
  let token = current p in
  p.position <- p.position + 1;
  token

let accept p text =
  if peek p = text then (
    ignore (take p);
    true)
  else false

let expect p text =
  if not (accept p text) then error (current p).at "expected %s, found %s" text (peek p)

let identifier p =
  let token = take p in
  if token.kind <> Word then error token.at "expected identifier, found %s" token.text;
  if
    List.mem token.text
      [
        "fn";
        "fun";
        "do";
        "end";
        "return";
        "requires";
        "ensures";
        "while";
        "let";
        "var";
        "if";
        "then";
        "else";
        "true";
        "false";
        "theorem";
        "proof";
        "calc";
        "by";
        "assume";
        "have";
        "show";
        "induct";
        "case";
        "witness";
        "forall";
        "exists";
        "in";
        "invariant";
        "decreases";
        "assert";
        "on";
        "old";
        "handle";
        "perform";
        "resume";
        "resumes";
        "modifies";
        "effect";
        "with";
        "borrow";
        "region";
        "buffer";
        "as";
        "unpack";
        "and";
        "or";
        "not";
        "implies";
        "iff";
        "module";
        "import";
        "signature";
        "record";
        "opaque";
        "export";
        "type";
      ]
  then error token.at "reserved keyword %s cannot bind a name" token.text;
  token.text

let module_path p =
  let rec more name = if accept p "::" then more (name ^ "::" ^ identifier p) else name in
  more (identifier p)

let rec separated p close parse =
  if accept p close then []
  else
    let item = parse p in
    if accept p "," then item :: separated p close parse
    else (
      expect p close;
      [ item ])

let binding_power = function
  | `Iff -> (1, 2)
  | `Implies -> (2, 2)
  | `Or -> (3, 4)
  | `And -> (4, 5)
  | `Equal | `NotEqual | `Lt | `Le | `Gt | `Ge -> (5, 6)
  | `Plus | `Minus -> (6, 7)
  | `Times | `Divide -> (7, 8)

let is_comparison = function `Equal | `NotEqual | `Lt | `Le | `Gt | `Ge -> true | _ -> false

let rec yield_tail = function
  | [] -> []
  | [ { statement = Eval value; span } ] -> [ { statement = Return value; span } ]
  | [ { statement = Branch (condition, yes, no); span } ] ->
      [ { statement = Branch (condition, yield_tail yes, yield_tail no); span } ]
  | [ { statement = Region (name, body); span } ] ->
      [ { statement = Region (name, yield_tail body); span } ]
  | [ { statement = Buffer (name, element, capacity, body); span } ] ->
      [ { statement = Buffer (name, element, capacity, yield_tail body); span } ]
  | [ { statement = Borrow (checked, parent, cut, left, right, body); span } ] ->
      [ { statement = Borrow (checked, parent, cut, left, right, yield_tail body); span } ]
  | [ { statement = BufferView (parent, view, body); span } ] ->
      [ { statement = BufferView (parent, view, yield_tail body); span } ]
  | first :: rest -> first :: yield_tail rest

let rec logical_block = function
  | [] | [ { statement = Return _; _ } ] -> true
  | { statement = Let (false, _, _, _); _ } :: rest -> logical_block rest
  | [ { statement = Branch (_, a, b); _ } ] -> logical_block a && logical_block b
  | _ -> false

let effect_row p =
  expect p "{";
  let rec labels acc =
    if accept p "}" then { labels = List.rev acc; tail = None }
    else if accept p "|" then (
      let tail = identifier p in
      expect p "}";
      { labels = List.rev acc; tail = Some tail })
    else
      let name = identifier p in
      if accept p "," then labels (name :: acc)
      else if peek p = "|" then labels (name :: acc)
      else (
        expect p "}";
        { labels = List.rev (name :: acc); tail = None })
  in
  labels []

let rec expression ?(fields = true) p minimum =
  let token = take p in
  let make = expr token.at in
  let left =
    match token.text with
    | "true" -> make (Boolean true)
    | "false" -> make (Boolean false)
    | ("-" | "not") as op -> make (Unary ((if op = "-" then `Minus else `Not), expression p 8))
    | "(" -> (
        let xs = separated p ")" (fun p -> expression p 0) in
        match xs with [ x ] -> x | _ -> make (Tuple xs))
    | "[" -> make (Vector (separated p "]" (fun p -> expression p 0)))
    | "if" ->
        let c = expression p 0 in
        expect p "then";
        let a = expression p 0 in
        let b = if accept p "else" then expression p 0 else make (Tuple []) in
        expect p "end";
        make (If (c, a, b))
    | "do" ->
        let body = statements p [ "end" ] in
        expect p "end";
        make (Block (yield_tail body))
    | "while" | "borrow" | "region" | "buffer" ->
        p.position <- p.position - 1;
        make (Block (yield_tail [ statement p ]))
    | "fun" ->
        expect p "(";
        let params =
          separated p ")" (fun p ->
              let name = identifier p in
              (name, annotation p))
        in
        expect p "=>";
        make (Lambda (params, expression p 0))
    | "fn" -> error token.at "use fun for an anonymous function"
    | ("forall" | "exists") as q ->
        let name = identifier p in
        expect p "in";
        let domain = expression ~fields:false p 0 in
        expect p ".";
        make (Quantify ((if q = "forall" then `Forall else `Exists), name, domain, expression p 0))
    | "old" ->
        expect p "(";
        let x = expression p 0 in
        expect p ")";
        make (Old x)
    | "resume" ->
        if peek p <> "(" then
          error (current p).at "named resumptions have been removed; use resume(value)";
        expect p "(";
        let value = expression p 0 in
        expect p ")";
        make (Resume value)
    | "perform" ->
        let instance = identifier p in
        expect p ".";
        let operation = identifier p in
        expect p "(";
        make (Perform (instance, operation, separated p ")" (fun p -> expression p 0)))
    | "match" ->
        let value = expression p 0 in
        expect p "with";
        let rec arms acc =
          if accept p "end" then List.rev acc
          else
            let name = module_path p in
            let binder =
              if accept p "(" then (
                let n = identifier p in
                expect p ")";
                Some n)
              else None
            in
            expect p "=>";
            let body = expression p 0 in
            arms ((name, binder, body) :: acc)
        in
        make (Match (value, arms []))
    | "handle" ->
        let instance = identifier p in
        expect p ":";
        let kind = module_path p in
        let arguments = if accept p "[" then separated p "]" parse_type else [] in
        let initial_state =
          if accept p "state" then (
            let name = identifier p in
            expect p "=";
            Some (name, expression p 0))
          else None
        in
        let rec invariants acc =
          if accept p "invariant" then invariants (expression p 0 :: acc) else List.rev acc
        in
        let handler_invariants = invariants [] in
        let answer_condition =
          if accept p "ensures" then (
            expect p "(";
            let answer = identifier p in
            expect p ")";
            Some (answer, expression p 0))
          else None
        in
        let spec = { initial_state; handler_invariants; answer_condition } in
        expect p "in";
        let body = expression p 0 in
        expect p "with";
        expect p "return";
        let result = identifier p in
        expect p "=>";
        let returned = expression p 0 in
        let rec clauses acc =
          if accept p "end" then List.rev acc
          else
            let operation = identifier p in
            expect p "(";
            let argument =
              if accept p ")" then None
              else
                let name = identifier p in
                expect p ")";
                Some name
            in
            if peek p = "resume" then
              error (current p).at
                "handler continuation binders have been removed; use resume(value) in the clause";
            expect p "=>";
            let clause = expression p 0 in
            clauses ((operation, argument, clause) :: acc)
        in
        make (Handle (instance, kind, arguments, spec, body, result, returned, clauses []))
    | _ -> (
        match token.kind with
        | Digits -> make (Number (Z.of_string token.text))
        | Word -> make (Name token.text)
        | Quoted value -> make (StringLiteral value)
        | Symbol | Eof -> error token.at "expected expression, found %s" token.text)
  in
  suffix ~fields p minimum left

and suffix ?(fields = true) p minimum left =
  if minimum <= 9 && accept p "::" then
    let member = identifier p in
    let name =
      match left.node with
      | Name name -> name ^ "::" ^ member
      | _ -> error left.span "module qualification requires an alias and member name"
    in
    suffix ~fields p minimum (expr left.span (Name name))
  else if minimum <= 9 && accept p "{" then
    let name =
      match left.node with
      | Name n -> n
      | _ -> error left.span "record constructor needs a type name"
    in
    let members =
      separated p "}" (fun p ->
          let name = identifier p in
          expect p "=";
          (name, expression p 0))
    in
    suffix ~fields p minimum (expr left.span (RecordLiteral (name, members)))
  else if
    fields && minimum <= 9
    && peek p = "."
    && p.position + 1 < Array.length p.tokens
    && p.tokens.(p.position + 1).kind = Digits
  then (
    ignore (take p);
    let field = take p in
    let index =
      try int_of_string field.text with Failure _ -> error field.at "invalid product projection"
    in
    suffix ~fields p minimum (expr left.span (Projection (left, index))))
  else if fields && minimum <= 9 && accept p "." then
    let name = identifier p in
    suffix ~fields p minimum (expr left.span (Field (left, name)))
  else if minimum <= 9 && accept p "(" then
    let args = separated p ")" (fun p -> expression p 0) in
    suffix ~fields p minimum (expr left.span (Call (left, args)))
  else if minimum <= 9 && accept p "[" then
    let indices = separated p "]" (fun p -> expression p 0) in
    let i = match indices with [ i ] -> i | _ -> expr left.span (Tuple indices) in
    suffix ~fields p minimum (expr left.span (Index (left, i)))
  else
    match Operator.binary_of_token (peek p) with
    | Some op when fst (binding_power op) >= minimum ->
        let _, rbp = binding_power op in
        ignore (take p);
        (match left.node with
        | Binary (previous, _, _) when is_comparison op && is_comparison previous ->
            error left.span "comparison chains require explicit boolean connectives"
        | _ -> ());
        let right = expression ~fields p rbp in
        suffix ~fields p minimum (expr left.span (Binary (op, left, right)))
    | _ -> left

and parse_type p =
  if accept p "fn" then (
    expect p "(";
    let parameters = separated p ")" parse_type in
    expect p "->";
    let result = parse_type p in
    let row = if accept p "effects" then effect_row p else unspecified_row in
    Function (parameters, result, row))
  else if accept p "borrow" then (
    let family = identifier p in
    if family <> "MutSlice" && family <> "Buffer" then
      error (current p).at "borrowed parameters require MutSlice[T] or Buffer[T]";
    expect p "[";
    let scalar =
      match parse_type p with
      | (Scalar _ | Named (_, [])) as element -> element
      | _ -> error (current p).at "storage requires a scalar or an abstract element type"
    in
    expect p "]";
    Borrowed (family, scalar))
  else if accept p "Ranked" then (
    expect p "[";
    let callback = parse_type p in
    expect p ",";
    Ranked (callback, separated p "]" (fun p -> expression p 0)))
  else if accept p "Array" then (
    expect p "[";
    let element = parse_type p in
    if accept p "]" then Array (element, [])
    else (
      expect p ",";
      Array (element, separated p "]" (fun p -> expression p 0))))
  else if accept p "Bytes" then Bytes
  else if accept p "Result" then (
    expect p "[";
    let ok = parse_type p in
    expect p ",";
    let err = parse_type p in
    expect p "]";
    Result (ok, err))
  else if accept p "!" then Never
  else if accept p "(" then
    match separated p ")" parse_type with [] -> Scalar Unit | ts -> Product ts
  else
    let token = take p in
    let scalar =
      match token.text with
      | "Bool" -> Some Bool
      | "Nat" -> Some Nat
      | "I64" -> Some I64
      | "Integer" -> Some Integer
      | "String" -> Some String
      | _ -> None
    in
    let rec qualified name =
      if accept p "::" then qualified (name ^ "::" ^ identifier p) else name
    in
    let name =
      match scalar with
      | None when token.kind = Word -> qualified token.text
      | None -> error token.at "expected type, found %s" token.text
      | Some _ -> token.text
    in
    match scalar with
    | Some s -> Scalar s
    | None ->
        let argument p =
          let first = peek p in
          if first = "-" || (first <> "" && first.[0] >= '0' && first.[0] <= '9') then
            DimensionArgument (expression p 0)
          else if
            first = "Result"
            && p.position + 1 < Array.length p.tokens
            && List.mem p.tokens.(p.position + 1).text [ ","; "]" ]
          then (
            ignore (take p);
            TypeArgument (Named ("Result", [])))
          else TypeArgument (parse_type p)
        in
        Named (name, if accept p "[" then separated p "]" argument else [])

and parameter p =
  let name = identifier p in
  expect p ":";
  let ty = parse_type p in
  (name, ty)

and annotation p = if accept p ":" then Some (parse_type p) else None

and proof_reference p =
  let at = (current p).at in
  let lemma = module_path p in
  let arguments = if accept p "(" then Some (separated p ")" (fun p -> expression p 0)) else None in
  { lemma; arguments; at }

and proof_commands p stops acc =
  match peek p with
  | token when List.mem token stops -> List.rev acc
  | "assume" ->
      ignore (take p);
      proof_commands p stops (Assume (expression p 0) :: acc)
  | "witness" ->
      ignore (take p);
      proof_commands p stops (Witness (expression p 0) :: acc)
  | "case" ->
      ignore (take p);
      let condition = expression p 0 in
      expect p "do";
      let yes = proof_commands p [ "else" ] [] in
      expect p "else";
      let no = proof_commands p [ "end" ] [] in
      expect p "end";
      proof_commands p stops (Cases (condition, yes, no) :: acc)
  | "induct" ->
      let at = (take p).at in
      if accept p "by" then (
        expect p "auto";
        proof_commands p stops (SuggestInduction at :: acc))
      else
        let names = if accept p "(" then separated p ")" identifier else [ identifier p ] in
        let general =
          if accept p "generalizing" then (
            let chosen = if accept p "(" then separated p ")" identifier else [ identifier p ] in
            if chosen = [] then error at "expected a generalization parameter";
            chosen)
          else []
        in
        let body =
          if accept p "by" then (
            expect p "auto";
            Automatic)
          else (
            expect p "do";
            expect p "case";
            let kind =
              if accept p "empty" then Vector_family
              else (
                expect p "zero";
                if List.length names <> 1 then error at "Nat induction needs one value parameter";
                Natural)
            in
            expect p "do";
            let base = proof_commands p [ "end" ] [] in
            expect p "end";
            expect p "case";
            expect p (if kind = Vector_family then "append" else "successor");
            expect p "do";
            let step = proof_commands p [ "end" ] [] in
            expect p "end";
            expect p "end";
            Branches (kind, base, step))
        in
        let command = Induct (names, body, at) in
        proof_commands p stops
          ((if general = [] then command else Generalize (general, command, at)) :: acc)
  | ("have" | "show") as kind ->
      ignore (take p);
      let claim = expression p 0 in
      let command =
        if kind = "have" && accept p "proof" then (
          let body = proof_commands p [ "end" ] [] in
          expect p "end";
          Subproof (claim, body))
        else (
          expect p "by";
          let reference = proof_reference p in
          if kind = "have" then Have (claim, reference) else Show (claim, reference))
      in
      proof_commands p stops (command :: acc)
  | "calc" ->
      ignore (take p);
      let first = expression p 6 in
      let rec steps acc =
        if accept p "end" then List.rev acc
        else
          let token = take p in
          let relation =
            match Operator.binary_of_token token.text with
            | Some ((`Equal | `Iff | `Implies) as relation) -> relation
            | _ -> error token.at "expected calc relation"
          in
          let term = expression p (if relation = `Equal then 6 else 3) in
          expect p "by";
          let reference = proof_reference p in
          steps ({ relation; term; reference; span = token.at } :: acc)
      in
      proof_commands p stops (Calc (first, steps []) :: acc)
  | _ -> error (current p).at "expected a proof command or its closing delimiter"

and statements p stops =
  if List.mem (peek p) stops then []
  else if peek p = "<eof>" then error (current p).at "unterminated block"
  else
    let stmt = statement p in
    ignore (accept p ";");
    stmt :: statements p stops

and statement p =
  let at = (current p).at in
  let statement =
    match peek p with
    | "let" | "var" ->
        let mutable_ = (take p).text = "var" in
        if (not mutable_) && accept p "borrow" then (
          let name = identifier p in
          expect p "=";
          Loan (name, expression p 0))
        else if (not mutable_) && accept p "unpack" then (
          expect p "(";
          let witness = identifier p in
          expect p ",";
          let name = identifier p in
          expect p ")";
          expect p "=";
          Unpack (witness, name, expression p 0))
        else
          let name = identifier p in
          let ty = annotation p in
          expect p "=";
          Let (mutable_, name, ty, expression p 0)
    | "return" ->
        ignore (take p);
        Return (expression p 0)
    | "assert" ->
        ignore (take p);
        Assert (expression p 0)
    | "have" ->
        ignore (take p);
        let claim = expression p 0 in
        if accept p "proof" then (
          let commands = proof_commands p [ "end" ] [] in
          expect p "end";
          HaveBlock (claim, commands))
        else (
          expect p "by";
          HaveProof (claim, proof_reference p))
    | "while" ->
        ignore (take p);
        let c = expression p 0 in
        let rec invariants acc =
          if accept p "invariant" then invariants (expression p 0 :: acc) else List.rev acc
        in
        let inv = invariants [] in
        let decrease = if accept p "decreases" then Some (expression p 0) else None in
        expect p "do";
        let body = statements p [ "end" ] in
        expect p "end";
        While (c, inv, decrease, body)
    | "if" ->
        ignore (take p);
        let c = expression p 0 in
        expect p "then";
        let yes = statements p [ "else"; "end" ] in
        let no = if accept p "else" then statements p [ "end" ] else [] in
        expect p "end";
        Branch (c, yes, no)
    | "borrow" ->
        ignore (take p);
        let operation = (take p).text in
        if operation = "bufferView" then (
          expect p "(";
          let parent = identifier p in
          expect p ")";
          expect p "as";
          let view = identifier p in
          expect p "do";
          let body = statements p [ "end" ] in
          expect p "end";
          BufferView (parent, view, body))
        else (
          if operation <> "splitMut" && operation <> "splitMutChecked" then
            error at "borrow requires bufferView, splitMut, or splitMutChecked";
          expect p "(";
          let parent = identifier p in
          expect p ",";
          let cut = expression p 0 in
          expect p ")";
          expect p "as";
          expect p "(";
          let left = identifier p in
          expect p ",";
          let right = identifier p in
          expect p ")";
          expect p "do";
          let body = statements p [ "end" ] in
          expect p "end";
          Borrow (operation = "splitMutChecked", parent, cut, left, right, body))
    | "region" ->
        ignore (take p);
        let name = identifier p in
        expect p "do";
        let body = statements p [ "end" ] in
        expect p "end";
        Region (name, body)
    | "buffer" ->
        ignore (take p);
        let name = identifier p in
        expect p ":";
        let element =
          match parse_type p with
          | Scalar scalar -> scalar
          | _ -> error at "buffer elements must have a scalar type"
        in
        expect p "capacity";
        let capacity = expression p 0 in
        expect p "do";
        let body = statements p [ "end" ] in
        expect p "end";
        Buffer (name, element, capacity, body)
    | _ when p.position + 1 < Array.length p.tokens && p.tokens.(p.position + 1).text = ":=" ->
        let name = identifier p in
        expect p ":=";
        Assign (name, expression p 0)
    | _ -> Eval (expression p 0)
  in
  { statement; span = at }

let dimensions p =
  if accept p "[" then
    separated p "]" (fun p ->
        let name = identifier p in
        expect p ":";
        expect p "Nat";
        name)
  else []

let bound p subject =
  let lacks = accept p "!" in
  let label = parse_type p in
  { subject; lacks; label }

let generic_parameters ?(constraints = []) p =
  let bounds = ref [] in
  let at = (current p).at in
  let binders =
    if accept p "[" then
      separated p "]" (fun p ->
          let name = identifier p in
          let annotation =
            if accept p ":" then
              if accept p "Nat" then `Dimension
              else if accept p "Effect" then `Row
              else if peek p = "!" || List.mem (peek p) constraints then (
                let rec more () =
                  bounds := bound p name :: !bounds;
                  if accept p "+" then more ()
                in
                more ();
                `Type)
              else `Instance (parse_type p)
            else `Type
          in
          (name, annotation))
    else []
  in
  let seen_dimension = ref false in
  List.iter
    (fun (_, annotation) ->
      match annotation with
      | `Row | `Dimension | `Instance _ -> seen_dimension := true
      | `Type ->
          if !seen_dimension then error at "type parameters must precede dimensions and instances")
    binders;
  ( List.filter_map (function n, `Type -> Some n | _ -> None) binders,
    List.filter_map (function n, `Dimension -> Some n | _ -> None) binders,
    List.filter_map (function n, `Instance t -> Some (n, t) | _ -> None) binders,
    List.filter_map (function n, `Row -> Some n | _ -> None) binders,
    List.rev !bounds )

let function_decl ?(constraints = []) ?(signature = false) ?(model = false) p =
  let span = (current p).at in
  expect p "fun";
  let name = identifier p in
  let type_parameters, dimensions, instances, row_parameters, inline =
    generic_parameters ~constraints p
  in
  expect p "(";
  let parameters = separated p ")" parameter in
  let witness, result, result_type =
    if accept p "=>" then (
      let witness =
        if accept p "exists" then (
          let name = identifier p in
          expect p ":";
          expect p "Nat";
          expect p ".";
          Some name)
        else None
      in
      expect p "(";
      let result, ty = parameter p in
      expect p ")";
      (witness, result, ty))
    else (None, "unit_result", Scalar Unit)
  in
  let bounds = ref (List.rev inline) in
  let effects = ref []
  and effect_tail = ref None
  and effects_explicit = ref false
  and operation_conditions = ref [] in
  let rec contracts req ens =
    match peek p with
    | "where" ->
        ignore (take p);
        let rec more () =
          let subject = identifier p in
          expect p ":";
          bounds := bound p subject :: !bounds;
          if accept p "," then more ()
        in
        more ();
        contracts req ens
    | "requires" ->
        ignore (take p);
        contracts (expression p 0 :: req) ens
    | "ensures" ->
        ignore (take p);
        contracts req (expression p 0 :: ens)
    | "effects" ->
        ignore (take p);
        if !effects_explicit then error (current p).at "duplicate effect row";
        effects_explicit := true;
        let row = effect_row p in
        effects := row.labels;
        effect_tail := row.tail;
        contracts req ens
    | "on" ->
        ignore (take p);
        let instance = identifier p in
        expect p ".";
        let operation = identifier p in
        expect p "(";
        let name = identifier p in
        expect p ")";
        expect p "ensures";
        let condition = expression p 0 in
        operation_conditions := (instance, operation, name, condition) :: !operation_conditions;
        contracts req ens
    | "do" when not signature -> (List.rev req, List.rev ens)
    | "end" when signature -> (List.rev req, List.rev ens)
    | _ -> error (current p).at "unsupported function clause %s" (peek p)
  in
  let requires, ensures = contracts [] [] in
  let body =
    if signature then []
    else (
      expect p "do";
      statements p [ "end" ])
  in
  expect p "end";
  {
    name;
    type_parameters;
    instances;
    dimensions;
    parameters;
    result;
    result_type;
    witness;
    requires;
    ensures;
    operation_conditions = List.rev !operation_conditions;
    body;
    effects = !effects;
    effect_tail = !effect_tail;
    effects_explicit = model || !effects_explicit;
    bounds = List.rev !bounds;
    provider = None;
    row_parameters;
    span;
  }

let theorem ?(signature = false) p public_ =
  let span = (current p).at in
  let rewrite = accept p "rewrite" in
  expect p "theorem";
  let theorem_name = identifier p in
  let type_parameters, dimensions, instances, row_parameters, bounds = generic_parameters p in
  if bounds <> [] then error span "theorem parameters cannot have implicit constraints";
  if row_parameters <> [] then error span "theorems cannot bind effect rows";
  if instances <> [] then error span "theorem parameters cannot be effect instances";
  expect p "(";
  let parameters = separated p ")" parameter in
  expect p ":";
  let proposition = expression p 0 in
  let proof =
    if signature then []
    else (
      expect p "proof";
      proof_commands p [ "end" ] [])
  in
  expect p "end";
  {
    theorem_name;
    rewrite;
    type_parameters;
    dimensions;
    parameters;
    proposition;
    proof;
    public_;
    span;
  }

let record_decl ?(opaque_ = false) p public_ =
  let at = (current p).at in
  expect p "record";
  let record_name = identifier p in
  let binders =
    if accept p "[" then
      separated p "]" (fun p ->
          let name = identifier p in
          let dimension =
            if accept p ":" then (
              expect p "Nat";
              true)
            else false
          in
          (name, dimension))
    else []
  in
  let seen_dimension = ref false in
  List.iter
    (fun (_, is_dimension) ->
      if is_dimension then seen_dimension := true
      else if !seen_dimension then error at "record type parameters must precede dimensions")
    binders;
  let record_types = List.filter_map (fun (n, d) -> if d then None else Some n) binders in
  let record_dimensions = List.filter_map (fun (n, d) -> if d then Some n else None) binders in
  expect p "do";
  let rec fields acc =
    if peek p = "end" || peek p = "invariant" then List.rev acc
    else
      let acc = parameter p :: acc in
      if accept p "," then fields acc else List.rev acc
  in
  let fields = fields [] in
  let rec clauses acc =
    if accept p "invariant" then clauses (expression p 0 :: acc) else List.rev acc
  in
  let invariants = clauses [] in
  expect p "end";
  { record_name; record_types; record_dimensions; fields; invariants; public_; opaque_; at }

let sum_decl ?(opaque_ = false) p public_ =
  let at = (current p).at in
  expect p "type";
  let sum_name = identifier p in
  let type_parameters = if accept p "[" then separated p "]" identifier else [] in
  expect p "=";
  let variant () =
    let name = identifier p in
    let payload =
      if accept p "(" then
        match separated p ")" parse_type with
        | [] -> Some (Scalar Unit)
        | [ t ] -> Some t
        | ts -> Some (Product ts)
      else None
    in
    (name, payload)
  in
  let rec variants acc =
    let v = variant () in
    if accept p "|" then variants (v :: acc) else List.rev (v :: acc)
  in
  { sum_name; type_parameters; variants = variants []; public_; opaque_; at }

let effect_decl p public_ =
  let at = (current p).at in
  expect p "effect";
  let effect_name = identifier p in
  let parameters = if accept p "[" then separated p "]" identifier else [] in
  let protocol_state =
    if accept p "state" then (
      let name = identifier p in
      expect p ":";
      match parse_type p with
      | Scalar ((Nat | Integer | I64 | Bool) as sort) -> Some (name, sort)
      | _ -> error at "protocol state needs a numeric or Boolean scalar")
    else None
  in
  expect p "do";
  let rec operations acc =
    if accept p "end" then List.rev acc
    else
      let operation = identifier p in
      expect p ":";
      let request = match parse_type p with Product [ request ] -> request | request -> request in
      expect p "->";
      let response = parse_type p in
      if peek p = "resume" then
        error (current p).at
          "operation resumption annotations have been removed; declare the result type only";
      let response = match response with Never -> None | response -> Some response in
      let request_condition =
        if accept p "requires" then (
          expect p "(";
          let input = identifier p in
          expect p ")";
          Some (input, expression p 0))
        else None
      in
      let response_condition =
        if accept p "resumes" then (
          if Option.is_none response then
            error (current p).at "an abortive operation cannot specify a response";
          expect p "(";
          let input = identifier p in
          expect p ",";
          let output = identifier p in
          expect p ")";
          Some (input, output, expression p 0))
        else None
      in
      let footprint =
        if accept p "modifies" then (
          expect p "{";
          if accept p "}" then Readonly
          else (
            expect p "request";
            expect p "}";
            Request_storage))
        else Unspecified
      in
      operations
        ({ operation; request; response; request_condition; response_condition; footprint } :: acc)
  in
  let operations = operations [] in
  if operations = [] then error at "effect interface needs at least one operation";
  { effect_name; parameters; protocol_state; operations; public_; at }

let signature_ref p =
  let location = (current p).at in
  let path () = module_path p in
  let path_name = path () in
  let rec constraints acc =
    expect p "type";
    let name = identifier p in
    expect p "=";
    let target = path () in
    let acc = (name, target) :: acc in
    if accept p "and" then constraints acc else List.rev acc
  in
  let sharing = if accept p "with" then constraints [] else [] in
  { path_name; sharing; location }

let equation p =
  let location = (take p).at in
  expect p "type";
  let alias_name = identifier p in
  let binders = if accept p "[" then separated p "]" identifier else [] in
  expect p "=";
  let target = parse_type p in
  { alias_name; binders; target; location }

let module_signature ~constraints p =
  let location = (current p).at in
  let signature_name = identifier p in
  expect p "do";
  let rec items acc =
    if accept p "end" then List.rev acc
    else
      let item =
        match peek p with
        | "include" ->
            ignore (take p);
            Include (signature_ref p)
        | "record" -> Public_record (record_decl p true)
        | "alias" -> Manifest (equation p)
        | "module" ->
            ignore (take p);
            let name = identifier p in
            expect p ":";
            Public_module (name, signature_ref p)
        | "model" ->
            ignore (take p);
            Public_model (function_decl ~signature:true ~model:true p)
        | "effect" -> Public_effect (effect_decl p true)
        | "type" ->
            let start = p.position in
            let at = (take p).at in
            let name = identifier p in
            let types, dimensions, instances, rows, bounds = generic_parameters p in
            if bounds <> [] then error at "abstract type parameters cannot have constraints";
            if rows <> [] then error (current p).at "abstract types cannot bind effect rows";
            if instances <> [] then error at "abstract types cannot bind effect instances";
            if peek p = "=" then (
              p.position <- start;
              Public_sum (sum_decl p true))
            else Abstract_type (name, types, dimensions, at)
        | "theorem" | "rewrite" -> Public_theorem (theorem ~signature:true p true)
        | "fun" -> Public_function (function_decl ~constraints ~signature:true p)
        | _ -> error (current p).at "unsupported signature member %s" (peek p)
      in
      items (item :: acc)
  in
  let members = items [] in
  { signature_name; members; location }

let rec structure p ~constraints ~standard_effects ~file ~nested module_name constraint_ =
  let children = ref [] and aliases = ref [] and includes = ref [] in
  let equations = ref [] and models = ref [] in
  let module_signatures = ref [] in
  let imports = ref [] and signatures = ref [] in
  let records = ref [] in
  let sums = ref [] in
  let effects = ref [] in
  let add_effect public_ =
    let declaration = effect_decl p public_ in
    let standard =
      List.find_opt (fun d -> d.effect_name = declaration.effect_name) standard_effects
    in
    match standard with
    | Some standard ->
        if List.length standard.parameters <> List.length declaration.parameters then
          error declaration.at "standard effect has an invalid type parameter count";
        let parameters = List.combine standard.parameters declaration.parameters in
        let rec rename = function
          | Named (n, []) when List.mem_assoc n parameters -> Named (List.assoc n parameters, [])
          | Named (n, args) ->
              Named
                ( n,
                  List.map
                    (function
                      | TypeArgument t -> TypeArgument (rename t)
                      | DimensionArgument d -> DimensionArgument d)
                    args )
          | Array (t, ds) -> Array (rename t, ds)
          | Product ts -> Product (List.map rename ts)
          | Result (a, b) -> Result (rename a, rename b)
          | Function (ps, r, row) -> Function (List.map rename ps, rename r, row)
          | Ranked (t, rs) -> Ranked (rename t, rs)
          | Borrowed (family, t) -> Borrowed (family, rename t)
          | (Scalar _ | Bytes | Never) as t -> t
        in
        let operations =
          List.map
            (fun op ->
              { op with request = rename op.request; response = Option.map rename op.response })
            standard.operations
        in
        if
          declaration.operations <> operations
          || declaration.protocol_state <> standard.protocol_state
        then error declaration.at "standard effect declaration has an invalid protocol"
    | None -> effects := declaration :: !effects
  in
  let protocols = ref [] and module_ids = ref [] in
  let rec declarations fs ts =
    let constraints = constraints @ List.map (fun x -> x.capability_name) !protocols in
    match peek p with
    | "end" when not nested -> error (current p).at "unexpected end of module"
    | "<eof>" when nested -> error (current p).at "unterminated module"
    | "<eof>" | "end" ->
        if nested then ignore (take p);
        let module_name =
          if
            module_name = None && !module_signatures <> [] && !signatures = [] && fs = [] && ts = []
            && !children = [] && !aliases = [] && !includes = [] && !equations = [] && !records = []
            && !sums = [] && !effects = []
          then Some ("$spec:" ^ file)
          else module_name
        in
        {
          children = List.rev !children;
          aliases = List.rev !aliases;
          includes = List.rev !includes;
          equations = List.rev !equations;
          module_name;
          constraint_;
          module_signatures = List.rev !module_signatures;
          imports = List.rev !imports;
          signatures = List.rev !signatures;
          implementation =
            {
              (program ~effects:(List.rev !effects) ~records:(List.rev !records)
                 ~sums:(List.rev !sums) (List.rev fs) (List.rev ts))
              with
              protocols = List.rev !protocols;
              models = List.rev !models;
            };
        }
    | ("implicit" | "export")
      when peek p = "implicit" || p.tokens.(p.position + 1).text = "implicit" ->
        let public = accept p "export" in
        let at = (take p).at in
        if accept p "signature" then (
          if public then error at "export an implicit module, not its signature";
          let capability_name = identifier p in
          expect p "[";
          let parameter = identifier p in
          expect p "]";
          let pointwise = accept p "pointwise" in
          let structural = accept p "structural" in
          if standard_effects <> [] && (pointwise || structural) then
            error at "derivation rules belong to the prelude";
          let primitives =
            if accept p "intrinsic" then (
              if standard_effects <> [] then error at "intrinsics belong to the prelude";
              expect p "[";
              separated p "]" (fun p ->
                  match parse_type p with
                  | Scalar s -> (s, if accept p "=" then Some (identifier p) else None)
                  | _ -> error at "expected primitive type"))
            else []
          in
          expect p "do";
          let rec methods acc =
            if accept p "end" then List.rev acc
            else
              let fn = function_decl ~signature:true p in
              methods (fn :: acc)
          in
          let methods = methods [] in
          protocols :=
            { capability_name; parameter; methods; primitives; pointwise; structural } :: !protocols;
          declarations fs ts)
        else (
          expect p "module";
          let module_id = identifier p in
          if List.mem module_id !module_ids then error at "duplicate implicit module %s" module_id;
          module_ids := module_id :: !module_ids;
          let types, dims, instances, rows, bounds = generic_parameters ~constraints p in
          if instances <> [] || rows <> [] then
            error at "implicit modules take type and dimension parameters";
          expect p ":";
          let protocol = identifier p in
          expect p "[";
          let target = parse_type p in
          expect p "]";
          expect p "do";
          let rec methods acc =
            if accept p "end" then (
              if acc = [] then error at "empty implicit module";
              declarations (acc @ fs) ts)
            else
              let fn = function_decl ~constraints p in
              if fn.type_parameters <> [] || fn.dimensions <> [] || fn.bounds <> [] then
                error at "method parameters belong on the implicit module";
              let provider = Some { module_id; protocol; target; method_name = fn.name } in
              let f =
                {
                  fn with
                  name = module_id ^ "$" ^ fn.name;
                  provider;
                  type_parameters = types;
                  dimensions = dims;
                  bounds = bounds @ fn.bounds;
                }
              in
              if public then
                signatures := { f with body = []; effects_explicit = true } :: !signatures;
              methods (f :: acc)
          in
          methods [])
    | "module" ->
        ignore (take p);
        let name = identifier p in
        (if accept p "=" then aliases := (name, module_path p) :: !aliases
         else
           let constraint_ = if accept p ":" then Some (signature_ref p) else None in
           expect p "do";
           let child =
             structure p ~constraints ~standard_effects ~file ~nested:true (Some name) constraint_
           in
           children := (name, child) :: !children);
        declarations fs ts
    | "include" ->
        ignore (take p);
        includes := module_path p :: !includes;
        declarations fs ts
    | "alias" ->
        equations := equation p :: !equations;
        declarations fs ts
    | "model" ->
        ignore (take p);
        let fn = function_decl ~model:true p in
        models := fn.name :: !models;
        declarations (fn :: fs) ts
    | "record" ->
        records := record_decl p false :: !records;
        declarations fs ts
    | "export" ->
        ignore (take p);
        if peek p = "theorem" || peek p = "rewrite" then declarations fs (theorem p true :: ts)
        else (
          if peek p = "effect" then add_effect true
          else if accept p "opaque" then
            if peek p = "record" then records := record_decl ~opaque_:true p true :: !records
            else sums := sum_decl ~opaque_:true p true :: !sums
          else if peek p = "record" then records := record_decl p true :: !records
          else sums := sum_decl p true :: !sums;
          declarations fs ts)
    | "type" ->
        sums := sum_decl p false :: !sums;
        declarations fs ts
    | "import" ->
        let at = (take p).at in
        let path, logical =
          match (current p).kind with
          | Quoted path ->
              ignore (take p);
              (path, false)
          | _ ->
              ignore (accept p "module");
              (module_path p, true)
        in
        expect p "as";
        let alias = identifier p in
        imports := { path; alias; at; logical } :: !imports;
        declarations fs ts
    | "signature" ->
        ignore (take p);
        if peek p = "fun" then
          let fn = function_decl ~constraints ~signature:true p in
          signatures := fn :: !signatures
        else module_signatures := module_signature ~constraints p :: !module_signatures;
        declarations fs ts
    | "fun" ->
        let f = function_decl ~constraints p in
        declarations (f :: fs) ts
    | "theorem" | "rewrite" ->
        let t = theorem p false in
        declarations fs (t :: ts)
    | "effect" ->
        add_effect false;
        declarations fs ts
    | _ -> error (current p).at "unsupported declaration %s" (peek p)
  in
  declarations [] []

let parse_unit_with ~constraints ~standard_effects ~file source =
  let p = { tokens = Lexer.scan ~file source; position = 0 } in
  let name, constraint_ =
    if accept p "module" then
      let name = module_path p in
      let constraint_ = if accept p ":" then Some (signature_ref p) else None in
      if peek p = "do" || peek p = "=" then (
        p.position <- 0;
        (None, None))
      else (Some name, constraint_)
    else (None, None)
  in
  structure p ~constraints ~standard_effects ~file ~nested:false name constraint_

let prelude =
  let unit =
    parse_unit_with ~constraints:[] ~standard_effects:[] ~file:"<prelude.l>" Prelude_source.text
  in
  let source = unit.implementation in
  if
    unit.module_name <> None || unit.imports <> [] || unit.signatures <> []
    || unit.module_signatures <> [] || unit.children <> [] || unit.aliases <> []
    || unit.equations <> [] || unit.includes <> [] || source.records <> [] || source.theorems <> []
  then
    error
      { nowhere with file = "<prelude.l>" }
      "the protocol prelude accepts only sums, effects and transparent functions";
  {
    source with
    sums = List.map (fun (d : sum_decl) -> { d with public_ = true }) source.sums;
    effect_declarations =
      List.map (fun (d : effect_decl) -> { d with public_ = true }) source.effect_declarations;
  }

(* Only transparent forwarding definitions can be erased at no cost.
   Arguments must occur once in evaluation order. A final dimension can
   be obtained from the already evaluated first vector, never by re-running it. *)
let forwarders =
  List.map
    (fun (f : function_decl) ->
      let reject () = error f.span "invalid transparent prelude definition" in
      if
        f.requires <> [] || f.ensures <> [] || f.instances <> [] || f.operation_conditions <> []
        || f.effects <> [] || f.type_parameters <> [] || f.row_parameters <> [] || f.witness <> None
      then reject ();
      match f.body with
      | [ { statement = Return { node = Call ({ node = Name op; _ }, args); _ }; _ } ] ->
          let builtin = match Operator.builtin_of_name op with Some b -> b | None -> reject () in
          let names =
            List.map (fun (x : expr) -> match x.node with Name n -> n | _ -> reject ()) args
          in
          let params = List.map fst f.parameters in
          let extent =
            match (f.parameters, f.dimensions) with
            | (_, Array (_, [ { node = Name n; _ } ])) :: _, [ d ]
              when d = n && names = params @ [ d ] ->
                true
            | _ when names = params -> false
            | _ -> reject ()
          in
          (f.name, (builtin, extent))
      | _ -> reject ())
    (List.filter (fun (f : function_decl) -> f.bounds = []) prelude.functions)

let constrained = List.filter (fun (f : function_decl) -> f.bounds <> []) prelude.functions
let standard_sums () = prelude.sums
let standard_effects () = prelude.effect_declarations
let is_standard_effect name = List.exists (fun d -> d.effect_name = name) (standard_effects ())

let parse_unit ~file source =
  parse_unit_with
    ~constraints:(List.map (fun x -> x.capability_name) prelude.protocols)
    ~standard_effects:(standard_effects ()) ~file source

let parse ~file source =
  let unit = parse_unit ~file source in
  if
    unit.module_name <> None || unit.imports <> [] || unit.signatures <> []
    || unit.module_signatures <> [] || unit.children <> [] || unit.aliases <> []
    || unit.equations <> [] || unit.includes <> []
  then error { nowhere with file } "module sources require the module resolver";
  unit.implementation
