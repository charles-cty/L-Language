(** The scalar fragment sent to cvc5. Only the printer assigns textual names. *)
type symbol =
  | Binding of int
  | Abstract of int
  | Length of int
  | View_length of int
  | Buffer_field of [ `BufferCapacity | `BufferLength ] * int

type binary =
  [ Operator.comparison | `Equal | `NotEqual | `Implies | `Or | `And | `Plus | `Minus | `Times ]

type t =
  | Int of Z.t
  | Bool of bool
  | Var of symbol
  | Negate of t
  | Not of t
  | Binary of binary * t * t
  | If of t * t * t

let binary_name : binary -> string = function
  | `Equal -> "="
  | `NotEqual -> "distinct"
  | `Implies -> "=>"
  | (#Operator.comparison | `Or | `And | `Plus | `Minus | `Times) as op -> Operator.name op

let binding fmt id =
  if id < 0 then Format.fprintf fmt "v_m%d" (-id) else Format.fprintf fmt "v_%d" id

let symbol fmt = function
  | Binding id -> binding fmt id
  | Abstract i -> Format.fprintf fmt "read_%d" i
  | Length id -> Format.fprintf fmt "len_%a" binding id
  | View_length id -> Format.fprintf fmt "viewlen_%a" binding id
  | Buffer_field (field, id) -> Format.fprintf fmt "%s_%a" (Operator.name field) binding id

let rec term fmt =
  let print format = Format.fprintf fmt format in
  function
  | Int n when Z.sign n < 0 -> print "(- %a)" Z.pp_print (Z.neg n)
  | Int n -> Z.pp_print fmt n
  | Bool b -> print "%b" b
  | Var id -> symbol fmt id
  | Negate x -> print "(- %a)" term x
  | Not x -> print "(not %a)" term x
  | Binary (op, a, b) -> print "(%s %a %a)" (binary_name op) term a term b
  | If (test, yes, no) -> print "(ite %a %a %a)" term test term yes term no

let query declarations assumptions goal =
  let buf = Buffer.create 512 in
  let fmt = Format.formatter_of_buffer buf in
  let print format = Format.fprintf fmt format in
  let assert_term x = print "(assert %a)\n" term x in
  print "(set-logic QF_LIA)\n";
  List.iter
    (fun (id, ty) ->
      let sort =
        match ty with
        | Syntax.Bool -> "Bool"
        | Nat | Integer | I64 -> "Int"
        | String | Unit -> invalid_arg "non-arithmetic SMT variable"
      in
      print "(declare-const %a %s)\n" symbol id sort;
      match ty with
      | Syntax.Nat -> assert_term (Binary (`Ge, Var id, Int Z.zero))
      | I64 ->
          let lower = Binary (`Ge, Var id, Int (Z.of_int64 Int64.min_int)) in
          let upper = Binary (`Le, Var id, Int (Z.of_int64 Int64.max_int)) in
          assert_term (Binary (`And, lower, upper))
      | _ -> ())
    declarations;
  List.iter assert_term assumptions;
  assert_term (Not goal);
  print "(check-sat)%!";
  Buffer.contents buf
