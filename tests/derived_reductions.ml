open L_language
open Harness

let cases =
  [
    ("right sum", "sum([9223372036854775807,1,-1])", "I64", Ok "9223372036854775807");
    ("intermediate sum overflow", "sum([-1,1,9223372036854775807])", "I64", Error "Overflow");
    ("right product", "product([0,9223372036854775807,2])", "I64", Error "Overflow");
    ("right product zero", "product([9223372036854775807,2,0])", "I64", Ok "0");
    ("prefix overflow", "sums([9223372036854775807,1,-1])", "Array[I64,3]", Error "Overflow");
    ("prefix values", "sums([3,-7,11])", "Array[I64,3]", Ok "[3,-4,7]");
    ("minimum", "minimum([3,-7,11])", "I64", Ok "-7");
    ("maximum", "maximum([3,-7,11])", "I64", Ok "11");
    ("all", "all([true,false,true])", "Bool", Ok "false");
    ("any", "any([false,true,false])", "Bool", Ok "true");
    ("eager operand", "any([true,1/0==0])", "Bool", Error "DivisionByZero");
    ("empty sum", "sum([])", "I64", Ok "0");
    ("empty product", "product([])", "I64", Ok "1");
    ("empty all", "all([])", "Bool", Ok "true");
    ("empty any", "any([])", "Bool", Ok "false");
    ("empty minimum", "minimum([])", "I64", Error "BoundsError");
    ("empty maximum", "maximum([])", "I64", Error "BoundsError");
    ("empty prefixes", "sums([])", "Array[I64,0]", Ok "[]");
  ]

let () =
  let path = "../stdlib/reduction_laws.l" in
  let laws = parse_and_check ~file:path (read path) in
  ensure (Prove.success (Prove.run laws)) "standard reduction definition theorems";
  List.iter
    (fun (label, expression, typ, expected) ->
      let source = Printf.sprintf "fun main() => (r:%s) do return %s end" typ expression in
      let program = parse_and_check source in
      let main = List.find (fun fn -> fn.Core.source.name = "main") (Core.functions program) in
      (match main.body with
      | [ { operation = Return { node = Call (callee, _); _ }; _ } ]
        when Syntax.is_prelude_name callee.spelling ->
          ()
      | _ -> failwith (label ^ ": expected an ordinary library call"));
      let admitted = Prove.admit program in
      expect ~label (fun () -> interpreted admitted) expected;
      expect ~label (fun () -> native admitted) expected)
    cases;
  List.iter
    (fun (expression, expected) ->
      let program = parse_and_check ("fun claim() ensures " ^ expression ^ " do end") in
      ensure (Prove.success (Prove.run program) = expected) expression)
    [
      ("sum([9223372036854775807,1,-1])==9223372036854775807", true);
      ("sum([-1,1,9223372036854775807])==9223372036854775807", false);
      ("product([0,9223372036854775807,2])==0", false);
      ("product([9223372036854775807,2,0])==0", true);
      ("sums([9223372036854775807,1,-1])[2]==9223372036854775807", false);
      ("any([false,true,false])", true);
    ];
  let flags false_at =
    List.init 64 (fun i -> string_of_bool (i <> false_at)) |> String.concat ","
  in
  let budget_program =
    Printf.sprintf
      "fun early() => (r:Bool) do return all([%s]) end fun late() => (r:Bool) do return all([%s]) \
       end fun prefixes() => (r:Array[I64,3]) do return sums([3,-7,11]) end"
      (flags 0) (flags 63)
    |> parse_and_check |> Prove.admit
  in
  let step_limit = { Interpret.default_limits with steps = 32 } in
  let element_limit = { Interpret.default_limits with elements = 3 } in
  List.iter
    (fun (entry, limits, expected) ->
      expected_interpreted ~entry ~limits ~expected budget_program;
      expected_native ~entry ~limits ~expected budget_program)
    [
      ("early", step_limit, Ok "false");
      ("late", step_limit, Error "ResourceExhausted: step budget");
      ("prefixes", element_limit, Error "ResourceExhausted: element budget");
    ];
  Printf.printf "%d library reduction checks passed\n" !checks
