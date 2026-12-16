open L_language
open Harness
module Normalized = L_language.Cbpv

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
    ("empty minimum", "minimum([])", "I64", Error "DomainError: empty extremum");
    ("empty maximum", "maximum([])", "I64", Error "DomainError: empty extremum");
    ("empty prefixes", "sums([])", "Array[I64,0]", Ok "[]");
  ]

let lowered = ref 0

let rec check_lowered (c : Normalized.computation) =
  (match c.operation with
  | Execute (Reduce _) -> incr lowered
  | Execute (Primitive (name, _)) ->
      ensure (Reduction.find name = None) "derived operation survived normalization"
  | Execute instruction ->
      List.iter
        (fun (v : Normalized.value) ->
          match v.form with Thunk (_, body) -> check_lowered body | _ -> ())
        (Normalized.operands instruction)
  | Return { form = Thunk (_, body); _ } -> check_lowered body
  | _ -> ());
  List.iter check_lowered (Normalized.children c)

let () =
  let path = "../stdlib/reduction_laws.l" in
  let laws = parse_and_check ~file:path (read path) in
  ensure (Prove.success (Prove.run laws)) "standard reduction definition theorems";
  List.iter
    (fun (label, expression, typ, expected) ->
      let source = Printf.sprintf "fun main() => (r:%s) do return %s end" typ expression in
      let program = parse_and_check source in
      let normalized = Normalized.normalize program in
      lowered := 0;
      List.iter
        (fun (fn : Core.function_decl) ->
          List.iter check_lowered (Normalized.block_roots (Normalized.body normalized fn.symbol)))
        (Core.functions program);
      ensure (!lowered > 0) (label ^ ": no fold definition in executable IR");
      let admitted = Prove.admit program in
      expect ~label (fun () -> interpreted admitted) expected;
      expect ~label (fun () -> native admitted) expected)
    cases;
  (* Proof domains must retain the same intermediate failures as execution. *)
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
  (* This algebra also expresses noncommutative folds; it is not a dispatch
     table with separate implementations hidden behind its seven entries. *)
  List.iter
    (fun (direction, expected) ->
      let fold : Reduction.t =
        { direction; combine = `Minus; seed = Literal (Number (Z.of_int 7)); stop = None }
      in
      let result =
        Reduction.evaluate fold
          ~literal:(function Number n -> Z.to_int n | Boolean _ -> assert false)
          ~combine:(fun _ -> ( - ))
          ~is_bool:(fun _ _ -> false)
          ~empty:(fun () -> assert false)
          ~length:2
          ~get:(Array.get [| 3; 11 |])
      in
      ensure (result = expected) "noncommutative ordered fold")
    [ (Reduction.Left, -7); (Reduction.Right, -1) ];
  (* Cost is observable independently of the value equations. Exercise the C
     fold with exact budgets, including short-circuit visits and prefix work. *)
  with_file ".c" (fun source ->
      with_file "" (fun executable ->
          write source
            {|#include "l_runtime.h"
#include <assert.h>
int main(void) {
  LContext ctx={.step_limit=6,.element_limit=3};
  LArena arena={0};
  l_arena_open(&arena);
  LValue items[]={l_number(L_I64,3),l_number(L_I64,-7),l_number(L_I64,11)};
  LValue xs={.tag=L_VECTOR,.length=3,.items=items};
  LValue zero=l_number(L_I64,0);
  LValue sum=l_ordered_reduce(&ctx,OP_ADD,zero,xs,false,true,-1,false,3);
  assert(sum.number==7 && ctx.steps==0 && ctx.allocated==0);
  LValue prefixes=l_prefix_reduce(&arena,&ctx,OP_ADD,zero,xs,false,true,-1,true);
  assert(ctx.steps==6 && ctx.allocated==3);
  assert(prefixes.items[0].number==3 && prefixes.items[1].number==-4 && prefixes.items[2].number==7);
  ctx.steps=0;ctx.step_limit=2;
  LValue flags[]={l_bool(true),l_bool(false),l_bool(true)};
  LValue bs={.tag=L_VECTOR,.length=3,.items=flags};
  LValue all=l_ordered_reduce(&ctx,OP_AND,l_bool(true),bs,false,false,0,true,3);
  assert(!l_truth(all) && ctx.steps==2 && ctx.allocated==3);
  ctx.steps=0;ctx.step_limit=3;
  LValue minimum=l_ordered_reduce(&ctx,OP_MIN,l_unit(),xs,true,false,-1,true,3);
  assert(minimum.number==-7 && ctx.steps==3 && ctx.allocated==3);
  ctx.steps=0;ctx.step_limit=0;
  xs.length=0;
  sum=l_ordered_reduce(&ctx,OP_ADD,zero,xs,false,true,-1,false,0);
  assert(sum.number==0 && ctx.steps==0 && ctx.allocated==3);
  l_arena_clear(&arena);
  return 0;
}
|};
          let cc = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
          let status, _, errors =
            execute cc
              [
                "-std=c11";
                "-D_GNU_SOURCE";
                "-O1";
                "-g";
                "-fsanitize=address,undefined";
                "-fno-omit-frame-pointer";
                "-fno-pie";
                "-no-pie";
                "-I../runtime";
                source;
                "-o";
                executable;
              ]
          in
          ensure (status = Unix.WEXITED 0) ("compile reduction cost probe: " ^ errors);
          let status, output, errors = execute executable [] in
          ensure
            (status = Unix.WEXITED 0 && output = "" && errors = "")
            ("reduction work/allocation accounting: " ^ errors)));
  Printf.printf "%d derived reduction, domain, and backend checks passed\n" !checks
