open L_language
open Harness

let cases =
  [
    (`Concat, "concat([3],[7,5])", "Array[I64,3]", "[3,7,5]");
    (`Take, "take(2,[7,5,4])", "Array[I64,2]", "[7,5]");
    (`Drop, "drop(1,[7,5,4])", "Array[I64,2]", "[5,4]");
    (`Reverse, "reverse([7,5,4])", "Array[I64,3]", "[4,5,7]");
    (`Transpose, "transpose(reshape([2,2],[7,5,4,0]))", "Array[I64,2,2]", "reshape([2,2],[7,4,5,0])");
    ( `PermuteAxes,
      "permuteAxes([1,0],reshape([2,2],[7,5,4,0]))",
      "Array[I64,2,2]",
      "reshape([2,2],[7,4,5,0])" );
    (`Compress, "compress([true,false,true],[4,3,2])", "Array[I64,2]", "[4,2]");
    (`Select, "select([true,false],7,[4,8])", "Array[I64,2]", "[7,8]");
    (`Update, "update([4,2],1,7)", "Array[I64,2]", "[4,7]");
    (`Scatter, "scatter([4,2],[1,0],[7,6])", "Array[I64,2]", "[6,7]");
    (`Grade, "grade([5,2,2,1])", "Array[Nat,4]", "[3,1,2,0]");
    (`Sort, "sort([5,2,2,1])", "Array[I64,4]", "[1,2,2,5]");
    (`Sorted, "sorted([1,2,2,5])", "Bool", "true");
  ]

let () =
  ensure
    (List.sort compare (List.map (fun (op, _, _, _) -> op) cases)
    = List.sort compare (List.map (fun d -> d.Array_plan.source) Array_plan.definitions))
    "missing plan";
  List.iter
    (fun (op, expr, typ, expected) ->
      let program = parse_and_check ("fun main() => (r:" ^ typ ^ ") do return " ^ expr ^ " end") in
      let normalized = L_language.Cbpv.normalize program in
      let found = ref 0 in
      let rec visit (c : L_language.Cbpv.computation) =
        (match c.operation with
        | Execute (Construct (d, _)) when d.source = op -> incr found
        | Execute (Primitive (name, _)) ->
            ensure (Array_plan.find name = None) "unexpanded operation"
        | _ -> ());
        List.iter visit (L_language.Cbpv.children c)
      in
      List.iter
        (fun (fn : Core.function_decl) ->
          List.iter visit (L_language.Cbpv.block_roots (L_language.Cbpv.body normalized fn.symbol)))
        (Core.functions program);
      ensure (!found = 1) expr;
      let admitted = Prove.admit program in
      expect ~label:expr (fun () -> interpreted admitted) (Ok expected);
      expect ~label:expr (fun () -> native admitted) (Ok expected))
    cases;
  with_file ".c" (fun source ->
      with_file "" (fun executable ->
          write source
            {|#include "l_runtime.h"
#include <assert.h>
int main(void) {
  LContext ctx={.step_limit=12,.element_limit=22};
  LArena arena={0};
  l_arena_open(&arena);
  LValue items[]={l_number(L_I64,4),l_number(L_I64,2),l_number(L_I64,1)};
  LValue xs={.tag=L_VECTOR,.length=3,.items=items};
  LValue prefix=l_span(&ctx,&arena,xs,0,2,false);
  LValue both=l_concat(&ctx,&arena,prefix,prefix);
  assert(ctx.allocated==6 && ctx.steps==0 && both.items[2].number==4);
  LValue rev=l_span(&ctx,&arena,xs,0,3,true);
  assert(ctx.allocated==9 && ctx.steps==3 && rev.items[0].number==1);
  LValue grade=l_order(&ctx,&arena,xs,true);
  assert(ctx.allocated==12 && ctx.steps==6 && grade.items[0].number==2);
  LValue one=l_overlay(&ctx,&arena,xs,grade.items[0],items[0],false);
  assert(ctx.allocated==15 && ctx.steps==6 && one.items[2].number==4);
  LValue batch=l_overlay(&ctx,&arena,xs,grade,xs,true);
  assert(ctx.allocated==18 && ctx.steps==12 && batch.items[0].number==1);
  ctx.step_limit=15;
  LValue axes=l_reindex(&ctx,&arena,l_unit(),batch);
  assert(ctx.allocated==21 && ctx.steps==15 && axes.items[2].number==4);
  ctx.step_limit=19;
  assert(l_truth(l_walk(&ctx,grade,0,1000,0)));
  assert(ctx.steps==19 && ctx.allocated==21);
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
                "-fsanitize=address,undefined";
                "-fno-pie";
                "-no-pie";
                "-I../runtime";
                source;
                "-o";
                executable;
              ]
          in
          ensure (status = Unix.WEXITED 0) errors;
          let status, _, errors = execute executable [] in
          ensure (status = Unix.WEXITED 0 && errors = "") ("native cost probe: " ^ errors)));
  Printf.printf "%d derived array plan and budget checks passed\n" !checks
