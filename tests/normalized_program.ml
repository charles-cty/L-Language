open L_language
open Harness
module IR = L_language.Cbpv

let detached () =
  let checked =
    parse_and_check
      {|
    fun id[A](x:A) => (r:A) do return x end
    fun main() => (r:Nat) requires true ensures r==7 do
      let f:fn(Nat)->Nat=fun(x)=>id(x)
      return if false and (1/0==0) then 0 else f(7) end
    end
  |}
  in
  let original = Weak.create 1 in
  let fn =
    List.find (fun (f : Core.function_decl) -> f.source.name = "main") (Core.functions checked)
  in
  Weak.set original 0 (Some (List.hd fn.requires));
  let program = IR.normalize checked in
  ensure (Core.functions (IR.readback program) = Core.functions checked) "typed readback";
  (original, program)

let () =
  let original, program = detached () in
  Gc.full_major ();
  ensure (not (Weak.check original 0)) "normalized program retained a checked expression";
  IR.validate_program program;
  let fn =
    List.find (fun (f : IR.function_decl) -> f.source.name = "main") (IR.functions program)
  in
  (match fn.body with
  | [
   { operation = Bind (_, { ctype = F (U ([ Scalar Nat ], F (Data (Scalar Nat)), _)); _ }); _ };
   { operation = Return c; _ };
  ] ->
      let rec forced (c : IR.computation) =
        match c.operation with Execute (Force _) -> true | _ -> List.exists forced (IR.children c)
      in
      ensure (forced c) "missing force"
  | _ -> failwith "missing suspended function type");
  let admitted, report = Prove.Admission.check_normalized program in
  ensure (Prove.success (Lazy.force report)) "verification from normalized program";
  ensure (Prove.Admission.executable admitted == program) "admission changed the program";
  ensure (interpreted admitted = Ok "7") "interpreter from normalized program";
  ensure (native admitted = Ok "7") "native from normalized program"
