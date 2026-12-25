open Lower
open Format

let required program =
  let rec block body =
    List.exists
      (function
        | Declare ("LMDelimiter", _, _) | Eval (Call ("l_machine_mode", _)) -> true
        | If (_, a, b) -> block a || block b
        | Scope b | While (_, b) | For (_, _, b) -> block b
        | _ -> false)
      body
  in
  List.exists (fun fn -> block fn.body) program.functions

type instruction =
  | Action of statement * int
  | Branch of expression * int * int
  | Jump of string
  | Finish of expression

type construction =
  | Shaped of construction * (int * string * int) list
  | Concat of expression * bool
  | DeferredConcat of expression list * bool
  | Aggregate of string * expression * expression * expression * expression * int * expression list

type compiled = {
  fn : fn;
  code : int;
  entry : int;
  fields : (string * string * int option) list;
  nodes : (int * instruction) list;
  labels : (string, int) Hashtbl.t;
}

(* A loop with only local arithmetic and bounded runtime operations cannot
   suspend. Keep its temporaries on the C stack within one machine step. *)
let local_loop body =
  let slots=ref 0 in
  let rec safe = function
    | Call (("l_tick_at"|"l_try_ticks"|"l_charge"|"l_fail"|"l_nat64"|"l_number"|"l_bool"|"l_truth"
      |"l_add64"|"l_sub64"|"l_mul64"|"l_div64"|"l_coordinate"|"l_index_one"
      |"l_lane_at"|"l_put"|"l_append_one"|"l_selected_lane"|"l_checked_lane"|"l_range_at"
      |"l_view_lane"|"l_view_store"|"l_unit"),args) ->
        List.for_all safe args
    | Id _ | Int _ | Text _ -> true
    | Field(x,_) | Not x | Void x | Address x -> safe x
    | Binary(_,x,y) | Subscript(x,y) -> safe x && safe y
    | Call _ -> false
  in
  let rec local = function
    | Declare(( "int64_t" | "size_t" | "bool" | "LValue" as ty),name,Some x) ->
        slots:= !slots + (if ty="LValue" then 16 else 1);
        not(String.starts_with ~prefix:"v" name) && safe x
    | Assign(a,b) -> safe a && safe b
    | Eval x -> safe x
    | If(c,a,b) -> safe c && List.for_all local a && List.for_all local b
    | Scope b -> List.for_all local b
    | Break -> true
    | _ -> false
  in List.for_all local body && !slots<=96

let compile code fn =
  let fields = ref (List.map (fun n -> ("LValue", n, None)) fn.parameters) in
  let add ty name count =
    if not (List.exists (fun (_, n, _) -> n = name) !fields) then
      fields := (ty, name, count) :: !fields
  in
  let nodes = ref [] and next_id = ref 0 and labels = Hashtbl.create 16 in
  let reserve () =
    let n = !next_id in
    incr next_id;
    n
  in
  let put n ins = nodes := (n, ins) :: !nodes in
  let emit ins =
    let n = reserve () in
    put n ins;
    n
  in
  let rec block body next break_to =
    List.fold_right (fun s next -> statement s next break_to) body next
  and statement s next break_to =
    match s with
    | Scope body -> block body next break_to
    | If (c, a, b) -> emit (Branch (c, block a next break_to, block b next break_to))
    | (While (Id "true",body) | For (_,_,body)) when local_loop body ->
        emit (Action(s,next))
    | While (c, b) ->
        let header = reserve () in
        let body = block b header next in
        put header (Branch (c, body, next));
        header
    | For (name, limit, body) ->
        add "size_t" name None;
        let header = reserve () in
        let increment =
          emit (Action (Assign (Id name, Binary (`Plus, Id name, Int Z.one)), header))
        in
        let body = block (Eval (Call ("l_tick", [ Id "ctx" ])) :: body) increment next in
        put header (Branch (Binary (`Lt, Id name, limit), body, next));
        emit (Action (Assign (Id name, Int Z.zero), header))
    | Label name ->
        Hashtbl.replace labels name next;
        next
    | Goto name -> emit (Jump name)
    | Break -> break_to
    | Return x -> emit (Finish x)
    | Declare (ty, name, value) -> (
        add ty name None;
        match value with None -> next | Some x -> emit (Action (Assign (Id name, x), next)))
    | DeclareArray (ty, name, count) ->
        add ty name (Some count);
        next
    | Assign _ | Eval _ -> emit (Action (s, next))
  in
  let terminal = emit (Finish (Call ("l_unit", []))) in
  let entry = block fn.body terminal terminal in
  { fn; code; entry; fields = List.rev !fields; nodes = List.sort compare !nodes; labels }

let write ~expression ~statement ~runtime fmt program =
  let functions = List.mapi compile program.functions in
  let all_functions = functions in
  let factory name =
    let c = List.find (fun c -> c.fn.name = name) all_functions in
    if String.starts_with ~prefix:"l_public_" name then "lm_" ^ name
    else "lm_make" ^ string_of_int c.code
  in
  let linkage name = if String.starts_with ~prefix:"l_public_" name then "" else "static " in
  let generated name = List.exists (fun c -> c.fn.name = name) all_functions in
  let functions = List.filter (fun c -> c.fn.body <> []) functions in
  pp_print_string fmt runtime;
  List.iter
    (fun c ->
      fprintf fmt "%sLMFrame *%s(LContext *,LArena *,LMFrame *,LValue *,LValue *,size_t);@\n"
        (linkage c.fn.name) (factory c.fn.name))
    all_functions;
  List.iter
    (fun c ->
      fprintf fmt "typedef struct { LMFrame base;@\n";
      List.iter
        (fun (ty, name, count) ->
          match count with
          | None -> fprintf fmt "%s %s;@\n" ty name
          | Some n -> fprintf fmt "%s %s[%d];@\n" ty name n)
        c.fields;
      fprintf fmt "} LMFrame%d;@\n" c.code;
      fprintf fmt "static LMFrame *lm_step%d(LContext *,LMFrame *);@\n" c.code;
      fprintf fmt "static void lm_relocate%d(LContext *,LMFrame *,LMFrame *);@\n" c.code;
      fprintf fmt
        "%sLMFrame *%s(LContext *ctx,LArena *dst,LMFrame *caller,LValue *result,LValue \
         *args,size_t argc) {@\n"
        (linkage c.fn.name) (factory c.fn.name);
      fprintf fmt "LMFrame%d *e=lm_allocate(sizeof(*e));LMFrame *base=&e->base;@\n" c.code;
      fprintf fmt "if(argc!=%d) l_fail(\"invalid machine arity\");@\n" (List.length c.fn.parameters);
      List.iteri (fun i n -> fprintf fmt "e->%s=args[%d];@\n" n i) c.fn.parameters;
      fprintf fmt "base->pc=%d;base->code=%d;base->step=lm_step%d;base->relocate=lm_relocate%d;@\n"
        c.entry c.code c.code c.code;
      fprintf fmt
        "base->caller=caller;base->dst=dst;base->result=result;@\n\
         base->continuation=caller?caller->continuation:NULL;@\n\
         base->older=lm_frames;if(lm_frames)lm_frames->newer=base;lm_frames=base;return base;}@\n";
      fprintf fmt
        "static void lm_relocate%d(LContext *ctx,LMFrame *f,LMFrame *old){LMFrame%d \
         *e=(LMFrame%d*)f;@\n"
        c.code c.code c.code;
      List.iter
        (fun name ->
          let borrowed =
            List.exists
              (function Eval (Call ("l_machine_borrowed", [ Id n ])) -> n = name | _ -> false)
              c.fn.body
          in
          let arguments =
            List.filter_map
              (function
                | Eval (Call ("l_machine_argument", [ Id n; Int index; Int slice ])) when n = name
                  ->
                    Some (Z.to_int index, not (Z.equal slice Z.zero))
                | _ -> None)
              c.fn.body
          in
          if arguments <> [] then (
            fprintf fmt "{LValue packed=e->%s;e->%s=l_array(ctx,&f->inputs,packed.length,false);@\n"
              name name;
            fprintf fmt "for(size_t i=0;i<packed.length;i++){@\n";
            let slices =
              List.filter_map (fun (i, slice) -> if slice then Some i else None) arguments
            in
            let condition =
              match slices with
              | [] -> "false"
              | _ -> String.concat "||" (List.map (Printf.sprintf "i==%d") slices)
            in
            fprintf fmt
              "e->%s.items[i]=(%s)?lm_relocate_slice(f,old,packed.items[i]):lm_relocate_value(ctx,f,old,packed.items[i]);}}@\n"
              name condition)
          else if borrowed then fprintf fmt "e->%s=lm_relocate_slice(f,old,e->%s);@\n" name name
          else fprintf fmt "e->%s=lm_relocate_value(ctx,f,old,e->%s);@\n" name name)
        c.fn.parameters;
      fprintf fmt "}@\n")
    functions;
  List.iter
    (fun c ->
      let local n = List.exists (fun (_, name, _) -> name = n) c.fields in
      let rec rename = function
        | Id "dst" -> Id "f->dst"
        | Id n when local n -> Id ("e->" ^ n)
        | Call ("l_effect", [ handler; count; Id dispatcher ]) ->
            Call
              ("lm_effect", [ rename handler; rename count; Id dispatcher; Id (factory dispatcher) ])
        | Call ("l_closure", [ ctx; arena; code; arity; captures; Id dispatcher ]) ->
            let target =
              match code with
              | Int code ->
                  let name = "l_closure" ^ Z.to_string code in
                  if
                    List.exists
                      (fun c ->
                        c.fn.name = name
                        && List.exists
                             (function Eval (Call ("l_machine_argument", _)) -> true | _ -> false)
                             c.fn.body)
                      functions
                  then name
                  else dispatcher
              | _ -> dispatcher
            in
            Call
              ( "lm_closure",
                [
                  rename ctx;
                  rename arena;
                  rename code;
                  rename arity;
                  rename captures;
                  Id dispatcher;
                  Id (factory target);
                ] )
        | Call ("l_machine_continuation", _) ->
            Id "((LValue){.tag=L_RESUMPTION,.continuation=f->continuation})"
        | Call ("l_machine_store", _) -> Call ("lm_open_store", [ Id "f" ])
        | Call ("l_machine_close_store", [ x ]) -> Call ("lm_close_store", [ Id "f"; rename x ])
        | Call (n, args) -> Call (n, List.map rename args)
        | Field (x, n) -> Field (rename x, n)
        | Subscript (a, b) -> Subscript (rename a, rename b)
        | Address x -> Address (rename x)
        | Binary (op, a, b) -> Binary (op, rename a, rename b)
        | Not x -> Not (rename x)
        | Void x -> Void (rename x)
        | x -> x
      in
      let expr fmt x = expression fmt (rename x) in
      let rec local_statement = function
          | Declare(ty,n,value) -> Declare(ty,n,Option.map rename value)
          | If(c,a,b) -> If(rename c,List.map local_statement a,List.map local_statement b)
          | While(c,b) -> While(rename c,List.map local_statement b)
          | Scope b -> Scope(List.map local_statement b)
          | Break -> Break
          | For(n,limit,body) -> For(n,rename limit,List.map local_statement body)
          | Assign (a, b) -> Assign (rename a, rename b)
          | Eval x -> Eval (rename x)
          | _ -> assert false
      in
      let emit s = statement fmt (local_statement s) in
      let jump next = fprintf fmt "f->pc=%d;return f;@\n" next in
      let tail_result value next =
        let constants = Hashtbl.create 8 in
        let deferred = Hashtbl.create 8 in
        let deferred_used = Hashtbl.create 8 in
        let reusable = ref true in
        let rec substitute = function
          | Id name as x -> (
              match Hashtbl.find_opt constants name with
              | None -> x
              | Some value -> substitute value)
          | Call (name, args) -> Call (name, List.map substitute args)
          | Field (x, n) -> Field (substitute x, n)
          | Subscript (x, i) -> Subscript (substitute x, substitute i)
          | x -> x
        in
        let rec construction = function
          | Shaped (c, paths) -> Shaped (construction c, paths)
          | Concat (x, suffix) -> Concat (substitute x, suffix)
          | DeferredConcat (values, suffix) -> DeferredConcat (List.map substitute values, suffix)
          | Aggregate (tag, number, name, fields, rank, hole, values) ->
              Aggregate
                ( tag,
                  substitute number,
                  substitute name,
                  substitute fields,
                  substitute rank,
                  hole,
                  List.map substitute values )
        in
        let checks xs =
          List.map (fun (path, axis, value, nominal) -> (path, axis, substitute value, nominal)) xs
        in
        let concat value suffix =
          match substitute value with
          | Id name when Hashtbl.mem deferred name ->
              if Hashtbl.mem deferred_used name then reusable := false;
              Hashtbl.replace deferred_used name ();
              DeferredConcat (Hashtbl.find deferred name, suffix)
          | _ -> Concat (value, suffix)
        in
        let rec follow visited aliases constructor checks pc =
          if List.mem pc visited then None
          else
            let visited = pc :: visited in
            match List.assoc pc c.nodes with
            | Finish (Id n)
              when !reusable && List.mem n aliases
                   && Hashtbl.fold
                        (fun name _ ok -> ok && Hashtbl.mem deferred_used name)
                        deferred true ->
                Some (constructor, List.rev checks)
            | Branch (_, yes, no) when yes = no -> follow visited aliases constructor checks yes
            | Action (Eval (Call ("l_variant_tag", [ Id n; _ ])), next)
              when List.mem n aliases
                   &&
                   match constructor with
                   | (Aggregate ("L_SUM", _, _, _, _, _, _), _) :: _ -> true
                   | _ -> false ->
                follow visited aliases constructor checks next
            | Jump label -> follow visited aliases constructor checks (Hashtbl.find c.labels label)
            | Action (Assign (Id n, Id source), next) when List.mem source aliases ->
                follow visited (n :: aliases) constructor checks next
            | Action (Assign (Id n, (Call (("l_number" | "l_bool" | "l_unit"), _) as value)), next)
              ->
                Hashtbl.replace constants n value;
                follow visited aliases constructor checks next
            | Action (Assign (Id n, (Id _ as value)), next) ->
                if value <> Id n then Hashtbl.replace constants n value;
                follow visited aliases constructor checks next
            | Action (Assign (Id n, Call ("l_finish", [ _; Id "dst"; _; Id source ])), next)
            | Action (Assign (Id n, Call ("l_copy", [ _; Id "dst"; Id source ])), next)
              when List.mem source aliases ->
                follow visited (n :: aliases) constructor checks next
            | Action (Eval (Call ("l_check_rank", [ Id n; rank ])), next) when List.mem n aliases ->
                follow visited aliases constructor (("", -1, rank, Id "NULL") :: checks) next
            | Action (Eval (Call ("l_check_axis", [ Id n; Int axis; expected ])), next)
              when List.mem n aliases ->
                follow visited aliases constructor
                  (("", Z.to_int axis, expected, Id "NULL") :: checks)
                  next
            | Action
                ( Eval (Call ("l_check_path", [ _; Id n; Text path; Int axis; expected; nominal ])),
                  next )
              when List.mem n aliases ->
                follow visited aliases constructor
                  ((path, Z.to_int axis, expected, nominal) :: checks)
                  next
            | Action (Assign (Id n, Call ("l_concat", [ _; _; prefix; Id child ])), next)
              when List.mem child aliases ->
                follow visited [ n ] ((concat prefix false, List.rev checks) :: constructor) [] next
            | Action (Assign (Id n, Call ("l_concat", [ _; _; Id child; suffix ])), next)
              when List.mem child aliases ->
                follow visited [ n ] ((concat suffix true, List.rev checks) :: constructor) [] next
            | Action
                ( Assign (Id n, Call ("l_variant", [ _; _; name; label; tag; Id child; Int count ])),
                  next )
              when List.mem child aliases && Z.equal count Z.one ->
                follow visited [ n ]
                  (( Aggregate ("L_SUM", tag, name, label, Int Z.zero, 0, [ Call ("l_unit", []) ]),
                     List.rev checks )
                  :: constructor)
                  [] next
            | Action
                ( Assign
                    ( Id n,
                      Call ((("l_product" | "l_array" | "l_vector" | "l_record") as allocator), args)
                    ),
                  next ) -> (
                let descriptor =
                  match (allocator, args) with
                  | "l_product", [ _; _; Int count ] ->
                      Some ("L_PRODUCT", Id "NULL", Id "NULL", Z.to_int count)
                  | "l_vector", [ _; _; Int count; Id "true"; _ ]
                  | "l_array", [ _; _; Int count; Id "true" ] ->
                      Some ("L_VECTOR", Id "NULL", Id "NULL", Z.to_int count)
                  | "l_record", [ _; _; name; fields; Int count; Id opaque ] ->
                      Some
                        ( "L_RECORD",
                          name,
                          (if opaque = "true" then Id "NULL" else fields),
                          Z.to_int count )
                  | _ -> None
                in
                match descriptor with
                | None -> None
                | Some (tag, name, fields, count) ->
                    let rec slots pc index hole values =
                      if index = count then
                        match hole with
                        | None when tag = "L_VECTOR" ->
                            Hashtbl.replace deferred n (List.rev values);
                            follow visited aliases constructor checks pc
                        | None -> None
                        | Some hole ->
                            follow visited [ n ]
                              (( Aggregate
                                   (tag, Int Z.zero, name, fields, Int Z.zero, hole, List.rev values),
                                 List.rev checks )
                              :: constructor)
                              [] pc
                      else
                        match List.assoc pc c.nodes with
                        | Action (Eval (Call ("l_put", [ Id owner; Int offset; value ])), next)
                        | Action
                            (Assign (Subscript (Field (Id owner, "items"), Int offset), value), next)
                          when owner = n && Z.equal offset (Z.of_int index) -> (
                            match value with
                            | Id child when List.mem child aliases && hole = None ->
                                slots next (index + 1) (Some index) (Call ("l_unit", []) :: values)
                            | Id child when List.mem child aliases -> None
                            | _ -> slots next (index + 1) hole (value :: values))
                        | _ -> None
                    in
                    slots next 0 None [])
            | Action (Assign (Field (Id n, "rank"), rank), next) when List.mem n aliases -> (
                match constructor with
                | (Aggregate ("L_RECORD", number, name, fields, _, hole, values), guards) :: rest ->
                    follow visited aliases
                      ((Aggregate ("L_RECORD", number, name, fields, rank, hole, values), guards)
                      :: rest)
                      checks next
                | _ -> None)
            | Action
                ( Assign
                    ( Field (Id n, "shape"),
                      Field (Call ("l_array", [ _; _; _; Id "false" ]), "items") ),
                  next )
              when List.mem n aliases ->
                follow visited aliases constructor checks next
            | Action
                ( Assign
                    ( Subscript (Field (Id n, "shape"), Int index),
                      Call ("l_number", [ Id "L_NAT"; Call ("l_axis", [ witness; Int axis ]) ]) ),
                  next )
              when List.mem n aliases -> (
                let rec path = function
                  | Id root when List.mem root aliases -> Some ""
                  | Call ("l_project", [ x; Int i ]) ->
                      Option.map (fun path -> path ^ "p" ^ Z.to_string i ^ ".") (path x)
                  | _ -> None
                in
                match (constructor, path witness) with
                | (Shaped (c, paths), guards) :: rest, Some path ->
                    follow visited aliases
                      ((Shaped (c, (Z.to_int index, path, Z.to_int axis) :: paths), guards) :: rest)
                      checks next
                | (c, guards) :: rest, Some path ->
                    follow visited aliases
                      ((Shaped (c, [ (Z.to_int index, path, Z.to_int axis) ]), guards) :: rest)
                      checks next
                | _ -> None)
            | Action
                ( Eval (Call (("l_arena_clear" | "l_leave" | "l_tick_at" | "l_storage_restore"), _)),
                  next ) ->
                follow visited aliases constructor checks next
            | _ -> None
        in
        let result = match value with Id name -> follow [] [ name ] [] [] next | _ -> None in
        Option.map
          (fun (built, guards) ->
            ( List.map (fun (built, guards) -> (construction built, checks guards)) built,
              checks guards ))
          result
      in
      let rec prepare_construction = function
        | Shaped (c, paths) ->
            prepare_construction c;
            List.iter
              (fun (index, path, axis) ->
                fprintf fmt "lm_prepare_shape(ctx,build,%d,%a,%d);@\n" index expression (Text path)
                  axis)
              paths
        | DeferredConcat (values, suffix) ->
            fprintf fmt "LMBuild *build=lm_prepare_deferred_concat(ctx,f,%d,%s);@\n"
              (List.length values)
              (if suffix then "true" else "false");
            List.iteri
              (fun i value ->
                fprintf fmt "build->prefix.items[%d]=l_copy(ctx,&build->arena,%a);@\n" i expr value)
              values
        | Concat (prefix, suffix) ->
            fprintf fmt "lm_prepare_concat(ctx,f,%a,%s);@\n" expr prefix
              (if suffix then "true" else "false")
        | Aggregate (tag, number, name, fields, rank, hole, values) ->
            fprintf fmt "LMBuild *build=lm_prepare_aggregate(ctx,f,%d,%d);@\n" (List.length values)
              hole;
            fprintf fmt
              "build->prefix.tag=%s;build->prefix.number=%a;build->prefix.record_name=%a;build->prefix.field_names=%a;build->prefix.rank=%a;@\n"
              tag expr number expr name expr fields expr rank;
            List.iteri
              (fun i value ->
                if i <> hole then
                  fprintf fmt "build->prefix.items[%d]=l_copy(ctx,&build->arena,%a);@\n" i expr
                    value)
              values
      in
      let call ?(tail = None) target args slot next =
        fprintf fmt "f->pc=%d;@\n" next;
        let guards checks =
          List.iter
            (fun (path, axis, expected, nominal) ->
              fprintf fmt "lm_tail_guard(f,%a,%d,%a,%a);@\n" expression (Text path) axis expr
                expected expr nominal)
            checks
        in
        let prepare () =
          Option.iter
            (fun (constructions, checks) ->
              guards checks;
              List.iter
                (fun (construction, checks) ->
                  fprintf fmt "{@\n";
                  prepare_construction construction;
                  guards checks;
                  fprintf fmt "}@\n")
                constructions)
            tail
        in
        match (target, args) with
        | "l_dispatch", [ _; arena; target; arg ] -> (
            fprintf fmt "LValue target=%a,argument=%a;@\n" expr target expr arg;
            fprintf fmt
              "if(target.tag==L_EFFECT)return lm_request(ctx,f,%a,%a,target,argument,false);@\n"
              expr arena expression slot;
            fprintf fmt
              "if(target.tag==L_RESUMPTION)return lm_apply_once(ctx,f,%a,%a,target,argument);@\n"
              expr arena expression slot;
            fprintf fmt "l_check_call(target,argument);LValue args[]={target,argument};";
            if Option.is_some tail then
              fprintf fmt "if(!lm_can_tail(f))return target.machine(ctx,%a,f,%a,args,2);@\n" expr
                arena expression slot;
            prepare ();
            match tail with
            | Some _ ->
                fprintf fmt "return lm_tailcall(target.machine,ctx,f,%a,%a,args,2);@\n" expr arena
                  expression slot
            | None ->
                fprintf fmt "return target.machine(ctx,%a,f,%a,args,2);@\n" expr arena expression
                  slot)
        | ("l_machine_resume" | "l_machine_tail_resume"), [ _; _; token; value ] ->
            fprintf fmt "return lm_resume(ctx,f,%a,%a,%a,%s);@\n" expression slot expr token expr
              value
              (if target = "l_machine_tail_resume" then "true" else "false")
        | _, _ :: dst :: args -> (
            fprintf fmt "LValue args[%d]={%a};"
              (max 1 (List.length args))
              (pp_print_list ~pp_sep:(fun f () -> fprintf f ",") expr)
              args;
            if Option.is_some tail then
              fprintf fmt "if(!lm_can_tail(f))return %s(ctx,%a,f,%a,args,%d);@\n" (factory target)
                expr dst expression slot (List.length args);
            prepare ();
            match tail with
            | Some _ ->
                fprintf fmt "return lm_tailcall(%s,ctx,f,%a,%a,args,%d);@\n" (factory target) expr
                  dst expression slot (List.length args)
            | None ->
                fprintf fmt "return %s(ctx,%a,f,%a,args,%d);@\n" (factory target) expr dst
                  expression slot (List.length args))
        | _ -> invalid_arg "machine call arity"
      in
      let emit_node (pc, ins) =
        fprintf fmt "case %d: {@\n" pc;
        (match ins with
        | Branch (test, yes, no) -> fprintf fmt "f->pc=(%a)?%d:%d;return f;@\n" expr test yes no
        | Jump name -> jump (Hashtbl.find c.labels name)
        | Finish value -> fprintf fmt "return lm_return(ctx,f,%a);@\n" expr value
        | Action (Assign (lhs, Call (target, args)), next)
          when generated target || target = "l_dispatch" || target = "l_machine_resume"
               || target = "l_machine_tail_resume" ->
            call ~tail:(tail_result lhs next) target args (Address (rename lhs)) next
        | Action (Eval (Call (("l_machine_reference" | "l_machine_cell_argument"), _)), next) ->
            fprintf fmt "f->references=true;@\n";
            jump next
        | Action
            ( Eval
                (Call ("l_machine_handle", [ _; delimiter; operations; count; result; Text label ])),
              next ) ->
            fprintf fmt "lm_handle(f,%a,%a,%a,%a,%d);@\n" expr delimiter expr operations expr count
              expr result (Hashtbl.find c.labels label);
            jump next
        | Action (Eval (Call ("l_machine_result", [ _; delimiter; value ])), _) ->
            fprintf fmt "LMDelimiter *d=%a;return lm_deliver(ctx,d,%a,d->boundary);@\n" expr
              delimiter expr value
        | Action (Eval (Call ("l_effect_fail", [ _; evidence; value ])), next) ->
            fprintf fmt "f->pc=%d;return lm_request(ctx,f,f->dst,NULL,%a,%a,true);@\n" next expr
              evidence expr value
        | Action
            ( Eval
                (Call
                  ( ( "l_enter" | "l_leave" | "l_machine_mode" | "l_machine_borrowed"
                    | "l_machine_argument" ),
                    _ )),
              next ) ->
            jump next
        | Action ((Eval (Call ("l_arena_open", [ arena ])) as s), next) ->
            emit s;
            fprintf fmt "lm_track_arena(f,%a);@\n" expr arena;
            jump next
        | Action ((Eval (Call ("l_arena_clear", [ arena ])) as s), next) ->
            fprintf fmt "lm_untrack(f,%a,l_unit());@\n" expr arena;
            emit s;
            jump next
        | Action ((Assign (_, Call ("l_storage_borrow", buffer :: _)) as s), next) ->
            emit s;
            fprintf fmt "lm_track_buffer(f,%a);@\n" expr buffer;
            jump next
        | Action ((Eval (Call ("l_storage_restore", [ buffer ])) as s), next) ->
            fprintf fmt "lm_untrack(f,NULL,%a);@\n" expr buffer;
            emit s;
            jump next
        | Action (s, next) ->
            emit s;
            jump next);
        fprintf fmt "}@\n"
      in
      let close_switch () =
        fprintf fmt "default:l_fail(\"invalid machine pc\");return NULL;}}@\n"
      in
      let emit_step name nodes =
        fprintf fmt
          "static __attribute__((noinline)) LMFrame *%s(LContext *ctx,LMFrame *f) {@\n\
           LMFrame%d *e=(LMFrame%d*)f; (void)e;@\n\
           switch(f->pc) {@\n"
          name c.code c.code;
        List.iter emit_node nodes;
        close_switch ()
      in
      let name = "lm_step" ^ string_of_int c.code in
      (* Bound the number of cases that share C temporaries under sanitizers. *)
      let group_size = 16 in
      if List.length c.nodes <= group_size then emit_step name c.nodes
      else
        let groups =
          List.fold_right
            (fun ((pc, _) as node) groups ->
              let group = pc / group_size in
              match groups with
              | (last, nodes) :: rest when last = group -> (last, node :: nodes) :: rest
              | _ -> (group, [ node ]) :: groups)
            c.nodes []
        in
        let group_name group = name ^ "_" ^ string_of_int group in
        List.iter (fun (group, nodes) -> emit_step (group_name group) nodes) groups;
        fprintf fmt "static LMFrame *%s(LContext *ctx,LMFrame *f) {@\n switch(f->pc/%d) {@\n" name
          group_size;
        List.iter
          (fun (group, _) -> fprintf fmt "case %d:return %s(ctx,f);@\n" group (group_name group))
          groups;
        close_switch ())
    functions;
  fprintf fmt
    "static LValue lm_run(LMFactory factory,LContext *ctx,LArena *dst,LValue *args,size_t argc) {@\n\
     LValue result=l_unit();LMFrame *f=factory(ctx,dst,NULL,&result,args,argc);@\n\
     while(f){f=f->step(ctx,f);}@\n\
     return result;}@\n";
  List.iter
    (fun c ->
      fprintf fmt "%s__attribute__((noinline)) LValue %s(LContext *ctx,LArena *dst"
        (linkage c.fn.name) c.fn.name;
      List.iter (fun name -> fprintf fmt ",LValue %s" name) c.fn.parameters;
      fprintf fmt ") {LValue args[%d]={%s};return lm_run(%s,ctx,dst,args,%d);}@\n"
        (max 1 (List.length c.fn.parameters))
        (String.concat "," c.fn.parameters)
        (factory c.fn.name) (List.length c.fn.parameters))
    functions
