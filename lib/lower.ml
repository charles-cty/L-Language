open Core

type expression =
  | Id of string
  | Int of Z.t
  | Text of string
  | Call of string * expression list
  | Field of expression * string
  | Subscript of expression * expression
  | Address of expression
  | Binary of [ `Minus | `Plus | `Equal | `Lt | `Gt ] * expression * expression
  | Not of expression
  | Void of expression

type statement =
  | Declare of string * string * expression option
  | DeclareArray of string * string * int
  | Assign of expression * expression
  | Eval of expression
  | If of expression * statement list * statement list
  | While of expression * statement list
  | For of string * expression * statement list
  | Return of expression
  | Break
  | Label of string
  | Goto of string
  | Scope of statement list

type fn = { name : string; parameters : string list; body : statement list }
type program = { functions : fn list; entry : string; stack_required : int }
type handler = { instance : int; ordinal : int; label : string; cleanups : statement list }

let id s = Id s
let call name args = Call (name, args)
let ctx = id "ctx"
let function_arena = Address (id "scratch")
let number tag n = call "l_number" [ id tag; Int n ]
let int n = Int (Z.of_int n)

let scalar_tag = function
  | Syntax.Bool -> "L_BOOL"
  | I64 -> "L_I64"
  | Nat -> "L_NAT"
  | Integer -> invalid_arg "native Integer is unsupported"
  | Unit -> "L_UNIT"
  | String -> "L_STRING"

let binding_name (b : binding) = "v" ^ string_of_int b.uid

let op : Operator.lifted -> string = function
  | `Plus -> "OP_ADD"
  | `Minus -> "OP_SUB"
  | `Times -> "OP_MUL"
  | `Divide -> "OP_DIV"
  | `Lt -> "OP_LT"
  | `Le -> "OP_LE"
  | `Gt -> "OP_GT"
  | `Ge -> "OP_GE"

let length x = Field (x, "length")
let item x i = Subscript (Field (x, "items"), i)
let get x i = call "l_get" [ x; i ]
let put x i v = Eval (call "l_put" [ x; i; v ])
let lane = function Scalar ((Nat | Bool | I64) as s) -> id (scalar_tag s) | _ -> id "L_UNIT"

let packed typ =
  match typ with Array (element, _) | Storage (element, _) -> lane element | _ -> id "L_UNIT"

let truth x = call "l_truth" [ x ]
let unit = call "l_unit" []
let fail message = Eval (call "l_fail" [ Text message ])

let capture_references captures body =
  let rec expression = function
    | Id n as value -> (
        match List.assoc_opt n captures with
        | None -> value
        | Some reference -> Subscript (Id reference, Int Z.zero))
    | Call (n, args) -> Call (n, List.map expression args)
    | Field (v, n) -> Field (expression v, n)
    | Subscript (v, i) -> Subscript (expression v, expression i)
    | Address v -> Address (expression v)
    | Binary (op, a, b) -> Binary (op, expression a, expression b)
    | Not v -> Not (expression v)
    | Void v -> Void (expression v)
    | v -> v
  in
  let rec statement = function
    | Declare (t, n, v) -> Declare (t, n, Option.map expression v)
    | Assign (a, b) -> Assign (expression a, expression b)
    | Eval v -> Eval (expression v)
    | Return v -> Return (expression v)
    | If (c, a, b) -> If (expression c, List.map statement a, List.map statement b)
    | While (c, b) -> While (expression c, List.map statement b)
    | For (n, c, b) -> For (n, expression c, List.map statement b)
    | Scope b -> Scope (List.map statement b)
    | s -> s
  in
  List.map statement body

let lower ?(reachable_only = false) ?owner admitted ~entry =
  let p =
    match owner with
    | None -> Prove.Admission.executable admitted
    | Some _ -> Prove.Admission.normalized admitted
  in
  let syntax = Cbpv.syntax p in
  let qualified name =
    match owner with
    | Some root when not (String.contains name ':') -> root ^ "::" ^ name
    | _ -> name
  in
  let rec general_continuation (c : Cbpv.computation) =
    (match c.operation with
    | ResumeScope _ -> Option.is_none (Cbpv.tail_response c)
    | Return { typ = Capability (Store _); _ } -> true
    | Execute (Primitive ((`StorePush | `StoreTake | `StoreSize | `DropOwned), _)) -> true
    | Return { form = Thunk (_, body); _ } -> general_continuation body
    | Execute ins ->
        List.exists
          (fun (v : Cbpv.value) ->
            match v.form with Thunk (_, body) -> general_continuation body | _ -> false)
          (Cbpv.operands ins)
    | _ -> false)
    || List.exists general_continuation (Cbpv.children c)
  in
  let rec has_call (c : Cbpv.computation) =
    (match c.operation with
    | Execute (Call _ | Force _) -> true
    | Execute ins ->
        List.exists
          (fun (v : Cbpv.value) ->
            match v.form with Thunk (_, body) -> has_call body | _ -> false)
          (Cbpv.operands ins)
    | Return { form = Thunk (_, body); _ } -> has_call body
    | _ -> false)
    || List.exists has_call (Cbpv.children c)
  in
  let is_model (fn : Cbpv.function_decl) = List.mem fn.source.name syntax.models in
  let functions =
    if reachable_only then Cbpv.reachable p ~entry
    else
      List.filter_map
        (fun (fn : Cbpv.function_decl) ->
          if Syntax.is_prelude_name fn.source.name || is_model fn then None else Some fn.symbol)
        (Cbpv.functions p)
      |> Cbpv.reachable_from p
  in
  let functions = List.filter (fun fn -> not (is_model fn)) functions in
  let machine =
    Option.is_some owner
    || List.exists
         (fun (fn : Cbpv.function_decl) ->
           List.exists (fun c -> general_continuation c || has_call c) (Cbpv.block_roots fn.body))
         functions
  in
  let tail_resumes =
    Cbpv.tail_resumptions
      (List.concat_map (fun (fn : Cbpv.function_decl) -> Cbpv.block_roots fn.body) functions)
  in
  let arena = ref function_arena in
  let function_cleanup = Eval (call "l_arena_clear" [ function_arena ]) in
  let scope_cleanups = ref [ function_cleanup ] in
  let binding_arenas = Hashtbl.create 32 in
  let home (b : binding) = Hashtbl.find binding_arenas b.uid in
  let native_name symbol =
    if Option.is_some owner && List.mem symbol.spelling syntax.module_exports then
      "l_public_" ^ Modules.digest (qualified symbol.spelling)
    else Printf.sprintf "l_fn%d" symbol.slot
  in
  let entry_function =
    if entry = "" && Option.is_some owner then None
    else
      match List.find_opt (fun (f : Cbpv.function_decl) -> f.source.name = entry) functions with
      | Some f when f.parameters = [] && f.source.instances = [] -> Some f
      | _ ->
          Diagnostic.error Diagnostic.nowhere "native entry must name a function with no parameters"
  in
  let ensure_type at ty =
    let rec check depth ty =
      if depth > 32 then Diagnostic.error at "native aggregate nesting exceeds 32 levels";
      match ty with
      | Product ts -> List.iter (check (depth + 1)) ts
      | Record (_, args, ds, fields) ->
          List.iter (check (depth + 1)) args;
          check depth (Array (Core.unit, ds));
          List.iter (fun (_, t) -> check (depth + 1) t) fields
      | Sum (_, args, variants) ->
          List.iter (check (depth + 1)) (args @ List.filter_map snd variants)
      | AffineFunction (ps, result, _) | Function (ps, result, _) ->
          List.iter (check (depth + 1)) ps;
          check (depth + 1) result
      | Ranked (_, callback) -> check (depth + 1) callback
      | Capability (Store _ as c) -> List.iter (check (depth + 1)) (Core.capability_types c)
      | Capability c when Core.effect_operations ty <> [] ->
          List.iter (check (depth + 1)) (Core.capability_types c)
      | Bottom | TypeParameter _ -> ()
      | Scalar Syntax.Integer | Array (Scalar Syntax.Integer, _) ->
          Diagnostic.error at "native Integer execution is unsupported; use I64 or the interpreter"
      | Array (element, dimensions) ->
          check (depth + 1) element;
          List.iter
            (function
              | Known n when not (Z.fits_int64 n) ->
                  Diagnostic.error at "native array dimension exceeds its size representation"
              | _ -> ())
            dimensions
      | Scalar _ -> ()
      | Storage (s, Interval _) -> check (depth + 1) s
      | Storage (s, Owner) -> check (depth + 1) s
      | _ -> Diagnostic.error at "unsupported native type %s" (Core.type_name ty)
    in
    check 0 ty
  in
  let fresh = ref 0 in
  let temporary prefix =
    let n = !fresh in
    incr fresh;
    prefix ^ string_of_int n
  in
  let value expr =
    let name = temporary "t" in
    ([ Declare ("LValue", name, Some expr) ], id name)
  in
  let handlers = ref [] in
  let result_type = ref Core.unit in
  let machine_shape_checks typ value =
    let rec checks path typ =
      let guard axis expected nominal =
        Eval (call "l_check_path" [ ctx; value; Text path; int axis; expected; nominal ])
      in
      let dimension axis = function
        | Known n -> [ guard axis (Int n) (Id "NULL") ]
        | Symbol (uid, _) ->
            [ guard axis (Field (Id ("v" ^ string_of_int uid), "number")) (Id "NULL") ]
        | Dynamic _ -> []
      in
      let project i = path ^ "p" ^ string_of_int i ^ "." in
      match typ with
      | Array (element, dimensions) ->
          guard (-1) (int (List.length dimensions)) (Id "NULL")
          :: (List.concat (List.mapi dimension dimensions) @ checks (path ^ "a") element)
      | Product types -> List.concat (List.mapi (fun i typ -> checks (project i) typ) types)
      | Record (name, _, dimensions, []) when List.mem name syntax.abstract_types ->
          List.concat (List.mapi dimension dimensions)
      | Record (_, _, _, fields) ->
          List.concat (List.mapi (fun i (_, typ) -> checks (project i) typ) fields)
      | Sum (name, _, variants) ->
          guard (-2) (int 0) (Text (qualified name))
          :: List.concat
               (List.mapi
                  (fun i (_, typ) ->
                    match typ with
                    | None -> []
                    | Some typ -> checks (path ^ "s" ^ string_of_int i ^ ".p0.") typ)
                  variants)
      | Bottom -> [ guard (-3) (int 0) (Id "NULL") ]
      | _ -> []
    in
    checks "" typ
  in
  let rec shape_check typ value =
    if machine then machine_shape_checks typ value
    else
      match typ with
      | Array (element, dimensions) ->
          let index = temporary "shapeIndex" in
          let inner = shape_check element (get value (id index)) in
          Eval (call "l_check_rank" [ value; int (List.length dimensions) ])
          :: (List.concat
                (List.mapi
                   (fun axis dimension ->
                     let expected =
                       match dimension with
                       | Known n -> Some (Int n)
                       | Symbol (uid, _) -> Some (Field (Id ("v" ^ string_of_int uid), "number"))
                       | Dynamic _ -> None
                     in
                     match expected with
                     | Some expected -> [ Eval (call "l_check_axis" [ value; int axis; expected ]) ]
                     | None -> [])
                   dimensions)
             @ if inner = [] then [] else [ For (index, length value, inner) ])
      | Product ts ->
          List.concat
            (List.mapi
               (fun index typ -> shape_check typ (call "l_project" [ value; int index ]))
               ts)
      | Record (name, _, dimensions, []) when List.mem name syntax.abstract_types ->
          List.concat
            (List.mapi
               (fun axis dimension ->
                 match dimension with
                 | Dynamic _ -> []
                 | Known size -> [ Eval (call "l_check_axis" [ value; int axis; Int size ]) ]
                 | Symbol (uid, _) ->
                     [
                       Eval
                         (call "l_check_axis"
                            [ value; int axis; Field (Id ("v" ^ string_of_int uid), "number") ]);
                     ])
               dimensions)
      | Record (_, _, _, fields) ->
          List.concat
            (List.mapi (fun i (_, t) -> shape_check t (call "l_project" [ value; int i ])) fields)
      | Sum (name, _, variants) ->
          let tag = call "l_variant_tag" [ value; Text (qualified name) ] in
          Eval tag
          :: List.concat
               (List.mapi
                  (fun index (_, payload) ->
                    match payload with
                    | None -> []
                    | Some typ ->
                        [
                          If
                            ( Binary (`Equal, tag, int index),
                              shape_check typ (call "l_project" [ value; int 0 ]),
                              [] );
                        ])
                  variants)
      | Bottom -> [ fail "value does not inhabit !" ]
      | _ -> []
  in
  let temporaries = ref [] in
  let lifted = ref [] and closures = Hashtbl.create 16 in
  let closure_count = ref 0 in
  let effect_count = ref 0 in
  let isolated = Hashtbl.create 8 in
  let lexical_region generate =
    let name = temporary "local" in
    let local = Address (id name) in
    let outer = !arena and stack = !scope_cleanups in
    let cleanup = Eval (call "l_arena_clear" [ local ]) in
    arena := local;
    scope_cleanups := cleanup :: stack;
    let body = generate () in
    arena := outer;
    scope_cleanups := stack;
    [
      Scope
        ([ Declare ("LArena", name, None); Eval (call "l_arena_open" [ local ]) ]
        @ body @ [ cleanup ]);
    ]
  in
  let rec operand (v : Cbpv.value) =
    match v.form with
    | Number n ->
        if not (Z.fits_int64 n) then
          Diagnostic.error Diagnostic.nowhere
            "native literal exceeds the supported size representation";
        value (number (scalar_tag (Option.get (element v.typ))) n)
    | Boolean b -> value (call "l_bool" [ int (if b then 1 else 0) ])
    | Unit -> value unit
    | Variable b -> ([], id (binding_name b))
    | Temporary uid -> ([], List.assoc uid !temporaries)
    | Thunk (parameters, body) -> make_closure parameters body
  and make_closure parameters (body : Cbpv.computation) =
    let code, captures =
      match Hashtbl.find_opt closures body.source with
      | Some descriptor -> descriptor
      | None ->
          let code = !closure_count in
          incr closure_count;
          let captures = Cbpv.captures parameters body in
          List.iter (fun (_, typ) -> ensure_type body.span typ) captures;
          Hashtbl.add closures body.source (code, captures);
          let outer_arena = !arena and outer_cleanups = !scope_cleanups in
          let outer_temporaries = !temporaries and outer_handlers = !handlers in
          arena := function_arena;
          scope_cleanups := [ function_cleanup ];
          temporaries := [];
          handlers := [];
          let declarations =
            List.mapi
              (fun ordinal (uid, _) ->
                Declare
                  ( "LValue",
                    "v" ^ string_of_int uid,
                    Some (call "l_capture" [ id "closure"; int ordinal ]) ))
              captures
            @ List.mapi
                (fun ordinal (b : binding) ->
                  Declare ("LValue", binding_name b, Some (item (id "arguments") (int ordinal))))
                parameters
          in
          List.iter
            (fun (b : binding) ->
              ensure_type body.span b.typ;
              match b.typ with
              | Storage (_, Owner) ->
                  Hashtbl.replace binding_arenas b.uid
                    (call "l_storage_owner" [ id (binding_name b) ])
              | _ -> ())
            parameters;
          let checks =
            (if machine then
               List.filter_map
                 (fun (ordinal, (b : binding)) ->
                   match b.typ with
                   | Storage _ | Capability (Declared _) ->
                       Some
                         (Eval
                            (call "l_machine_argument"
                               [
                                 id "arguments";
                                 int ordinal;
                                 int (match b.typ with Storage (_, Interval _) -> 1 | _ -> 0);
                               ]))
                   | _ -> None)
                 (List.mapi (fun ordinal b -> (ordinal, b)) parameters)
             else [])
            @ List.concat_map
                (fun (b : binding) -> shape_check b.typ (id (binding_name b)))
                parameters
          in
          let code_body, result = compute body in
          let copy, returned = value (call "l_copy" [ ctx; id "dst"; result ]) in
          let fn =
            {
              name = "l_closure" ^ string_of_int code;
              parameters = [ "closure"; "arguments" ];
              body =
                Eval (call "l_enter" [ ctx ])
                :: Declare ("LArena", "scratch", None)
                :: Eval (call "l_arena_open" [ function_arena ])
                :: declarations
                @ checks @ code_body
                @ shape_check (Cbpv.result_type body) result
                @ copy
                @ [
                    Eval (call "l_arena_clear" [ function_arena ]);
                    Eval (call "l_leave" [ ctx ]);
                    Return returned;
                  ];
            }
          in
          lifted := fn :: !lifted;
          arena := outer_arena;
          scope_cleanups := outer_cleanups;
          temporaries := outer_temporaries;
          handlers := outer_handlers;
          (code, captures)
    in
    let before, environment =
      value (call "l_array" [ ctx; !arena; int (List.length captures); id "false" ])
    in
    let assignments =
      List.mapi
        (fun ordinal (uid, _) ->
          Assign (item environment (int ordinal), id ("v" ^ string_of_int uid)))
        captures
    in
    let after, result =
      value
        (call "l_closure"
           [ ctx; !arena; int code; int (List.length parameters); environment; id "l_apply" ])
    in
    (before @ assignments @ after, result)
  and apply_values callback arguments =
    let allocation, packed =
      value (call "l_array" [ ctx; !arena; int (List.length arguments); id "false" ])
    in
    let assignments =
      List.mapi (fun ordinal argument -> Assign (item packed (int ordinal), argument)) arguments
    in
    let after, result = value (call "l_dispatch" [ ctx; !arena; callback; packed ]) in
    (allocation @ assignments @ after @ propagate (), result)
  and propagate () =
    if machine then []
    else
      let branches =
        List.map
          (fun handler ->
            let rec abandoned = function
              | cleanups when cleanups == handler.cleanups -> []
              | cleanup :: rest -> cleanup :: abandoned rest
              | [] -> invalid_arg "handler arena is outside its native function"
            in
            If
              ( call "l_effect_matches"
                  [
                    ctx;
                    call "l_effect_operation"
                      [ id ("v" ^ string_of_int handler.instance); int handler.ordinal ];
                  ],
                abandoned !scope_cleanups @ [ Goto handler.label ],
                [] ))
          !handlers
      in
      [
        If
          ( call "l_effect_pending" [ ctx ],
            branches @ !scope_cleanups @ [ Eval (call "l_leave" [ ctx ]); Return unit ],
            [] );
      ]
  and effect_evidence (instance : binding) operation descriptor argument (clause : Cbpv.computation)
      =
    let request, response = Option.get (Core.effect_signature instance.typ operation) in
    let abortive = response = Abort && not machine in
    let payload =
      if machine then Cbpv.result_type clause
      else match response with Abort -> request | Once t -> t
    in
    let clause =
      if abortive || machine then clause
      else
        match Cbpv.tail_response clause with
        | Some response -> response
        | None ->
            Diagnostic.error clause.span "native affine continuation lowering is not yet available"
    in
    let captures =
      if abortive then []
      else Cbpv.captures ~types:[ payload; request ] (Option.to_list argument) clause
    in
    let code = if abortive then -1 else !effect_count in
    if not abortive then (
      incr effect_count;
      let outer_arena = !arena and outer_cleanups = !scope_cleanups in
      let outer_temporaries = !temporaries and outer_handlers = !handlers in
      let saved_owners = Hashtbl.copy binding_arenas in
      arena := function_arena;
      scope_cleanups := [ function_cleanup ];
      temporaries := [];
      handlers := [];
      let declarations =
        List.mapi
          (fun ordinal (uid, typ) ->
            ensure_type clause.span typ;
            if Hashtbl.mem binding_arenas uid then
              Hashtbl.replace binding_arenas uid
                (call "l_effect_owner" [ id "evidence"; int ordinal ]);
            Declare
              ( "LValue *",
                "capture" ^ string_of_int uid,
                Some (call "l_effect_reference" [ id "evidence"; int ordinal ]) ))
          captures
      in
      let body, result = compute clause in
      let argument_code =
        match argument with
        | None -> []
        | Some b ->
            [ Declare ("LValue", binding_name b, Some (id "request")) ]
            @ shape_check b.typ (id (binding_name b))
      in
      let copy, returned = value (call "l_copy" [ ctx; id "dst"; result ]) in
      lifted :=
        {
          name = "l_effect" ^ string_of_int code;
          parameters = [ "evidence"; "request" ];
          body =
            [
              Eval (call "l_enter" [ ctx ]);
              Declare ("LArena", "scratch", None);
              Eval (call "l_arena_open" [ function_arena ]);
            ]
            @ declarations
            @ capture_references
                (List.map
                   (fun (uid, _) -> ("v" ^ string_of_int uid, "capture" ^ string_of_int uid))
                   captures)
                (argument_code @ body @ shape_check payload result @ copy)
            @ [
                Eval (call "l_arena_clear" [ function_arena ]);
                Eval (call "l_leave" [ ctx ]);
                Return returned;
              ];
        }
        :: !lifted;
      Hashtbl.clear binding_arenas;
      Hashtbl.iter (Hashtbl.add binding_arenas) saved_owners;
      arena := outer_arena;
      scope_cleanups := outer_cleanups;
      temporaries := outer_temporaries;
      handlers := outer_handlers);
    let references = temporary "effectRefs" and owners = temporary "effectOwners" in
    let declarations =
      if captures = [] then []
      else
        [
          DeclareArray ("LValue *", references, List.length captures);
          DeclareArray ("LArena *", owners, List.length captures);
        ]
        @ List.concat
            (List.mapi
               (fun ordinal (uid, _typ) ->
                 [
                   Assign
                     (Subscript (id references, int ordinal), Address (id ("v" ^ string_of_int uid)));
                   Assign
                     ( Subscript (id owners, int ordinal),
                       Option.value (Hashtbl.find_opt binding_arenas uid) ~default:(id "NULL") );
                 ])
               captures)
    in
    declarations
    @ [
        Assign (Field (descriptor, "code"), int code);
        Assign
          ( Field (descriptor, "borrowed"),
            id (match request with Storage _ -> "true" | _ -> "false") );
        Assign (Field (descriptor, "abortive"), id (if abortive then "true" else "false"));
        Assign (Field (descriptor, "references"), id (if captures = [] then "NULL" else references));
        Assign (Field (descriptor, "owners"), id (if captures = [] then "NULL" else owners));
        Assign (Field (descriptor, "count"), int (List.length captures));
        Assign (Field (descriptor, "destination"), !arena);
        Assign (Field (descriptor, "machine_delimiter"), id "NULL");
      ]
  and operands xs =
    List.fold_left
      (fun (before, values) x ->
        let code, result = operand x in
        (before @ code, values @ [ result ]))
      ([], []) xs
  and compute ?destination ?(plan = Native_access.Copy) ?(observe = false) (t : Cbpv.computation) =
    ensure_type t.span (Cbpv.result_type t);
    let site = Diagnostic.location t.span ^ Cbpv.function_at p t.span in
    let tick = Eval (call "l_tick_at" [ ctx; Text site ]) in
    let stmts, result =
      match t.operation with
      | Return v -> operand v
      | Bind (uid, producer, body) ->
          let observe = Native_access.observes uid body in
          let before, produced =
            match plan with
            | Consume _ -> compute ?destination ~plan ~observe producer
            | _ -> compute ~observe producer
          in
          let declaration, captured = value produced in
          let outer = !temporaries in
          temporaries := (uid, captured) :: outer;
          let code, result = compute ?destination ~plan body in
          temporaries := outer;
          (before @ declaration @ code, result)
      | Block body ->
          let declaration, out = value unit in
          let finished = temporary "blockDone" in
          let destination = !arena and stack = !scope_cleanups in
          let rec cleanups = function
            | current when current == stack -> []
            | cleanup :: rest -> cleanup :: cleanups rest
            | [] -> assert false
          in
          let return x =
            let code, result = compute x in
            let checks = shape_check (Cbpv.result_type t) result in
            let promote, result =
              if !arena = destination then ([], result)
              else value (call "l_copy" [ ctx; destination; result ])
            in
            code @ checks @ promote
            @ [ Assign (out, result) ]
            @ cleanups !scope_cleanups @ [ Goto finished ]
          in
          let body = lexical_region (fun () -> statements ~return body) in
          (declaration @ body @ [ Goto finished; Label finished ], out)
      | ResumeScope (binder, _, body) ->
          let code, result = compute body in
          ( Declare ("LValue", binding_name binder, Some (call "l_machine_continuation" [ ctx ]))
            :: code,
            result )
      | Snapshot _ -> Diagnostic.error t.span "old is restricted to specifications in native code"
      | Handle (_, _, _, _, clauses)
        when (not (Hashtbl.mem isolated t.source))
             && List.exists (fun (_, _, c) -> Cbpv.transfers c) clauses ->
          (* A movable delimiter owns a separate activation. Nothing outside
             this activation is needed to resume its program counter. *)
          Hashtbl.add isolated t.source ();
          let name = temporary "l_region" in
          let captures = Cbpv.captures [] t in
          let parameters = List.map (fun (uid, _) -> "v" ^ string_of_int uid) captures in
          let saved_arena = !arena and saved_stack = !scope_cleanups in
          let saved_handlers = !handlers and saved_temps = !temporaries in
          arena := function_arena;
          scope_cleanups := [ function_cleanup ];
          handlers := [];
          temporaries := [];
          let body, result = compute t in
          let copy, out = value (call "l_copy" [ ctx; id "dst"; result ]) in
          let inputs =
            List.map2
              (fun n (_, ty) ->
                let x = id n in
                match ty with
                | Capability _ -> Eval (Void x)
                | _ -> Assign (x, call "l_copy" [ ctx; function_arena; x ]))
              parameters captures
          in
          lifted :=
            {
              name;
              parameters;
              body =
                [
                  Declare ("LArena", "scratch", None); Eval (call "l_arena_open" [ function_arena ]);
                ]
                @ inputs @ body @ copy @ [ function_cleanup; Return out ];
            }
            :: !lifted;
          arena := saved_arena;
          scope_cleanups := saved_stack;
          handlers := saved_handlers;
          temporaries := saved_temps;
          value (call name (ctx :: !arena :: List.map id parameters))
      | Handle (instance, body, result, returned, clauses) ->
          let declaration, out = value unit in
          let finished = temporary "effectDone" in
          let operations = Core.effect_operations instance.typ in
          let descriptors = temporary "effects" in
          let ordered =
            List.mapi
              (fun ordinal (operation, _, response) ->
                let _, argument, clause = List.find (fun (op, _, _) -> op = operation) clauses in
                (ordinal, operation, response, argument, clause, temporary "handled"))
              operations
          in
          let evidence =
            [ DeclareArray ("LHandler", descriptors, List.length operations) ]
            @ List.concat_map
                (fun (ordinal, op, _, arg, clause, _) ->
                  effect_evidence instance op (Subscript (id descriptors, int ordinal)) arg clause)
                ordered
            @ [
                Declare
                  ( "LValue",
                    binding_name instance,
                    Some
                      (call "l_effect"
                         [
                           Address (Subscript (id descriptors, int 0));
                           int (List.length operations);
                           id "l_effect_apply";
                         ]) );
              ]
          in
          let outer = !handlers in
          handlers :=
            List.filter_map
              (fun (ordinal, _, response, _, _, label) ->
                if response <> Abort then None
                else Some { instance = instance.uid; ordinal; label; cleanups = !scope_cleanups })
              ordered
            @ outer;
          let body_code, body_value = compute body in
          handlers := outer;
          let return_code, return_value = compute returned in
          let failure_code =
            List.concat_map
              (fun (ordinal, _, response, argument, clause, label) ->
                if response <> Abort || machine then []
                else
                  let evidence =
                    call "l_effect_operation" [ id (binding_name instance); int ordinal ]
                  in
                  let code, value = compute clause in
                  let taken =
                    match argument with
                    | None -> [ Eval (call "l_effect_take" [ ctx; evidence ]) ]
                    | Some argument ->
                        [
                          Declare
                            ( "LValue",
                              binding_name argument,
                              Some (call "l_effect_take" [ ctx; evidence ]) );
                        ]
                        @ shape_check argument.typ (id (binding_name argument))
                  in
                  [ Label label ] @ taken @ code @ [ Assign (out, value); Goto finished ])
              ordered
          in
          let failure_code =
            if failure_code = [] then [] else (Goto finished :: failure_code) @ [ Label finished ]
          in
          if machine then
            let delimiter = temporary "delimiter" in
            ( declaration @ evidence
              @ [
                  Declare ("LMDelimiter", delimiter, None);
                  Eval
                    (call "l_machine_handle"
                       [
                         ctx;
                         Address (id delimiter);
                         id descriptors;
                         int (List.length operations);
                         Address out;
                         Text finished;
                       ]);
                ]
              @ body_code
              @ [ Declare ("LValue", binding_name result, Some body_value) ]
              @ return_code
              @ [
                  Eval (call "l_machine_result" [ ctx; Address (id delimiter); return_value ]);
                  Label finished;
                ],
              out )
          else
            ( declaration @ evidence @ body_code
              @ [ Declare ("LValue", binding_name result, Some body_value) ]
              @ return_code
              @ [ Assign (out, return_value) ]
              @ failure_code,
              out )
      | Case (_, condition, yes, no) ->
          let before, condition = operand condition in
          let declaration, out = value unit in
          let yes_code, yes_result = compute yes in
          let no_code, no_result = compute no in
          ( before @ declaration
            @ [
                If
                  ( truth condition,
                    yes_code @ [ Assign (out, yes_result) ],
                    no_code @ [ Assign (out, no_result) ] );
              ],
            out )
      | Quantify (q, b, domain, body) ->
          let before, domain = operand domain in
          let decl, out = value (call "l_bool" [ int (if q = `Forall then 1 else 0) ]) in
          let index = temporary "i" in
          let body_code, predicate = compute body in
          let test = if q = `Forall then Not (truth predicate) else truth predicate in
          ( before @ decl
            @ [
                For
                  ( index,
                    length domain,
                    (Declare ("LValue", binding_name b, Some (get domain (id index))) :: body_code)
                    @ [
                        If
                          ( test,
                            [
                              Assign (out, call "l_bool" [ int (if q = `Forall then 0 else 1) ]);
                              Break;
                            ],
                            [] );
                      ] );
              ],
            out )
      | MatchSum (x, arms) ->
          let before, input = operand x in
          let declaration, out = value unit in
          let name, variants = match x.typ with Sum (n, _, vs) -> (n, vs) | _ -> assert false in
          let rec branches = function
            | [] -> [ fail "invalid sum tag" ]
            | (label, binder, body) :: rest ->
                let index = Option.get (List.find_index (fun (n, _) -> n = label) variants) in
                let code, result = compute body in
                let binders =
                  List.map
                    (fun b ->
                      Declare ("LValue", binding_name b, Some (call "l_project" [ input; int 0 ])))
                    (Option.to_list binder)
                in
                [
                  If
                    ( Binary
                        (`Equal, call "l_variant_tag" [ input; Text (qualified name) ], int index),
                      binders @ code @ [ Assign (out, result) ],
                      branches rest );
                ]
          in
          (before @ declaration @ branches arms, out)
      | Execute (Read b) when Native_access.managed b.typ && (not observe) && plan <> Consume b.uid
        ->
          value (call "l_copy" [ ctx; !arena; id (binding_name b) ])
      | Execute ((Vector _ | Primitive (`Iota, _) | Construct _) as instruction) ->
          (* Only the final constructor writes into the target. All producer
             temporaries and effect requests stay in their lexical arena. *)
          execute ?destination ~plan t instruction
      | Execute instruction -> execute t instruction
    in
    (tick :: stmts, result)
  and execute ?destination ?(plan = Native_access.Copy) (t : Cbpv.computation)
      (instruction : Cbpv.instruction) =
    let target = Option.value destination ~default:!arena in
    match instruction with
    | Cbpv.Variant (name, payload) ->
        let before, values = operands (Option.to_list payload) in
        let type_name, variants =
          match Cbpv.result_type t with Sum (n, _, vs) -> (n, vs) | _ -> assert false
        in
        let index = Option.get (List.find_index (fun (n, _) -> n = name) variants) in
        let payload_value = match values with [] -> unit | [ v ] -> v | _ -> assert false in
        let opaque =
          List.exists
            (fun (d : Syntax.sum_decl) -> d.sum_name = type_name && d.opaque_)
            (Cbpv.syntax p).sums
        in
        let wanted = List.assoc name variants in
        let checks = match (wanted, values) with Some typ, [ v ] -> shape_check typ v | _ -> [] in
        let allocation, out =
          value
            (call "l_variant"
               [
                 ctx;
                 !arena;
                 Text (qualified type_name);
                 (if opaque then id "NULL" else Text name);
                 int index;
                 payload_value;
                 int (List.length values);
               ])
        in
        (before @ checks @ allocation, out)
    | Resume (binder, argument) ->
        let before, argument = operand argument in
        let after, result =
          value
            (call
               (if List.mem t.source tail_resumes then "l_machine_tail_resume"
                else "l_machine_resume")
               [ ctx; !arena; id (binding_name binder); argument ])
        in
        let response =
          match binder.typ with
          | AffineFunction ([ response ], _, _) -> response
          | _ -> assert false
        in
        (before @ shape_check response argument @ after, result)
    | Read b -> value (id (binding_name b))
    | Text text -> value (call "l_string" [ ctx; !arena; Text text; int (String.length text) ])
    | Perform (instance, dispatch, args) -> (
        let ordinal, request, protocol, adapter = Cbpv.protocol instance dispatch in
        let before, values = operands args in
        let target = if instance.uid < 0 then unit else id (binding_name instance) in
        let evidence = call "l_effect_operation" [ target; int ordinal ] in
        let pack, payload =
          match (dispatch, request, values) with
          | External _, Product _, xs ->
              let allocation, out =
                value (call "l_product" [ ctx; !arena; int (List.length xs) ])
              in
              (allocation @ List.mapi (fun i v -> Assign (item out (int i), v)) xs, out)
          | _, _, [] -> ([], unit)
          | _, _, [ v ] -> ([], v)
          | _ -> assert false
        in
        let scoped, out =
          match protocol with
          | Once _ ->
              let code, result = value (call "l_dispatch" [ ctx; !arena; evidence; payload ]) in
              ( pack @ shape_check request payload @ code @ propagate ()
                @ shape_check (Cbpv.result_type t) result,
                result )
          | Abort ->
              ( pack @ shape_check request payload
                @ [ Eval (call "l_effect_fail" [ ctx; evidence; payload ]) ]
                @ propagate (),
                unit )
        in
        match adapter with
        | None -> (before @ scoped, out)
        | Some op ->
            let flat =
              match (dispatch, request) with
              | Scoped _, Product ts ->
                  List.mapi (fun i _ -> call "l_project" [ payload; int i ]) ts
              | _ -> values
            in
            let declaration, result = value unit in
            let external_call =
              Assign (result, call op.Host.native_symbol (ctx :: !arena :: flat))
            in
            ( before @ declaration
              @ [
                  If
                    ( Binary (`Equal, Field (target, "tag"), id "L_UNIT"),
                      [ external_call ],
                      scoped @ [ Assign (result, out) ] );
                ],
              result ))
    | Vector xs ->
        let before, values = operands xs in
        let element = Option.get (Core.array_element (Cbpv.result_type t)) in
        let checks = List.concat_map (shape_check element) values in
        let alloc, out =
          value (call "l_vector" [ ctx; target; int (List.length xs); id "true"; lane element ])
        in
        (before @ checks @ alloc @ List.mapi (fun i v -> put out (int i) v) values, out)
    | Unary (`Not, x) ->
        let before, x = operand x in
        let after, out = value (call "l_bool" [ Not (truth x) ]) in
        (before @ after, out)
    | Unary (`Minus, x) ->
        let before, x = operand x in
        let after, out = value (call "l_negate" [ ctx; !arena; x ]) in
        (before @ after, out)
    | Binary (((`Equal | `NotEqual | `Iff) as op), a, b) ->
        let before, xs = operands [ a; b ] in
        let expr = call "l_equal" xs in
        let expr = if op = `NotEqual then Not expr else expr in
        let after, out = value (call "l_bool" [ expr ]) in
        (before @ after, out)
    | Binary ((#Operator.numeric as operator), a, b) ->
        let before, xs = operands [ a; b ] in
        let after, out =
          value (call "l_binary" (ctx :: !arena :: id (op (operator :> Operator.lifted)) :: xs))
        in
        (before @ after, out)
    | Index (x, i) ->
        let before, xs = operands [ x; i ] in
        let after, out = value (call "l_index" (ctx :: !arena :: xs)) in
        (before @ after, out)
    | Tuple xs ->
        let before, values = operands xs in
        let allocation, out = value (call "l_product" [ ctx; !arena; int (List.length xs) ]) in
        (before @ allocation @ List.mapi (fun i x -> Assign (item out (int i), x)) values, out)
    | Cbpv.Record (name, fields) ->
        let before, vs = operands (List.map snd fields) in
        let declared =
          match Cbpv.result_type t with Core.Record (_, _, _, types) -> types | _ -> assert false
        in
        let fields = List.combine (List.map fst fields) vs in
        let names = String.concat "," (List.map fst declared) in
        let allocation, out =
          let opaque =
            List.exists
              (fun (r : Syntax.record_decl) -> r.record_name = name && r.opaque_)
              (Cbpv.syntax p).records
          in
          value
            (call "l_record"
               [
                 ctx;
                 !arena;
                 Text (qualified name);
                 Text names;
                 int (List.length declared);
                 id (if opaque then "true" else "false");
               ])
        in
        ( (before
          @ List.concat_map (fun (n, t) -> shape_check t (List.assoc n fields)) declared
          @ allocation
          @ List.mapi (fun i (n, _) -> Assign (item out (int i), List.assoc n fields)) declared
          @
          match Cbpv.record_paths p name with
          | [] -> []
          | paths ->
              let rank = int (List.length paths) in
              [
                Assign (Field (out, "rank"), rank);
                Assign
                  ( Field (out, "shape"),
                    Field (call "l_array" [ ctx; !arena; rank; id "false" ], "items") );
              ]
              @ List.mapi
                  (fun index (path, axis) ->
                    let witness =
                      List.fold_left
                        (fun record field -> call "l_project" [ record; int field ])
                        out path
                    in
                    Assign
                      ( Subscript (Field (out, "shape"), int index),
                        call "l_number" [ id "L_NAT"; call "l_axis" [ witness; int axis ] ] ))
                  paths),
          out )
    | Projection (x, index) ->
        let before, x = operand x in
        let after, out = value (call "l_project" [ x; int index ]) in
        (before @ after, out)
    | Access (definition, args) ->
        let before, values = operands args in
        let target = List.hd values in
        let arg () = List.nth values 1 in
        let view =
          match (List.hd args).typ with
          | Storage (_, Owner) -> call "l_initialized" [ target ]
          | _ -> target
        in
        let guard = function
          | Storage.Fits -> call "l_fits" values
          | Larger ->
              Binary
                ( `Gt,
                  Field (arg (), "number"),
                  Field (call "l_storage_capacity" [ target ], "number") )
          | Initialized -> call "l_in_prefix" values
        in
        let decl, result = value unit in
        let branch code test yes no = code @ [ If (guard test, yes [], no []) ] in
        let check code test next =
          next (code @ [ If (Not (guard test), [ fail "BoundsError" ], []) ])
        in
        let change code edit =
          let command =
            match edit with
            | Storage.Initialize -> call "l_initialize" values
            | Reallocate -> call "l_reallocate" (ctx :: values)
            | Forget -> call "l_forget" values
            | Store -> call "l_view_write" values
            | Broadcast -> call "l_fill" values
          in
          code @ [ Eval command ]
        in
        let finish code answer =
          match answer with
          | Storage.Unit -> code
          | _ ->
              let expr =
                match answer with
                | Storage.Flag b -> call "l_bool" [ int (Bool.to_int b) ]
                | Extent -> call "l_number" [ id "L_NAT"; length view ]
                | Capacity -> call "l_storage_capacity" [ target ]
                | Snapshot -> call "l_snapshot" [ ctx; !arena; view ]
                | Load -> call "l_view_at" values
                | Separate -> call "l_bool" [ int 1 ]
                | Unit -> assert false
              in
              code @ [ Assign (result, expr) ]
        in
        (before @ decl @ Storage.run ~branch ~check ~change ~finish [] definition.program, result)
    | Construct (definition, args) -> (
        let before, xs = operands args in
        let allocated ?(checks = []) helper values =
          let after, out = value (call helper (ctx :: target :: values)) in
          (before @ checks @ after, out)
        in
        let bool b = id (if b then "true" else "false") in
        match Array_plan.bind definition xs with
        | Spans _ when Array_plan.append definition -> allocated "l_concat" xs
        | Spans [ piece ] ->
            let bound = function
              | Array_plan.Start -> int 0
              | End -> length piece.input
              | Cut x -> Field (x, "number")
            in
            allocated "l_span" [ piece.input; bound piece.lo; bound piece.hi ]
        | Spans _ -> invalid_arg "unsupported span schedule"
        | Overlay (kind, input, indices, replacements) -> (
            let element = Option.get (Core.array_element (List.hd args).typ) in
            let typ =
              match kind with
              | Singleton -> element
              | Batch -> Core.Array (element, Core.dimensions_of (List.nth args 2).typ)
            in
            let args = [ input; indices; replacements; bool (kind = Batch) ] in
            let checks = shape_check typ replacements in
            match plan with
            | Consume _ -> allocated ~checks "l_overlay_impl" (args @ [ bool true ])
            | _ -> allocated ~checks "l_overlay" args)
        | Filter (m, x) -> allocated "l_compress" [ m; x ]
        | Axes (order, x) -> allocated "l_reindex" [ Option.value ~default:unit order; x ])
    | Force (f, args) -> primitive t `Apply (f :: args)
    | Primitive (name, args) -> primitive ~target t name args
    | Rank (ranks, f, args) -> primitive ~ranks t `Rank (f :: args)
    | Call (name, instances, types, args) ->
        List.iter (ensure_type t.span) (Cbpv.result_type t :: types);
        let before, xs = operands args in
        let checks = List.concat (List.map2 shape_check types xs) in
        let evidence =
          List.map (fun (b : binding) -> if b.uid < 0 then unit else id (binding_name b)) instances
        in
        let after, out = value (call (native_name name) ((ctx :: !arena :: evidence) @ xs)) in
        (before @ checks @ after @ propagate () @ shape_check (Cbpv.result_type t) out, out)
  and primitive ?(target = !arena) ?(ranks = []) t name args =
    let allocated helper args =
      let before, xs = operands args in
      let after, out = value (call helper (ctx :: !arena :: xs)) in
      (before @ after, out)
    in
    match (name, args) with
    | `StorePush, [ ({ typ = Capability (Store item); _ } as q); v ] ->
        let before, q = operand q in
        let code, v = operand v in
        let after, out = value (call "lm_push" [ ctx; !arena; q; v ]) in
        (before @ code @ shape_check item v @ after, out)
    | `StoreTake, _ -> allocated "lm_take" args
    | `StoreSize, _ -> allocated "lm_size" args
    | `DropOwned, _ -> allocated "lm_drop_owned" args
    | (`RankValue | `RankCallback), [ callback ] -> operand callback
    | `Rank, ({ Cbpv.typ = Function (parameter_types, cell_result, _); _ } as callback) :: arguments
      ->
        let callback_code, callable =
          match callback.form with
          | Thunk _ -> ([], None)
          | _ ->
              let code, value = operand callback in
              (code, Some value)
        in
        let before, inputs = operands arguments in
        let outer = !arena in
        let declaration, frame = value (call "l_array" [ ctx; outer; int 0; id "false" ]) in
        let dimension = function
          | Known n -> Int n
          | Symbol (uid, _) -> Field (id ("v" ^ string_of_int uid), "number")
          | Dynamic _ -> Diagnostic.error t.span "rank result shape is not uniform"
        in
        let setup, frames =
          List.fold_left2
            (fun (code, frames) (rank, parameter) input ->
              let setup, own_frame = value (call "l_rank_frame" [ ctx; outer; input; int rank ]) in
              let checks =
                match (rank, parameter) with
                | 0, _ -> []
                | _, Array (_, ds) ->
                    List.concat
                      (List.mapi
                         (fun axis d ->
                           match d with
                           | Dynamic _ -> []
                           | _ ->
                               [
                                 Eval
                                   (call "l_rank_check_axis"
                                      [ input; int rank; int axis; dimension d ]);
                               ])
                         ds)
                | _ -> []
              in
              ( code @ setup @ checks
                @ [ Assign (frame, call "l_rank_merge_frame" [ frame; own_frame ]) ],
                frames @ [ own_frame ] ))
            ([], [])
            (List.combine ranks parameter_types)
            inputs
        in
        let scalar, ds =
          match cell_result with
          | Scalar _ -> (true, [])
          | Array (_, ds) -> (false, ds)
          | _ -> (true, [])
        in
        let shape_code, shape =
          value (call "l_array" [ ctx; outer; int (List.length ds); id "false" ])
        in
        let shape_code =
          shape_code
          @ List.mapi
              (fun axis d ->
                Assign (item shape (int axis), call "l_number" [ id "L_NAT"; dimension d ]))
              ds
        in
        let count = temporary "frames" and index = temporary "cell" in
        let allocation, out =
          value
            (call "l_rank_result"
               [
                 ctx;
                 outer;
                 frame;
                 shape;
                 id (if scalar then "true" else "false");
                 packed (Cbpv.result_type t);
               ])
        in
        let scratch_name = temporary "rankScratch" in
        let scratch = Address (id scratch_name) in
        let stack = !scope_cleanups in
        arena := scratch;
        scope_cleanups := Eval (call "l_arena_clear" [ scratch ]) :: stack;
        let cell_code, cells =
          List.fold_left2
            (fun (code, cells) (rank, input) own_frame ->
              let next, cell =
                value (call "l_rank_cell" [ ctx; scratch; input; int rank; own_frame; id index ])
              in
              (code @ next, cells @ [ cell ]))
            ([], []) (List.combine ranks inputs) frames
        in
        let body_code, body_value =
          match (callback.form, callable) with
          | Thunk (parameters, body), None ->
              let bindings =
                List.map2
                  (fun (b : binding) cell -> Declare ("LValue", binding_name b, Some cell))
                  parameters cells
              in
              let code, result = compute body in
              let checks =
                List.concat
                  (List.map2 (fun (b : binding) cell -> shape_check b.typ cell) parameters cells)
              in
              (cell_code @ bindings @ checks @ code, result)
          | _, Some callable ->
              let code, result = apply_values callable cells in
              (cell_code @ code, result)
          | _ -> assert false
        in
        arena := outer;
        scope_cleanups := stack;
        let loop =
          Scope
            (Declare ("LArena", scratch_name, None)
             :: Eval (call "l_arena_open" [ scratch ])
             :: body_code
            @ [
                Assign
                  ( out,
                    call "l_rank_store"
                      [
                        ctx;
                        outer;
                        out;
                        frame;
                        shape;
                        id (if scalar then "true" else "false");
                        id index;
                        body_value;
                      ] );
                Eval (call "l_arena_clear" [ scratch ]);
              ])
        in
        ( callback_code @ before @ declaration @ setup @ shape_code
          @ [ Declare ("size_t", count, Some (call "l_shape_size" [ frame ])) ]
          @ allocation
          @ [ For (index, id count, [ loop ]) ],
          out )
    | `RankOf, [ x ] ->
        let before, x = operand x in
        let after, result = value (call "l_number" [ id "L_NAT"; call "l_rank" [ x ] ]) in
        (before @ after, result)
    | `Tabulate, [ shape; { Cbpv.form = Thunk ([ parameter ], body); _ } ] ->
        let before, shape = operand shape in
        let alloc, result =
          value (call "l_tabulate_array" [ ctx; !arena; shape; packed (Cbpv.result_type t) ])
        in
        let index = temporary "index" in
        let body_code, body_value = compute body in
        ( before @ alloc
          @ [
              For
                ( index,
                  length result,
                  Declare
                    ( "LValue",
                      binding_name parameter,
                      Some (call "l_tabulate_index" [ ctx; !arena; shape; id index ]) )
                  :: body_code
                  @ shape_check (Option.get (Core.array_element (Cbpv.result_type t))) body_value
                  @ [ put result (id index) body_value ] );
            ],
          result )
    | `Tabulate, [ shape; callback ] ->
        let before, shape = operand shape in
        let callback_code, callback = operand callback in
        let allocation, result =
          value (call "l_tabulate_array" [ ctx; !arena; shape; packed (Cbpv.result_type t) ])
        in
        let index = temporary "index" in
        let coordinate_code, coordinate =
          value (call "l_tabulate_index" [ ctx; !arena; shape; id index ])
        in
        let code, element = apply_values callback [ coordinate ] in
        ( before @ callback_code @ allocation
          @ [
              For
                ( index,
                  length result,
                  coordinate_code @ code
                  @ shape_check (Option.get (Core.array_element (Cbpv.result_type t))) element
                  @ [ put result (id index) element ] );
            ],
          result )
    | `Reshape, _ -> allocated "l_reshape" args
    | `Shape, _ -> allocated "l_shape" args
    | `CheckedNat, [ x ] ->
        let before, x = operand x in
        let after, out = value (call "l_number" [ id "L_NAT"; Field (x, "number") ]) in
        (before @ after, out)
    | `Apply, callback :: arguments ->
        let before, fn = operand callback in
        let arguments_code, values = operands arguments in
        let types, result_type =
          match callback.typ with
          | AffineFunction (ps, r, _) | Function (ps, r, _) -> (ps, r)
          | _ -> assert false
        in
        let checks = List.concat (List.map2 shape_check types values) in
        let code, result = apply_values fn values in
        (before @ arguments_code @ checks @ code @ shape_check result_type result, result)
    | `Size, [ x ] ->
        let before, x = operand x in
        let after, out = value (call "l_number" [ id "L_NAT"; length x ]) in
        (before @ after, out)
    | `Iota, [ n ] ->
        let before, n = operand n in
        let alloc, out =
          value (call "l_vector" [ ctx; target; Field (n, "number"); id "true"; id "L_NAT" ])
        in
        let i = temporary "i" in
        ( before @ alloc
          @ [ For (i, length out, [ put out (id i) (call "l_number" [ id "L_NAT"; id i ]) ]) ],
          out )
    | (`Foldl | `Foldr | `Scanl), [ callback; seed; xs ] ->
        (* A literal callback is inlined into the loop; a stored one is called
           through its value. Both produce the step body from [args]. *)
        let callback_code, callable =
          match callback.Cbpv.form with
          | Thunk _ -> ([], None)
          | _ ->
              let code, value = operand callback in
              (code, Some value)
        in
        let seed_type = seed.Cbpv.typ in
        let before, values = operands [ seed; xs ] in
        let seed = List.hd values and xs = List.nth values 1 in
        let declaration, acc = value seed in
        let allocation, out =
          if name = `Scanl then
            value
              (call "l_vector"
                 [ ctx; !arena; Binary (`Plus, length xs, int 1); id "true"; lane seed_type ])
          else ([], acc)
        in
        let i = temporary "i" in
        let index =
          if name = `Foldr then Binary (`Minus, Binary (`Minus, length xs, int 1), id i) else id i
        in
        let args = if name = `Foldr then [ get xs index; acc ] else [ acc; get xs index ] in
        let code, result =
          match callback.form with
          | Thunk (params, body) ->
              let bindings =
                List.map2 (fun b x -> Declare ("LValue", binding_name b, Some x)) params args
              in
              let checks =
                List.concat
                  (List.map2 (fun (b : binding) value -> shape_check b.typ value) params args)
              in
              let code, result = compute body in
              (checks @ bindings @ code, result)
          | _ -> apply_values (Option.get callable) args
        in
        ( callback_code @ before @ declaration @ allocation
          @ (if name = `Scanl then [ put out (int 0) seed ] else [])
          @ [
              For
                ( i,
                  length xs,
                  code @ shape_check seed_type result
                  @ [ Assign (acc, result) ]
                  @ if name = `Scanl then [ put out (Binary (`Plus, id i, int 1)) acc ] else [] );
            ],
          out )
    | _ -> Diagnostic.error t.span "native primitive %s is unsupported" (Operator.name name)
  and function_return x =
    let direct =
      Native_access.vector !result_type && Native_access.producer x = Native_access.Initialize
    in
    let code, x = compute ~observe:true ?destination:(if direct then Some (id "dst") else None) x in
    let copy, result =
      if direct then ([], x)
      else if Native_access.vector !result_type then
        value (call "l_finish" [ ctx; id "dst"; !arena; x ])
      else value (call "l_copy" [ ctx; id "dst"; x ])
    in
    code @ shape_check !result_type x @ copy @ !scope_cleanups
    @ [ Eval (call "l_leave" [ ctx ]); Return result ]
  and statements ~return body =
    List.concat_map
      (fun (s : Cbpv.statement) ->
        match s.operation with
        | Bind (b, x) ->
            (* Only a writable binding needs a destination arena. An immutable
               capture may move into a frame outside the declaring scope. *)
            if b.mutable_ then Hashtbl.replace binding_arenas b.uid !arena;
            let copy =
              b.mutable_ && Native_access.managed b.typ
              &&
              match x.operation with
              | Execute (Read source) when Native_access.managed source.typ -> false
              | _ -> not (Native_access.vector b.typ && Native_access.producer x = Initialize)
            in
            let code, x = compute x in
            let checks = shape_check b.typ x in
            let init = if copy then call "l_copy" [ ctx; !arena; x ] else x in
            code @ checks @ [ Declare ("LValue", binding_name b, Some init) ]
        | Unpack (witness, b, x) ->
            let code, x = compute x in
            code
            @ [
                Declare
                  ("LValue", binding_name witness, Some (call "l_number" [ id "L_NAT"; length x ]));
                Declare ("LValue", binding_name b, Some x);
              ]
        | Set (b, x) ->
            let managed = Native_access.managed b.typ in
            let plan = Native_access.assignment b x in
            let destination = if plan = Copy then None else Some (home b) in
            let code, x = compute ?destination ~plan ~observe:managed x in
            let check =
              match b.typ with
              | Array _ ->
                  [
                    If
                      ( Not (call "l_same_shape" [ x; id (binding_name b) ]),
                        [ fail "ShapeMismatch" ],
                        [] );
                  ]
              | _ -> []
            in
            let checks = shape_check b.typ x in
            let promote, x =
              if plan <> Copy || ((not managed) && home b = !arena) then ([], x)
              else value (call "l_copy" [ ctx; home b; x ])
            in
            let target = id (binding_name b) in
            let next = if managed then call "l_replace" [ target; x ] else x in
            code @ checks @ check @ promote @ [ Assign (target, next) ]
        | Return x -> return x
        | Assert x ->
            let code, x = compute x in
            code @ [ If (Not (truth x), [ fail "AssertionFailed" ], []) ]
        | Have _ | HaveBlock _ -> []
        | Eval x ->
            let code, result = compute x in
            code @ [ Eval (Void result) ]
        | Branch (c, a, b) ->
            let code, c = compute c in
            code @ [ If (truth c, statements ~return a, statements ~return b) ]
        | Loop (c, _, _, body) ->
            let declare, condition = value unit in
            let code =
              lexical_region (fun () ->
                  let before, result = compute c in
                  before @ [ Assign (condition, result) ])
            in
            [
              While
                ( id "true",
                  declare @ code
                  @ [ If (Not (truth condition), [ Break ], []) ]
                  @ lexical_region (fun () -> statements ~return body) );
            ]
        | Region ({ typ = Capability (Store _); _ }, None, body) when not machine ->
            (* An unused store has no observable allocation. *)
            lexical_region (fun () -> statements ~return body)
        | Region (({ typ = Capability (Store _); _ } as b), None, body) ->
            let stack = !scope_cleanups in
            let clear = Eval (call "l_machine_close_store" [ id (binding_name b) ]) in
            scope_cleanups := clear :: stack;
            let code = lexical_region (fun () -> statements ~return body) in
            scope_cleanups := stack;
            [
              Scope
                ([ Declare ("LValue", binding_name b, Some (call "l_machine_store" [])) ]
                @ code @ [ clear ]);
            ]
        | Region (region, capacity, body) ->
            let name = "region" ^ string_of_int region.uid in
            let local = Address (id name) in
            let before, install =
              match capacity with
              | None -> ([], [])
              | Some size ->
                  let code, capacity = compute size in
                  Hashtbl.replace binding_arenas region.uid local;
                  ( code,
                    [
                      Declare
                        ( "LValue",
                          binding_name region,
                          Some (call "l_storage_new" [ ctx; local; capacity; packed region.typ ]) );
                    ] )
            in
            let outer = !arena and stack = !scope_cleanups in
            let cleanup = Eval (call "l_arena_clear" [ local ]) in
            arena := local;
            scope_cleanups := cleanup :: stack;
            let body = statements ~return body in
            arena := outer;
            scope_cleanups := stack;
            before
            @ [
                Scope
                  ([ Declare ("LArena", name, None); Eval (call "l_arena_open" [ local ]) ]
                  @ install @ body @ [ cleanup ]);
              ]
        | Lend (parent, partition, body) ->
            let code, boundary =
              match partition with
              | Storage.Whole _ -> ([], int 0)
              | Split (cut, _, _) ->
                  let code, v = compute cut in
                  (code, Field (v, "number"))
            in
            let parent_value = id (binding_name parent) in
            let allocation, source, cleanup =
              match parent.typ with
              | Array _ ->
                  let check = Eval (call "l_check_split" [ parent_value; boundary ]) in
                  let code, copy = value (call "l_snapshot" [ ctx; home parent; parent_value ]) in
                  let publish =
                    if Native_access.vector parent.typ then call "l_replace" [ parent_value; copy ]
                    else copy
                  in
                  (check :: code, copy, [ Assign (parent_value, publish) ])
              | Storage (_, Owner) ->
                  let code, source = value (call "l_storage_borrow" [ parent_value; boundary ]) in
                  (code, source, [ Eval (call "l_storage_restore" [ parent_value ]) ])
              | Storage (_, Interval _) ->
                  ([ Eval (call "l_check_split" [ parent_value; boundary ]) ], parent_value, [])
              | _ -> assert false
            in
            let stack = !scope_cleanups in
            scope_cleanups := cleanup @ stack;
            let body = lexical_region (fun () -> statements ~return body) in
            scope_cleanups := stack;
            let bind b expr = Declare ("LValue", binding_name b, Some expr) in
            let views =
              match partition with
              | Whole b -> [ bind b source ]
              | Split (_, l, r) ->
                  [
                    bind l (call "l_view" [ source; int 0; boundary ]);
                    bind r (call "l_view" [ source; boundary; length source ]);
                  ]
            in
            code @ allocation @ views @ body @ cleanup)
      body
  in
  let lowered =
    List.map
      (fun (fn : Cbpv.function_decl) ->
        if List.mem fn.source.name syntax.externals then
          {
            name = native_name fn.symbol;
            parameters = List.map binding_name (fn.instances @ fn.parameters);
            body = [];
          }
        else (
          List.iter
            (fun (b : binding) ->
              match b.typ with
              | Storage (_, Owner) ->
                  Hashtbl.replace binding_arenas b.uid
                    (call "l_storage_owner" [ id (binding_name b) ])
              | _ -> ())
            fn.parameters;
          result_type :=
            if Option.is_some fn.witness then
              match fn.result.typ with Array (s, _) -> Array (s, [ Dynamic (-1) ]) | t -> t
            else fn.result.typ;
          ensure_type fn.source.span fn.result.typ;
          List.iter
            (fun (b : binding) -> ensure_type fn.source.span b.typ)
            (fn.instances @ fn.parameters);
          let dimension_decls =
            List.map
              (fun (b : binding) ->
                let source, axis =
                  List.find_map
                    (fun (p : binding) ->
                      Option.map
                        (fun (path, axis) ->
                          ( List.fold_left
                              (fun v i -> call "l_project" [ v; int i ])
                              (id (binding_name p))
                              path,
                            axis ))
                        (Core.dimension_path b.uid p.typ))
                    fn.parameters
                  |> Option.get
                in
                Declare
                  ( "LValue",
                    binding_name b,
                    Some (call "l_number" [ id "L_NAT"; call "l_axis" [ source; int axis ] ]) ))
              fn.dimensions
          in
          let argument_checks =
            List.concat_map
              (fun (b : binding) -> shape_check b.typ (Id (binding_name b)))
              fn.parameters
          in
          {
            name = native_name fn.symbol;
            parameters = List.map binding_name (fn.instances @ fn.parameters);
            body =
              [
                Eval (call "l_enter" [ ctx ]);
                Declare ("LArena", "scratch", None);
                Eval (call "l_arena_open" [ !arena ]);
              ]
              @ (if machine then
                   List.filter_map
                     (fun (b : binding) ->
                       match b.typ with
                       | Storage (_, Interval _) ->
                           Some (Eval (call "l_machine_borrowed" [ Id (binding_name b) ]))
                       | _ -> None)
                     fn.parameters
                 else [])
              @ dimension_decls @ argument_checks
              @ statements ~return:function_return fn.body
              @ [
                  Eval (call "l_arena_clear" [ !arena ]); Eval (call "l_leave" [ ctx ]); Return unit;
                ];
          }))
      functions
  in
  let entry =
    match entry_function with
    | None -> ("", [])
    | Some fn -> (
        let target = native_name fn.symbol in
        match fn.requires with
        | [] when fn.instances = [] -> (target, [])
        | requirements ->
            let guards =
              List.concat_map
                (fun condition ->
                  let code, value = compute condition in
                  code @ [ If (Not (truth value), [ fail "PreconditionFailed" ], []) ])
                requirements
            in
            ( "l_checked_entry",
              [
                {
                  name = "l_checked_entry";
                  parameters = [];
                  body =
                    [ Declare ("LArena", "scratch", None); Eval (call "l_arena_open" [ !arena ]) ]
                    @ guards
                    @ [
                        Eval (call "l_arena_clear" [ !arena ]);
                        Declare
                          ( "LValue",
                            "entry_result",
                            Some
                              (call target
                                 ([ ctx; id "dst" ] @ List.map (fun _ -> unit) fn.instances)) );
                        Return (id "entry_result");
                      ];
                };
              ] ))
  in
  let dispatches =
    List.init !closure_count (fun code ->
        let result = "dispatch" ^ string_of_int code in
        If
          ( Binary (`Equal, Field (id "closure", "number"), int code),
            [
              Declare
                ( "LValue",
                  result,
                  Some
                    (call
                       ("l_closure" ^ string_of_int code)
                       [ ctx; id "dst"; id "closure"; id "arguments" ]) );
              Eval (call "l_leave" [ ctx ]);
              Return (id result);
            ],
            [] ))
  in
  let dispatcher =
    {
      name = "l_apply";
      parameters = [ "closure"; "arguments" ];
      body =
        Eval (call "l_enter" [ ctx ])
        :: Eval (call "l_check_call" [ id "closure"; id "arguments" ])
        :: dispatches
        @ [ fail "invalid closure code"; Return unit ];
    }
  in
  let effect_dispatches =
    List.init !effect_count (fun code ->
        let result = "effectResult" ^ string_of_int code in
        If
          ( Binary (`Equal, call "l_effect_code" [ id "evidence" ], int code),
            [
              Declare
                ( "LValue",
                  result,
                  Some
                    (call
                       ("l_effect" ^ string_of_int code)
                       [ ctx; id "dst"; id "evidence"; id "request" ]) );
              Eval (call "l_leave" [ ctx ]);
              Return (id result);
            ],
            [] ))
  in
  let effect_dispatcher =
    {
      name = "l_effect_apply";
      parameters = [ "evidence"; "request" ];
      body =
        (Eval (call "l_enter" [ ctx ]) :: effect_dispatches)
        @ [ fail "invalid effect code"; Return unit ];
    }
  in
  {
    functions =
      (if machine then
         List.map
           (fun fn ->
             if fn.body = [] then fn
             else { fn with body = Eval (call "l_machine_mode" []) :: fn.body })
           (lowered @ snd entry @ List.rev !lifted @ [ dispatcher; effect_dispatcher ])
       else lowered @ snd entry @ List.rev !lifted @ [ dispatcher; effect_dispatcher ]);
    entry = fst entry;
    stack_required = ((128 + 64) * 8192) + 524288;
  }
