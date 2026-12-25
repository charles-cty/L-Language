open Core
module IntMap = Map.Make (Int)
module IntSet = Set.Make (Int)

type fact = { relation : string; fields : int list }
type symbol = { id : int; category : string; name : string; span : Diagnostic.span }
type projection = { facts : fact list; symbols : symbol list }
type state = { values : int IntMap.t; resources : int IntMap.t }
type scope = { owner : int; region : int }

(* IDs below -1 belong to the projection; -1 is the host file capability.
   Mutable versions are immutable observations, never storage permissions. *)
let project program =
  let rows = ref [] and symbols = ref [] and next = ref (-2) in
  let resource_owners = Hashtbl.create 16 in
  let add relation fields = rows := { relation; fields } :: !rows in
  let fresh category name span =
    let id = !next in
    decr next;
    symbols := { id; category; name; span } :: !symbols;
    id
  in
  let note id category name span = symbols := { id; category; name; span } :: !symbols in
  let binding (b : binding) = note b.uid "binding" b.name Diagnostic.nowhere in
  let syntax = Core.syntax program in
  let module_ids =
    List.map
      (fun (file, _) ->
        let id = fresh "module" file { Diagnostic.nowhere with file } in
        add "Module" [ id ];
        (file, id))
      syntax.source_files
  in
  let owner_modules = Hashtbl.create 16 in
  let functions =
    List.map
      (fun fn ->
        let owner = fresh "function" fn.source.name fn.source.span in
        let region = fresh "region" (fn.source.name ^ ".scratch") fn.source.span in
        add "Function" [ owner ];
        add "FunctionRegion" [ owner; region ];
        Option.iter
          (fun file ->
            let module_id = List.assoc file module_ids in
            Hashtbl.add owner_modules owner module_id;
            add "ModuleMember" [ owner; module_id ])
          (List.assoc_opt fn.source.name syntax.module_origins);
        if List.mem fn.source.name syntax.module_exports then add "Exported" [ owner ];
        (fn, { owner; region }))
      (Core.linked program)
  in
  let function_regions = Hashtbl.create (List.length functions) in
  List.iter (fun (fn, scope) -> Hashtbl.add function_regions fn.symbol scope) functions;
  let declared_resources = Hashtbl.create 32 in
  let resource kind base region id =
    Hashtbl.replace declared_resources id ();
    add "Resource" [ id; kind ];
    add "ResourceBase" [ id; base ];
    add "ResourceRegion" [ id; region ]
  in
  let parameter scope state (ordinal, (b : binding)) =
    binding b;
    add "Parameter" [ scope.owner; ordinal; b.uid ];
    (match b.typ with
    | Function _ | AffineFunction _ | Ranked _ -> add "OpenFunctionValue" [ b.uid ]
    | _ -> ());
    add "Def" [ b.uid; scope.owner ];
    match b.typ with
    | Storage _ | Capability (Store _) ->
        add "BorrowedParameter" [ scope.owner; ordinal; b.uid ];
        resource 0 b.uid scope.region b.uid;
        Hashtbl.replace resource_owners b.uid scope.owner;
        add "ResourceValue" [ b.uid; b.uid ];
        {
          values = IntMap.add b.uid b.uid state.values;
          resources = IntMap.add b.uid b.uid state.resources;
        }
    | _ -> { state with values = IntMap.add b.uid b.uid state.values }
  in
  let view_bindings = ref [] in
  let record_view uid typ =
    (match typ with
    | Storage (_, Cell (_, root, path)) ->
        List.iter
          (fun (other_uid, other_typ) ->
            match other_typ with
            | Storage (_, Cell (_, other_root, other_path))
              when root = other_root && Storage.separate_cells path other_path ->
                add "Disjoint" [ uid; other_uid ];
                add "Disjoint" [ other_uid; uid ]
            | _ -> ())
          !view_bindings
    | Storage (_, Interval (root, path)) ->
        List.iter
          (fun (other_uid, other_typ) ->
            match other_typ with
            | Storage (_, Interval (other_root, other_path))
              when root = other_root && Storage.separate path other_path ->
                add "Disjoint" [ uid; other_uid ];
                add "Disjoint" [ other_uid; uid ]
            | _ -> ())
          !view_bindings
    | _ -> assert false);
    view_bindings := (uid, typ) :: !view_bindings
  in
  resource 2 (-1) (-1) (-1);
  let point scope id kind span =
    add "Node" [ id; kind ];
    add "Owner" [ id; scope.owner ];
    add "InRegion" [ id; scope.region ];
    note id "node" (string_of_int kind) span
  in
  let children term =
    match term.node with
    | Number _ | StringLiteral _ | Boolean _ | Variable _ -> []
    | Resume (_, x)
    | ResumeScope (_, _, x)
    | Unary (_, x)
    | Old x
    | Lambda (_, x)
    | Projection (x, _) ->
        [ x ]
    | Binary (_, a, b) | Index (a, b) -> [ a; b ]
    | ProofApply _ -> invalid_arg "theorem in executable code"
    | Primitive (_, xs) | Call (_, xs) | Vector xs | Tuple xs | Perform (_, _, xs) -> xs
    | Rank (_, f, args) -> f :: args
    | RecordLiteral (_, fields) -> List.map snd fields
    | Variant (_, payload) -> Option.to_list payload
    | MatchSum (x, arms) -> x :: List.map (fun (_, _, t) -> t) arms
    | Conditional (c, a, b) -> [ c; a; b ]
    | Quantify (_, _, d, p) -> [ d; p ]
    | Handle (_, a, _, b, clauses) -> a :: b :: List.map (fun (_, _, c) -> c) clauses
    | Block _ -> []
  in
  let rec type_variables bound = function
    | Array (element, ds) ->
        List.fold_left
          (fun ids d ->
            match d with
            | Symbol (uid, _) when not (IntSet.mem uid bound) -> IntSet.add uid ids
            | _ -> ids)
          (type_variables bound element) ds
    | Product ts ->
        List.fold_left (fun ids t -> IntSet.union ids (type_variables bound t)) IntSet.empty ts
    | Record (_, args, ds, fields) ->
        List.fold_left
          (fun ids (_, t) -> IntSet.union ids (type_variables bound t))
          (type_variables bound (Product (Array (unit, ds) :: args)))
          fields
    | Sum (_, args, variants) ->
        List.fold_left
          (fun ids t -> IntSet.union ids (type_variables bound t))
          IntSet.empty
          (args @ List.filter_map snd variants)
    | AffineFunction (ps, r, _) | Function (ps, r, _) ->
        List.fold_left
          (fun ids t -> IntSet.union ids (type_variables bound t))
          (type_variables bound r) ps
    | Ranked (_, t) -> type_variables bound t
    | Capability c -> type_variables bound (Product (Core.capability_types c))
    | _ -> IntSet.empty
  in
  let rec free_variables bound term =
    let free = free_variables bound in
    let union xs = List.fold_left IntSet.union IntSet.empty xs in
    let syntax_variables =
      match term.node with
      | Block body -> free_block bound body
      | MatchSum (x, arms) ->
          union
            (free x
            :: List.map
                 (fun (_, b, t) ->
                   free_variables
                     (List.fold_left (fun ids b -> IntSet.add b.uid ids) bound (Option.to_list b))
                     t)
                 arms)
      | ResumeScope (k, _, body) -> free_variables (IntSet.add k.uid bound) body
      | Variable b | Perform (b, _, _) | Resume (b, _) ->
          let own = if IntSet.mem b.uid bound then IntSet.empty else IntSet.singleton b.uid in
          union (own :: List.map free (children term))
      | Lambda (parameters, body) ->
          free_variables (List.fold_left (fun ids b -> IntSet.add b.uid ids) bound parameters) body
      | Quantify (_, b, domain, body) ->
          IntSet.union (free domain) (free_variables (IntSet.add b.uid bound) body)
      | Handle (instance, body, result, returned, clauses) ->
          union
            ([
               free_variables (IntSet.add instance.uid bound) body;
               free_variables (IntSet.add result.uid bound) returned;
             ]
            @ List.map
                (fun (_, argument, clause) ->
                  free_variables
                    (List.fold_left
                       (fun ids b -> IntSet.add b.uid ids)
                       bound (Option.to_list argument))
                    clause)
                clauses)
      | _ -> union (List.map free (children term))
    in
    IntSet.union (type_variables bound term.typ) syntax_variables
  and free_block bound = function
    | [] -> IntSet.empty
    | s :: rest ->
        let free = free_variables bound in
        let add (b : binding) = IntSet.add b.uid bound in
        let used, next =
          match s.operation with
          | Bind (b, x) -> (IntSet.union (free x) (type_variables bound b.typ), add b)
          | Unpack (w, b, x) -> (free x, IntSet.add w.uid (add b))
          | Set (b, x) -> (IntSet.union (free x) (IntSet.diff (IntSet.singleton b.uid) bound), bound)
          | Return x | Assert x | Eval x -> (free x, bound)
          | Branch (c, a, b) ->
              (IntSet.union (free c) (IntSet.union (free_block bound a) (free_block bound b)), bound)
          | Loop (c, _, _, body) -> (IntSet.union (free c) (free_block bound body), bound)
          | Region (b, None, body) -> (free_block (add b) body, bound)
          | Region (b, Some c, body) -> (IntSet.union (free c) (free_block (add b) body), bound)
          | Lend (p, Storage.Split (c, a, b), body) ->
              ( IntSet.union
                  (IntSet.diff (IntSet.singleton p.uid) bound)
                  (IntSet.union (free c) (free_block (IntSet.add a.uid (add b)) body)),
                bound )
          | Lend (p, Storage.Whole b, body) ->
              ( IntSet.union (IntSet.diff (IntSet.singleton p.uid) bound) (free_block (add b) body),
                bound )
          | Lend (p, Storage.Focus (path, b), body) ->
              ( IntSet.union (free path)
                  (IntSet.union
                     (IntSet.diff (IntSet.singleton p.uid) bound)
                     (free_block (add b) body)),
                bound )
          | Have _ | HaveBlock _ -> (IntSet.empty, bound)
        in
        IntSet.union used (free_block next rest)
  in
  let rec assigned_term term =
    match term.node with
    | Block body -> assigned body
    | Lambda _ -> IntSet.empty
    | _ ->
        List.fold_left
          (fun ids t -> IntSet.union ids (assigned_term t))
          IntSet.empty (children term)
  and assigned body =
    List.fold_left
      (fun ids statement ->
        let used =
          match statement.operation with
          | Set (b, x) -> IntSet.add b.uid (assigned_term x)
          | Lend (b, Storage.Split (c, _, _), body) | Lend (b, Storage.Focus (c, _), body) ->
              IntSet.add b.uid (IntSet.union (assigned_term c) (assigned body))
          | Lend (b, Storage.Whole _, body) -> IntSet.add b.uid (assigned body)
          | Branch (c, a, b) ->
              IntSet.union (assigned_term c) (IntSet.union (assigned a) (assigned b))
          | Loop (c, _, _, body) | Region (_, Some c, body) ->
              IntSet.union (assigned_term c) (assigned body)
          | Region (_, None, body) -> assigned body
          | Bind (_, x) | Return x | Assert x | Eval x | Unpack (_, _, x) -> assigned_term x
          | Have _ | HaveBlock _ -> IntSet.empty
        in
        IntSet.union ids used)
      IntSet.empty body
  in
  let value state (b : binding) =
    Option.value (IntMap.find_opt b.uid state.values) ~default:b.uid
  in
  let read scope resource = add "LocalRead" [ scope.owner; resource ] in
  let write scope resource = add "LocalWrite" [ scope.owner; resource ] in
  let version scope state at (b : binding) initial =
    let id = fresh "version" b.name at in
    add "ValueVersion" [ id; b.uid; scope.region; id ];
    add "ValueFlow" [ id; initial ];
    add "Equivalent" [ id; initial ];
    { state with values = IntMap.add b.uid id state.values }
  in
  let kind term =
    match term.node with
    | Number _ -> 0
    | StringLiteral _ -> 1
    | Boolean _ -> 2
    | Variable _ -> 3
    | Vector _ -> 4
    | Tuple _ -> 5
    | Unary _ -> 6
    | Binary _ -> 7
    | Primitive _ -> 8
    | ProofApply _ -> invalid_arg "theorem in executable code"
    | Call _ -> 9
    | Index _ -> 10
    | Conditional _ -> 11
    | Lambda _ -> 12
    | Quantify _ -> 13
    | Old _ -> 14
    | Perform _ -> 15
    | Handle _ -> 16
    | Projection _ -> 18
    | RecordLiteral _ -> 21
    | Variant _ -> 22
    | MatchSum _ -> 23
    | Rank _ -> 24
    | Block _ -> 25
    | Resume _ -> 26
    | ResumeScope _ -> 27
  in
  (* Carries the value versions reached inside a nested block back out. *)
  let merge before after =
    {
      before with
      values =
        IntMap.mapi
          (fun uid value -> Option.value (IntMap.find_opt uid after.values) ~default:value)
          before.values;
    }
  in
  let join scope span before states =
    {
      before with
      values =
        IntMap.mapi
          (fun uid value ->
            let inputs =
              List.map
                (fun state -> Option.value (IntMap.find_opt uid state.values) ~default:value)
                states
              |> List.sort_uniq Int.compare
            in
            match inputs with
            | [] -> value
            | [ value ] -> value
            | _ ->
                let merged = fresh "merge" "branch" span in
                List.iter (fun input -> add "ValueFlow" [ merged; input ]) inputs;
                if IntMap.mem uid before.resources then
                  add "ValueVersion" [ merged; uid; scope.region; merged ];
                merged)
          before.values;
    }
  in
  let rec visit scope state (term : Core.term) =
    point scope term.id (kind term) term.span;
    List.iteri
      (fun ordinal (child : Core.term) -> add "Child" [ term.id; ordinal; child.id ])
      (children term);
    let visit_child = visit scope state in
    match term.node with
    | Block body ->
        let exits = ref [] in
        let yield value state =
          add "ValueFlow" [ term.id; value ];
          exits := state :: !exits
        in
        let region = fresh "region" "block" term.span in
        add "RegionParent" [ region; scope.region ];
        let after = block ~yield_to:yield ~parent:(term.id, 0) { scope with region } state body in
        (join scope term.span state (after :: !exits), term.id)
    | MatchSum (x, arms) ->
        let state, input = visit_child x in
        let states =
          List.map
            (fun (_, b, t) ->
              let branch =
                List.fold_left
                  (fun state b ->
                    binding b;
                    add "Def" [ b.uid; input ];
                    add "ValueFlow" [ b.uid; input ];
                    { state with values = IntMap.add b.uid input state.values })
                  state (Option.to_list b)
              in
              let after, output = visit scope branch t in
              add "ValueFlow" [ term.id; output ];
              after)
            arms
        in
        (join scope term.span state states, term.id)
    | ResumeScope (k, _, body) ->
        binding k;
        add "Def" [ k.uid; term.id ];
        let after, result =
          visit scope { state with values = IntMap.add k.uid k.uid state.values } body
        in
        add "ValueFlow" [ term.id; result ];
        (merge state after, term.id)
    | Variable b ->
        binding b;
        add "Use" [ term.id; b.uid ];
        let current = value state b in
        add "ValueFlow" [ term.id; current ];
        add "Equivalent" [ term.id; current ];
        if b.mutable_ then read scope b.uid;
        (state, current)
    | Lambda (parameters, body) ->
        add "Function" [ term.id ];
        add "Closure" [ term.id; term.id ];
        add "FunctionRegion" [ term.id; scope.region ];
        Option.iter
          (fun module_id ->
            Hashtbl.add owner_modules term.id module_id;
            add "ModuleMember" [ term.id; module_id ])
          (Hashtbl.find_opt owner_modules scope.owner);
        IntSet.iter
          (fun uid ->
            let current = Option.value (IntMap.find_opt uid state.values) ~default:uid in
            add "CaptureValue" [ term.id; current ];
            Option.iter
              (fun resource -> add "Capture" [ term.id; resource ])
              (IntMap.find_opt uid state.resources))
          (free_variables IntSet.empty term);
        let body_state =
          List.fold_left
            (parameter { scope with owner = term.id })
            state
            (List.mapi (fun i b -> (i, b)) parameters)
        in
        let _, result = visit { scope with owner = term.id } body_state body in
        add "ReturnValue" [ term.id; result ];
        (state, term.id)
    | Old _ ->
        (* Ghost snapshots cannot add execution effects or a current-state
           equality. Their expression is retained by the checked Core. *)
        add "SpecificationOnly" [ term.id ];
        (state, term.id)
    | Handle (instance, body, result, returned, clauses) ->
        binding instance;
        let region = fresh "region" (instance.name ^ ".handler") term.span in
        add "RegionParent" [ region; scope.region ];
        resource 2 instance.uid region instance.uid;
        Hashtbl.replace resource_owners instance.uid scope.owner;
        add "Def" [ instance.uid; term.id ];
        let nested = { scope with region } in
        let inner =
          { state with resources = IntMap.add instance.uid instance.uid state.resources }
        in
        let after_body, body_value = visit nested inner body in
        binding result;
        add "Def" [ result.uid; term.id ];
        let normal_state =
          { state with values = IntMap.add result.uid body_value after_body.values }
        in
        let after_return, normal = visit scope normal_state returned in
        add "ValueFlow" [ term.id; normal ];
        let after_clauses =
          List.map
            (fun (_operation, argument, clause) ->
              let clause_state =
                match argument with
                | None -> merge state after_body
                | Some b ->
                    binding b;
                    add "Def" [ b.uid; term.id ];
                    { state with values = IntMap.add b.uid b.uid after_body.values }
              in
              let after, clause_value = visit scope clause_state clause in
              add "ValueFlow" [ term.id; clause_value ];
              after)
            clauses
        in
        add "Handler" [ term.id; instance.uid ];
        (join scope term.span state (after_return :: after_clauses), term.id)
    | Quantify (_, b, domain, body) ->
        let state, _ = visit_child domain in
        binding b;
        add "Def" [ b.uid; term.id ];
        let after, _ =
          visit scope { state with values = IntMap.add b.uid b.uid state.values } body
        in
        (join scope term.span state [ state; after ], term.id)
    | Conditional (c, a, b) ->
        let state, _ = visit_child c in
        let after_a, a = visit scope state a and after_b, b = visit scope state b in
        add "ValueFlow" [ term.id; a ];
        add "ValueFlow" [ term.id; b ];
        (join scope term.span state [ after_a; after_b ], term.id)
    | Binary ((`And | `Or | `Implies), a, b) ->
        let state, _ = visit_child a in
        let after, _ = visit scope state b in
        (join scope term.span state [ state; after ], term.id)
    | _ ->
        let state, values = List.fold_left_map (visit scope) state (children term) in
        (match (term.node, values) with
        | Primitive (`RefBorrow, { node = Variable b; _ } :: _), _ ->
            let root = match term.typ with Storage (_, Cell (_, root, _)) -> root | _ -> b.uid in
            if not (Hashtbl.mem declared_resources root) then (
              resource 0 root scope.region root;
              Hashtbl.replace resource_owners root scope.owner);
            resource 0 root scope.region term.id;
            Hashtbl.replace resource_owners term.id scope.owner;
            add "ResourceValue" [ term.id; term.id ];
            record_view term.id term.typ
        | Primitive ((`RankValue | `RankCallback), _), [ callback ] ->
            add "ValueFlow" [ term.id; callback ]
        | Primitive (`Compress, _), [ mask; x ] -> add "Filter" [ term.id; x; mask ]
        | Primitive (`Tabulate, _), [ _; fn ] ->
            add "IndirectCall" [ term.id; scope.owner; fn ];
            add "Actual" [ term.id; 0; fresh "element" "tabulate index" term.span ]
        | Rank _, fn :: arguments ->
            add "IndirectCall" [ term.id; scope.owner; fn ];
            List.iteri
              (fun ordinal _ ->
                add "Actual" [ term.id; ordinal; fresh "element" "rank cell" term.span ])
              arguments
        | Primitive ((`Apply | `Foldl | `Foldr | `Scanl), _), fn :: args -> (
            add "IndirectCall" [ term.id; scope.owner; fn ];
            match (term.node, args) with
            | Primitive (`Apply, _), _ ->
                List.iteri (fun ordinal value -> add "Actual" [ term.id; ordinal; value ]) args
            | _ -> add "UnknownActuals" [ term.id ])
        | Call (name, _), args ->
            let callee = Hashtbl.find function_regions name in
            add "DirectCall" [ term.id; scope.owner; callee.owner ];
            List.iteri
              (fun ordinal (b : binding) ->
                binding b;
                add "InstanceActual" [ term.id; ordinal; b.uid ])
              (Core.call_instances program term);
            List.iteri (fun ordinal value -> add "Actual" [ term.id; ordinal; value ]) args
        | Index (_, index), [ x; i ] when match index.typ with Array _ -> true | _ -> false ->
            add "Gather" [ term.id; x; i ]
        | Resume (b, _), _ -> add "Use" [ term.id; b.uid ]
        | Primitive (`RefRead, _), [ target ] -> add "ReadValue" [ scope.owner; target ]
        | Primitive (`RefWrite, _), target :: _ ->
            add "WriteValue" [ scope.owner; target ];
            add "ReadValue" [ scope.owner; target ]
        | Primitive (`StoreSize, _), [ target ] -> add "ReadValue" [ scope.owner; target ]
        | Primitive ((`StorePush | `StoreTake), _), target :: _ ->
            add "WriteValue" [ scope.owner; target ];
            add "ReadValue" [ scope.owner; target ]
        | Primitive (op, _), target :: _ when Option.is_some (Container.find op) ->
            let plan = (Option.get (Container.find op)).program in
            if Storage.writes `Contents plan || Storage.writes `Capacity plan then
              add "WriteValue" [ scope.owner; target ]
            else add "ReadValue" [ scope.owner; target ]
        | Perform (instance, Host_operation op, _), _ -> (
            add "EffectRequest" [ scope.owner; instance.uid ];
            match op.access with Host.Read -> read scope (-1) | Write -> write scope (-1))
        | Perform (instance, Scoped_operation _, [ { typ = Storage _; _ } ]), [ target ] ->
            add "EffectRequest" [ scope.owner; instance.uid ];
            add "ReadValue" [ scope.owner; target ];
            add "WriteValue" [ scope.owner; target ]
        | Perform (instance, Scoped_operation _, _), _ ->
            add "EffectRequest" [ scope.owner; instance.uid ]
        | Projection _, [ x ] -> add "ValueFlow" [ term.id; x ]
        | Variant _, xs -> List.iter (fun x -> add "ValueFlow" [ term.id; x ]) xs
        | Tuple _, xs -> List.iter (fun x -> add "ValueFlow" [ term.id; x ]) xs
        | RecordLiteral _, xs -> List.iter (fun x -> add "ValueFlow" [ term.id; x ]) xs
        | _ -> ());
        (match term.node with
        | Call _ | Rank _ | Primitive ((`Apply | `Foldl | `Foldr | `Scanl | `Tabulate | `Rank), _)
          ->
            add "CallResult" [ term.id; term.id ]
        | _ -> ());
        (state, term.id)
  and block ?yield_to ?parent scope state body =
    match body with
    | [] -> state
    | (statement : Core.statement) :: rest ->
        let id = fresh "statement" "statement" statement.span in
        point scope id 20 statement.span;
        Option.iter (fun (node, ordinal) -> add "Child" [ node; ordinal; id ]) parent;
        let state =
          match statement.operation with
          | Have _ | HaveBlock _ -> state
          | Bind (b, x) ->
              let state, input = visit scope state x in
              binding b;
              add "Def" [ b.uid; id ];
              if b.mutable_ then (
                resource 0 b.uid scope.region b.uid;
                Hashtbl.replace resource_owners b.uid scope.owner;
                write scope b.uid;
                let state = { state with resources = IntMap.add b.uid b.uid state.resources } in
                version scope state statement.span b input)
              else { state with values = IntMap.add b.uid input state.values }
          | Unpack (w, b, x) ->
              let state, input = visit scope state x in
              binding w;
              binding b;
              add "Def" [ w.uid; id ];
              add "Def" [ b.uid; id ];
              { state with values = IntMap.add b.uid input (IntMap.add w.uid w.uid state.values) }
          | Set (b, x) ->
              let state, input = visit scope state x in
              add "Def" [ b.uid; id ];
              write scope b.uid;
              version scope state statement.span b input
          | Return x ->
              let state, input = visit scope state x in
              (match yield_to with
              | Some yield -> yield input state
              | None -> add "ReturnValue" [ scope.owner; input ]);
              state
          | Assert x | Eval x -> fst (visit scope state x)
          | Branch (c, a, b) ->
              let state, _ = visit scope state c in
              let yes = block ?yield_to scope state a and no = block ?yield_to scope state b in
              join scope statement.span state [ yes; no ]
          | Loop (c, _, _, body) ->
              let changed = IntSet.union (assigned_term c) (assigned body) in
              let loop_state =
                {
                  state with
                  values =
                    IntMap.mapi
                      (fun uid before ->
                        if IntSet.mem uid changed then (
                          let merged = fresh "merge" "loop" statement.span in
                          add "ValueFlow" [ merged; before ];
                          add "ValueVersion" [ merged; uid; scope.region; merged ];
                          merged)
                        else before)
                      state.values;
                }
              in
              let head, _ = visit scope loop_state c in
              let region = fresh "region" "iteration" statement.span in
              add "RegionParent" [ region; scope.region ];
              let after = block ?yield_to { scope with region } head body in
              IntSet.iter
                (fun uid ->
                  match
                    (IntMap.find_opt uid loop_state.values, IntMap.find_opt uid after.values)
                  with
                  | Some merged, Some back -> add "ValueFlow" [ merged; back ]
                  | _ -> ())
                changed;
              loop_state
          | Region (region, None, body) ->
              note region.uid "region" region.name statement.span;
              add "RegionParent" [ region.uid; scope.region ];
              let inner =
                match region.typ with
                | Capability (Store _) ->
                    add "Def" [ region.uid; id ];
                    resource 0 region.uid region.uid region.uid;
                    Hashtbl.replace resource_owners region.uid scope.owner;
                    add "ResourceValue" [ region.uid; region.uid ];
                    {
                      values = IntMap.add region.uid region.uid state.values;
                      resources = IntMap.add region.uid region.uid state.resources;
                    }
                | _ -> state
              in
              let after = block ?yield_to { scope with region = region.uid } inner body in
              merge state after
          | Region (buffer, Some capacity, body) ->
              let state, _ = visit scope state capacity in
              let region = fresh "region" (buffer.name ^ ".buffer") statement.span in
              add "RegionParent" [ region; scope.region ];
              binding buffer;
              add "Def" [ buffer.uid; id ];
              resource 0 buffer.uid region buffer.uid;
              Hashtbl.replace resource_owners buffer.uid scope.owner;
              add "ResourceValue" [ buffer.uid; buffer.uid ];
              write scope buffer.uid;
              let inner =
                {
                  values = IntMap.add buffer.uid buffer.uid state.values;
                  resources = IntMap.add buffer.uid buffer.uid state.resources;
                }
              in
              let after = block ?yield_to { scope with region } inner body in
              merge state after
          | Lend (parent, Storage.Focus (path, view), body) ->
              let state, _ = visit scope state path in
              read scope parent.uid;
              binding view;
              let root =
                match view.typ with Storage (_, Cell (_, root, _)) -> root | _ -> parent.uid
              in
              if not (Hashtbl.mem declared_resources root) then (
                resource 0 root scope.region root;
                Hashtbl.replace resource_owners root scope.owner);
              resource 0 root scope.region view.uid;
              Hashtbl.replace resource_owners view.uid scope.owner;
              add "ResourceValue" [ view.uid; view.uid ];
              record_view view.uid view.typ;
              let inner =
                {
                  resources = IntMap.add view.uid view.uid state.resources;
                  values = IntMap.add view.uid view.uid state.values;
                }
              in
              let after = block ?yield_to scope inner body in
              let state = merge state after in
              write scope parent.uid;
              version scope state statement.span parent
                (fresh "value" "borrow result" statement.span)
          | Lend (parent, Storage.Whole view, body) ->
              read scope parent.uid;
              let region = fresh "region" (parent.name ^ ".view") statement.span in
              add "RegionParent" [ region; scope.region ];
              binding view;
              record_view view.uid view.typ;
              let root =
                match parent.typ with Storage (_, Interval (root, _)) -> root | _ -> parent.uid
              in
              resource 0 root region view.uid;
              Hashtbl.replace resource_owners view.uid scope.owner;
              add "Def" [ view.uid; id ];
              add "ResourceValue" [ view.uid; view.uid ];
              let inner =
                {
                  values = IntMap.add view.uid view.uid state.values;
                  resources = IntMap.add view.uid view.uid state.resources;
                }
              in
              let after = block ?yield_to { scope with region } inner body in
              let state = merge state after in
              write scope parent.uid;
              version scope state statement.span parent
                (fresh "value" "whole view result" statement.span)
          | Lend (parent, Storage.Split (cut, left, right), body) ->
              let state, _ = visit scope state cut in
              read scope parent.uid;
              let region = fresh "region" (parent.name ^ ".borrow") statement.span in
              add "RegionParent" [ region; scope.region ];
              List.iter
                (fun b ->
                  binding b;
                  record_view b.uid b.typ;
                  let root =
                    match parent.typ with
                    | Storage (_, Interval (root, _)) -> root
                    | _ -> parent.uid
                  in
                  resource 0 root region b.uid;
                  Hashtbl.replace resource_owners b.uid scope.owner;
                  add "Def" [ b.uid; id ];
                  add "ResourceValue" [ b.uid; b.uid ])
                [ left; right ];
              add "Disjoint" [ left.uid; right.uid ];
              add "Disjoint" [ right.uid; left.uid ];
              let inner =
                {
                  resources =
                    IntMap.add left.uid left.uid (IntMap.add right.uid right.uid state.resources);
                  values =
                    IntMap.add left.uid left.uid (IntMap.add right.uid right.uid state.values);
                }
              in
              let after = block ?yield_to { scope with region } inner body in
              let state = merge state after in
              write scope parent.uid;
              let unknown = fresh "value" "borrow result" statement.span in
              version scope state statement.span parent unknown
        in
        let parent = Option.map (fun (node, ordinal) -> (node, ordinal + 1)) parent in
        block ?yield_to ?parent scope state rest
  in
  List.iter
    (fun (fn, scope) ->
      let initial = { values = IntMap.empty; resources = IntMap.empty } in
      let initial =
        List.fold_left
          (fun state (ordinal, b) ->
            binding b;
            add "InstanceParameter" [ scope.owner; ordinal; b.uid ];
            add "Def" [ b.uid; scope.owner ];
            resource 2 b.uid scope.region b.uid;
            Hashtbl.replace resource_owners b.uid scope.owner;
            {
              values = IntMap.add b.uid b.uid state.values;
              resources = IntMap.add b.uid b.uid state.resources;
            })
          initial
          (List.mapi (fun i b -> (i, b)) fn.instances)
      in
      let initial =
        List.fold_left (parameter scope) initial (List.mapi (fun i b -> (i, b)) fn.parameters)
      in
      let initial =
        List.fold_left
          (fun state b ->
            binding b;
            add "Def" [ b.uid; scope.owner ];
            { state with values = IntMap.add b.uid b.uid state.values })
          initial fn.dimensions
      in
      ignore (block scope initial fn.body))
    functions;
  (* Each function receives a finite abstract resource environment. Private
     callee allocation sites map to distinct caller-side summary resources.
     Repeated/recursive invocations share an abstraction, which overapproximates
     overlap without conflating a callee's locals with the caller's own locals. *)
  let original_resources =
    List.filter_map
      (fun fact ->
        match (fact.relation, fact.fields) with
        | "Resource", [ id; kind ] -> Some (id, kind)
        | _ -> None)
      !rows
  in
  let bases =
    List.filter_map
      (fun fact ->
        match (fact.relation, fact.fields) with
        | "ResourceBase", [ id; base ] -> Some (id, base)
        | _ -> None)
      !rows
  in
  let disjoint =
    List.filter_map
      (fun fact ->
        match (fact.relation, fact.fields) with "Disjoint", [ a; b ] -> Some (a, b) | _ -> None)
      !rows
  in
  let owners =
    List.filter_map
      (fun fact ->
        match (fact.relation, fact.fields) with "Function", [ owner ] -> Some owner | _ -> None)
      !rows
    |> List.sort_uniq compare
  in
  List.iter
    (fun owner ->
      let instances =
        List.map
          (fun (origin, kind) ->
            let instance =
              if origin = -1 || Hashtbl.find_opt resource_owners origin = Some owner then origin
              else
                fresh "resource instance" (Printf.sprintf "%d@%d" origin owner) Diagnostic.nowhere
            in
            add "ResourceIn" [ owner; origin; instance ];
            add "ResourceOrigin" [ instance; origin ];
            add "Resource" [ instance; kind ];
            (origin, instance))
          original_resources
      in
      List.iter
        (fun (origin, instance) ->
          add "ResourceBase" [ instance; List.assoc (List.assoc origin bases) instances ])
        instances;
      List.iter
        (fun (a, b) -> add "Disjoint" [ List.assoc a instances; List.assoc b instances ])
        disjoint)
    owners;
  { facts = List.sort_uniq compare !rows; symbols = List.sort_uniq compare !symbols }

let schemas =
  [
    ("Node", 2);
    ("Child", 3);
    ("Owner", 2);
    ("InRegion", 2);
    ("Function", 1);
    ("FunctionRegion", 2);
    ("Module", 1);
    ("ModuleMember", 2);
    ("Exported", 1);
    ("Def", 2);
    ("Use", 2);
    ("ValueVersion", 4);
    ("ValueFlow", 2);
    ("Equivalent", 2);
    ("RegionParent", 2);
    ("Resource", 2);
    ("ResourceBase", 2);
    ("ResourceRegion", 2);
    ("ResourceValue", 2);
    ("ResourceIn", 3);
    ("ResourceOrigin", 2);
    ("Disjoint", 2);
    ("Capture", 2);
    ("CaptureValue", 2);
    ("SpecificationOnly", 1);
    ("Gather", 3);
    ("Filter", 3);
    ("Closure", 2);
    ("OpenFunctionValue", 1);
    ("Parameter", 3);
    ("BorrowedParameter", 3);
    ("InstanceParameter", 3);
    ("InstanceActual", 3);
    ("Actual", 3);
    ("DirectCall", 3);
    ("IndirectCall", 3);
    ("UnknownActuals", 1);
    ("CallResult", 2);
    ("ReturnValue", 2);
    ("LocalRead", 2);
    ("LocalWrite", 2);
    ("ReadValue", 2);
    ("WriteValue", 2);
    ("EffectRequest", 2);
    ("Handler", 2);
  ]

let write directory program =
  if not (Sys.file_exists directory) then Unix.mkdir directory 0o700;
  let projection = project program in
  List.iter
    (fun (relation, arity) ->
      let output = open_out (Filename.concat directory (relation ^ ".facts")) in
      Fun.protect
        ~finally:(fun () -> close_out output)
        (fun () ->
          List.iter
            (fun fact ->
              if fact.relation = relation then (
                if List.length fact.fields <> arity then
                  invalid_arg ("wrong fact arity for " ^ relation);
                Printf.fprintf output "%s\n"
                  (String.concat "\t" (List.map string_of_int fact.fields))))
            projection.facts))
    schemas;
  let output = open_out (Filename.concat directory "symbols.tsv") in
  Fun.protect
    ~finally:(fun () -> close_out output)
    (fun () ->
      List.iter
        (fun symbol ->
          Printf.fprintf output "%d\t%s\t%s\t%d\t%d\n" symbol.id symbol.category symbol.name
            symbol.span.line symbol.span.column)
        projection.symbols)

let run ~rules ~directory program =
  write directory program;
  let executable = Option.value (Sys.getenv_opt "L_SOUFFLE") ~default:"souffle" in
  let args = [| executable; "-F"; directory; "-D"; directory; rules |] in
  let pid = Unix.create_process executable args Unix.stdin Unix.stdout Unix.stderr in
  match snd (Unix.waitpid [] pid) with
  | Unix.WEXITED 0 -> ()
  | _ -> failwith "Souffle analysis failed"
