open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"generic-theorems.l" source

let prove source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (goal : Prove.evidence) ->
        if not (Prove.proved goal) then Printf.eprintf "%s: %s\n%!" goal.subject goal.goal)
      report.goals;
  ensure (Prove.success report) source;
  program

let good =
  [
    "theorem collect[A,n:Nat](xs:Array[A,n]):size(tabulate([n],fun(i:Nat)=>xs[i]))==n proof show \
     size(tabulate([n],fun(i:Nat)=>xs[i]))==n by arithmetic end theorem client[m:Nat](xs:Array[Nat,m]): \
     size(tabulate([m],fun(i:Nat)=>xs[i]))==m proof show size(tabulate([m],fun(i:Nat)=>xs[i]))==m by \
     collect(xs)end";
    "theorem present[A,n:Nat](xs:Array[A,n]):n>0 implies exists x in xs.true proof assume n>0 \
     witness xs[0]show true by arithmetic end";
    "theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show size(xs)==n by arithmetic end \
     theorem client[B,m:Nat](xs:Array[B,m]):size(xs)==m proof show size(xs)==m by length end";
    "record Box[A,n:Nat]do data:Array[A,n]end theorem width[A,n:Nat](x:Box[A,n]):size(x.data)==n \
     proof show size(x.data)==n by arithmetic end theorem client[m:Nat](x:Box[Array[Nat,2],m]): \
     size(x.data)==m proof show size(x.data)==m by width(x)end";
    "theorem same[A,n:Nat](x:Array[A,n],y:Array[A,n]):size(x)==size(y)proof show \
     size(x)==size(y)by arithmetic end theorem client[m:Nat](x:Array[String,m],y:Array[String,m]): \
     size(x)==size(y)proof show size(x)==size(y)by same end";
    "theorem sizes[A,B,m:Nat,n:Nat](p:(Array[A,m],Array[B,n])):size(p.0)+size(p.1)==m+n proof show \
     size(p.0)+size(p.1)==m+n by arithmetic end theorem client(x:(Array[Nat,2],Array[String,3])): \
     size(x.0)+size(x.1)==5 proof show size(x.0)+size(x.1)==5 by sizes(x)end";
    "theorem bounded[A,n:Nat](xs:Array[A,n]):forall i in iota(size(xs)).i<n proof show forall i in \
     iota(size(xs)).i<n by arithmetic end theorem client[B,m:Nat](xs:Array[B,m]): forall j in \
     iota(size(xs)).j<m proof show forall k in iota(size(xs)).k<m by bounded end";
    "theorem premise[A,n:Nat](xs:Array[A,n]):n>0 implies size(xs)>0 proof assume n>0 show \
     size(xs)>0 by arithmetic end theorem client[m:Nat](xs:Array[Nat,m]):m>0 implies size(xs)>0 proof \
     assume m>0 show size(xs)>0 by premise(xs)end";
    "theorem bridge[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show size(xs)==n by later(xs)end \
     theorem later[B,m:Nat](ys:Array[B,m]):size(ys)==m proof show size(ys)==m by arithmetic end";
    "theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show size(xs)==n by arithmetic end \
     fun count[B,n:Nat](xs:Array[B,n]) => (r:Nat)ensures r==n do have size(xs)==n proof show \
     size(xs)==n by length(xs)end return size(xs)end";
  ]

let rejected =
  [
    "theorem bad[A,A](x:A):true proof show true by arithmetic end";
    "theorem bad[A](A:Nat):true proof show true by arithmetic end";
    "theorem bad[Nat](x:Nat):true proof show true by arithmetic end";
    "theorem bad[n:Nat,A](x:Array[A,n]):true proof show true by arithmetic end";
    "theorem bad[failures:Fail[Nat]]():true proof show true by arithmetic end";
    "theorem bad[A](x:A):x+1==x proof show x+1==x by arithmetic end";
    "theorem bad[A](x:A):x==x proof show x==x by reflexivity end";
    "theorem bad[A](x:A):size(x)==0 proof show size(x)==0 by arithmetic end";
    "theorem same[A,n:Nat](x:Array[A,n],y:Array[A,n]):size(x)==size(y)proof show \
     size(x)==size(y)by arithmetic end theorem client(x:Array[Nat,2],y:Array[I64,2]):size(x)==size(y) proof \
     show size(x)==size(y)by same(x,y)end";
    "theorem unused[A](x:Nat):x>=0 proof show x>=0 by arithmetic end theorem client(n:Nat):n>=0 \
     proof show n>=0 by unused(n)end";
  ]

let unproved =
  [
    "theorem fixed[A,n:Nat](xs:Array[A,n],ys:Array[Nat,2]):size(xs)==n proof show size(xs)==n by \
     arithmetic end fun client(xs:Array[Nat,1],ys:Bytes)do have size(xs)==1 by fixed(xs,ys)end";
    "theorem present[A,n:Nat](xs:Array[A,n]):exists x in xs.true proof witness xs[0]show true by \
     arithmetic end";
    "theorem bad[A,n:Nat](xs:Array[A,n]):false proof show false by arithmetic end";
    "theorem bad[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show size(xs)==n by bad(xs)end";
    "theorem same[A,n:Nat](x:Array[A,n],y:Array[A,n]):size(x)==size(y)proof show \
     size(x)==size(y)by arithmetic end theorem mismatch(x:Array[Nat,2],y:Array[I64,2]):size(x)==size(y) proof \
     show size(x)==size(y)by same end";
    "theorem premise[A,n:Nat](xs:Array[A,n]):n>0 implies size(xs)>0 proof assume n>0 show \
     size(xs)>0 by arithmetic end theorem missing[m:Nat](xs:Array[Nat,m]):size(xs)>0 proof show \
     size(xs)>0 by premise(xs)end";
    "theorem safe[A,n:Nat](xs:Array[A,n],i:Nat):i<n implies i<n proof assume i<n show i<n by \
     arithmetic end theorem unsafe(xs:Array[Nat,1]):true proof show true by safe([xs[1]],0)end";
    "theorem wrong[A,n:Nat](xs:Array[A,n]):size(xs)>n proof show size(xs)>n by arithmetic end fun \
     caller(xs:Array[Nat,0])do have size(xs)>0 by wrong(xs)end";
  ]

let with_file suffix action =
  let path = Temp.file "l-generic-theorem-" suffix in
  Fun.protect
    ~finally:(fun () -> if Sys.file_exists path then Sys.remove path)
    (fun () -> action path)

let read path =
  let channel = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in channel)
    (fun () -> really_input_string channel (in_channel_length channel))

let execute executable arguments =
  with_file ".out" (fun output ->
      with_file ".err" (fun errors ->
          let out = Unix.openfile output [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600
          and err = Unix.openfile errors [ Unix.O_WRONLY; Unix.O_TRUNC ] 0o600 in
          let status =
            Fun.protect
              ~finally:(fun () ->
                Unix.close out;
                Unix.close err)
              (fun () ->
                let pid =
                  Unix.create_process executable
                    (Array.of_list (executable :: arguments))
                    Unix.stdin out err
                in
                snd (Unix.waitpid [] pid))
          in
          (status, String.trim (read output), String.trim (read errors))))

let write path text =
  let channel = open_out_bin path in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () -> output_string channel text)

let () =
  List.iter (fun source -> ignore (prove source)) good;
  List.iter
    (fun source ->
      ensure
        (try
           ignore (checked source);
           false
         with Diagnostic.Error _ -> true)
        source)
    rejected;
  List.iter
    (fun source ->
      let program = checked source in
      ensure (not (Prove.success (Prove.run program))) source;
      if Core.proofs program <> [] then
        ensure
          (try
             ignore (Prove.admit program);
             false
           with Diagnostic.Error _ -> true)
          "unproved generic theorem reached execution admission")
    unproved;
  let program = L_language.Modules.load ~file:"../examples/generic_theorems.l" |> Elaborate.check in
  let report = Prove.run program in
  ensure (Prove.success report) "exported generic theorem example";
  let recorded = Prove.json program report in
  ensure (Prove.replay program recorded) "generic theorem source replay";
  let old =
    match recorded with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (n, v) -> (n, if n = "rules_version" then `String "l-rules-57" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay program old)) "old generic theorem rule version replayed";
  let open Yojson.Basic.Util in
  ensure
    (List.exists
       (fun entry -> entry |> member "type_parameters" |> to_list |> List.length > 0)
       (recorded |> member "theorem_interfaces" |> to_list))
    "generic interfaces absent from report";
  ensure
    (List.exists
       (fun (goal : Prove.evidence) -> List.mem "theorem:ShapeLemmas::length" goal.dependencies)
       report.goals)
    "generic theorem dependency missing";
  let admitted = Prove.admit program in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "(3,2,0)"
    | Error _ -> false)
    "generic theorem interpreter";
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true admitted ~entry:"main";
      let status, value, errors = execute output [] in
      ensure
        (status = Unix.WEXITED 0 && value = "(3,2,0)" && errors = "")
        "generic theorem native erasure");
  with_file ".json" (fun output ->
      let status, _, errors =
        execute "../bin/main.exe" [ "prove"; "../examples/generic_theorems.l"; "--json"; output ]
      in
      ensure (status = Unix.WEXITED 0) ("CLI generic theorem proof: " ^ errors);
      let status, _, errors =
        execute "../bin/main.exe" [ "replay"; "../examples/generic_theorems.l"; "-o"; output ]
      in
      ensure (status = Unix.WEXITED 0) ("CLI generic theorem replay: " ^ errors));
  let model =
    prove
      "theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show size(xs)==n by arithmetic end \
       fun count[A,n:Nat](xs:Array[A,n]) => (r:Nat)ensures r==n do have size(xs)==n by \
       length(xs)return size(xs)end"
    |> Prove.admit
  in
  let random = Random.State.make [| 0x544850; 2026; 12; 11 |] in
  for sample = 0 to 119 do
    let length = sample mod 13 in
    let values =
      Array.init length (fun _ ->
          if sample mod 2 = 0 then Interpret.Bool (Random.State.bool random)
          else
            Interpret.Vector
              (Array.init 2 (fun _ ->
                   Interpret.Num (Syntax.Nat, Z.of_int (Random.State.int random 101)))))
    in
    ensure
      (match Interpret.run model ~entry:"count" [ Interpret.Vector values ] with
      | Ok (Interpret.Num (Syntax.Nat, n)) -> Z.equal n (Z.of_int length)
      | _ -> false)
      "independent generic theorem length model"
  done;
  with_file ".directory" (fun directory ->
      Sys.remove directory;
      Unix.mkdir directory 0o700;
      let library = Filename.concat directory "library.l"
      and client = Filename.concat directory "main.l" in
      Fun.protect
        ~finally:(fun () ->
          Sys.remove library;
          Sys.remove client;
          Unix.rmdir directory)
        (fun () ->
          write library
            "module Generic export theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n proof show \
             size(xs)==n by arithmetic end";
          write client
            "import \"library.l\" as G fun main() => (r:Nat)do let xs:Array[Nat,2]=[3,7] have \
             size(xs)==2 by G::length(xs)return size(xs)end";
          let load () = L_language.Modules.load ~file:client |> Elaborate.check in
          let original = load () in
          let record = Prove.json original (Prove.run original) in
          write library (read library ^ "\n// Changed theorem source.\n");
          ensure (not (Prove.replay (load ()) record)) "changed imported generic theorem replayed";
          write library
            "module Generic export theorem length[A,n:Nat](xs:Array[A,n]):size(xs)==n proof have \
             false by arithmetic show size(xs)==n by arithmetic end";
          ensure
            (try
               ignore (Prove.admit (load ()));
               false
             with Diagnostic.Error _ -> true)
            "unproved exported generic theorem reached admission"));
  Printf.printf
    "%d generic theorem, type instance, module, admission, replay, and native checks passed\n"
    !checks
