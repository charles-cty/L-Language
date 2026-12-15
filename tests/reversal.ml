open L_language

let checks = ref 0

let ensure condition message =
  incr checks;
  if not condition then failwith message

let checked source = Elaborate.parse_and_check ~file:"reversal.l" source

let prove source =
  let program = checked source in
  let report = Prove.run program in
  if not (Prove.success report) then
    List.iter
      (fun (g : Prove.evidence) ->
        if not (Prove.proved g) then Printf.eprintf "%s: %s\n%!" g.subject g.goal)
      report.goals;
  ensure (Prove.success report) source;
  Prove.admit program

let good =
  [
    "fun twice[n:Nat](xs:Array[I64,n]) => (r:Array[I64,n])ensures r==xs do return reverse(reverse(xs))end";
    "theorem length[A,n:Nat](xs:Array[A,n]):size(reverse(xs))==n proof show size(reverse(xs))==n \
     by arithmetic end";
    "fun index[n:Nat](xs:Array[Nat,n],i:Nat)requires i<n ensures reverse(xs)[i]==xs[n-1-i]do end";
    "fun bools[n:Nat](xs:Array[Bool,n],i:Nat)requires i<n ensures reverse(xs)[i]==xs[n-1-i]do end";
    "fun gather[n:Nat,k:Nat](xs:Array[I64,n],indices:Array[Nat,k])requires all(indices<n)ensures forall i in \
     iota(k).reverse(xs)[indices][i]==xs[n-1-indices[i]]do end";
    "fun suffix[n:Nat](xs:Array[Nat,n],k:Nat)requires k<=n ensures \
     drop(k,reverse(xs))==reverse(take(n-k,xs))do end";
    "fun arithmetic[n:Nat](xs:Array[Integer,n],ys:Array[Integer,n])ensures \
     reverse(xs+ys)==reverse(xs)+reverse(ys)do end";
    "record Cell do value:Nat end fun fields[n:Nat](xs:Array[Cell,n],i:Nat)requires i<n ensures \
     reverse(xs)[i].value==xs[n-1-i].value do end";
    "fun nested[n:Nat](xs:Array[Array[Nat,2],n],i:Nat)requires i<n ensures \
     reverse(xs)[i][1]==xs[n-1-i][1]do end";
    "fun empty(xs:Array[Nat,0])ensures reverse(xs)==[]do end";
    "fun first(xs:Array[Nat,3])ensures reverse(xs)[0]==xs[2]ensures reverse(xs)[2]==xs[0]do end";
    "fun callback[n:Nat](xs:Array[Nat,n])ensures size(map(fun(x:Nat)=>x,reverse(xs)))==n do end";
    "fun rows[m:Nat](xs:Array[Nat,m,2])ensures forall i in iota(m). rank(reverse,1)(xs)[i,0]==xs[i,1]do \
     end";
  ]

let bad =
  [
    "fun wrong[n:Nat](xs:Array[Nat,n],i:Nat)requires i<n ensures reverse(xs)[i]==xs[n-i]do end";
    "fun wrong[n:Nat](xs:Array[Nat,n],i:Nat)requires i<n ensures reverse(xs)[i]==xs[i]do end";
    "fun wrong[n:Nat](xs:Array[Nat,n],k:Nat)requires k<=n ensures \
     take(k,reverse(xs))==reverse(take(k,xs))do end";
    "fun wrong(xs:Array[I64,2])ensures reverse(reverse(xs+1))==xs+1 do end";
    "fun wrong(xs:Array[Nat,0])ensures reverse(xs)[0]==0 do end";
    "fun wrong(xs:Array[Nat,2])ensures reverse([xs[2]])==reverse([xs[2]])do end";
    "fun wrong[n:Nat](xs:Array[Nat,n])ensures reverse(reverse(take(n+1,xs)))==take(n+1,xs)do end";
    "fun wrong()ensures reverse(reverse([1/0]))==[0]do end";
    "fun wrong()ensures reverse(reverse(tabulate([1],fun(i:Nat)=>1/0)))==[0]do end";
  ]

let with_file suffix action =
  let path = Temp.file "l-reversal-" suffix in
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

let native ?(limits = Interpret.default_limits) admitted expected =
  with_file "" (fun output ->
      Emit_c.build ~runtime:"../runtime/l_runtime.h" ~output ~sanitize:true ~limits admitted
        ~entry:"main";
      let status, value, errors = execute output [] in
      ensure
        (match expected with
        | Ok result -> status = Unix.WEXITED 0 && value = result && errors = ""
        | Error prefix -> status = Unix.WEXITED 2 && value = "" && String.starts_with ~prefix errors)
        ("native reversal: " ^ value ^ errors))

let () =
  List.iter (fun source -> ignore (prove source)) good;
  List.iter (fun source -> ensure (not (Prove.success (Prove.run (checked source)))) source) bad;
  let example = L_language.Modules.load ~file:"../examples/reversal.l" |> Elaborate.check in
  let report = Prove.run example in
  ensure (Prove.success report) "imported reversal proof";
  ensure
    (List.exists
       (fun (g : Prove.evidence) -> List.mem "trusted vector reversal rules" g.dependencies)
       report.goals)
    "reversal rule dependency";
  let record = Prove.json example report in
  ensure (Prove.replay example record) "reversal replay";
  let old =
    match record with
    | `Assoc fields ->
        `Assoc
          (List.map
             (fun (k, v) -> (k, if k = "rules_version" then `String "l-rules-58" else v))
             fields)
    | _ -> assert false
  in
  ensure (not (Prove.replay example old)) "old reversal rule version replayed";
  let admitted = Prove.admit example in
  ensure
    (match Interpret.run admitted ~entry:"main" [] with
    | Ok value -> Interpret.display value = "([11,7,3],0)"
    | _ -> false)
    "example interpreter";
  native admitted (Ok "([11,7,3],0)");
  let model =
    prove
      "fun reverseCopy[A,n:Nat](xs:Array[A,n]) => (r:Array[A,n])do return reverse(xs)end fun \
       window[n:Nat](xs:Array[I64,n],k:Nat) => exists m:Nat.(r:Array[I64,m]) requires k<=n do return \
       take(k,reverse(xs))end"
  in
  let random = Random.State.make [| 0x524556; 2026; 12; 11 |] in
  for sample = 0 to 159 do
    let length = sample mod 17 in
    let xs =
      Array.init length (fun i ->
          Interpret.Num (Syntax.I64, Z.of_int ((i * 101) + Random.State.int random 31)))
    in
    let reversed = Array.copy xs in
    for i = 0 to (length / 2) - 1 do
      let other = length - 1 - i in
      let before = reversed.(i) in
      reversed.(i) <- reversed.(other);
      reversed.(other) <- before
    done;
    ensure
      (match Interpret.run model ~entry:"reverseCopy" [ Interpret.Vector xs ] with
      | Ok value -> Interpret.equal value (Interpret.Vector reversed)
      | _ -> false)
      "independent reversal model";
    for k = 0 to length do
      let expected = Array.sub reversed 0 k in
      ensure
        (match
           Interpret.run model ~entry:"window"
             [ Interpret.Vector xs; Interpret.Num (Syntax.Nat, Z.of_int k) ]
         with
        | Ok value -> Interpret.equal value (Interpret.Vector expected)
        | _ -> false)
        "reversed prefix model"
    done
  done;
  List.iter
    (fun (source, expected) ->
      let admitted = checked source |> Prove.admit in
      ensure
        (match (expected, Interpret.run admitted ~entry:"main" []) with
        | Ok expected, Ok actual -> Interpret.display actual = expected
        | Error prefix, Error failure -> String.starts_with ~prefix failure.message
        | _ -> false)
        "native boundary agrees with interpreted reversal";
      native admitted expected)
    [
      ( "record Cell do xs:Array[Nat,2]end fun main() => (r:Array[Cell,2])do region local do return \
         reverse([Cell{xs=[3,7]},Cell{xs=[11,19]}])end end",
        Ok "[Cell{xs=[11,19]},Cell{xs=[3,7]}]" );
      ("fun main() => (r:Array[Nat,0])do return reverse([])end", Ok "[]");
      ("fun main() => (r:Array[Nat,1])do return reverse([7])end", Ok "[7]");
      ("fun main() => (r:Array[I64,1])do return reverse([9223372036854775807+1])end", Error "Overflow");
      ("fun main() => (r:I64)do return reverse([3,7])[2]end", Error "BoundsError");
    ];
  let budget =
    checked "fun main() => (r:Array[Nat,3])do return reverse(reverse([3,7,11]))end" |> Prove.admit
  in
  let limits = { Interpret.default_limits with elements = 8 } in
  ensure
    (match Interpret.run ~limits budget ~entry:"main" [] with
    | Error failure -> String.starts_with ~prefix:"ResourceExhausted" failure.message
    | _ -> false)
    "double reversal keeps allocation budget";
  native ~limits budget (Error "ResourceExhausted");
  let limits = { limits with elements = 9 } in
  ensure
    (match Interpret.run ~limits budget ~entry:"main" [] with
    | Ok value -> Interpret.display value = "[3,7,11]"
    | _ -> false)
    "double reversal succeeds at the allocation boundary";
  native ~limits budget (Ok "[3,7,11]");
  Printf.printf "%d reversal, coordinate, domain, model, replay, and native checks passed\n" !checks
