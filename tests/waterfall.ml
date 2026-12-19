open L_language
open Harness

let acc =
  {|
fun steps(n:Nat,a:Nat) => (r:Nat) effects {} do
 if n<2 then return a+n else return steps(n-2,a+2) end
end
|}

let recursive =
  "import \"../examples/triangular.l\" as Triangle\n" ^ acc
  ^ {|
theorem addition(a:Nat,n:Nat):steps(n,a)==a+n
proof induct by auto end
theorem neutral(n:Nat):steps(n,0)==n proof induct by auto end
theorem compound(n:Nat,a:Nat):steps(n,a+1)==(a+1)+n
proof show steps(n,a+1)==(a+1)+n by auto end
fun zeros(n:Nat) => (r:Nat) effects {} do
 if n<2 then return 0 else return if zeros(n-1)==0 then zeros(n-2) else 0 end end
end
theorem none(n:Nat):zeros(n)==0
proof induct by auto end
theorem together(n:Nat,a:Nat):steps(n,a)==a+n and zeros(n)==0
proof show steps(n,a)==a+n and zeros(n)==0 by auto end
theorem mixed(n:Nat,a:Nat,b:Bool):
 (if b then steps(n,a) else zeros(n) end)==(if b then a+n else 0 end)
proof show (if b then steps(n,a) else zeros(n) end)==(if b then a+n else 0 end) by auto end
theorem prefix(n:Nat):Triangle::total(n)+1>=n
proof show Triangle::total(n)+1>=n by auto end
|}

let rec remove key = function
  | `List xs -> `List (List.map (remove key) xs)
  | `Assoc fields ->
      `Assoc (List.remove_assoc key fields |> List.map (fun (k, v) -> (k, remove key v)))
  | x -> x

let check source =
  let program = parse_and_check source in
  let report = Prove.run program in
  List.iter
    (fun (e : Prove.evidence) ->
      if not (Prove.proved e) then Printf.eprintf "%s: %s\n%!" e.subject e.goal)
    report.goals;
  ensure (Prove.success report) "source proof";
  let record = Prove.json program report in
  ensure (Prove.replay program record) "replay";
  (program, record)

let reject source =
  ensure
    (try not (Prove.success (Prove.run (parse_and_check source))) with Diagnostic.Error _ -> true)
    ("invalid proof accepted: " ^ source)

let find text part =
  let rec loop i =
    if i + String.length part > String.length text then failwith ("missing " ^ part)
    else if String.sub text i (String.length part) = part then i
    else loop (i + 1)
  in
  loop 0

let replace text part by =
  let i = find text part in
  let j = i + String.length part in
  String.sub text 0 i ^ by ^ String.sub text j (String.length text - j)

let () =
  ignore (check (acc ^ "fun use(n:Nat,a:Nat) do have steps(n,a)==a+n proof induct by auto end end"));
  let program, record = check recursive in
  List.iter
    (fun key -> ensure (not (Prove.replay program (remove key record))) ("missing " ^ key))
    [ "arguments"; "measure"; "predicate"; "generalized"; "strengthened"; "premises"; "no"; "yes" ];
  List.iter
    (fun source -> reject (acc ^ source))
    [
      "theorem wrong(n:Nat,a:Nat):steps(n,a)==a proof induct by auto end";
      "theorem bad(n:Nat,a:Nat,b:Bool):(if b then steps(n,a) else 0 end)==a+n proof show (if b \
       then steps(n,a) else 0 end)==a+n by auto end";
      "theorem lost(n:Nat,a:Nat):a==0 implies steps(n,a)==0 proof assume a==0 induct by auto end";
      "theorem wrong(n:Nat,a:Nat):steps(n,a+1)==a+n proof induct by auto end";
      "theorem wrong(n:Nat,a:Nat):steps(n,a)==a+n proof induct n generalizing n by auto end";
      "theorem wrong(n:Nat,a:Nat):steps(n,a)==a+n proof induct n generalizing (a,a) by auto end";
      "theorem wrong(n:Nat,a:Nat):n==0 proof induct n generalizing a do case zero do show n==0 by \
       auto end case successor do show n==0 by induction(a) end end end";
      "theorem wrong(n:Nat,a:Nat):a==a proof induct n generalizing a do case zero do show a==a by \
       induction(a) end case successor do show a==a by auto end end end";
      "theorem domain(n:Nat,a:Nat):a==a proof induct n generalizing a do case zero do show a==a by \
       auto end case successor do have a==a by induction(a/0) show a==a by auto end end end";
      "theorem wrong(n:Nat,a:Nat):a==a proof induct n generalizing a do case zero do show a==a by \
       auto end case successor do show a==a by induction(true) end end end";
    ];
  reject
    "fun diverge(n:Nat) => (r:Nat) effects {} do return diverge(n) end theorem \
     bad(n:Nat):diverge(n)==0 proof induct by auto end";
  with_file ".l" (fun library ->
      with_file ".l" (fun client ->
          write library
            ("module Counter signature fun steps(n:Nat,a:Nat) => (r:Nat) effects {} end " ^ acc);
          write client
            (Printf.sprintf
               {|import %S as C
        theorem client(a:Nat,n:Nat):C::steps(n,a)==a+n proof induct by auto end|}
               (Filename.basename library));
          let p = L_language.Modules.load ~file:client |> Elaborate.check in
          ensure (not (Prove.success (Prove.run p))) "private recursive body escaped module"));
  let theory = read "../stdlib/parent_vectors.l" in
  let i = find theory "theorem noInjection" and j = find theory "theorem repetition" in
  let source = String.sub theory i (j - i) in
  let program, record = check source in
  ensure (not (Prove.replay program (remove "arguments" record))) "missing table";
  let goals = Yojson.Basic.Util.(record |> member "goals" |> to_list) in
  ensure
    (List.exists
       (fun g ->
         let open Yojson.Basic.Util in
         member "subject" g = `String "noInjection"
         && member "rule" g = `String "generalized induction hypothesis"
         && List.length (g |> member "derivation" |> member "premises" |> to_list) = 3)
       goals)
    "the compressed table must satisfy length, range and injectivity";
  List.iter
    (fun (before, after) -> reject (replace source before after))
    [
      ("else xs[j+1]-1 end))", "else xs[j+1] end))");
      ("if xs[j+1]<xs[0] then xs[j+1] else xs[j+1]-1 end))", "xs[j]))");
      ("induct n generalizing xs", "induct n");
      ("show false by induction(tabulate([n]", "show false by induction(tabulate([n+1]");
      ("assume forall a in iota(n+1). xs[a]<n", "assume forall a in iota(n+1). xs[a]<=n");
    ];
  let direct =
    {|theorem pigeonhole(xs:Bytes,n:Nat):
    size(xs)==n+1 implies (forall j in iota(n+1). xs[j]<n) implies
    exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b]
    proof assume size(xs)==n+1 assume forall j in iota(n+1). xs[j]<n
    show exists a in iota(n+1). exists b in iota(n+1). a<b and xs[a]==xs[b] by auto end|}
  in
  reject direct;
  Printf.printf "%d induction search, generalization and replay checks passed\n" !checks
