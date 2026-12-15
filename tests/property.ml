open L_language

let checked name = Elaborate.parse_and_check ~file:name

let read path =
  let ch = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in ch)
    (fun () -> really_input_string ch (in_channel_length ch))

let run admitted entry arguments =
  match Interpret.run admitted ~entry arguments with
  | Ok value -> value
  | Error failure -> failwith failure.message

let vector scalar xs =
  Interpret.Vector (Array.of_list (List.map (fun x -> Interpret.Num (scalar, Z.of_int x)) xs))

let integer n = Interpret.Num (Syntax.Integer, n)

let assert_value actual expected =
  if not (Interpret.equal actual expected) then
    failwith
      (Printf.sprintf "expected %s, got %s" (Interpret.display expected) (Interpret.display actual))

let () =
  let state = Random.State.make [| 0x4c; 2026; 12; 9 |] in
  let gather =
    Prove.admit
      (checked "gather.l"
         "fun gather[n:Nat,m:Nat,k:Nat](x:Array[I64,n],ids:Array[Nat,m,k]) => (r:Array[I64,m,k])do return x[ids] \
          end")
  in
  for height = 0 to 5 do
    for width = 0 to 5 do
      for count = 1 to 6 do
        let xs = Array.init count (fun i -> Interpret.Num (Syntax.I64, Z.of_int ((17 * i) - 7))) in
        let ids = Array.init (height * width) (fun _ -> Random.State.int state count) in
        let shape = [ height; width ] in
        let matrix =
          Interpret.Matrix (shape, Array.map (fun i -> Interpret.Num (Syntax.Nat, Z.of_int i)) ids)
        in
        assert_value
          (run gather "gather" [ Interpret.Vector xs; matrix ])
          (Interpret.Matrix (shape, Array.map (Array.get xs) ids))
      done
    done
  done;
  let layout =
    Prove.admit
      (checked "layout.l"
         "fun transposed[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,n,m]) do return transpose(x) end \
          fun rows[m:Nat,n:Nat](x:Array[I64,m,n]) => (r:Array[I64,m]) do return rank(sum,1)(x) end")
  in
  for rows = 0 to 5 do
    for columns = 0 to 5 do
      let values =
        Array.init (rows * columns) (fun i -> Interpret.Num (Syntax.I64, Z.of_int ((i * 3) - 7)))
      in
      let matrix = Interpret.Matrix ([ rows; columns ], values) in
      let expected = Array.make (rows * columns) Interpret.Unit in
      for row = 0 to rows - 1 do
        for column = 0 to columns - 1 do
          expected.((column * rows) + row) <- values.((row * columns) + column)
        done
      done;
      assert_value
        (run layout "transposed" [ matrix ])
        (Interpret.Matrix ([ columns; rows ], expected));
      let sums =
        Array.init rows (fun row ->
            let sum = ref Z.zero in
            for column = 0 to columns - 1 do
              sum := Z.add !sum (Z.of_int ((((row * columns) + column) * 3) - 7))
            done;
            Interpret.Num (Syntax.I64, !sum))
      in
      assert_value (run layout "rows" [ matrix ]) (Interpret.Vector sums)
    done
  done;
  let sum = Prove.admit (checked "sum.l" (read "../examples/positive_sum.l")) in
  let sorted = Prove.admit (checked "sorted.l" (read "../examples/positive_sorted.l")) in
  let balance = Prove.admit (checked "balance.l" (read "../examples/balance.l")) in
  let loop = Prove.admit (checked "loop.l" (read "../examples/local_sum.l")) in
  let cases = ref 0 in
  let clear = Prove.admit (checked "clear.l" (read "../examples/clear_prefix.l")) in
  let splits = ref 0 in
  for length = 0 to 24 do
    for _sample = 0 to 15 do
      let xs = List.init length (fun _ -> Random.State.int state 201 - 100) in
      let expected =
        List.fold_left (fun s x -> if x > 0 then Z.add s (Z.of_int x) else s) Z.zero xs
      in
      assert_value (run sum "sumPositive" [ vector Syntax.Integer xs ]) (integer expected);
      assert_value (run loop "sumPositiveLoop" [ vector Syntax.Integer xs ]) (integer expected);
      let expected = List.sort compare (List.filter (fun x -> x > 0) xs) in
      assert_value
        (run sorted "positiveSorted" [ vector Syntax.I64 xs ])
        (vector Syntax.I64 expected);
      let _, minimum =
        List.fold_left
          (fun (balance, minimum) x ->
            let balance = balance + x in
            (balance, min minimum balance))
          (0, 0) xs
      in
      assert_value
        (run balance "requiredOpening" [ vector Syntax.Integer xs ])
        (integer (Z.of_int (-minimum)));
      for cut = 0 to length do
        let expected = List.mapi (fun i value -> if i < cut then 0 else value) xs in
        assert_value
          (run clear "clearPrefix"
             [ vector Syntax.I64 xs; Interpret.Num (Syntax.Nat, Z.of_int cut) ])
          (vector Syntax.I64 expected);
        incr splits
      done;
      incr cases
    done
  done;
  let arithmetic =
    checked "folds.l"
      "fun left[n:Nat](x:Array[I64,n]) => (r:I64) do return foldl(add,0,x) end fun \
       right[n:Nat](x:Array[I64,n]) => (r:I64) do return foldr(add,0,x) end"
  in
  let admitted = Prove.admit arithmetic in
  let pool = [| Int64.min_int; Int64.max_int; 0L; 1L; -1L; 2L; -2L |] in
  for _case = 0 to 399 do
    let length = Random.State.int state 9 in
    let xs =
      List.init length (fun _ -> Z.of_int64 pool.(Random.State.int state (Array.length pool)))
    in
    List.iter
      (fun (entry, order) ->
        let expected =
          List.fold_left
            (fun acc x ->
              match acc with
              | Error () -> Error ()
              | Ok s ->
                  let n = Z.add s x in
                  if Z.fits_int64 n then Ok n else Error ())
            (Ok Z.zero) order
        in
        let actual =
          Interpret.run admitted ~entry
            [
              Interpret.Vector
                (Array.of_list (List.map (fun n -> Interpret.Num (Syntax.I64, n)) xs));
            ]
        in
        match (expected, actual) with
        | Ok n, Ok value -> assert_value value (Interpret.Num (Syntax.I64, n))
        | Error (), Error failure when failure.message = "Overflow" -> ()
        | _ -> failwith "checked fold disagrees with exact prefix oracle")
      [ ("left", xs); ("right", List.rev xs) ]
  done;
  let empty = checked "budget.l" "fun main() => (r:Array[Nat,100]) do return iota(100) end" in
  (match
     Interpret.run ~limits:{ steps = 1000; elements = 99 } (Prove.admit empty) ~entry:"main" []
   with
  | Error f when String.starts_with ~prefix:"ResourceExhausted" f.message -> ()
  | _ -> failwith "array budget was not enforced");
  let recursive =
    checked "recursion.l"
      "fun descend(x:Nat) => (r:Nat) do if x==0 then return x else return descend(x-1) end end"
  in
  assert_value
    (run (Prove.admit recursive) "descend" [ Interpret.Num (Syntax.Nat, Z.of_int 5000) ])
    (Interpret.Num (Syntax.Nat, Z.zero));
  Printf.printf
    "216 gather models, 36 independent matrix models, %d structured array cases, %d split borrows, \
     800 checked folds, allocation budget, and 5000 recursive calls passed\n"
    !cases !splits
