(** A bounded traversal visits the start and both endpoints, with an optional early stop. Validation
    is independent of the stopping test. *)
let walk ~tick ~invalid ~length ~read ~start ~limit ~target ~finish =
  let size = Z.of_int length in
  let valid i = Z.sign i >= 0 && Z.lt i size in
  let rec validate i =
    tick (fun () ->
        if i = length then loop start limit
        else if valid (read i) then validate (i + 1)
        else invalid ())
  and loop current left =
    tick (fun () ->
        if Option.fold ~none:false ~some:(Z.equal current) target then finish current true
        else if Z.equal left Z.zero then finish current false
        else loop (read (Z.to_int current)) (Z.pred left))
  in
  if
    (not (valid start))
    || Z.sign limit < 0
    || Option.fold ~none:false ~some:(fun i -> not (valid i)) target
  then invalid ()
  else validate 0
