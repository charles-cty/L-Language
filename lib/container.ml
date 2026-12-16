open Storage

type definition = { source : Operator.primitive; program : Storage.program }

let find source =
  let define program = Some { source; program } in
  match source with
  | `TryAppend -> define (If (Fits, Change (Initialize, Flag true), Return (Flag false)))
  | `BufferReserve -> define (If (Larger, Change (Reallocate, Unit), Return Unit))
  | `BufferTruncate -> define (Check (Initialized, Change (Forget, Unit)))
  | `BufferCapacity -> define (Return Capacity)
  | `BufferLength | `ViewLength -> define (Return Extent)
  | `BufferValues | `Values -> define (Return Snapshot)
  | `ViewAt -> define (Return Load)
  | `ViewWrite -> define (Change (Store, Unit))
  | `Fill -> define (Change (Broadcast, Unit))
  | `Independent -> define (Return Separate)
  | _ -> None
