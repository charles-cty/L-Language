type span = { file : string; start : int; stop : int; line : int; column : int }

let nowhere = { file = "<internal>"; start = 0; stop = 0; line = 1; column = 1 }

exception Error of span * string

let error span fmt = Printf.ksprintf (fun message -> raise (Error (span, message))) fmt
let render (span, message) = Printf.sprintf "%s:%d:%d: %s" span.file span.line span.column message
