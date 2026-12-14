type span = { file : string; start : int; stop : int; line : int; column : int }

let nowhere = { file = "<internal>"; start = 0; stop = 0; line = 1; column = 1 }

exception Error of span * string

let error span fmt = Printf.ksprintf (fun message -> raise (Error (span, message))) fmt
let location span = Printf.sprintf "%s:%d:%d" span.file span.line span.column
let render (span, message) = location span ^ ": " ^ message

type outcome = Proved | Disproved | Unknown | Blocked | Timeout

let outcome_name = function
  | Proved -> "proved"
  | Disproved -> "disproved"
  | Unknown -> "unknown"
  | Blocked -> "blocked"
  | Timeout -> "timeout"

type severity = Error_level | Warning

type t = {
  code : string;
  severity : severity;
  primary : span;
  message : string;
  outcome : outcome;
  labels : (span * string) list;
  notes : string list;
  suggestions : string list;
}

let make ?(severity = Error_level) ?(labels = []) ?(notes = []) ?(suggestions = []) code primary
    outcome message =
  { code; severity; primary; message; outcome; labels; notes; suggestions }

let message_text diagnostic =
  let indent note = "  " ^ String.concat "\n  " (String.split_on_char '\n' note) in
  String.concat "\n"
    ((diagnostic.message :: List.map indent diagnostic.notes)
    @ List.map render diagnostic.labels
    @ List.map (fun hint -> "  help: " ^ hint) diagnostic.suggestions)

let format diagnostic = render (diagnostic.primary, message_text diagnostic)

let excerpt span =
  try
    if (Unix.stat span.file).st_kind <> Unix.S_REG || span.column > 160 then None
    else
      In_channel.with_open_text span.file (fun channel ->
          for _line = 2 to span.line do
            ignore (input_line channel)
          done;
          let line = input_line channel in
          if String.length line > 180 || span.column < 1 || span.column > String.length line then
            None
          else
            let indent =
              String.init (span.column - 1) (fun index -> if line.[index] = '\t' then '\t' else ' ')
            in
            Some (Printf.sprintf "  | %s\n  | %s^" line indent))
  with Sys_error _ | Unix.Unix_error _ | End_of_file -> None

let span_json span =
  `Assoc [ ("file", `String span.file); ("line", `Int span.line); ("column", `Int span.column) ]

let json diagnostic =
  let strings items = `List (List.map (fun item -> `String item) items) in
  `Assoc
    [
      ("code", `String diagnostic.code);
      ( "severity",
        `String (match diagnostic.severity with Error_level -> "error" | Warning -> "warning") );
      ("location", span_json diagnostic.primary);
      ("message", `String diagnostic.message);
      ("outcome", `String (outcome_name diagnostic.outcome));
      ( "labels",
        `List
          (List.map
             (fun (span, label) ->
               `Assoc [ ("location", span_json span); ("message", `String label) ])
             diagnostic.labels) );
      ("notes", strings diagnostic.notes);
      ("suggestions", strings diagnostic.suggestions);
    ]
