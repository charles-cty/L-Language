type result = Unsat | Sat | Unknown of string

val executable : unit -> string
val query_count : unit -> int
val check : string -> result
val with_cache : (unit -> 'a) -> 'a
val begin_capture : unit -> unit
val end_capture : unit -> unit
val captured_unsat : unit -> string list
val use_certificates : directory:string -> unit
val use_solver : unit -> unit
