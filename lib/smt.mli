type result = Unsat | Sat | Unknown of string

val executable : unit -> string
val query_count : unit -> int
val timeout_count : unit -> int
val set_debug_script : (string -> unit) -> unit

type request = { digest : string; purpose : string list; assumptions : int; discharged : bool }

val trace : (unit -> 'a) -> 'a * request list
val with_purpose : string -> (unit -> 'a) -> 'a
val request_json : request -> Yojson.Basic.t
val check : ?usage:string -> ?assumptions:int -> string -> result
val with_cache : (unit -> 'a) -> 'a
val begin_capture : unit -> unit
val end_capture : unit -> unit
val captured_unsat : unit -> string list
val use_certificates : directory:string -> unit
val use_solver : unit -> unit
val certificate_mode : unit -> bool
val use_proof_cache : directory:string -> unit
val proof_cache_hits : unit -> int
