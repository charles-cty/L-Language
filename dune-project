(lang dune 3.16)
(name l_language)
(generate_opam_files true)
(package
 (name l_language)
 (synopsis "An experimental array language with checked execution and contracts")
 (depends (ocaml (>= 5.2)) dune zarith yojson))
