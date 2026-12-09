let directory () =
  let directory =
    Option.value (Sys.getenv_opt "L_TEMP_DIR")
      ~default:(Filename.concat (Filename.get_temp_dir_name ()) "l-language")
  in
  (if not (Sys.file_exists directory) then
     try Unix.mkdir directory 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  directory

let file prefix suffix = Filename.temp_file ~temp_dir:(directory ()) prefix suffix
