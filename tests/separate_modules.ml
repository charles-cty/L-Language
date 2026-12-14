open L_language

let checks = ref 0

let ensure ok message =
  incr checks;
  if not ok then failwith message

let () =
  let directory = Temp.file "separate-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  let path = Filename.concat directory in
  let invoke ?(reject = false) args =
    let status, out, err = Certificate.execute "../bin/main.exe" args in
    ensure
      (status = Unix.WEXITED (if reject then 1 else 0))
      (String.concat " " args ^ "\n" ^ out ^ err);
    out ^ err
  in
  let run args = ignore (invoke args) in
  let reject args = ignore (invoke ~reject:true args) in
  let source text =
    Certificate.write (path "source.l") text;
    path "source.l"
  in
  let publish owner text =
    run
      [
        "interface"; source text; "--module"; owner; "--signature"; "S"; "-o"; path (owner ^ ".lmi");
      ]
  in
  let use owner = [ "--use"; owner ^ "=" ^ path (owner ^ ".lmi") ] in
  let compile ?(uses = [ "Service" ]) name text =
    [ "compile"; source text; "-o"; path name ] @ List.concat_map use uses
  in
  let link objects = [ "link" ] @ List.map path objects @ [ "-o"; path "app" ] in
  let execute expected =
    let status, out, err = Certificate.execute (path "app") [] in
    ensure (status = Unix.WEXITED 0 && String.trim out = expected) (out ^ err)
  in
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun name -> Sys.remove (path name)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () ->
      let structure =
        "signature Leaf do type T fn create() returns(r:T) end fn read(x:T) returns(r:Nat) end end\n\
        \      module Outer do\n\
        \        module Child : Leaf do\n\
        \          record T do data:Nat end\n\
        \          fn create() returns(r:T) do return T{data=5} end\n\
        \          fn read(x:T) returns(r:Nat) do return x.data end\n\
        \        end\n\
        \        include Child\n\
        \      end\n\
        \      module Alias = Outer::Child\n\
        \      fn main() returns(r:Nat) do let item:Outer::T=Alias::create() return \
         Outer::read(item) end"
      in
      run (compile ~uses:[] "nested" structure);
      run (link [ "nested" ]);
      execute "5";
      reject
        (compile ~uses:[] "dup"
           "module Leaf do export record T do end end include Leaf include Leaf fn main() do end");
      let spec = "signature S do total fn ident(x:Nat) returns(r:Nat) end end" in
      publish "Service" spec;
      let client =
        "import Service as I fn main() returns(r:Bool) ensures r do\n\
        \      let first=I::ident(4) let second=I::ident(4) return first==second end"
      in
      let proof command option =
        [ command; source client; option; path "proof.json" ] @ use "Service"
      in
      run (proof "prove" "--json");
      ensure
        (Yojson.Basic.Util.member "conditional" (Yojson.Basic.from_file (path "proof.json"))
        = `Bool true)
        "conditional report";
      run (proof "replay" "-o");
      run (compile "client.lmo" client);
      let cached = invoke (compile "client.lmo" client) in
      ensure (String.starts_with ~prefix:"up to date:" cached) "client cache miss";
      reject [ "run"; source client; "--use"; "Service=" ^ path "Service.lmi"; "--development" ];
      reject (link [ "client.lmo" ]);
      let provider body = "module Service fn ident(x:Nat) returns(r:Nat) do " ^ body ^ " end" in
      List.iter
        (fun body ->
          run (compile "implementation.lmo" (provider body));
          Sys.remove (path "source.l");
          run (link [ "client.lmo"; "implementation.lmo" ]);
          execute "true")
        [ "return x"; "assert true return x+1" ];
      reject (link [ "client.lmo"; "implementation.lmo"; "implementation.lmo" ]);
      publish "Service" "signature S do total fn ident(x:Nat) returns(r:Nat) ensures r==x end end";
      reject (compile "implementation.lmo" (provider "return x+1"));
      run (compile "implementation.lmo" (provider "return x"));
      reject (link [ "client.lmo"; "implementation.lmo" ]);
      run (compile "client.lmo" client);
      Certificate.write (path "implementation.lmo") "edited";
      reject (link [ "client.lmo"; "implementation.lmo" ]);
      publish "Service" "signature S do fn positive(x:Nat) requires x>0 end end";
      reject (compile "bad" "import Service as I fn main() do I::positive(0) end");
      publish "Service" "signature S do theorem bad(x:Nat):x==0 end end";
      reject
        (compile "bad" "module Service theorem bad(x:Nat):x==0 proof show x==0 by arithmetic end");
      reject
        [
          "interface";
          source "signature S do alias type Bad=Missing end";
          "--module";
          "Bad";
          "--signature";
          "S";
          "-o";
          path "Bad.lmi";
        ];
      publish "Base" "signature S do type T fn make() returns(r:T) end end";
      run
        ([
           "interface";
           source "import Base as B signature S do fn consume(x:B::T) returns(r:Nat) end end";
           "--module";
           "User";
           "--signature";
           "S";
           "-o";
           path "User.lmi";
         ]
        @ use "Base");
      let uses = [ "Base"; "User" ] in
      reject (compile ~uses:[ "User" ] "bad" "import User as U fn main() do end");
      run
        (compile ~uses "consumer"
           "import Base as B import User as U\n\
           \       fn main() returns(r:Nat) do return U::consume(B::make()) end");
      run
        (compile ~uses "base"
           "module Base record T do data:Nat end fn make() returns(r:T) do return T{data=1} end");
      run
        (compile ~uses "user"
           "module User import Base as Lib\n\
           \       fn consume(x:Lib::T) returns(r:Nat) do return 8 end");
      run (link [ "consumer"; "base"; "user" ]);
      execute "8";
      publish "Base" "signature S do type T end";
      reject (compile ~uses "stale" "import User as U fn main() do end");
      let nested =
        "signature Inner do type T model fn value(x:T) returns(r:Nat) end\n\
        \      total fn make(x:Nat) returns(r:T) ensures value(r)==x end\n\
        \      total fn read(x:T) returns(r:Nat) ensures r==value(x) end end\n\
        \      signature S do module Inner : Inner fn seed() returns(r:Inner::T) ensures \
         Inner::value(r)==7 end end"
      in
      publish "Service" nested;
      publish "Other" nested;
      let imports = "import Service as I module View = I::Inner include View " in
      let main body = imports ^ "fn main() returns(r:Nat) do " ^ body ^ " end" in
      reject (compile "bad" (main "return I::Inner::value(I::seed())"));
      reject (compile "bad" (main "return I::seed().data"));
      reject (compile "bad" (main "return I::Private::secret()"));
      reject
        (compile ~uses:[ "Service"; "Other" ] "bad"
           ("import Other as O " ^ main "return O::Inner::read(I::seed())"));
      run
        (compile "client.lmo"
           (imports ^ "fn main() returns(r:Nat) ensures r==7 do return read(I::seed()) end"));
      reject (compile "bad" "module Service fn seed() returns(r:Nat) do return 0 end");
      run
        (compile "service.lmo"
           "module Service\n\
           \      module Inner do\n\
           \        record T do data:Nat end\n\
           \        model fn value(x:T) returns(r:Nat) do return x.data end\n\
           \        fn make(x:Nat) returns(r:T) do return T{data=x} end\n\
           \        fn read(x:T) returns(r:Nat) do return x.data end\n\
           \      end\n\
           \      module Private do signature fn secret() returns(r:Nat) end fn secret() \
            returns(r:Nat) do return 0 end end\n\
           \      fn seed() returns(r:Inner::T) do return Inner::make(7) end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "7";
      publish "Service"
        "signature S do type Box[A,n:Nat]\n\
        \      alias type Pair[A]=(A,A)\n\
        \      fn make[n:Nat](xs:Nat[n]) returns(r:Box[Nat,n]) end\n\
        \      fn pair(x:Nat) returns(r:Pair[Nat]) end end";
      run
        (compile "client.lmo"
           "import Service as I fn count[n:Nat](box:I::Box[Nat,n]) returns(r:Nat) do return n end\n\
           \      fn main() returns(r:Nat) do return count(I::make([1,2]))+I::pair(5).0 end");
      run
        (compile "service.lmo"
           "module Service record Box[A,n:Nat] do xs:Array[A,n] end\n\
           \      alias type Pair[B]=(B,B)\n\
           \      fn make[n:Nat](xs:Nat[n]) returns(r:Box[Nat,n]) do return Box{xs=xs} end\n\
           \      fn pair(x:Nat) returns(r:Pair[Nat]) do return (x,x) end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "7";
      publish "Service"
        "signature S do fn get[config:Reader[Nat]]() returns(r:Nat) effects {config} end\n\
        \      fn make() returns(r:Nat -> Nat) end end";
      run
        (compile "client.lmo"
           "import Service as I fn main() returns(r:Nat) do\n\
           \      let value=handle config:Reader[Nat] in I::get[config]() with return x=>x get() \
            resume k=>resume k(6) end\n\
           \      return I::make()(value) end");
      run
        (compile "service.lmo"
           "module Service fn get[config:Reader[Nat]]() returns(r:Nat) effects {config} do return \
            perform config.get() end\n\
           \      fn make() returns(r:Nat -> Nat) do return fn(x:Nat)=>x+2 end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "8";
      List.iter (fun name -> publish name "signature S do end") [ "First"; "Second" ];
      let cycle owner other =
        run
          (compile ~uses:[ "First"; "Second" ] owner
             ("module " ^ owner ^ " import " ^ other ^ " as Dep"))
      in
      cycle "First" "Second";
      cycle "Second" "First";
      reject (link [ "client.lmo"; "service.lmo"; "First"; "Second" ]);
      run
        [
          "interface";
          "../examples/modules/counter_spec.l";
          "--module";
          "Counter";
          "--signature";
          "COUNTER";
          "-o";
          path "Counter.lmi";
        ];
      let example name = Modules.read ("../examples/modules/separate_" ^ name ^ ".l") in
      List.iter
        (fun name -> run (compile ~uses:[ "Counter" ] name (example name)))
        [ "client"; "counter" ];
      run (link [ "counter"; "client" ]);
      execute "42");
  Printf.printf "%d separate module, proof, cache and native link checks passed\n" !checks
