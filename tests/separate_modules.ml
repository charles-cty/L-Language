open L_language
open Harness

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
      publish "Edit"
        "signature S do fun bump(x:borrow mut Nat) end fun read(x:borrow Nat) => (r:Nat) end end";
      run
        (compile ~uses:[ "Edit" ] "edit"
           "module Edit fun bump(x:borrow mut Nat) do x:=x+1 end fun read(x:borrow Nat) => (r:Nat) \
            do return x end");
      run
        (compile ~uses:[ "Edit" ] "edit-client"
           "import Edit as E record Pair do left:Nat,right:Nat end fun main() => (r:Nat) do var \
            p=Pair{left=3,right=7} E::bump(p.left) return E::read(p.left)+p.right end");
      run (link [ "edit-client"; "edit" ]);
      execute "11";
      let structure =
        "signature Leaf do type T fun create() => (r:T) end fun read(x:T) => (r:Nat) end end\n\
        \      module Outer do\n\
        \        module Child : Leaf do\n\
        \          record T do data:Nat end\n\
        \          fun create() => (r:T) do return T{data=5} end\n\
        \          fun read(x:T) => (r:Nat) do return x.data end\n\
        \        end\n\
        \        include Child\n\
        \      end\n\
        \      module Alias = Outer::Child\n\
        \      fun main() => (r:Nat) do let item:Outer::T=Alias::create() return Outer::read(item) \
         end"
      in
      run (compile ~uses:[] "nested" structure);
      run (link [ "nested" ]);
      execute "5";
      reject
        (compile ~uses:[] "dup"
           "module Leaf do export record T do end end include Leaf include Leaf fun main() do end");
      publish "Service" "signature S do fun fetch() => (r:Bytes) effects {files,div,trap} end end";
      run
        (compile "fetch"
           {|module Service fun fetch() => (r:Bytes) effects {files,div,trap} do
         return perform files.read("ignored") end|});
      run
        (compile "handle"
           {|import Service as I fun main() => (r:Bytes) effects {div,trap} do
         return handle files:FileSystem in I::fetch() with
         return x=>x read(path, k)=>k([13]) write(request, k)=>k(())
         tryRead(path, k)=>k(Ok([7])) tryWrite(request, k)=>k(Ok(()))
         end end|});
      run (link [ "fetch"; "handle" ]);
      execute "[13]";
      let protocol =
        {|effect Input do
          read: Nat -> Bytes requires (n) n > 0 resumes (n, data) size(data)==n modifies {}
          stop: Nat -> ! modifies {}
        end|}
      in
      let load_header =
        {|fun load[e:Input](out:borrow mut Buffer[Nat], bad:Bool) => (data:Bytes) effects {e}
          requires bufferLength(out)==0 and bufferCapacity(out)>0
          ensures not bad and size(data)==1
          on e.read(n) ensures n==1 and not bad
          on e.stop(code) ensures code==7 and bad and bufferValues(out)==[7]|}
      in
      publish "Transport" ("signature S do " ^ protocol ^ " " ^ load_header ^ " end end");
      reject
        (compile ~uses:[ "Transport" ] "invalid-transport"
           ("module Transport " ^ protocol ^ " " ^ load_header
          ^ {| do
              if bad then return perform e.stop(9)
              else return perform e.read(1) end
            end|}
           ));
      run
        (compile ~uses:[ "Transport" ] "transport"
           ("module Transport " ^ protocol ^ " " ^ load_header
          ^ {| do
              if bad then
                assert tryAppend(out,[7])
                return perform e.stop(7)
              else return perform e.read(1) end
            end|}
           ));
      let handler_header = "fun get(bad:Bool) => (out:Nat) effects {} ensures out==7 end" in
      publish "Handler" ("signature S do " ^ handler_header ^ " end");
      let handler bytes =
        {|module Handler import Transport as T
          fun get(bad:Bool) => (out:Nat) effects {} ensures out==7 do
            buffer b:Nat capacity 1 do
              return handle e:T::Input in T::load[e](b,bad)
                with return data=>6+size(data)
                  read(n, k)=>k(|}
        ^ bytes ^ {|) stop(code)=>bufferValues(b)[0] end
            end
          end|}
      in
      let both = [ "Transport"; "Handler" ] in
      reject (compile ~uses:both "bad-handler" (handler "[]"));
      run (compile ~uses:both "handler" (handler "[0]"));
      run
        (compile ~uses:both "protocol-client"
           {|import Handler as H
             fun main() => (out:Nat) effects {} ensures out==14 do
               return H::get(false)+H::get(true)
             end|});
      run (link [ "protocol-client"; "handler"; "transport" ]);
      execute "14";
      let apply_header =
        {|fun apply[r:Effect](f:fn(Nat)->Nat effects {|r}, x:Nat)
            => (out:Nat) effects {|r} where r: !div|}
      in
      publish "Apply" ("signature S do " ^ apply_header ^ " end end");
      run
        (compile ~uses:[ "Apply" ] "apply" ("module Apply " ^ apply_header ^ " do return f(x) end"));
      run
        (compile ~uses:[ "Apply" ] "apply-client"
           {|import Apply as A
              fun stop[e:Fail[Nat]](x:Nat) => (out:Nat) effects {e}
                do return perform e.fail(x) end
              fun main() => (out:Nat) effects {} do
                return handle e:Fail[Nat] in A::apply(fun(x:Nat)=>stop[e](x),7)
                  with return value=>value fail(code)=>code end
              end|});
      run (link [ "apply-client"; "apply" ]);
      execute "7";
      let hidden = "fun hide[e:Fail[Nat]]() => (v:Nat) effects {e} on e.fail(n) ensures false" in
      publish "Escape" ("signature S do " ^ hidden ^ " end end");
      reject
        (compile ~uses:[ "Escape" ] "hidden-exit"
           ("module Escape fun relay[r:Effect](f:fn()->Nat effects {|r}) => (r0:Nat) effects {|r} \
             do return f() end " ^ hidden ^ " do return relay(fun()=>perform e.fail(7)) end"));
      let store =
        {|effect Store state cell:Nat do
            put: Nat -> () resumes (x,u) cell==x modifies {}
            get: () -> Nat resumes (u,v) v==old(cell) and cell==old(cell) modifies {}
          end|}
      in
      let roundtrip = "fun roundTrip[s:Store](x:Nat) => (v:Nat) effects {s} ensures v==x" in
      publish "StoreOps" ("signature S do " ^ store ^ " " ^ roundtrip ^ " end end");
      let uses = [ "StoreOps" ] in
      let provider state =
        "module StoreOps " ^ state ^ " " ^ roundtrip
        ^ " do perform s.put(x) return perform s.get() end"
      in
      reject
        (compile ~uses "store-wrong"
           (provider
              {|effect Store state c:Nat do
            put: Nat -> () resumes (x,u) c==x modifies {}
            get: () -> Nat resumes (u,v) v==0 and c==old(c) modifies {}
          end|}));
      run
        (compile ~uses "store"
           (provider
              {|effect Store state c:Nat do
            put: Nat -> () resumes (x,u) c==x modifies {}
            get: () -> Nat resumes (u,v) v==old(c) and c==old(c) modifies {}
          end|}));
      let client value =
        {|import StoreOps as S
          fun main() => (out:Nat) effects {} ensures out==10 do
            return handle e:S::Store state current=0 invariant current>=0
              ensures (answer) answer==10 in S::roundTrip[e](10) with
              return x=>x
              put(x, k)=>do current:=x return k(()) end
              get(k)=>k(|}
        ^ value ^ ") end end"
      in
      reject (compile ~uses "store-bad-client" (client "0"));
      run (compile ~uses "store-client" (client "current"));
      run (link [ "store-client"; "store" ]);
      execute "10";
      let spec = "signature S do fun ident(x:Nat) => (r:Nat) effects {} end end" in
      publish "Service" spec;
      let client =
        "import Service as I fun main() => (r:Bool) ensures r do\n\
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
      let provider body = "module Service fun ident(x:Nat) => (r:Nat) do " ^ body ^ " end" in
      List.iter
        (fun body ->
          run (compile "implementation.lmo" (provider body));
          Sys.remove (path "source.l");
          run (link [ "client.lmo"; "implementation.lmo" ]);
          execute "true")
        [
          "return x";
          "assert true return x+1";
          "var i:Nat=0 while i<x invariant i<=x decreases x-i do i:=i+1 end return i";
          "if x==0 then return 0 else return ident(x-1) end";
        ];
      reject (compile "invalid.lmo" (provider "return ident(x)"));
      reject (compile "invalid.lmo" (provider "return x/0"));
      reject (link [ "client.lmo"; "implementation.lmo"; "implementation.lmo" ]);
      publish "Service" "signature S do fun ident(x:Nat) => (r:Nat) effects {} ensures r==x end end";
      reject (compile "implementation.lmo" (provider "return x+1"));
      run (compile "implementation.lmo" (provider "return x"));
      reject (link [ "client.lmo"; "implementation.lmo" ]);
      run (compile "client.lmo" client);
      Certificate.write (path "implementation.lmo") "edited";
      reject (link [ "client.lmo"; "implementation.lmo" ]);
      publish "Service" "signature S do fun positive(x:Nat) requires x>0 end end";
      reject (compile "bad" "import Service as I fun main() do I::positive(0) end");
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
      publish "Base" "signature S do type T fun make() => (r:T) end end";
      run
        ([
           "interface";
           source "import Base as B signature S do fun consume(x:B::T) => (r:Nat) end end";
           "--module";
           "User";
           "--signature";
           "S";
           "-o";
           path "User.lmi";
         ]
        @ use "Base");
      let uses = [ "Base"; "User" ] in
      reject (compile ~uses:[ "User" ] "bad" "import User as U fun main() do end");
      run
        (compile ~uses "consumer"
           "import Base as B import User as U\n\
           \       fun main() => (r:Nat) do return U::consume(B::make()) end");
      run
        (compile ~uses "base"
           "module Base record T do data:Nat end fun make() => (r:T) do return T{data=1} end");
      run
        (compile ~uses "user"
           "module User import Base as Lib\n       fun consume(x:Lib::T) => (r:Nat) do return 8 end");
      run (link [ "consumer"; "base"; "user" ]);
      execute "8";
      publish "Base" "signature S do type T end";
      reject (compile ~uses "stale" "import User as U fun main() do end");
      let nested =
        "signature Inner do type T model fun value(x:T) => (r:Nat) end\n\
        \      fun make(x:Nat) => (r:T) effects {} ensures value(r)==x end\n\
        \      fun read(x:T) => (r:Nat) effects {} ensures r==value(x) end end\n\
        \      signature S do module Inner : Inner fun seed() => (r:Inner::T) ensures \
         Inner::value(r)==7 end end"
      in
      publish "Service" nested;
      publish "Other" nested;
      let imports = "import Service as I module View = I::Inner include View " in
      let main body = imports ^ "fun main() => (r:Nat) do " ^ body ^ " end" in
      reject (compile "bad" (main "return I::Inner::value(I::seed())"));
      reject (compile "bad" (main "return I::seed().data"));
      reject (compile "bad" (main "return I::Private::secret()"));
      reject
        (compile ~uses:[ "Service"; "Other" ] "bad"
           ("import Other as O " ^ main "return O::Inner::read(I::seed())"));
      run
        (compile "client.lmo"
           (imports ^ "fun main() => (r:Nat) ensures r==7 do return read(I::seed()) end"));
      reject (compile "bad" "module Service fun seed() => (r:Nat) do return 0 end");
      run
        (compile "service.lmo"
           "module Service\n\
           \      module Inner do\n\
           \        record T do data:Nat end\n\
           \        model fun value(x:T) => (r:Nat) do return x.data end\n\
           \        fun make(x:Nat) => (r:T) do return T{data=x} end\n\
           \        fun read(x:T) => (r:Nat) do return x.data end\n\
           \      end\n\
           \      module Private do signature fun secret() => (r:Nat) end fun secret() => (r:Nat) \
            do return 0 end end\n\
           \      fun seed() => (r:Inner::T) do return Inner::make(7) end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "7";
      publish "Service"
        "signature S do type Box[A,n:Nat]\n\
        \      alias type Pair[A]=(A,A)\n\
        \      fun make[n:Nat](xs:Array[Nat,n]) => (r:Box[Nat,n]) end\n\
        \      fun pair(x:Nat) => (r:Pair[Nat]) end end";
      run
        (compile "client.lmo"
           "import Service as I fun count[n:Nat](box:I::Box[Nat,n]) => (r:Nat) do return n end\n\
           \      fun main() => (r:Nat) do return count(I::make([1,2]))+I::pair(5).0 end");
      run
        (compile "service.lmo"
           "module Service record Box[A,n:Nat] do xs:Array[A,n] end\n\
           \      alias type Pair[B]=(B,B)\n\
           \      fun make[n:Nat](xs:Array[Nat,n]) => (r:Box[Nat,n]) do return Box{xs=xs} end\n\
           \      fun pair(x:Nat) => (r:Pair[Nat]) do return (x,x) end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "7";
      publish "Service"
        "signature S do fun get[config:Reader[Nat]]() => (r:Nat) effects {config} end\n\
        \      fun make() => (r:fn(Nat) -> Nat) end end";
      run
        (compile "client.lmo"
           "import Service as I fun main() => (r:Nat) do\n\
           \      let value=handle config:Reader[Nat] in I::get[config]() with return x=>x get(k) \
            =>k(6)+1 end\n\
           \      return I::make()(value) end");
      run
        (compile "service.lmo"
           "module Service fun get[config:Reader[Nat]]() => (r:Nat) effects {config} do return \
            perform config.get() end\n\
           \      fun make() => (r:fn(Nat) -> Nat) do return fun(x:Nat)=>x+2 end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "9";
      publish "Service"
        {|signature S do
            fun push[A,B](items:borrow mut Store[affine fn(A)->B],item:affine fn(A)->B) end
            fun pop[A,B](items:borrow mut Store[affine fn(A)->B]) => (k:affine fn(A)->B) end
          end|};
      run
        (compile "client.lmo"
           {|import Service as I
             fun main() => (r:Nat) do
               store q:affine fn(Nat)->Nat do
                 let first=handle a:Reader[Nat] in perform a.get()+2 with
                   return done=>done
                   get(again)=>do I::push(q,again) return 0 end
                 end
                 let token=I::pop(q)
                 return token(40)
               end
             end|});
      run
        (compile "service.lmo"
           {|module Service
             fun push[A,B](items:borrow mut Store[affine fn(A)->B],item:affine fn(A)->B) do
               storePush(items,item)
             end
             fun pop[A,B](items:borrow mut Store[affine fn(A)->B]) => (k:affine fn(A)->B) do
               return storeTake(items,0)
             end|});
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "42";
      publish "Service" "signature S do fun twice[T](x:T) => (out:(T,T)) end end";
      reject
        (compile "bad-copy" "module Service fun twice[T](x:T) => (out:(T,T)) do return (x,x) end");
      publish "Service" "signature S do fun twice[T:Copy](x:T) => (out:(T,T)) end end";
      run
        (compile "twice" "module Service fun twice[T:Copy](x:T) => (out:(T,T)) do return (x,x) end");
      reject
        (compile "invalid-copy"
           "import Service as I fun main() do let f:affine fn()->Nat=fun()=>1 let x=I::twice(f) end");
      publish "Service"
        "signature S do fun apply[r:Effect](f:fn() -> Nat effects {|r}) => (out:Nat) effects {|r} \
         end end";
      run
        (compile "client.lmo"
           "import Service as I fun main() => (r:Nat) do return handle e:Reader[Nat] in \
            I::apply(fun()=>perform e.get())+2 with return x=>x*3 get(k)=>k(5)+1 end end");
      run
        (compile "service.lmo"
           "module Service fun apply[s:Effect](f:fn() -> Nat effects {|s}) => (out:Nat) effects \
            {|s} do return f() end");
      run (link [ "client.lmo"; "service.lmo" ]);
      execute "22";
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
      let example name = L_language.Modules.read ("../examples/modules/separate_" ^ name ^ ".l") in
      List.iter
        (fun name -> run (compile ~uses:[ "Counter" ] name (example name)))
        [ "client"; "counter" ];
      run (link [ "counter"; "client" ]);
      execute "42");
  Printf.printf "%d separate module, proof, cache and native link checks passed\n" !checks
