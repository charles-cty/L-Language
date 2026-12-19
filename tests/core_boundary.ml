open L_language
open Harness

let cases =
  [
    ( "saved callback",
      {|fun main() => (r:Array[Nat,2]) effects {} do
         let xs:Array[Nat,2]=[1,2]
         let f=fun(x:Nat)=>x let g=f
         return map(g,xs)
       end|},
      "[1,2]" );
    ( "named callback and forward declaration",
      {|fun main() => (r:Array[Nat,2]) do
         let xs:Array[Nat,2]=[1,2] return map(identity,xs)
       end
       fun identity(x:Nat) => (r:Nat) effects {} do return x end|},
      "[1,2]" );
    ( "stored callback projection",
      {|record Callbacks do f:fn(Nat)->Nat effects {} end
       fun main() => (r:Array[Nat,2]) do
         let xs:Array[Nat,2]=[1,2]
         let c=Callbacks{f=fun(x:Nat)=>x}
         return map(c.f,xs)
       end|},
      "[1,2]" );
    ( "nested pure call",
      {|fun identity(x:Nat) => (r:Nat) effects {} do return x end
       fun another(x:Nat) => (r:Nat) effects {} do return identity(x) end
       fun main() => (r:Array[Nat,2]) do
         let xs:Array[Nat,2]=[1,2] return map(another,xs)
       end|},
      "[1,2]" );
    ( "proved loop callback",
      {|fun keep(x:Nat) => (r:Nat) effects {} do
          var i:Nat=0
          while i<2 invariant i<=2 decreases 2-i do i:=i+1 end
          return x
        end
        fun main() => (r:Array[Nat,2]) do
          let xs:Array[Nat,2]=[1,2] return map(keep,xs)
        end|},
      "[1,2]" );
    ( "resource independent closure",
      {|fun main() => (r:Nat) do buffer b:Nat capacity 1 do
         let f=fun(x:Nat)=>x return f(7)
       end end|},
      "7" );
    ( "resource snapshot closure",
      {|fun main() => (r:Array[Nat,1]) do buffer b:Nat capacity 1 do
         assert tryAppend(b,[7]) let snapshot=bufferValues(b)
         let f=fun()=>snapshot return f()
       end end|},
      "[7]" );
    ( "closure returned from resource scope",
      {|fun make() => (r:fn(Nat)->Nat) do buffer b:Nat capacity 1 do
         let n:Nat=7 return fun(x:Nat)=>n
       end end
       fun main() => (r:Nat) do return make()(0) end|},
      "7" );
    ( "Result through ordinary sum path",
      {|type Outer[A] = Wrap(A)
       fun main() => (r:Nat) do
         let x:Outer[Result[Nat,String]]=Wrap(Ok(7))
         return match x with Wrap(y)=>match y with Ok(v)=>v Err(e)=>0 end end
       end|},
      "7" );
    ( "prelude constructor shadowing is per name",
      {|fun Ok(x:Nat) => (r:Nat) do return x end
        fun main() => (r:Nat) do let e:Result[Nat,String]=Err("error")
          return match e with Ok(x)=>x Err(message)=>Ok(7) end
        end|},
      "7" );
    ( "Reader and Fail declarations",
      {|fun main() => (r:Nat) do
         return handle e:Fail[Nat] in
           handle r:Reader[Nat] in perform e.fail(perform r.get()) with
             return x=>x get()=>resume(7)
           end
         with return x=>0 fail(n)=>n end
       end|},
      "7" );
    ( "replaceable file protocol",
      {|fun fetch[f:FileSystem]() => (r:Bytes) effects {f} do
         return perform f.read("ignored")
       end
       fun main() => (r:Bytes) do
         return handle files:FileSystem in fetch[files]() with
           return x=>x
           read(path)=>resume([7])
           write(request)=>resume(())
           tryRead(path)=>resume(Ok([7]))
           tryWrite(request)=>resume(Ok(()))
         end
       end|},
      "[7]" );
    ( "host product request evaluated once",
      {|fun main() => (r:Nat) effects {files,div,trap} do
          var count:Nat=0
          let result:Result[(),String]=handle request:Reader[(String,Bytes)] in
              perform files.tryWrite(perform request.get())
            with return x=>x
              get()=>do count:=count+1 return resume(("",[7])) end
            end
          return count
        end|},
      "1" );
    ( "abortive host product request",
      {|fun main() => (r:Nat) effects {files,div,trap} do
          return handle stop:Fail[Nat] in perform files.tryWrite(perform stop.fail(7)) with
            return x=>0 fail(code)=>code
          end
        end|},
      "7" );
    ( "file write request sugar",
      {|fun main() => (r:()) do
         return handle files:FileSystem in perform files.write("ignored",[7]) with
           return x=>x
           read(path)=>resume([7])
           write(request)=>resume(())
           tryRead(path)=>resume(Ok([7]))
           tryWrite(request)=>resume(Ok(()))
         end
       end|},
      "()" );
    ( "explicit implicit-host relay",
      {|fun fetch() => (r:Bytes) effects {files,div,trap} do return perform files.read("ignored") end
fun relay() => (r:Bytes) effects {files,div,trap} do return fetch() end
fun main() => (r:Bytes) effects {div,trap} do
 return handle files:FileSystem in relay() with
 return x=>x
 read(path)=>resume([7])
 write(request)=>resume(())
 tryRead(path)=>resume(Ok([7]))
 tryWrite(request)=>resume(Ok(()))
 end
end
|},
      "[7]" );
    ( "returned thunk keeps outer instance",
      {|fun fetch() => (r:fn()->Bytes effects {files,div,trap}) do return fun()=>perform files.read("ignored") end
fun main() => (r:Bytes) effects {div,trap} do
 return handle files:FileSystem in do let f=fetch()
 return handle files:FileSystem in f() with
 return x=>x
 read(path)=>resume([8])
 write(request)=>resume(())
 tryRead(path)=>resume(Ok([8]))
 tryWrite(request)=>resume(Ok(()))
 end end with
 return x=>x
 read(path)=>resume([7])
 write(request)=>resume(())
 tryRead(path)=>resume(Ok([7]))
 tryWrite(request)=>resume(Ok(()))
 end
end
|},
      "[7]" );
    ( "product host request via implicit evidence",
      {|fun put() effects {files,div,trap} do perform files.write("ignored",[5]) end
fun main() => (r:Nat) effects {div,trap} do
 return handle files:FileSystem in put() with return x=>0
 read(path)=>resume([7])
 write(request)=>request.1[0]
 tryRead(path)=>resume(Ok([7]))
 tryWrite(request)=>resume(Ok(()))
 end end|},
      "5" );
  ]

let rejected =
  [
    ( "implicit request overlaps suspended storage",
      {|fun fetch() => (r:Bytes) effects {files,div,trap} do return perform files.read("ignored") end
      fun main() => (r:Bytes) do
        buffer b:Nat capacity 1 do
         return handle files:FileSystem in do
          borrow bufferView(b) as v do return fetch() end
         end with return x=>x
         read(path)=>resume(bufferValues(b))
         write(request)=>resume(())
         tryRead(path)=>resume(Ok([7]))
         tryWrite(request)=>resume(Ok(()))
         end
        end
      end|}
    );
    ( "implicit instance cannot escape",
      {|fun fetch() => (r:fn()->Bytes effects {files,div,trap}) do
      return fun()=>perform files.read("ignored") end
      fun main() => (r:fn()->Bytes effects {files,div,trap}) do
       return handle files:FileSystem in fetch() with
         return x=>x read(path)=>resume([7]) write(request)=>resume(())
         tryRead(path)=>resume(Ok([7])) tryWrite(request)=>resume(Ok(()))
       end end|}
    );
    ( "unchecked total assertion",
      {|fun bad(x:I64) => (r:I64) effects {} do return x+1 end
       fun main() => (r:Array[I64,1]) do return map(bad,[0]) end|}
    );
    ( "transitive callback contract",
      {|fun unsafe(x:I64) => (r:I64) do return x+1 end
        fun wrapped(x:I64) => (r:I64) effects {} do return unsafe(x) end
        fun main() => (r:Array[I64,1]) do return map(wrapped,[0]) end|}
    );
    ( "recursive total assertion",
      {|fun bad(x:Nat) => (r:Nat) effects {} do return bad(x) end
       fun main() => (r:Array[Nat,1]) do let xs:Array[Nat,1]=[0] return map(bad,xs) end|}
    );
    ( "conditional callback precondition",
      {|fun restricted(x:Nat) => (r:Nat) effects {} requires x>0 do return x end
       fun main() => (r:Array[Nat,1]) do let xs:Array[Nat,1]=[0] return map(restricted,xs) end|}
    );
    ( "mutated callback evidence",
      {|fun main() => (r:Array[Nat,1]) do let xs:Array[Nat,1]=[0]
         var f:fn(Nat)->Nat=fun(x:Nat)=>x
         f:=fun(x:Nat)=>1/x return map(f,xs)
       end|}
    );
    ( "callback hidden shape narrowing",
      {|fun main() => (r:Array[Nat,1]) do
         let f:fn(Bytes)->Nat=fun(x:Array[Nat,2])=>size(x)
         let xs:Array[Bytes,1]=[[1,2,3]] return map(f,xs)
       end|}
    );
    ( "direct resource capture",
      {|fun main() do buffer b:Nat capacity 1 do let f=fun()=>bufferLength(b) end end|} );
    ( "resource capture through effect",
      {|fun main() do buffer b:Nat capacity 1 do
         let n:Nat=handle e:Reader[Nat] in do
           let f=fun()=>perform e.get() return f()
         end with return x=>x get()=>resume(bufferLength(b)) end
       end end|}
    );
    ("mutable location capture", {|fun main() do var x:Nat=0 let f=fun()=>x end|});
    ( "effectful callback",
      {|fun main() => (r:Array[Nat,1]) do
         let xs:Array[Nat,1]=[0]
         return handle e:Reader[Nat] in do
           let f=fun(x:Nat)=>perform e.get() return map(f,xs)
         end with return x=>x get()=>resume(7) end
       end|}
    );
  ]

let () =
  let prelude_source = read "../stdlib/prelude.l" in
  let fingerprinted = parse_and_check "fun main() => (r:Nat) do return 7 end" in
  let syntax = Core.syntax fingerprinted in
  ensure
    (syntax.prelude_digest = Digest.to_hex (Digest.string prelude_source))
    "proof input includes the protocol prelude digest";
  let receipt = Prove.json fingerprinted (Prove.run fingerprinted) in
  let changed = Elaborate.check { syntax with prelude_digest = "changed-prelude" } in
  ensure (not (Prove.replay changed receipt)) "prelude change invalidates proof replay";
  List.iter
    (fun (name, source, expected) ->
      let p =
        try parse_and_check source |> Prove.admit with
        | Invalid_argument message -> failwith (name ^ ": " ^ message)
        | Diagnostic.Error (at, message) -> failwith (name ^ ": " ^ Diagnostic.render (at, message))
      in
      if name = "saved callback" then ignore (proved (Prove.Admission.checked p));
      ensure (interpreted p = Ok expected) (name ^ ": interpreter");
      ensure (native p = Ok expected) (name ^ ": native"))
    cases;
  List.iter
    (fun (name, source) -> ensure (rejects (fun () -> parse_and_check source |> Prove.admit)) name)
    rejected;
  let p =
    parse_and_check
      (let _, s, _ = List.nth cases 8 in
       s)
  in
  let fn = List.hd (Core.functions p) in
  let saw_sum = ref false in
  let rec inspect (t : Core.term) =
    (match t.node with Core.MatchSum _ -> saw_sum := true | _ -> ());
    List.iter inspect (Core.children t)
  in
  List.iter (function { Core.operation = Core.Return t; _ } -> inspect t | _ -> ()) fn.body;
  ensure !saw_sum "Result and user sums share match elimination";
  let rewriting =
    parse_and_check
      {|
    fun zero(x:Integer) => (r:Integer) effects {} do return x-x end
    rewrite theorem zero_def(x:Integer):zero(x)==0
      proof show zero(x)==0 by auto end
    fun use(x:Integer,y:Integer) ensures zero(x)*y==0 do end
  |}
  in
  ensure (Prove.success (Prove.run rewriting)) "checked library calls are rewrite heads";
  let conditional =
    parse_and_check
      {|
    fun partial(x:Nat) => (r:Nat) effects {} requires x>0 do return x end
    rewrite theorem unsafe(x:Nat):partial(x)==x
      proof show partial(x)==x by auto end
  |}
  in
  ensure
    (not (Prove.success (Prove.run conditional)))
    "conditional call domains cannot be omitted from rewrite theorems";
  Printf.printf "%d core boundary, callback evidence, capture, and host protocol checks passed\n"
    !checks
