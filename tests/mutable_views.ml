open L_language
open Harness

let checked = parse_and_check ~file:"mutable-views.l"

let cases =
  [
    ( {|fun main() => (r:(Array[Nat,3],Array[Nat,3])) do
          var xs:Array[Nat,3]=[3,7,11]
          let saved=xs
          borrow mutView(xs) as v do
            v[1]:=v[0]+10
            borrow mutView(v) as inner do
              inner[2]:=17
              assert inner[1]==13
            end
          end
          return (xs,saved)
        end|},
      Ok "([3,13,17],[3,7,11])" );
    ( {|fun edit(v:borrow MutSlice[I64]) do v[0]:=v[1]-10 end
        fun main() => (r:Array[I64,2]) do
          var xs:Array[I64,2]=[3,7]
          borrow mutView(xs) as v do edit(v) end
          return xs
        end|},
      Ok "[-3,7]" );
    ( {|fun main() => (r:Array[Bool,3]) do
          var xs:Array[Bool,3]=[true,false,true]
          borrow mutView(xs) as v do
            v[0]:=v[1]
            v[1]:=not v[2]
          end
          return xs
        end|},
      Ok "[false,false,true]" );
    ( {|fun main() => (r:Array[Nat,3]) do
          buffer b:Nat capacity 5 do
            assert tryAppend(b,[3,7])
            borrow mutView(b) as v do
              assert viewLength(v)==2
              v[1]:=11
            end
            assert tryAppend(b,[13])
            return bufferValues(b)
          end
        end|},
      Ok "[3,11,13]" );
    ( {|fun main() => (r:Array[Nat,3]) do
          var xs:Array[Nat,3]=[3,7,11]
          borrow splitMutChecked(xs,1) as (a,b) do
            borrow mutView(b) as v do
              assert independent(a,v)
              v[0]:=a[0]+10
            end
            b[1]:=17
          end
          return xs
        end|},
      Ok "[3,13,17]" );
    ( {|fun main() => (r:Nat) do
          var xs:Array[Nat,1]=[0]
          var order:Nat=0
          borrow mutView(xs) as v do
            v[do order:=order+1 return 0 end]:=
              do order:=order*10+2 return order end
          end
          return xs[0]+order
        end|},
      Ok "24" );
    ( {|fun main() => (r:Nat) do
          var xs:Array[Nat,0]=[]
          borrow mutView(xs) as v do v[0]:=1/0 end
          return 7
        end|},
      Error "DivisionByZero" );
    ( {|fun main() => (r:Nat) do
          var xs:Array[Nat,0]=[]
          borrow mutView(xs) as v do v[0]:=7 end
          return 7
        end|},
      Error "BoundsError" );
    ( {|fun main() => (r:Nat) do
          var xs:Array[Nat,0]=[]
          borrow mutView(xs) as v do return v[0] end
        end|},
      Error "BoundsError" );
    ( {|fun main() => (r:Array[Nat,0]) do
          var xs:Array[Nat,0]=[]
          borrow mutView(xs) as v do assert viewLength(v)==0 end
          return xs
        end|},
      Ok "[]" );
    ( {|fun main() => (r:Array[Nat,2]) do
          var xs:Array[Nat,2]=[3,7]
          borrow mutView(xs) as v do
            let observed=handle c:Reader[Nat] in perform c.get()
              with return x=>x get(k)=>k(do v[1]:=v[0]+8 return v[1] end) end
          end
          return xs
        end|},
      Ok "[3,11]" );
    ( {|fun abort[e:Fail[Nat]](b:borrow Buffer[Nat]) => (r:Nat) effects {e,trap} do
          borrow mutView(b) as v do v[0]:=11 return perform e.fail(v[0]) end
        end
        fun main() => (r:Array[Nat,2]) do
          buffer b:Nat capacity 2 do assert tryAppend(b,[3])
            let code=handle e:Fail[Nat] in abort[e](b)
              with return x=>x fail(code)=>code end
            assert tryAppend(b,[code])
            return bufferValues(b)
          end
        end|},
      Ok "[11,11]" );
  ]

let rejected =
  [
    "fun main() do let xs:Array[Nat,1]=[3] borrow mutView(xs) as v do end end";
    "fun main() do var xs:Array[Nat,1]=[3] xs[0]:=7 end";
    "fun main() do buffer b:Nat capacity 1 do b[0]:=7 end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do xs:= [7] end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do let x=xs[0] end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as xs do end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do v[0]:=true end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do v[true]:=7 end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do let copy=v end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do return v end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do end v[0]:=7 end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do borrow mutView(v) as w do \
     v[0]:=7 end end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do borrow mutView(xs) as w do \
     end end end";
    "fun main() do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do let f=fun()=>do v[0]:=7 end \
     end end";
    "fun main() do var xs:Array[String,1]=[\"x\"] borrow mutView(xs) as v do end end";
  ]

let () =
  List.iteri
    (fun index (source, expected) ->
      let program = checked source |> Prove.admit in
      expect
        ~label:(Printf.sprintf "whole view interpreter %d" index)
        (fun () -> interpreted program)
        expected;
      expect
        ~label:(Printf.sprintf "whole view native %d" index)
        (fun () -> native program)
        expected)
    cases;
  List.iter
    (fun source -> ensure (rejects (fun () -> checked source |> Prove.admit)) "unsafe whole view")
    rejected;
  let program =
    checked
      {|fun main() => (r:Array[Nat,2]) ensures r==[17,19] do
          var xs:Array[Nat,2]=[3,7]
          borrow mutView(xs) as v do
            v[0]:=17
            borrow mutView(v) as w do w[1]:=19 end
          end
          return xs
        end|}
    |> proved
  in
  expected_native ~expected:(Ok "[17,19]") program;
  ensure
    (not
       (Prove.success
          (Prove.run
             (checked
                {|fun main() => (r:Array[Nat,2]) ensures r==[3,7] do
               var xs:Array[Nat,2]=[3,7]
               borrow mutView(xs) as v do
                 borrow mutView(v) as w do w[1]:=19 end
               end
               return xs
             end|}))))
    "whole reborrow cannot retain stale array facts";
  with_file ".l" (fun library ->
      with_file ".l" (fun application ->
          write library
            {|module Editor
              signature fun main() => (r:Array[Nat,2]) end
              fun edit(v:borrow MutSlice[Nat]) do
                borrow mutView(v) as w do w[0]:=17 end
              end
              fun main() => (r:Array[Nat,2]) do
                var xs:Array[Nat,2]=[3,7]
                borrow mutView(xs) as v do edit(v) end
                return xs
              end|};
          write application
            (Printf.sprintf "import %S as E fun main() => (r:Array[Nat,2]) do return E::main() end"
               (Filename.basename library));
          let program =
            Elaborate.check (L_language.Modules.load ~file:application) |> Prove.admit
          in
          expected_interpreted ~expected:(Ok "[17,7]") program;
          expected_native ~expected:(Ok "[17,7]") program));
  let program =
    checked
      {|fun main() => (r:Nat) do
          buffer b:Nat capacity 1 do assert tryAppend(b,[3])
            borrow mutView(b) as v do
              borrow mutView(v) as w do w[0]:=7 return w[0] end
            end
          end
        end|}
    |> Prove.admit
  in
  let limits = { Interpret.default_limits with elements = 3 } in
  expected_interpreted ~limits ~expected:(Ok "7") program;
  expected_native ~limits ~expected:(Ok "7") program;
  let program =
    checked
      "fun main() => (r:Nat) do var xs:Array[Nat,1]=[3] borrow mutView(xs) as v do return v[0] end \
       end"
    |> Prove.admit
  in
  for elements = 1 to 2 do
    let limits = { Interpret.default_limits with elements } in
    let expected = if elements = 1 then Error "ResourceExhausted" else Ok "3" in
    expected_interpreted ~limits ~expected program;
    expected_native ~limits ~expected program
  done;
  Printf.printf "%d whole-view, indexed-write, ownership, proof, budget, and native checks passed\n"
    !checks
