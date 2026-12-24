open L_language
open Harness

let both ?limits source expected =
  let p = parse_and_check source |> Prove.admit in
  expected_interpreted ?limits ~expected p;
  expected_native ?limits ~expected p

let bounded source result =
  let p = parse_and_check source |> Prove.admit in
  let limits = { Interpret.steps = 20_000_000; elements = 12_000_000 } in
  expected_native ~limits ~sanitize:false ~address_space:67_108_864 ~expected:(Ok result) p

let () =
  (* Over 76 MiB of scalar data if all generations survive. *)
  bounded
    {|fun main() => (r:Nat) do
      var i:Nat=0
      while i+99900<size(iota(100000)) do i:=i+1 end
      return i
    end|}
    "100";
  bounded
    {|fun main() => (r:Nat) do
      var a=iota(100000)
      var i:Nat=0
      while i<100 do
        let v=iota(100000)
        a:=v
        i:=i+1
      end
      return a[99999]
    end|}
    "99999";
  bounded
    {|fun main() => (r:Nat) do
      buffer b:Nat capacity 100000 do
        assert tryAppend(b,iota(100000))
        var i:Nat=0
        while i<100 do
          i:=i+1
          bufferReserve(b,100000+i)
        end
        borrow bufferView(b) as v do return v[99999] end
      end
    end|}
    "99999";
  bounded
    {|fun main() => (r:Nat) do
      var a=iota(100000)
      let keep=a
      var i:Nat=0
      while i<100 do a:=update(a,i,i+1) i:=i+1 end
      return a[99]+keep[99]
    end|}
    "199";
  (* A descriptor per element would exceed the address-space limit. *)
  bounded
    {|fun main() => (r:Nat) do
      let xs=iota(1000000)
      return xs[999999]
    end|}
    "999999";
  both
    {|fun main() => (r:(Bytes,Bytes,Bytes,Bytes)) do
      var a=iota(3)
      let first=a
      let f=fun()=>first
      a:=update(a,1,5)
      let pair=(a,42)
      var b=a
      a:=update(a,1,6)
      b:=update(b,1,7)
      return (f(),pair.0,a,b)
    end|}
    (Ok "([0,1,2],[0,5,2],[0,6,2],[0,7,2])");
  both
    {|fun make() => (r:Bytes) do
        region inner do let v=iota(3) return v end
      end
      fun main() => (r:Bytes) do
        var a=make()
        a:=update(a,2,8)
        let saved=a
        borrow splitMutChecked(a,1) as (left,right) do fill(right,9) end
        assert saved[2]==8
        return a
      end|}
    (Ok "[0,9,9]");
  both
    {|fun main() => (r:Array[Bool,3]) do
        var a=[true,false,true]
        let before=a
        a:=update(a,1,true)
        assert not before[1]
        return a
      end|}
    (Ok "[true,true,true]");
  both
    {|fun main() => (r:Bytes) do
        var a=iota(3)
        let first=a
        a:=update(a,0,do a:=iota(3)+1 return a[2] end)
        assert first==[0,1,2]
        return a
      end|}
    (Ok "[3,1,2]");
  both
    {|fun get() => (r:Nat) do return 4 end
      fun main() => (r:Nat) do
        let n=get()
        var i:Nat=0
        while i<size(iota(n)) do i:=i+1 end
        return i
      end|}
    (Ok "4");
  both
    {|fun main() => (r:Nat) do
        var i:Nat=0
        while iota(3)[i]<3 do i:=i+1 end
        return i
      end|}
    (Error "BoundsError");
  both
    {|fun main() => (r:Nat) do
        return handle e:Fail[Nat] in do
          while size(iota(5))>0 do return perform e.fail(7) end
          return 2
        end with return v=>v fail(n)=>n end
      end|}
    (Ok "7");
  both
    {|fun main() => (r:Bytes) do
        store q:affine fn(Nat)->Bytes do
          let first:Bytes=handle a:Reader[Nat] in do
            var xs=iota(3)
            let saved=xs
            let n=perform a.get()
            xs:=update(xs,0,n)
            assert saved[0]==0
            return xs
          end with return x=>x get(k)=>do storePush(q,k) return [] end end
          let token=storeTake(q,0)
          return token(8)
        end
      end|}
    (Ok "[8,1,2]");
  both
    {|fun main() => (r:Bytes) do
        var a=iota(4)
        let saved=a
        if size(a)==4 then
          region inner do
            a:=scatter(a,[0,2],[9,7])
          end
        else a:=update(a,0,5) end
        assert saved[0]==0
        return a
      end|}
    (Ok "[9,1,7,3]");
  both
    {|fun main() => (r:Bytes) do
        var a=iota(0)
        a:=iota(0)
        buffer b:Nat capacity 0 do
          bufferReserve(b,2)
          assert tryAppend(b,a)
          return bufferValues(b)
        end
      end|}
    (Ok "[]");
  (* Each occurrence of row and each escaping read must keep its value. *)
  both
    {|fun main() => (r:Array[Array[Nat,2],2]) do
        let row=iota(2)
        var rows=[row,row]
        let saved=rows
        let first=rows[0]
        rows:=update(rows,0,update(rows[0],1,9))
        assert first[1]==1
        assert row[1]==1
        assert saved[0][1]==1
        return rows
      end|}
    (Ok "[[0,9],[0,1]]");
  both
    {|fun main() => (r:Array[Array[Nat,2],2]) do
        let row=iota(2)
        var rows=[row,row]
        region inner do
          rows:=update(rows,0,update(rows[1],1,9))
        end
        rows:=update(rows,1,update(rows[1],0,8))
        return rows
      end|}
    (Ok "[[0,9],[8,1]]");
  both
    {|fun main() => (r:Array[Array[Array[Nat,2],2],2]) do
        let row=iota(2)
        let rows=[row,row]
        var cube=[rows,rows]
        var i:Nat=1
        cube:=update(cube,i,update(cube[i],0,update(cube[i][0],1,7)))
        return cube
      end|}
    (Ok "[[[0,1],[0,1]],[[0,7],[0,1]]]");
  both
    {|fun main() => (r:Array[Array[Nat,2],2]) do
        let row=iota(2)
        var rows=[row,row]
        let saved=rows
        rows:=update(rows,0,update(rows[0],1,do rows:=[[5,6],[7,8]] return rows[1][1] end))
        assert saved[0][1]==1
        return rows
      end|}
    (Ok "[[0,8],[0,1]]");
  both
    {|fun main() => (r:Array[Array[Nat,2],2]) do
        store q:affine fn(Nat)->Array[Array[Nat,2],2] do
          let row=iota(2)
          let first:Array[Array[Nat,2],2]=handle e:Reader[Nat] in do
            var rows=[row,row]
            let saved=rows
            let n=perform e.get()
            rows:=update(rows,0,update(rows[0],1,n))
            assert saved[0][1]==1
            return rows
          end with return x=>x get(k)=>do storePush(q,k) return [row,row] end end
          let token=storeTake(q,0)
          return token(8)
        end
      end|}
    (Ok "[[0,8],[0,1]]");
  both
    {|fun main() => (r:Array[Array[Bool,2],2]) do
        let row=[true,false]
        var rows=[row,row]
        let saved=rows[0]
        let f=fun()=>saved
        var i:Nat=0
        while i<99 do
           rows:=update(rows,0,update(rows[0],1,not rows[0][1]))
           i:=i+1
        end
        assert not f()[1]
        return rows
      end|}
    (Ok "[[true,true],[true,false]]");
  both
    {|fun main() => (r:Array[Array[Nat,2],2]) do
        var rows:Array[Array[Nat,2],2]=[[1,2],[3,4]]
        var other=rows
        rows:=rows
        let saved=rows
        region inner do
          rows:=other
          other:=update(other,1,update(other[1],1,5))
          rows:=update(rows,1,update(rows[1],0,7))
        end
        assert saved[1][0]==3
        assert other[1][0]==3
        return rows
      end|}
    (Ok "[[1,2],[7,4]]");
  both
    ~limits:{ Interpret.steps = 1000; elements = 7 }
    {|fun main() => (r:Nat) do
        let row=iota(2)
        var rows=[row,row]
        rows:=update(rows,0,update(rows[0],1,9))
        return rows[0][1]
      end|}
    (Error "ResourceExhausted: element budget");
  let limits = { Interpret.steps = 1000; elements = 5 } in
  both ~limits "fun main() => (r:Bytes) do var a=iota(3) a:=update(a,1,8) return a end"
    (Error "ResourceExhausted: element budget");
  both ~limits "fun main() => (r:Bytes) do var a=iota(3) a:=update(a,3,8) return a end"
    (Error "BoundsError");
  with_file "" (fun exe ->
      let cc = Option.value (Sys.getenv_opt "CC") ~default:"cc" in
      let status, _, err =
        execute cc
          [
            "-std=c11";
            "-O1";
            "-fsanitize=address,undefined";
            "-pthread";
            "-I../runtime";
            "native_memory_probe.c";
            "-o";
            exe;
          ]
      in
      ensure (status = Unix.WEXITED 0) err;
      let status, _, err = execute exe [] in
      ensure (status = Unix.WEXITED 0 && err = "") err);
  Printf.printf "%d native memory, lifetime and ownership checks passed\n" !checks
