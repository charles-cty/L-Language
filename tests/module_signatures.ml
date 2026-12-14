open L_language

let checks = ref 0

let ensure result message =
  incr checks;
  if not result then failwith message

let reject source =
  match Elaborate.parse_and_check ~file:"bad.l" source |> Prove.admit with
  | exception Diagnostic.Error _ -> incr checks
  | _ -> failwith ("expected rejection: " ^ source)

let load file = L_language.Modules.load ~file |> Elaborate.check

let run program =
  let admitted, report = Prove.Admission.check program in
  ensure (Prove.success (Lazy.force report)) "module proof incomplete";
  match Interpret.run admitted ~entry:"main" [] with
  | Ok value -> Interpret.display value
  | Error failure -> failwith failure.message

let () =
  let counter = load "../examples/modules/counter_main.l" in
  ensure (run counter = "42") "counter";
  ensure (Prove.replay counter (Prove.json counter (Prove.run counter))) "counter replay";
  let metadata = (Core.syntax counter).module_interfaces in
  ensure (List.length metadata = 3) "interface manifest";
  ensure
    (List.exists
       (fun (entry : Syntax.module_interface) -> entry.ascription = Some "Spec::COUNTER")
       metadata)
    "ascription";
  List.iter reject
    [
      "signature S do fn read(value:Missing) end end";
      "signature S do type T type T end";
      "signature S do include S end";
      "signature S do include Other end";
      "signature S do include T end signature T do include S end";
      "signature A do type T end signature B do include A type T end";
      "module Bad : S with type T = Nat signature S do type T end";
      "module Bad : S with type T = Base::T signature S do type T[A] end";
      "signature S do total fn both[n:Nat](xs:Nat[n],ys:Nat[n]) returns(r:Nat) end theorem \
       bad[n:Nat,m:Nat](xs:Nat[n],ys:Nat[m]):both(xs,ys)==0 end end";
      "signature S do type T fn read(value:T) returns(r:Nat) ensures r==value.data end end";
      "module Bad : S signature S do type T end";
      "module Bad : S signature S do type T[A] end record T do end";
      "module Bad : S signature S do record T do data:Nat end end record T do data:Bool end";
      "module Bad : S signature S do type T=Off|On end type T=Off|Other";
      "module Bad : S signature S do fn read(value:Nat) end end";
      "module Bad : S signature S do fn read(value:Nat) end end fn read(value:Bool) do end";
      "module Bad : S signature S do end export record Leak do end";
      "module Bad : S signature S do theorem fact(x:Nat):x==x end end";
      "module Bad : S signature S do theorem fact(x:Nat):x==x end end theorem fact(x:Nat):true \
       proof show true by auto end";
      "module Bad : S signature S do type T end record T do value:Nat invariant value>0 end fn \
       bad() returns(r:T) do return T{value=0} end";
      "record Token do value:Nat invariant unknown>0 end";
      "export record Token do value:Nat invariant value>0 end";
      "record Token do value:Nat invariant 1/value==1 end fn bad() returns(r:Token) do return \
       Token{value=0} end";
      "module Bad : S signature S do effect Reader2[A] do get:Unit->A resume tail_once end end \
       effect Reader2[A] do get:Unit->Bool resume tail_once end";
    ];
  let directory = Temp.file "l-signature-" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () ->
      Array.iter (fun name -> Sys.remove (Filename.concat directory name)) (Sys.readdir directory);
      Unix.rmdir directory)
    (fun () ->
      let put name text =
        let path = Filename.concat directory name in
        Certificate.write path text;
        path
      in
      let library text = ignore (put "library.l" text) in
      let client text = load (put "client.l" ("import \"library.l\" as L " ^ text)) in
      let hidden text =
        match client text |> Prove.admit with
        | exception Diagnostic.Error _ -> incr checks
        | _ -> failwith ("hidden member available: " ^ text)
      in
      let signature =
        "signature S do type T total fn read(item:T) returns(r:Nat) end total fn make(value:Nat) \
         returns(item:T) ensures read(item)==value end end"
      in
      ignore (put "api.li" signature);
      let implementation name =
        "module " ^ name
        ^ " : API::S import \"api.li\" as API record T do data:Nat end fn private() do end fn \
           make(x:Nat) returns(r:T) do return T{data=x} end fn read(x:T) returns(r:Nat) do return \
           x.data end"
      in
      library (implementation "Library");
      let source = "fn main() returns(r:Nat) ensures r==5 do return L::read(L::make(5)) end" in
      let first = client source in
      ensure (run first = "5") "roundtrip from contract alone";
      hidden "fn main() do L::private() end";
      hidden "fn main() returns(r:Nat) do return L::make(5).data end";
      hidden "fn main() returns(r:L::T) do return L::T{data=5} end";
      ignore (put "other.l" (implementation "Other"));
      let twice = client ("import \"library.l\" as Again " ^ source) in
      ensure
        (List.exists
           (fun (entry : Syntax.module_interface) -> entry.imports_used = [ "Library" ])
           (Core.syntax twice).module_interfaces)
        "duplicate alias dependencies";
      ignore
        (put "extended.li"
           {|import "api.li" as Spec
        import "other.l" as Original
        signature Extended do
          include Spec::S
          fn pass(value:Original::T) returns(result:Original::T) end
        end|});
      library
        {|module Library : API::Extended
        import "extended.li" as API
        import "other.l" as Base
        record T do data:Nat end
        fn read(t:T) returns(r:Nat) do return t.data end
        fn make(x:Nat) returns(r:T) do return T{data=x} end
        fn pass(x:Base::T) returns(r:Base::T) do return x end|};
      ensure
        (run
           (client
              {|import "other.l" as O
        fn main() returns(r:Nat) do return O::read(L::pass(O::make(7))) end|})
        = "7")
        "signature must resolve imports at definition";
      library (implementation "Library");
      hidden "import \"other.l\" as O fn main() returns(r:Nat) do return L::read(O::make(1)) end";
      let cache = Prove.Proof_cache.create () in
      ensure (Prove.success (Prove.run_incremental cache first)) "initial proof";
      let before = Prove.Proof_cache.hits cache in
      let api program =
        List.find
          (fun (item : Syntax.module_interface) -> item.owner = "Library")
          (Core.syntax program).module_interfaces
      in
      library (implementation "Library" ^ " fn another() do end");
      let second = client source in
      ensure
        ((api first).interface_hash = (api second).interface_hash)
        "private change changed interface";
      ensure
        ((api first).implementation_hash <> (api second).implementation_hash)
        "implementation hash";
      ensure (Prove.success (Prove.run_incremental cache second)) "replacement proof";
      ensure (Prove.Proof_cache.hits cache > before) "no client cache hits";
      ensure
        (not (Prove.replay second (Prove.json first (Prove.run first))))
        "stale report accepted";
      library
        "module Library : API::S import \"api.li\" as API type T=Some(Nat) fn read(t:T) \
         returns(r:Nat) do return match t with Some(x)=>x end end fn make(x:Nat) returns(r:T) do \
         return Some(x) end";
      let alternate = client source in
      ensure (run alternate = "5") "sum implementation";
      ensure ((api first).interface_hash = (api alternate).interface_hash) "representation leaked";
      library
        "module Library : API::S import \"api.li\" as API record T do data:Nat end fn read(t:T) \
         returns(r:Nat) do return 0 end fn make(x:Nat) returns(r:T) do return T{data=x} end";
      let bad = Prove.run_incremental cache (client source) in
      ensure
        (List.exists
           (fun (goal : Prove.evidence) -> goal.subject = "main" && not (Prove.proved goal))
           bad.goals)
        "unproved export reused";
      library
        {|module Library : S
          signature S do
            type T
            total fn make(x:Nat) returns(t:T) ensures true end
            total fn read(t:T) returns(r:Nat) end
            theorem law(x:Nat):read(make(x))==x end
          end
          record T do data:Nat end
          fn make(x:Nat) returns(t:T) do return T{data=x} end
          fn read(t:T) returns(r:Nat) do return t.data end
          theorem law(y:Nat):read(make(y))==y
          proof show read(make(y))==y by arithmetic end|};
      let use_law =
        {|fn main() returns(r:Nat) ensures r==5 do
            have L::read(L::make(5))==5 by L::law(5)
            let item=L::make(5)
            return L::read(item)
          end|}
      in
      ensure (run (client use_law) = "5") "theorem applied to a contracted result";
      ensure (not (Prove.success (Prove.run (client source)))) "implicit use of private body";
      library
        "module Library : S with type T = Base::T import \"other.l\" as Base signature S do type T \
         fn pass(x:T) returns(r:T) end end fn pass(x:T) returns(r:T) do return x end";
      ensure
        (run
           (client
              "import \"other.l\" as Base fn main() returns(r:Nat) do let \
               item:L::T=L::pass(Base::make(9)) return Base::read(item) end")
        = "9")
        "type sharing";
      library
        "module Library : S signature S do type Box[A,n:Nat] fn make[A,n:Nat](xs:Array[A,n]) \
         returns(r:Box[A,n]) end fn count[A,n:Nat](x:Box[A,n]) returns(r:Nat) ensures r==n end end \
         record Box[B,m:Nat] do data:Array[B,m] end fn make[B,m:Nat](ys:Array[B,m]) \
         returns(out:Box[B,m]) do return Box{data=ys} end fn count[B,m:Nat](box:Box[B,m]) \
         returns(out:Nat) do return size(box.data) end";
      ensure
        (run (client "fn main() returns(r:Nat) do return L::count(L::make([1,2])) end") = "2")
        "abstract dimensions";
      library
        "module Library : S signature S do type Box[A,n:Nat] total fn \
         contents[A,n:Nat](box:Box[A,n]) returns(r:Array[A,n]) end total fn \
         make[n:Nat](xs:Array[Nat,n]) returns(r:Box[Nat,n]) ensures contents(r)==xs end end record \
         Box[A,n:Nat] do data:Array[A,n] invariant size(data)==n end fn \
         make[n:Nat](xs:Array[Nat,n]) returns(r:Box[Nat,n]) do return Box{data=xs} end fn \
         contents[A,n:Nat](box:Box[A,n]) returns(r:Array[A,n]) do return box.data end";
      ensure
        (run
           (client
              "fn copy[n:Nat](xs:Array[Nat,n]) returns(r:Array[Nat,n]) ensures r==xs do return \
               L::contents(L::make(xs)) end fn main() returns(r:Nat) do return size(copy([3,5])) \
               end")
        = "2")
        "generic observation";
      library
        "module Library : S signature S do fn next(x:Nat) returns(r:Nat) requires x<=100 ensures \
         r>x end end fn next(value:Nat) returns(out:Nat) requires true ensures out==value+1 do \
         return value+1 end";
      ensure
        (run (client "fn main() returns(r:Nat) ensures r>1 do return L::next(1) end") = "2")
        "behavioral matching";
      hidden "fn main() returns(r:Nat) do return L::next(101) end";
      ensure
        (not
           (Prove.success
              (Prove.run (client "fn main() returns(r:Nat) ensures r==2 do return L::next(1) end"))))
        "stronger postcondition leaked";
      library
        "module Library : S signature S do theorem invalid(x:Nat):x==0 end end theorem \
         invalid(x:Nat):x==0 proof show x==0 by arithmetic end";
      hidden "fn main() do have 1==0 by L::invalid(1) end";
      library
        "module Library : S signature S do type T fn make(x:Nat) returns(r:T) requires x>0 end fn \
         read(x:T) returns(r:Nat) ensures r>0 end end record T do n:Nat invariant n>0 end fn \
         make(x:Nat) returns(r:T) do return T{n=x} end fn read(x:T) returns(r:Nat) do return x.n \
         end";
      ensure
        (run (client "fn main() returns(r:Nat) ensures r>0 do return L::read(L::make(4)) end") = "4")
        "private invariant";
      library
        "module Library : S signature S do effect Request[A] do get:Unit->A resume tail_once end \
         end effect Request[B] do get:Unit->B resume tail_once end";
      ensure (run (client "fn main() returns(r:Nat) do return 3 end") = "3") "effect matching";
      library
        {|module Library : S
        signature S do
          type Block[A,n:Nat]
          record Wrapper[A,n:Nat] do block:Block[A,n] end
        end
        record Block[B,m:Nat] do data:Array[B,m] end
        record Wrapper[B,m:Nat] do block:Block[B,m] end|};
      ensure
        (run (client "fn main() returns(r:Nat) do return 1 end") = "1")
        "nested record dimension renaming";
      library
        "module Library : S signature S do record Point do data:Nat end type \
         Choice=OkValue(Point)|NoValue end record Point do data:Nat end type \
         Choice=OkValue(Point)|NoValue";
      ensure
        (run
           (client
              "fn main() returns(r:Nat) do let choice:L::Choice=L::OkValue(L::Point{data=6}) \
               return match choice with L::OkValue(point)=>point.data L::NoValue=>0 end end")
        = "6")
        "transparent members");
  Printf.printf "%d named module signature checks passed\n" !checks
