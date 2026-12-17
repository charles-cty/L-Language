effect Ask do
  other: () -> Nat
  get: () -> Nat resumes (u,v) v==5 modifies {}
end
fun ask[e:Ask]() => (v:Nat) effects {e} ensures v==5
do return perform e.get() end
fun main() => (out:Nat) effects {} ensures out==22
do
  return handle e:Ask in ask[e]()+2 with
    return x=>x*3
    other()=>0
    get()=>resume(5)+1
  end
end
