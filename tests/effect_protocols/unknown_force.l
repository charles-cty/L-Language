fun hide[e:Fail[Nat]](f:fn()->Nat effects {e}) => (v:Nat) effects {e}
    on e.fail(n) ensures false
do
    return f()
end

fun main() => (out:Nat) effects {} ensures out==0
do
    return handle e:Fail[Nat] in hide[e](fun()=>perform e.fail(7)) with
        return x => 0
        fail(n) => n
    end
end
