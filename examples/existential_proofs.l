theorem nonempty[n:Nat](input:Array[I64,n]):
    (exists value in input. value>7) implies n>0
proof
    assume exists value in input. value>7
    show n>0 by arithmetic
end

theorem weaken[n:Nat](input:Array[I64,n]):
    (exists i in iota(n). input[i]>7) implies
    exists i in iota(n). input[i]>0
proof
    assume exists i in iota(n). input[i]>7
    show exists i in iota(n). input[i]>0 by arithmetic
end

fun first[n:Nat](input:Array[I64,n]) => (result:I64)
    requires n>0
    ensures result==input[0]
do
    return input[0]
end

fun checkedFirst[n:Nat](input:Array[I64,n]) => (result:I64)
    requires exists value in input. value>7
    ensures result==input[0]
do
    have n>0 proof
        show n>0 by nonempty(input)
    end
    return first(input)
end

fun main() => (result:I64) do
    return checkedFirst([-3,11,5])
end
