theorem twice[n:Nat](input:Array[Integer,n]):
    input*2==input+input
proof
    show input*2==input+input by arithmetic
end

theorem shifted[n:Nat](input:Array[Integer,n]):
    (input+1)*2==(input+1)+(input+1)
proof
    calc
        (input+1)*2
        == (input+1)+(input+1) by twice(input+1)
    end
end

theorem positiveStep(x:Integer): x>=0 implies x+1>0
proof
    assume x>=0
    have x+1>=1 by arithmetic
    show x+1>0 by arithmetic
end

theorem positivePair(x:Integer): x>=0 implies x+2>0
proof
    assume x>=0
    have x+1>0 by positiveStep(x)
    show x+2>0 by arithmetic
end

fun main() => (result:Array[Nat,3]) do
    return [3,7,11]*2
end
