// These calculations use the checked standard theory and array extensionality.
theorem positiveSum[n: Nat](x: Array[Integer,n]):
    sum(compress(x > 0,x)) == sum(max(0,x))
proof
    calc
        sum(compress(x > 0,x))
        == sum(max(0,x)) by auto
    end
end

theorem distributeTwice[n: Nat](x: Array[Integer,n],y: Array[Integer,n]):
    (x+y)*2 == x*2+y*2
proof
    calc
        (x+y)*2
        == x*2+y*2 by arithmetic
    end
end

theorem mapComposition[n: Nat](x: Array[Integer,n]):
    map(fun(v:Integer)=>v*2,map(fun(v:Integer)=>v+1,x))
    == map(fun(v:Integer)=>(v+1)*2,x)
proof
    calc
        map(fun(v:Integer)=>v*2,map(fun(v:Integer)=>v+1,x))
        == map(fun(v:Integer)=>(v+1)*2,x) by arithmetic
    end
end
