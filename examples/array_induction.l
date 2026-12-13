theorem sumLower[n:Nat](input:Integer[n]):
    (forall value in input. value>=1) implies sum(input)>=toInteger(n)
proof
    assume forall value in input. value>=1
    induct input by auto
end

fn countBound[n:Nat](input:Nat[n]) returns(result:Nat)
    ensures result==n
do
    have size(input)==n proof
        induct input by auto
    end
    return size(input)
end

fn naturalLower[n:Nat](input:Nat[n]) returns(result:Nat)
    requires forall value in input. value>=1
    ensures result>=n
do
    have sum(input)>=n proof
        induct input by auto
    end
    return sum(input)
end

fn main() returns(result:Nat) do
    return countBound([3,7,11])
end
