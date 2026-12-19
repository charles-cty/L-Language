module ExtremaLaws

import "reduction_laws.l" as Reduction

export theorem minimumBound[n:Nat](input:Array[Integer,n],index:Nat):
    index<n implies minimum(input)<=input[index]
proof
    assume index<n
    show minimum(input)<=input[index] by Reduction::minimumLeItem(input,index)
end

export theorem maximumBound[n:Nat](input:Array[Integer,n],index:Nat):
    index<n implies input[index]<=maximum(input)
proof
    assume index<n
    have maximum(input)>=input[index] by Reduction::maximumGeItem(input,index)
    show input[index]<=maximum(input) by arithmetic
end

export theorem allNonnegative[n:Nat](input:Array[Integer,n]):
    n>0 implies (all(input>=0) iff minimum(input)>=0)
proof
    assume n>0
    have (forall value in input. value>=0) iff minimum(input)>=0
        by Reduction::minimumLowerBound(input,toInteger(0))
    show all(input>=0) iff minimum(input)>=0 by arithmetic
end

export theorem minTranslation[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies minimum(offset+input)==offset+minimum(input)
proof
    assume n>0
    have (forall value in input. value>=minimum(input)) iff minimum(input)>=minimum(input)
        by Reduction::minimumLowerBound(input,minimum(input))
    have forall value in input. value>=minimum(input) by arithmetic
    have (forall value in offset+input. value>=offset+minimum(input)) by arithmetic
    have (forall value in offset+input. value>=offset+minimum(input)) iff
        minimum(offset+input)>=offset+minimum(input)
        by Reduction::minimumLowerBound(offset+input,offset+minimum(input))
    have minimum(offset+input)>=offset+minimum(input) by arithmetic

    have (forall value in offset+input. value>=minimum(offset+input)) iff
        minimum(offset+input)>=minimum(offset+input)
        by Reduction::minimumLowerBound(offset+input,minimum(offset+input))
    have forall value in offset+input. value>=minimum(offset+input) by arithmetic
    have (forall value in input. value>=minimum(offset+input)-offset) by arithmetic
    have (forall value in input. value>=minimum(offset+input)-offset) iff
        minimum(input)>=minimum(offset+input)-offset
        by Reduction::minimumLowerBound(input,minimum(offset+input)-offset)
    have minimum(input)>=minimum(offset+input)-offset by arithmetic
    show minimum(offset+input)==offset+minimum(input) by arithmetic
end

export theorem maxTranslation[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies maximum(offset+input)==offset+maximum(input)
proof
    assume n>0
    have (forall value in input. value<=maximum(input)) iff maximum(input)<=maximum(input)
        by Reduction::maximumUpperBound(input,maximum(input))
    have forall value in input. value<=maximum(input) by arithmetic
    have (forall value in offset+input. value<=offset+maximum(input)) by arithmetic
    have (forall value in offset+input. value<=offset+maximum(input)) iff
        maximum(offset+input)<=offset+maximum(input)
        by Reduction::maximumUpperBound(offset+input,offset+maximum(input))
    have maximum(offset+input)<=offset+maximum(input) by arithmetic

    have (forall value in offset+input. value<=maximum(offset+input)) iff
        maximum(offset+input)<=maximum(offset+input)
        by Reduction::maximumUpperBound(offset+input,maximum(offset+input))
    have forall value in offset+input. value<=maximum(offset+input) by arithmetic
    have (forall value in input. value<=maximum(offset+input)-offset) by arithmetic
    have (forall value in input. value<=maximum(offset+input)-offset) iff
        maximum(input)<=maximum(offset+input)-offset
        by Reduction::maximumUpperBound(input,maximum(offset+input)-offset)
    have maximum(input)<=maximum(offset+input)-offset by arithmetic
    show maximum(offset+input)==offset+maximum(input) by arithmetic
end

export theorem bounds[n:Nat](input:Array[Integer,n]):
    n>0 implies minimum(input)<=maximum(input)
proof
    assume n>0
    have minimum(input)<=input[0] by minimumBound(input,0)
    have input[0]<=maximum(input) by maximumBound(input,0)
    show minimum(input)<=maximum(input) by arithmetic
end

export theorem minimumIndex[n:Nat](input:Array[Integer,n]):
    n>0 implies exists i in iota(n). input[i]==minimum(input)
proof
    assume n>0
    case exists i in iota(n). input[i]==minimum(input) do
        show exists i in iota(n). input[i]==minimum(input) by reflexivity
    else
        have (forall v in input. v>=minimum(input)) iff minimum(input)>=minimum(input)
            by Reduction::minimumLowerBound(input,minimum(input))
        have forall v in input. v>=minimum(input) by arithmetic
        have forall i in iota(n). input[i]!=minimum(input) by arithmetic
        have forall v in input. v>=minimum(input)+1 by arithmetic
        have (forall v in input. v>=minimum(input)+1) iff minimum(input)>=minimum(input)+1
            by Reduction::minimumLowerBound(input,minimum(input)+1)
        have minimum(input)>=minimum(input)+1 by arithmetic
        show exists i in iota(n). input[i]==minimum(input) by arithmetic
    end
end

export theorem maximumItem[n:Nat](input:Array[Integer,n]):
    n>0 implies exists v in input. v==maximum(input)
proof
    assume n>0
    case exists v in input. v==maximum(input) do
        show exists v in input. v==maximum(input) by reflexivity
    else
        have (forall v in input. v<=maximum(input)) iff maximum(input)<=maximum(input)
            by Reduction::maximumUpperBound(input,maximum(input))
        have forall v in input. v<=maximum(input) by arithmetic
        have forall v in input. v!=maximum(input) by arithmetic
        have forall v in input. v<=maximum(input)-1 by arithmetic
        have (forall v in input. v<=maximum(input)-1) iff maximum(input)<=maximum(input)-1
            by Reduction::maximumUpperBound(input,maximum(input)-1)
        have maximum(input)<=maximum(input)-1 by arithmetic
        show exists v in input. v==maximum(input) by arithmetic
    end
end

export theorem offsetBound[n:Nat](input:Array[Integer,n],offset:Integer):
    n>0 implies (all(offset+input>=0) iff offset>=-minimum(input))
proof
    assume n>0
    calc
        all(offset+input>=0)
        iff (forall value in input. value>=-offset) by arithmetic
        iff minimum(input)>=-offset by Reduction::minimumLowerBound(input,-offset)
        iff offset>=-minimum(input) by arithmetic
    end
end

theorem i64FoldBounds[n:Nat](xs:Array[I64,n],seed:I64,index:Nat):
    foldl(min,seed,xs)<=(if index<n then xs[index] else seed end) and
    foldl(max,seed,xs)>=(if index<n then xs[index] else seed end)
proof
    induct xs do
        case empty do
            show foldl(min,seed,xs)<=(if index<n then xs[index] else seed end) and
                foldl(max,seed,xs)>=(if index<n then xs[index] else seed end) by arithmetic
        end
        case append do
            have foldl(min,seed,take(n-1,xs))<=(if index<n-1 then take(n-1,xs)[index] else seed end) and
                foldl(max,seed,take(n-1,xs))>=(if index<n-1 then take(n-1,xs)[index] else seed end)
                by induction
            show foldl(min,seed,xs)<=(if index<n then xs[index] else seed end) and
                foldl(max,seed,xs)>=(if index<n then xs[index] else seed end) by arithmetic
        end
    end
end

export theorem i64Bounds[n:Nat](xs:Array[I64,n],i:Nat):
    i<n implies minimum(xs)<=xs[i] and maximum(xs)>=xs[i]
proof
    assume i<n
    case i==0 do
        have foldl(min,xs[0],drop(1,xs))<=
            (if size(drop(1,xs))<size(drop(1,xs)) then drop(1,xs)[size(drop(1,xs))] else xs[0] end) and
            foldl(max,xs[0],drop(1,xs))>=
            (if size(drop(1,xs))<size(drop(1,xs)) then drop(1,xs)[size(drop(1,xs))] else xs[0] end)
            by i64FoldBounds(drop(1,xs),xs[0],size(drop(1,xs)))
        show minimum(xs)<=xs[i] and maximum(xs)>=xs[i] by arithmetic
    else
        have i-1<size(drop(1,xs)) by arithmetic
        have drop(1,xs)[i-1]==xs[i] by arithmetic
        have foldl(min,xs[0],drop(1,xs))<=(if i-1<size(drop(1,xs)) then drop(1,xs)[i-1] else xs[0] end) and
            foldl(max,xs[0],drop(1,xs))>=(if i-1<size(drop(1,xs)) then drop(1,xs)[i-1] else xs[0] end)
            by i64FoldBounds(drop(1,xs),xs[0],i-1)
        have foldl(min,xs[0],drop(1,xs))<=xs[i] and foldl(max,xs[0],drop(1,xs))>=xs[i] by arithmetic
        show minimum(xs)<=xs[i] and maximum(xs)>=xs[i] by arithmetic
    end
end

theorem natFoldMinConstant[n:Nat](xs:Array[Nat,n],value:Nat):
    (forall item in xs. item==value) implies foldl(min,value,xs)==value
proof
    assume forall item in xs. item==value
    induct xs do
        case empty do
            show foldl(min,value,xs)==value by arithmetic
        end
        case append do
            have forall item in take(n-1,xs). item==value by arithmetic
            have foldl(min,value,take(n-1,xs))==value by induction
            have xs[n-1]==value by arithmetic
            show foldl(min,value,xs)==value by arithmetic
        end
    end
end

theorem natFoldMaxConstant[n:Nat](xs:Array[Nat,n],value:Nat):
    (forall item in xs. item==value) implies foldl(max,value,xs)==value
proof
    assume forall item in xs. item==value
    induct xs do
        case empty do
            show foldl(max,value,xs)==value by arithmetic
        end
        case append do
            have forall item in take(n-1,xs). item==value by arithmetic
            have foldl(max,value,take(n-1,xs))==value by induction
            have xs[n-1]==value by arithmetic
            show foldl(max,value,xs)==value by arithmetic
        end
    end
end

export theorem natConstant[n:Nat](xs:Array[Nat,n],value:Nat):
    n>0 implies (forall item in xs. item==value) implies minimum(xs)==value and maximum(xs)==value
proof
    assume n>0
    assume forall item in xs. item==value
    have xs[0]==value by arithmetic
    have forall item in drop(1,xs). item==value by arithmetic
    have foldl(min,value,drop(1,xs))==value by natFoldMinConstant(drop(1,xs),value)
    have foldl(max,value,drop(1,xs))==value by natFoldMaxConstant(drop(1,xs),value)
    show minimum(xs)==value and maximum(xs)==value by arithmetic
end
