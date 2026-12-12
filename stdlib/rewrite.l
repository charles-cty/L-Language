// The proof of this rule uses only the vector constructors and scalar arithmetic.
rewrite theorem maskedSum[n:Nat](mask:Bool[n],x:Integer[n]):
    sum(compress(mask,x))==sum(select(mask,x,0))
proof
    induct (mask,x) do
        case empty do
            show sum(compress(mask,x))==sum(select(mask,x,0)) by auto
        end
        case append do
            case mask[n-1] do
                show sum(compress(mask,x))==sum(select(mask,x,0)) by induction
            else
                show sum(compress(mask,x))==sum(select(mask,x,0)) by induction
            end
        end
    end
end
