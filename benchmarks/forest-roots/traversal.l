import "../../stdlib/parent_vectors.l" as ParentVectors

fun forestRoots[n:Nat](parent:Array[Nat,n],depth:Array[Nat,n]) => (roots:Array[Nat,n])
    effects {} requires forall item in parent. item<n
    requires forall i in iota(n).
        parent[i]==i or depth[parent[i]]<depth[i]
    ensures all(roots<n)
    ensures parent[roots]==roots
    ensures forall i in iota(n). ParentVectors::ancestor(parent,i,roots[i])
do
    var result:Array[Nat,n]=iota(n)
    var index:Nat=0
    while index<n
        invariant index<=n
        invariant forall i in iota(n). result[i]<n
        invariant forall i in iota(index). result[i]==ParentVectors::ancestorAt(parent,i,n)
        decreases n-index
    do
        let root=ParentVectors::ancestorAt(parent,index,n)
        result:=update(result,index,root)
        index:=index+1
    end
    return result
end

fun main() => (result:Nat) do
    let parent:Array[Nat,32]=[0,0,1,3,3,4,5,6,7,8,9,10,11,12,13,14,
        15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
    let depth=iota(32)
    return sum(forestRoots(parent,depth))
end
