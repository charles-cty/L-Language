import "../stdlib/sequence.l" as Seq
import "../stdlib/set.l" as S
import "../stdlib/map.l" as M
import "../stdlib/multiset.l" as Bag

fun main() => (r:Nat)
    effects {} ensures r==3
do
    let xs:Array[Nat,2]=[1,2]
    let three:Nat=3
    let unpack(n,ys)=Seq::appendNat(xs,3)
    assert n==3
    assert Seq::atNat(ys,2)==three
    have concat(xs,[three])[2]==3 by Seq::readAppend(xs,three)
    let s=S::insert([false,false,false],1)
    assert S::contains(s,1)
    let m:Array[M::Entry[Nat],3]=[M::Missing,M::Missing,M::Missing]
    let updated=M::putNat(m,1,3)
    let entry=M::getNat(updated,1)
    assert entry==M::Present(three)
    have update(m,1,M::Present(three))[1]==M::Present(three) by M::readWrite(m,1,three)
    let counts:Array[Nat,3]=[0,2,0]
    let more=Bag::insert(counts,1)
    return Bag::count(more,1)
end

// The generic contracts retain the key and position bounds across updates.
fun replaceThenRead[A,n:Nat](xs:Array[A,n],m:Array[M::Entry[A],n],i:Nat,x:A)
    => (r:(A,M::Entry[A]))
    effects {} requires i<n
do
    let ys=Seq::replace(xs,i,x)
    let updated=M::put(m,i,x)
    return (Seq::at(ys,i),M::get(updated,i))
end
