rewrite theorem chooseSmaller(x:Integer,y:Integer):
    x<=y implies (if x<y then x else y end)==x
proof
    assume x<=y
    show (if x<y then x else y end)==x by arithmetic
end

rewrite theorem chooseLarger(x:Integer,y:Integer):
    y<=x implies (if x<y then y else x end)==x
proof
    assume y<=x
    show (if x<y then y else x end)==x by arithmetic
end

rewrite theorem selectionLength[A,n:Nat](mask:Array[Bool,n],xs:Array[A,n]):
    (size(compress(mask,xs))<=n iff true)
proof
    induct (mask,xs) by auto
end
