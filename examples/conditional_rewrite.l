rewrite theorem cut(x:Integer,y:Integer):
    x==0 implies x*y==0
proof
    assume x==0
    show x*y==0 by arithmetic
end

fun client(x:Integer,y:Integer,z:Integer,w:Integer,irrelevant:Integer)
    requires x<=y
    requires y<=z
    requires z<=0
    requires x>=0
    requires irrelevant>=42
    ensures (x*w)*w==0
do end
