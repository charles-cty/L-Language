rewrite theorem cut(x:Integer):
    x<=0 implies max(x,0)==0
proof
    assume x<=0
    show max(x,0)==0 by arithmetic
end

fun client(x:Integer,y:Integer,z:Integer,irrelevant:Integer)
    requires x<=y
    requires y<=z
    requires z<=0
    requires irrelevant>=42
    ensures max(x,0)==0
do end
