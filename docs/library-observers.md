# 普通库函数的证明接口

纯函数调用可以保留稳定的逻辑身份（stable observation identity），作为普通定理和重写规则的对象。这个身份与调用的定义域、函数的总性（totality）证据分别检查。写上 `total` 不会自动产生证据。

```text
fun pred(x:Nat) => (r:Nat)
    effects {} requires x>0
    ensures r+1==x
do return x-1 end

rewrite theorem predLaw(x:Nat):x>0 implies pred(x)+1==x
proof
    assume x>0
    show pred(x)+1==x by auto
end
```

去掉定理中的 `x>0` 会使定义域义务失败。即使等式能够被约掉，源表达式的定义域仍必须成立。前置条件自身的除零、越界等定义域，以及参数的形状要求，也必须在调用处建立。

## 契约与定义

通过验证的后置条件可以描述循环函数，不需要把循环本体展开为一个表达式：

```text
fun count(n:Nat) => (r:Nat) effects {} ensures r==n do
    var i:Nat=0
    while i<n invariant i<=n decreases n-i do i:=i+1 end
    return i
end

rewrite theorem countLaw(n:Nat):count(n)==n
proof show count(n)==n by auto end
```

同样的接口支持已经验证递减性的递归函数。简单的局部函数定义可以按需展开一步，保留原始归纳假设；例如下面的定理没有借用额外的函数后置条件：

```text
fun down(n:Nat) => (r:Nat) effects {} do
    if n==0 then return 0 else return down(n-1) end
end
rewrite theorem downLaw(n:Nat):down(n)==0
proof induct n by auto end
```

泛型参数、形状参数和跨模块函数身份都保留在观察项中。重写时实例化类型与形状，并检查重复形状参数的相等义务。存在长度见证的返回值用调用结果的 `size` 实例化见证；同一纯函数的相同实参不会因调用位置不同而产生不同的逻辑身份。跨模块推理使用公开的已验证契约和导出的定理，不展开模块的私有实现。函数内部的局部变量、buffer 或已处理的 effect 不妨碍纯接口；它们的安全性、终止性和返回契约必须先通过普通函数验证。

## 证据顺序

验证器逐轮建立证据：函数只能使用上一轮已建立的定理；随后定理才能使用已完成的函数契约。函数的传递调用依赖也必须验证通过，忽略一次失败调用的返回值不能掩盖这个依赖。没有新证据时停止。不完整的验证不会发布契约，错误的 `total` 声明、未证明的循环、非递减递归，以及函数与定理相互假设的环都不能启动这条证据链。

报告保存前置验证的义务，标为 `independent observer:`；使用函数契约的推导记录 `contract:函数名`。缓存区分已验证的函数模板与模块指纹。重放（replay）重新检查相同的建立顺序。

有限执行预算、实际分配失败仍可能中止运行；这里的总性沿用 L 的数学定义域和终止判断。

## 总回调和只读资源

```text
fun use(f:fn(Nat)->Nat effects {},x:Nat) => (r:Nat)
    effects {} ensures r==f(x)
do return f(x) end

rewrite theorem applyLaw(f:fn(Nat)->Nat effects {},x:Nat):use(f,x)==f(x)
proof show use(f,x)==f(x) by auto end

fun len(b:borrow Buffer[Nat]) => (r:Nat)
    effects {} ensures r==bufferLength(b)
do return bufferLength(b) end
```

`fn(T)->U effects {}` 把终止和安全保证放在箭头类型中。重写头要求可用于逻辑观察的纯回调。带 effect 的回调也可以用行约束单独要求终止。

只读借用观察的逻辑身份含当前存储状态。写入、截断或更改区间后，不能用旧结果替换新调用。修改借用实参的函数继续走状态契约和帧规则（frame rule）。函数的 effect 行为空并不能单独证明它只读。

简单的递归定义还可为[自动归纳](inductive-proofs.md#induction-from-definitions)提供方案。选择方案前须有总性证据，自动化不跨过私有模块边界。

测试在 `tests/observer_contracts.ml`，覆盖条件、循环、递归、归纳、泛型、量化定义域、局部资源、跨模块调用、缓存失效，以及对应的不安全反例。
