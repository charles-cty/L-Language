# L 语言设计：面向演绎验证的数组语言

**范围**：语言的抽象语义、静态纪律、规范与证明接口。  
**配套文档**：[实现设计](language-implementation.md)。

> 原则1：Minimal but general. 以少量、通用、正交、可组合的机制承载语言能力。受 Koka 语言的设计原则启发。
> 原则2: Be able to reason about code. 程序员要能够对代码进行推理，受到 Dijkstra, Hoare, Iverson, Lamport, ... 等计算机科学家的思想启发。
> 原则3：优先级上，正确性与语义明确性 > 数学可推理性与证明稳定性 > 通用软件表达能力 > 性能 > 语法便利性。性能和实用性仍是约束，而非事后附加。

语言名称为 **L**。含数学符号的核心判断、推理规则及公式均为元语言。APL 是 L 的数组语义、代数和编程方法论来源；文中提及 APL 时指该语言或其传统，L 的具体语义由本文定义。

**阅读指引**：§1–3 是设计的基础原理(rationale)；§4–8 是语言核心；§9–10 是验证核心；§11–13 是通用软件能力、保证与语义摘要；§14 是研究索引。

## 1. 目标

L 面向需要演绎验证（一种形式化验证）的日常软件。它试图让程序、数学规范、程序推导及证明共享一套简洁、可执行或可解释的形式表达语言；通过整体数据变换、非干涉纪律和结构化存储，减少验证问题本身的复杂度；通过编译器分析与专用证明规则，使开发者主要承担数学推理，而不承担求解器工程。

程序的关键正确性论证可以通过代码、结构化文字、纸笔或白板完成，并直接转化为可检查的证明。

Memory safety is a mandatory language guarantee for every executable L program,
including programs with incomplete functional proofs. An implementation must
reject an unsupported safety obligation or enforce a specified runtime check
before the operation.

相关：Koka 的 minimal but general；Iverson 的 *Notation as a Tool of Thought*；Dijkstra、Gries 的 program calculation；Bird–Meertens formalism。[R1–R3]

## 2. 核心架构：四个机制，一种证明纪律

| 机制 | 负责的维度 |
|---|---|
| CBPV（含代数数据类型、高阶函数） | 值、计算、求值与组合 |
| 数组演算 | 形状、秩、索引与整体数据变换 |
| 区域化代数效应 | 局部状态、外部操作、失败、控制 |
| SCI 与结构化区域 | 权限、非干涉、生命周期、续延使用 |
| Specification Logic（横切） | 行为契约、精化、程序演算与证明 |

CBPV 是统一的程序核心；数组是其中的值与具有数学语义的计算构造；效应是计算的行为接口；SCI 与区域是核心类型判断上的静态纪律；Specification Logic 是关于该核心语言的规范逻辑。

## 3. 共同表达语言与表面语法

### 3.1 英文名称优先，保留数组语义

L 保留 APL 的数组值、整体运算、秩提升、索引代数、高阶组合子及程序演算方法，但不要求源码采用 APL 字形或传统数学排版。程序、规范与证明共享表达式和数学语义；推理可以采用等式链，也可以采用结构化文字。推理能力来自语言的结构和定律，而非特定字形。

源码采用唯一规范语法：ASCII 标识符、英文名称与关键词、少量常见 ASCII 运算符；UTF-8 字符串和注释不受此限。标识符匹配 `[A-Za-z_][A-Za-z0-9_]*`，区分大小写；不对标识符进行 Unicode 兼容归一化。数学元语言、论文和工具展示可以使用 Unicode，但不引入第二套正式源码拼写。`map`、`sum`、`rank` 等是标准绑定，不是保留字；名称解析确定其身份，普通同名函数不自动获得标准定理。仅为真正的语法构造保留关键词，不为每个组合子增加特殊文法。

| 类别 | 规范拼写及含义 |
|---|---|
| 数值及基本类型 | `Bool`、`Nat`、`Integer`、`I64`、`()`、`!`；可执行范围见 §5.4 |
| 类型与形状 | `x: A`、`fn(A) -> B`、`Array[A,n]`、`Array[A,m,n]` |
| 产品与数组 | `(a, b)`、`(A, B)` 为产品值与类型；`()` 为单位类型及其唯一值，`[a,b]` 为向量字面量，`[]` 为空向量（由上下文确定元素类型）；拼接用 `concat` |
| 绑定与状态 | `let x = e` 计算一次并绑定不可变值；`var x = e` 创建局部可变位置（可写 `var x: A = e`）；`x := e` 修改已有位置，需写权限；`x.0`、`x.1` 分别投影产品的前两个分量 |
| 函数与计算 | `fun f(x: A) => (r: B) ... do ... end`；`f(x)`；`fun(x: A) => e` 为匿名函数；`return e` 返回值 |
| 算术与关系 | `+ - * /`；`< <= > >=` 可按 §5 提升；`==` 是结构值相等（标量 Bool），`rank(eq,(0,0))(a,b)` 逐元素比较 |
| 逻辑 | `true`、`false`、`not`、`and`、`or`、`implies`、`iff`、`forall`、`exists`；数组布尔组合用 `rank` 应用 `boolNot`、`boolAnd` 和 `boolOr`，用 `all` 和 `any` 归约 |
| 契约 | `requires P`、`ensures Q`、`on instance.operation(payload) ensures R`、`effects {...}`、`where r: !div`、`old(e)`、`assert P`、`invariant P`、`decreases e` |
| 规格关系 | `independent(a,b)` |
| 效应 | `effects { ... }`、`effect`、`perform`、`handle`、`k(value)` |
| 证明 | `theorem`、`proof`、`calc`、`by`、`assume`、`have`、`show`、`induct`、`case`、`witness`、`end` |
| 注释 | `//` 到行末 |

`do … end` 可以作为表达式，按顺序执行绑定、赋值和其他语句，并产生最后一个表达式的值。正常到达块末尾时，没有结果表达式的块产生 `()`。`return e` 提前结束最近的值块或函数体。非 unit 函数体也可以用最后一个表达式返回结果。条件、匹配和资源作用域可以组合这些块。[块表达式](value-blocks.md)

### 3.2 应用、求值和表达式

命名函数可直接接受多个显式参数；不引入隐式柯里化或偏应用。需要派生函数时使用普通函数值，例如 `fun(x: A) => f(a,x)`；捕获受 SCI 及区域纪律约束。`rank(f,1)` 是正常返回函数值的高阶组合子。静态形状参数用 `fun f[n: Nat](...)` 声明，可由实参推断。

函数类型用 `fn(参数类型列表) -> 结果类型` 表示。`fn() -> A` 有零个参数，`fn(()) -> A` 有一个 unit 参数。`fn(A, B) -> C` 有两个参数，`fn((A, B)) -> C` 有一个二元组参数。`!` 是无值的类型。声明 `fun stop(...) => (r: !)` 表示该函数没有正常返回值，例如它总是通过终止型效应请求退出。

[具名泛型函数作为值](generic-functions.md#named-functions-as-values)时，每处引用由期望的箭头类型确定一个实例。例如 `let f:fn(Nat)->Nat=identity` 选定了 `Nat` 实例。调用 `apply(identity,42)` 时，`identity` 的签名先约束输入和输出类型相同，后续实参和结果上下文可以进一步确定类型。没有类型上下文的 `let f=identity` 仍会因类型参数未确定而被拒绝。

产品分量可用 `.0`、`.1` 等零基投影访问。索引从 0 开始，`x[i]` 是标量索引，`x[I]` 是相应的 gather；形状、合法范围及 cell 规则见 §5。`-` 同时作为一元取负和二元减法。`add`、`sub`、`mul` 等普通函数绑定可作为高阶参数，遵循相同的标量数值语义。基本运算符具有常规优先级，按从紧到松排列：调用/索引/字段访问；一元 `-` 与 `not`；`* /`；`+ -`；比较与 `==`（不允许连写）；`and`；`or`；`implies`（右结合）；`iff`（不允许连写）。算术二元运算及 `and`、`or` 左结合。量词体延伸到当前公式边界，可用括号限定。复杂函数与数组操作统一用显式参数边界，不引入用户自定义中缀优先级。

`==` 只对具有已定义结构相等的类型有效，数组先比较形状，再逐项比较；结果是标量 Bool，不参与秩提升。它不比较函数行为、引用地址或资源身份。用 `rank(eq,(0,0))(a,b)` 比较可比较的元素；`x > 0` 等比较也可提升。

### 3.3 函数接口、契约与动态形状

函数接口按“函数头 → 契约 → `do` → 可执行体 → `end`”排列。`requires` 在入口解释，`ensures` 在正常返回时解释。重复条款取合取，省略 `requires` 等价于 `requires true`。`=> (r: T)` 为正常结果声明名称和类型，名称只在正常后置条件中使用。`return` 的值按声明的类型检查。省略结果子句时，结果类型为 `()`。

`=> exists k: Nat. (r: Array[A,k])` 中 k 是本次正常返回产生的形状见证，不是入口参数。返回时根据形状构造存在包；调用者以 `let unpack (k, r) = f(x)` 解包，k 在该局部作用域中新鲜，不能未经重新打包逃出。失败条款不绑定正常结果或其见证。只有接口没有函数体的声明用 `signature fun ... end`，在模块接口或原语规范中出现；实现必须满足其规格，或作为明确的可信依赖报告。

以下例子采用数学 `Integer`，Bool 与 Integer 不作隐式转换：

```text
fun positives[n: Nat](x: Array[Integer,n])
    => exists k: Nat. (r: Array[Integer,k])
    ensures k <= n
    ensures r == compress(x > 0, x)
    ensures all(r > 0)
do
    return compress(x > 0, x)
end

fun sumPositive[n: Nat](x: Array[Integer,n])
    => (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    return sum(rank(max,(0,0))(0, x))
end
```

第一个例子规范稳定筛选，第二个例子展示规范与实现共享数组表达式。空输入时 `sum([])` 为 0，`all([])` 为 true（元素类型由调用上下文确定）。

| 类别 | 例中的内容 | 检查责任 |
|---|---|---|
| 输入类型约束 | `n: Nat`、`x: Array[Integer,n]` | 调用实参必须满足类型与形状要求；n 可为 0 |
| 前置条件 | 省略，即 true | 调用者无需证明额外的入口命题 |
| 结果类型 | `exists k: Nat. Array[Integer,k]` | 实现正常返回长度见证及对应向量；已有 `k >= 0` |
| 后置条件 | `k <= n`、结果等式、元素为正 | 实现须在正常返回时建立；调用者在正常返回后可使用 |

非空要求是实际的前置条件：

```text
fun first[n: Nat](x: Array[Integer,n])
    => (r: Integer)
    requires n > 0
    ensures r == x[0]
do
    return x[0]
end
```

调用者必须建立 `n > 0`；函数体据此证明索引合法。前置条件本身不定义运行时失败；需要动态检查的接口须另行规定失败出口。无额外入口要求也不表示必定正常返回。总性、失败和资源充足性见 §9.1。

### 3.4 规范是表达式语言的保守扩展

在逻辑中，已证明总、纯且在给定定义域内正常返回的程序表达式沿用其数学语义；部分函数只能在已建立定义域的上下文中使用。量词写作 `forall i in D. P` / `exists i in D. P`（有界域）。不把任意布尔数组当作命题；用 `all` 或 `any` 形成标量 Bool。

`old(e)` 表示当前函数调用入口对 e 的逻辑快照，且 e 必须在入口有定义。执行代码不得依赖 ghost 值。

相关：APL、J、K、q、Nial、BQN、Futhark；Iverson；Program Calculation、Algebra of Programming；Mathematics of Arrays（MoA）；Isabelle/Isar 的结构化证明。[R2–R4,R9,R19]

## 4. 核心语义：Call-by-Push-Value

### 4.1 值与计算

以下为 CBPV 的示意类型语法：

```text
A, B ::= 𝟙 | 𝟘 | 𝔹 | 𝕀₆₄ | ℤ | A × B | A + B
       | Array(A,s) | U C
       | α | ∃n.A
C    ::= F_ε A | A → C
```

`F_ε A` 是可能产生效应 ε 并返回 A 的计算，`U C` 是挂起计算的值；`s` 是形状。效应注解位于返回计算上；函数值可表示为 `U(A → F_∅ B)`。产品、和类型承载记录、枚举、Option、Result 等。

最小计算构造：`return`、`bind`、`force`、函数抽象及应用、和类型消去、递归/迭代、数组构造及组合子、区域引入、效应操作和处理。值构造包含变量、常量、产品、和类型、已构造数组与 thunk。区分总计算、可能失败和可能发散。

核心等式（需满足类型、线性使用与语义前提）：

```text
bind (return v) k ≃ k v
force (thunk M)  ≃ M
bind M return    ≃ M
bind (bind M k) h ≃ bind M (λx. bind (k x) h)
```

这里的 `return`、`bind`、`force`、`thunk` 是 Core 构造的元语言名称；L 源程序使用 §3 的绑定、应用和控制构造展开到它们。这些等式使用计算等价 `≃`，前提包含相同的可观察行为。

### 4.2 纯度、被动性与局部状态

- **纯、总计算**：无外部可观察效应，在定义域中终止，可以解释为数学函数。
- **被动计算**：允许读取明确的可变资源，不写入它们；其结果可能依赖当前状态。
- **主动计算**：可以写入明确授权的资源或执行其他效应。

局部状态可以封装在纯函数内部。

相关：Idealized Algol、Reynolds、Levy 的 CBPV、Prism、runST。[R5–R8]

## 5. 数组演算与类型

### 5.1 逻辑数组模型

数组 `Array(A,s)` 是一对 `(s, f)`，其中 `s ∈ ℕ*`，`f : Index(s) → A`，`Index(s) = ∏ⱼ [0,sⱼ)`。L 统一用 `Array[A,d0,...]` 声明固定秩数组类型，首项是元素类型，其余各项是轴的长度。秩为形状长度，元素数为各维乘积。零秩数组 `Array[A]` 包含一个元素，任一维为零则为空数组。值相等指形状相同且元素逐一相等。

默认规则数组、同质元素类型。记录与和类型可以作为元素。异构列表用和类型或产品。逻辑数组不承诺具体的 AoS/SoA 或连续布局。

### 5.2 形状与秩

形状是类型索引；允许静态未知、运行时确定的自然数维度，以及显式存在形状。普通类型采用参数多态和受限依赖索引。

命名类型可绑定自身的维度参数。`Block[n]` 应用 `Block` 的维度参数，`Array[Block[n],m]` 表示由 `m` 个这种块组成的数组。数组各轴的长度可写为非负常量或稳定的 `Nat` 绑定。

静态秩多态允许通过 frame/cell 分解提升函数：函数作用于规定秩的 cell，输出 frame 与结果 cell shape 的拼接。规则只接受相同 frame 或空 frame 的复制。算术和比较运算符可按该规则自动提升，例如 `x + 1` 和 `x > 0`。普通函数按声明的类型调用。用 `map` 或 `rank` 显式应用到数组，例如 `rank(max,(0,0))(0,x)`。

### 5.3 数组构造的分层

名称是标准绑定，可由普通应用语法使用；编译器保留其已解析的组合子身份。

| 类别 | L 构造 | 关键语义 |
|---|---|---|
| 形状与索引 | `shape(x)`、`rankOf(x)`、`size(x)`、`iota(n)`、`tabulate(s,f)`、`x[I]` | 形状、秩、元素数、整数序列、按索引构造、gather |
| 变换 | `map(f,x)`、`rank(f,r)` | 显式提升、派生函数 |
| 布局与结构 | `take(k,x)`、`drop(k,x)`、`reshape(s,x)`、`transpose(x)`、`reverse(x)`、`concat(x,y)` | 合法切片、元素对应与拼接 |
| 递归与归约 | `foldl(f,e,x)`、`foldr(f,e,x)`、`scanl(f,e,x)` | 明确方向、基例、归纳规则 |
| 筛选 | `compress(m,x)` | 稳定筛选 |
| 更新 | `update(x,i,v)`、`scatter(x,I,v)`、`splitMut(a,k)` | 值更新、未修改位置保持、冲突规则、资源拆分 |
| 归约与排序 | `sum`、`sums`、`product`、`all`、`any`、`minimum`、`maximum`、`grade`、`sort` | 常用归约、排序和可复用定理 |

`map(f,x)` 将总纯函数应用于向量元素；更一般的 cell 提升用 `rank(f,r)` 产生函数值，例如 `rank(sum,1)(a)` 对矩阵各行求和。双参数 cell rank 可以用相应的 rank 产品表示。普通函数应用不隐式偏应用；`foldl(f,e,x)` 等是固定产品参数接口。需要部分应用可用显式匿名函数。

`take/drop` 对向量要求 `0 <= k and k <= size(x)`；`reshape` 必须保持元素数及规定的线性次序。默认 `transpose(x)` 反转轴次序，显式轴置换使用 `permuteAxes(order,x)`，必须给出合法排列。Gather 必须证明索引有效或进行明确的运行时检查。Scatter 要求索引唯一。`compress(m,x)` 取掩码为 true 的元素并保持次序及重复次数；要求同长度布尔掩码。

`foldl(f,e,x)` 固定左向累积（`f(acc,element)`），`foldr(f,e,x)` 固定右折叠（`f(element,acc)`），空输入返回 e。`scanl(f,e,x)` 包含初始值 e。`sum`、`product` 以相应右折叠及 0、1 为规范基准，`sums` 表示各非空前缀的 `sum`；`all`、`any` 对布尔向量归约，空输入分别为 true、false。更高秩的轴归约使用 `rank`。`minimum(x)` / `maximum(x)` 要求非空；二元 `rank(min,(0,0))(a,b)` / `rank(max,(0,0))(a,b)` 是逐 cell 比较运算。

`select(m,a,b)` 在已求值的两个值之间选择，m 为标量 Bool。用 `rank(select,(0,0,0))(m,a,b)` 逐元素选择。选择性求值用 `if P then M else N end`，P 为标量 Bool，只执行所选分支。它在 Core 中展开为 `Case`，不能用掩码乘法隐藏除零等定义域错误。一般守卫分支可派生为嵌套条件；必须覆盖所有情况或明确失败。

相关：APL/J/K/q/Nial/BQN、Remora、MoA、Futhark 的尺寸类型与唯一性类型、Mechanical Proofs in an Array-Combinator Language。[R4,R9,R10,R19]

### 5.4 数值、失败和总性

`I64` 的取值范围为 `[−2⁶³,2⁶³−1]`，运算溢出产生明确失败。`Nat` 用于形状与逻辑量化，执行时的尺寸表示仍须检查界限。所有边界、形状乘积和分配大小计算有明确溢出语义。机器整数运算默认检查失败。

除零、越界、容量不足等失败有明确结果或效应，不允许未定义行为。

## 6. SCI：非干涉、权限与使用纪律

### 6.1 判断形式与资源粒度

采用现代 SCI 思想，不照搬原始 Algol call-by-name 的规则。核心类型判断可写作：

```text
Γ ; Δ ; R ⊢ M : F_ε A
```

`Γ` 为可共享值及稳定逻辑假设，`Δ` 为资源环境，`R` 为区域关系。

资源有标识及足迹；独占可写权限不能与重叠的有效读写权限同时使用。读写集合 `Rd(M)`、`Wr(M)` 的静态近似必须健全。对于独立的存储访问，以下为非干涉的充分条件：

```text
Wr(M) ∩ (Rd(N) ∪ Wr(N)) = ∅
Wr(N) ∩ (Rd(M) ∪ Wr(M)) = ∅
```

对视图 `(ρ,s,φ,π)`，足迹由底层资源与索引映射 φ 决定，不由变量名决定。可写视图默认要求 φ 单射。

### 6.2 借用与区域

`splitMut(a,k)` 的两个子切片指向同一底层资源，区间采用半开边界。`k=0` 和 `k=n` 允许一侧为空。在子权限有效期间，父权限暂停；子权限归还之后才能恢复。容量变化或重新分配必须确保不存在仍可访问旧缓冲区的视图。

### 6.3 使用约束

顺序使用同一独占资源是允许的。

相关：Reynolds SCI；SCI Revisited；Idealized Algol；Ada/SPARK ownership/anti-aliasing；linear/affine types；Prism coeffects。[R5,R8,R11]

### 6.4 Shared evidence for safety and functional correctness

SCI supplies the footprint and permission facts used by the specification
logic. The specification logic can establish mathematical premises needed by
SCI. Both operate on the same checked Core and resource identities:

| Established fact | Memory-safety use | Functional-verification use |
|---|---|---|
| Valid indices | Authorize a writable view within an owned allocation | Relate each update to its logical element |
| Disjoint physical footprints | Split an existing exclusive permission | Preserve the other footprint's assertions by the frame rule |
| A loop's prefix invariant | Prove access bounds and initialized coverage | Prove the computed prefix has the required value |

A proof of disjointness can justify splitting a permission that the caller
already owns.

Facts about mutable resources name their state version and physical mapping.
A write invalidates dependent facts unless an established frame or preservation
rule retains them. A resize requires the absence of usable old views. Immutable
entry snapshots such as `old(e)` remain logical values after a state change.

## 7. 代数效应与处理器

### 7.1 操作、实例、规范

效应接口由操作签名组成。效应行记录有作用域的实例，处理器只消除自己处理的实例的一层标签。

函数值按参数类型、结果类型和潜在效应行统一。实例身份及标签重数必须匹配。检查闭合接口时，允许扩大 `div` 和 `trap` 静态标签的许可范围。高阶接口通过 `[r:Effect]` 和开放行共享效应。未标注的不可变局部 lambda 及其直接别名可以泛化最外层新引入的行尾，每次使用独立实例化。捕获的实例身份和外层刚性行变量保持不变。省略行标注时允许 `div` 和 `trap`，外部请求行为空。详见[回调行统一](effect-rows.md#unifying-callback-rows)。

检查计算时，函数体可以只使用声明许可的一部分效应。检查器单独核对处理后剩余的请求，不在此步骤特化行变量。资源权限和闭包捕获另行检查。这些规则分别参考 Koka 的开放行统一和 Prism 对效应与使用约束的区分。[R1,R8]

```text
effect State[A] do
    get: () -> A
    put: A -> ()
end
```

操作结果类型 `!` 表示没有正常返回；其他类型规定恢复时提供的值。所有续延统一遵循 affine 纪律，最多恢复一次，允许丢弃；操作声明不包含恢复等级。操作应用例如 `perform state.get()`、`perform state.put(v)`，其中限定名解析到已绑定的效应实例及操作。`effects { ... }` 在函数接口声明可能发生的具体实例/操作族；局部封装可隐藏新鲜实例。`effect` 只引入操作接口，失败出口和清理责任仍由协议规定。

操作和处理器是统一的扩展机制。文件系统使用显式能力；操作协议规定可观察结果、错误、状态。

采用深处理器：恢复时重新安装对应处理器，未处理的操作向外传播。操作接口可声明请求前提、恢复保证和资源修改范围；处理顺序具有可观察意义，不假设任意两个处理器交换。

效应族可以用 `state cell:Nat` 声明每实例的协议状态，当前支持一个 `Nat`、`Integer`、`I64` 或 `Bool` 单元。安装处理器时提供 `state current = initial`，并可附加 `invariant P` 和 `ensures (answer) Q`。私有可变单元供操作子句、返回子句和注解使用，受处理的计算只能通过操作访问它。初始化、每次恢复及每条答案路径都要建立不变式，正常返回、丢弃续延及非尾部恢复后缀都要建立答案谓词。`modifies {}` 保护外层资源，同时允许更新当前处理器的私有单元。

操作恢复保证中的 `old` 指向该次分派的状态。抽象调用和循环会遗忘可能修改的状态，两项形式实例可能别名，响应规则据此使旧状态事实失效。函数 `on` 子句约束所有匹配的逃逸请求，零次请求也满足这一约束。独立模块的契约不保证请求次数或顺序。一般轨迹、活性和延迟递归的下降证明仍有局限，详见[处理器契约](handler-contracts.md)和[验证条件生成](vcgen.md)。

### 7.2 恢复纪律与栈安全

| 控制等级 | 允许行为 | 地位 |
|---|---|---|
| abortive | 不恢复；按语义退出并清理 | 核心 |
| affine | 恢复零次或一次，允许非尾部恢复 | 核心 |

尾部恢复必须保证 proper tail resume；非尾部恢复返回整个 handler 的结果后可以继续计算。丢弃续延时必须清理其拥有的资源。

A resumable operation binds its affine continuation last. A clause such as
`get(k)=>k(5)` supplies a response directly. Passing `k` by value can
transfer it to a [scoped store](regions.md) for [delayed resumption](async.md).
The suspended computation owns the cleanup obligations of its local regions.
The effect row records the ambient permissions needed when it runs again.

相关：Plotkin–Pretnar algebraic effects；Koka；Prism；Soundly Handling Linearity。[R1,R8,R12]

## 8. 栈优先与区域存储

词法区域默认随作用域退出释放，长寿命数据使用显式外层/调用者区域。引用不能比其区域活得更久；退出时保证清理（包括失败退出）。区域可容纳动态大小数组。

函数返回数组遵循值语义；可在调用者指定的结果区域构造。局部区域不得通过返回值、闭包、续延或外部状态泄露引用。一个逻辑数组可由多个物理表示实现，但共享/视图必须遵守 SCI。

运行时可报告 `ResourceExhausted`（可见行为）。

相关：Algol 式栈存储；Tofte–Talpin region calculus；Ada/SPARK；Goose v4 draft。[R5,R11,R13]

### 8.1 Mandatory memory-safety contract

Every permitted access must refer to live storage, stay within its allocation
and logical view, use the correct type and alignment, and hold the required
permission. Every read must observe an initialized value. Releases and
continuation disposal must preserve these conditions for all remaining values.

| Obligation | Required treatment |
|---|---|
| Types, initialization, region escape, permission use, continuation use | Establish statically |
| Index bounds, view bounds, shape products, allocation sizes and offsets | Prove, or check before access/allocation under a specified failure contract |
| Allocation capacity and execution-stack limits | Enforce a budget or a checked allocation mechanism; exhaustion must preserve memory safety |
| Release and failure unwinding | Follow the checked ownership and cleanup protocol on every defined exit |

An interface that requires failure-free execution must prove the checks succeed.

### 8.2 Initialization, construction, and publication

Source bindings and mutable locations receive initialized values before use.
Array constructors establish every element of the published array.
An empty array is initialized without constructing an element.

An implementation may construct a value in private uninitialized storage. It
must track the initialized fields or elements and publish the value only after
construction succeeds. Partial failure cleans up exactly the initialized owned
parts and releases the unfinished allocation. It must neither inspect nor
destroy uninitialized bytes.

For a buffer, logical length covers initialized elements and does not exceed
capacity. An append initializes new elements before publishing the increased
length. A failing append retains the previously published contents.
Reserve and resize specify their commit point and the state preserved on failure. Physical
size, alignment, and offset calculations use checked arithmetic before pointer
formation or allocation.

### 8.3 Lifetime transitions and failure cleanup

A region reset is permitted only after its live borrows have ended. Returned
arrays live in the caller's result region.

The implementation records cleanup obligations as resources are acquired.
Normal return, an explicit failure, and abandonment of a continuation discharge
each obligation once, in reverse acquisition order consistent with resource
dependencies. Borrow return restores the parent permission after its children
are no longer usable. It leaves the current state intact unless the operation's
contract explicitly provides rollback.

Memory and permission cleanup must terminate, require no fresh allocation, and
perform no resumable user operation. This permits safe cleanup after allocation
failure. External actions such as closing a file have their own protocols. A
reported close error must leave ownership in a specified state; it must not
skip remaining memory cleanup or cause a second release.

An abortive handler cannot retain a reference or capability into a discarded
region.

## 9. Specification Logic：行为规范与程序演算

### 9.1 逻辑接口

保留 Reynolds Specification Logic 的核心思想：以契约表达部分正确性、完全正确性与资源非干涉。

```text
⦃P⦄ M ⦃Q⦄       部分正确性（正常返回时 Q 成立）
[P] M [Q]         完全正确性（指定前提下终止并满足 Q）
M # P             M 不改变 P 的观察
```

失败、外部效应与发散应在行为模型中显式区分。一般计算规格使用正常后置条件 `Qok(v,σ')`、失败后置条件 `Qerr(e,σ')` 和初始状态 `σ`。总性和正常返回保证可单独声明。状态包含必要的抽象资源。

L 的函数接口在 `do` 前使用 `requires P`、正常 `ensures Q` 和 `on instance.operation(payload) ensures R`。操作条款按实例和操作匹配，覆盖所有逃逸的对应请求，并可描述中止时的载荷与资源状态。行中排除 `div` 要求证明终止，排除 `trap` 要求证明执行路径的源级检查安全。显式中止属于终止出口。正常返回的保证还要求排除逃逸中止。这些证明以资源充足为前提。资源耗尽政策见 §8。中间断言、循环不变量和终止度量使用 `assert`、`invariant`、`decreases`。

标准顺序规则：

```text
wp(return v,Q) = Q(v)
wp(bind M k,Q) = wp(M,λv.wp(k(v),Q))
```

上述是省略状态参数的表示。相关：Dijkstra predicate transformers、Dijkstra Monads for All。[R14]

SCI 支持以下框架原则（数学元语言）：

```text
⦃P⦄ C ⦃Q⦄    C # R
------------------
⦃P ∧ R⦄ C ⦃Q ∧ R⦄
```

高阶过程参数可具有行为契约。规范应支持私有表示、抽象状态；调用者只依赖公开规格。

### 9.2 证明是演算，而非搜索脚本

证明语言首先支持等式链、蕴含链、定理应用、全称引入、存在见证、分类讨论、归纳、循环不变量。英文结构化证明与普通代码共享表达式；不要求把所有论证压缩成数学符号。例：

```text
theorem distributeTwice[n: Nat](x: Array[Integer,n], y: Array[Integer,n]):
    (x+y)*2 == x*2+y*2
proof
    calc
        (x+y)*2
        == x*2+y*2 by arithmetic
    end
end
```

`calc` 中每个 `== ... by lemma` 建立前一项与当前项的等式，检查首尾与目标一致；也支持同质的 `implies` 和 `iff` 链。该证明使用逐点数组算术，包含空向量。

结构化证明可用 `assume` 引入当前目标允许的假设，`have P by lemma` 建立中间命题，`show P by lemma` 关闭相应目标，`induct` / `case` 提供归纳和分类结构，`witness` 给出存在见证。普通引理使用 `by name` 或 `by name(args)`；参数可由检查器有限匹配，不要求用户控制搜索。证明步骤应具有独立数学含义，不能依赖某个 SMT 的 trigger、展开次数或搜索顺序。

相关：Isabelle/Isar、Lean/Dafny calculational proofs、Dijkstra/Gries。[R3,R19]

### 9.3 路径、归纳与程序推导

**路径复杂性**：将逐元素分类写为掩码，可把最坏情况下 2ⁿ 种分支选择统一为关于任意布尔数组的定理。现代 VC 生成器也能避免直接枚举路径；数组语言的特殊优势在于保留了可应用代数定理的源级结构。

对固定左折叠，定义前缀不变量：

```text
s == foldl(f, e, take(i, x)) and 0 <= i and i <= n
```

由 `foldl` 的递推等式推导初始化和更新，终止时 i=n 即得到目标规范。对满足 `h(concat(u,v)) == combine(h(u),h(v))` 的幺半群同态（combine 为结合运算），还可以采用剩余工作不变量 `combine(s,h(drop(i,x))) == h(x)`。后者不一定唯一确定 s，实际证明按需要保留更强的前缀关系。

归约的安全性证明归约为基例及一步保持。允许用户提供前缀、区间、分区、排列或其他语义不变量。

显式循环示例（精确整数）：

```text
fun sumPositiveLoop[n: Nat](x: Array[Integer,n])
    => (r: Integer)
    ensures r == sum(rank(max,(0,0))(0, x))
do
    var i: Nat = 0
    var s: Integer = 0
    while i < n
        invariant 0 <= i and i <= n
        invariant s == sum(rank(max,(0,0))(0, take(i, x)))
        decreases n - i
    do
        s := s + max(0, x[i])
        i := i + 1
    end
    return s
end
```

`while` 的不变量在入口与每轮正常回边成立；终止度量在要求总性时须良基严格下降。循环可解释为受控递归，保留其证明结构。此例用前缀规范推导初始化及一步更新。编译器降低数组组合子产生的循环由库/编译变换承担其正确性，不要求应用开发者重复提供不变量。

相关：Bird–Meertens、Gries/Dijkstra、Backhouse program construction、Flanagan–Saxe compact VC generation。[R3,R15]

## 10. 性质演算与自动验证契约

### 10.1 共享数学事实

数组、效应和资源定律是统一的规范基础。编译器与验证器应能共享形状、索引范围、单射、双射、排列、有序、子序列、非干涉等事实。

典型性质传播（数学元语言中的推理规则）：

```text
Sorted(x)                     ⇒ Sorted(compress(mask,x))
Permutation(i,n)              ⇒ Multiset(x[i])=Multiset(x)
```

适用条件（稳定筛选、全序、索引有效、函数定义域等）必须明确。所有关于可变状态的事实需绑定对应的状态版本，不能跨越破坏它的写效应。

数组等式优先使用外延性：证明相同形状，取任意合法索引 i，化简对应元素等式。Map、索引变换、布尔代数与多项式恒等式适合正规化；Fold/Scan、排序等需要专用定理和归纳。

### 10.2 分层自动化

| 层 | 典型义务 | 期望保证 |
|---|---|---|
| 静态纪律 | 类型、形状统一、SCI、区域、效应 | 在明确子片段内可判定、局部、可预测 |
| 演算逻辑 | 数组定律、结构归纳、属性传递、局部 WP | 自动优先，失败显示数学子目标 |

不提供用户级 SMT trigger、fuel、seed 等搜索参数。可以提供明确的定理应用或归纳指示，不能把更换全局重写顺序、启发式优先级等变成用户的日常负担。自动传播的属性集合和规则应有限、可解释；任意用户定理不会因导入模块而无条件进入全局搜索。

求解器不是语义定义的一部分；未解决的证明不能当作成功。成功证明应具有可检查证据或明确的可信假设，并尽可能稳定重放。静态规范失败必须报告未证明，不得默默降级为成功。

### 10.3 Evidence admissible for execution

Safety and functional goals share proof rules and evidence. Their acceptance
policies differ: unresolved functional goals may remain in an explicit
development run; unresolved safety goals must have a specified runtime guard or
block execution. A proposition can serve both purposes, and then it must meet
the safety acceptance policy wherever execution depends on it.

Admissible safety evidence consists of checked static derivations, established
theorems and contracts with admissible dependencies, successful runtime guards
on the current path, and explicitly declared trusted primitive contracts.
Proof backends may belong to the implementation's declared trusted computing
base. Their scope and dependencies must be reported.

An unproved postcondition, unchecked user axiom, or experimental `assumed` fact
cannot authorize memory access, permission construction, or check elimination.
This restriction follows transitive proof dependencies. A theorem derived from
such a fact retains the restriction. A report label alone never converts a
claim into a trusted primitive contract.

Function preconditions are legitimate local hypotheses when every executable
call establishes them. A `requires` clause does not itself insert a dynamic
check. A caller that needs dynamic validation must use an explicitly checked
interface with a defined failure exit. The condition must be executable, and
evaluating it must itself be safe.
External entry points follow the same admission rule.

Unproved function contracts are not exported as established facts. Recursive
contracts require the specification logic's sound recursive rule; importing
mutually dependent declarations does not establish their claims. Solver
`unknown`, timeout, or unsupported proof evidence preserves the obligation.

相关：Futhark 编译器式数组验证（2025/2026）；MoA；Liquid Types/Refinement Reflection；proof-producing automation；SMT proof certificates；abstract interpretation。[R4,R10,R16]

## 11. 通用软件模型：从核心派生能力

The [static module rules](separate-modules.md) separate logical module identity,
public specifications, private proofs and physical compilation units.
Verification under imported assumptions and verification of a closed
executable are distinct judgments.

| 用户能力 | 主要来源 | 约束 |
|---|---|---|
| 记录、枚举、模式匹配、Option/Result | 产品与和类型 | 穷尽检查，资源使用一致 |
| 局部变量、赋值、while | 区域状态、bind、递归 | 权限及不变量、必要时终止度量 |
| 错误处理、清理、Reader | 代数效应与处理器 | 协议、恢复次数、顺序语义 |
| 泛型集合、排序、表格、树 | 参数多态与数组/索引关系 | 逻辑模型、索引有效性与表示不变量 |
| 模块、接口、抽象数据类型 | 静态封装与行为契约 | 模块化验证、表示独立性 |
| 文件 | 能力效应、资源协议 | 环境假设 |

### 11.1 核心与派生能力的划分

核心提供值与计算的组合、类型和形状抽象、效应实例与控制、区域与存储权限、数组构造与迭代，以及检查逻辑证据的规则。引入一个源构造时，先说明它能否用这些机制定义。语法糖给出展开规则，派生操作给出通用定义，确需原语支持的观察或外部操作则明确其定义域、协议和可信依赖。领域定理和用户定理遵守相同的证明规则。

效应行（effect row）描述计算可以请求哪些操作。访问权限和捕获约束分别决定可读写的存储及其生命周期。例如，接受独占借用的函数即使声明 `effects {}` 也可以修改实参。处理器最多恢复一次仍可能在恢复前访问被挂起的资源，因此还要检查子句和续延的访问是否冲突。详见[借用与效应](borrowed-arrows.md#calls-and-effects)。

编译器可以保留便于证明或优化的高层结构。其展开和特化都要保持操作数求值次数、失败次序、中间溢出、权限恢复和外部轨迹。若分配量或步数会决定程序能否成功，还要说明预算如何计费。具体分层见[实现设计](language-implementation.md#31-原语与派生定义)。

### 11.2 数组表示与领域定理

借鉴 Co-dfns/BQN 的数组化数据表示：树采用 parent/depth vector，表采用等长列。索引安全与身份安全不同：压缩或重排之后旧下标可能失效。允许普通 ADT，不强制所有算法物化为密集数组。

例：父向量 p 满足 `p[i] == i` 或 `depth[p[i]] < depth[i]`。迭代 `q := q[q]` 的不变量是数学上的 q = p^(2^k)（函数复合的幂，初始 q=p），当跳跃跨度达到最大深度时，每个元素到达其根。这个例子说明数据表示本身可以降低控制流与证明复杂性。

相关：Co-dfns、BQN、Datalog/关系代数、有限格与数据流分析。[R17,R18]

## 12. 可观察语义、保证和可信边界

语言必须给出一个统一的可观察行为模型：正常结果、规定的失败、发散，以及外部效应轨迹和公开资源状态。布局、内部局部状态和未逃逸存储通常不可观察，但不得借此忽略显式失败或外部效果顺序。

保证分级：`type-safe`、`proved`（指定规格已证明）、`runtime-checked`（特定义务运行时检查）、`assumed`（明确可信假设）、`unproved`。完整验证报告须标明哪些性质已证明、哪些未证明，及外部模型/编译器/运行时等信任边界。

### 12.1 Trusted boundary

The compiler, primitive implementations, allocator, cleanup machinery, and
target platform form part of the trusted computing base. Generating C adds
obligations for pointer provenance, alignment, arithmetic, and C object lifetimes.

## 13. 语义摘要

| 方面 | 语义 |
|---|---|
| 名称 | L；APL 指数组语义、演算与编程方法论的来源 |
| 表面语法 | 唯一英文 ASCII 规范语法；`let`、`var`、`:=`、显式产品参数调用、前置接口契约、结构化证明；UTF-8 字符串和注释 |
| 求值与结合 | 左到右严格求值，常规算术优先级、算术左结合；归约方向独立定义 |
| 相等与逻辑 | `==` 结构相等，`eq` 逐元素相等；标量短路逻辑与数组逻辑分开 |
| 核心语义 | CBPV + 产品/和/高阶函数 + 数组 + 区域化效应 |
| 数组模型 | 值语义、规则数组、静态形状约束与有限秩多态 |
| 资源模型 | SCI、词法区域、独占写 |
| Memory safety | Mandatory for every executable program; SCI, regions, contracts, proofs, and runtime guards share one safety argument (§6.4, §8.1–8.3, §10.3, §12.1) |
| Handler | 深处理器，操作可中止或仿射恢复（affine resumption），最多恢复一次 |
| 验证 | Specification Logic + 演算式证明；后端无关 |
| 自动化 | 性质传播、正规化、结构归纳优先；无用户级 solver tuning |
| 存储 | 结构化生命周期；arena、布局不属于源语义 |

## 14. 研究依据与阅读索引

- **[R1]** Daan Leijen / Koka：[The Koka Programming Language，Minimal but General](https://koka-lang.github.io/koka/doc/book.html)；[Row-polymorphic effect types](https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types/)。
- **[R2]** Kenneth E. Iverson：[Notation as a Tool of Thought](https://www.jsoftware.com/papers/tot1.htm)；APL、J、K、BQN。关键词：array notation、rank、tacit programming。
- **[R3]** Richard Bird、Oege de Moor：[Algebra of Programming](https://ora.ox.ac.uk/objects/uuid%3Abb2438d9-a3e5-490c-b783-ede826998209)；Bird–Meertens formalism；Dijkstra、Gries、Backhouse：program calculation、program construction、predicate transformers。
- **[R4]** Lenore Mullin：A Mathematics of Arrays、ψ-calculus、denotational/operational normal forms；[相关综述](https://doi.org/10.3390/math14091479)。
- **[R5]** John C. Reynolds：Idealized Algol、Specification Logic、[Syntactic Control of Interference (1978)](https://doi.org/10.1145/512760.512766)；R. D. Tennent：[Semantical Analysis of Specification Logic](https://www.lfcs.inf.ed.ac.uk/reports/86/ECS-LFCS-86-5/)。
- **[R6]** O'Hearn、Tennent 等：Syntactic Control of Interference Revisited；linear logic、passivity、possible-world semantics。
- **[R7]** Paul Blain Levy：[Call-by-Push-Value（作者主页与著作）](https://pblevy.github.io/)；CBPV stack machine、value/computation distinction。
- **[R8]** Stephen Diehl：[Prism](https://www.stephendiehl.com/posts/prism/)；typed effects、coeffects、local state、resumption grades。
- **[R9]** Remora：[The Semantics of Rank Polymorphism](https://arxiv.org/abs/1907.00509)；[Futhark](https://futhark-lang.org/)：size-dependent types、uniqueness、array fusion。
- **[R10]** Hinnerskov、Schenck、Oancea：[Mechanical Proofs in an Array-Combinator Language (2024)](https://pldi24.sigplan.org/details/ARRAY-2024-papers/12/Mechanical-Proofs-in-an-Array-Combinator-Language)；[Verifying Properties of Index Arrays (2025)](https://arxiv.org/abs/2506.23058)；[Verifying Array Properties in Pure Data-Parallel Programs (PLDI 2026)](https://doi.org/10.1145/3808304)。
- **[R11]** [Ada/SPARK User's Guide](https://docs.adacore.com/spark2014-docs/html/ug/en/)；参数反别名、ownership、contracts、flow analysis；Tofte、Talpin：[Region-Based Memory Management](https://www.sciencedirect.com/science/article/pii/S0890540196926139)。
- **[R12]** Plotkin、Pretnar：[Handling Algebraic Effects](https://lmcs.episciences.org/705)；Tang 等：[Soundly Handling Linearity (POPL 2024)](https://doi.org/10.1145/3632896)；effect protocols、control-flow linearity。
- **[R13]** Wouter van Oortmerssen：[Goose Specification v4 draft](https://aardappel.github.io/goose/docs/goose_spec.html)。借鉴多数据栈和结构化动态值，不要求全程序编译或复制其别名语义。
- **[R14]** [Dijkstra Monads for All](https://arxiv.org/abs/1903.01237)；effectful specification logic、Hoare-style predicate transformers。
- **[R15]** Flanagan、Saxe：Avoiding Exponential Explosion: Generating Compact Verification Conditions (2001)；Gries：The Science of Programming；loop invariant by generalization。
- **[R16]** Abstract interpretation；Array Property Fragment；Refinement Reflection / Proof by Logical Evaluation；Mariposa；Trigger Selection Strategies to Stabilize Program Verifiers；proof by reflection；Alethe / Carcara。
- **[R17]** Aaron W. Hsu：[A Data Parallel Compiler Hosted on the GPU (2019)](https://scholarworks.iu.edu/dspace/items/3ab772c9-92c9-4f59-bd95-40aff99e8c7a)；[Co-dfns versus BQN's implementation](https://mlochbaum.github.io/BQN/implementation/codfns.html)。
- **[R18]** [Soufflé Datalog](https://souffle-lang.org/docs/)；relational static analysis、monotone dataflow analysis、finite lattices、proof provenance。

- **[R19]** Nial（Nested Interactive Array Language）、q/K：英文数组原语与整体数组编程；Futhark：命名数组组合子；Isabelle/Isar、Lean/Dafny `calc`：结构化证明及演算式证明。借鉴记号与证明组织方式。
