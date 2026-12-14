# L 语言设计：面向演绎验证的数组语言
、
**范围**：语言的抽象语义、静态纪律、规范与证明接口。  
**配套文档**：[实现设计](language-implementation.md)。

> 原则1：Minimal but general. 以少量、通用、正交、可组合的机制承载语言能力。受 Koka 语言的设计原则启发。
> 原则2: Be able to reason about code. 程序员要能够对代码进行推理，受到 Dijkstra, Hoare, Iverson, Lamport, ... 等计算机科学家的思想启发。
> 原则3：优先级上，正确性与语义明确性 > 数学可推理性与证明稳定性 > 通用软件表达能力 > 性能 > 语法便利性。性能和实用性仍是约束，而非事后附加。

语言名称为 **L**。本文中的「应」「必须」表示拟议的语言设计约束，而非已实现的保证。公式是核心演算的设计接口。源程序示例使用 L 的拟议 ASCII 语法；含数学符号的核心判断、推理规则及公式均为元语言。APL 是 L 的数组语义、代数和编程方法论来源，而非必须沿用的字符集；文中提及 APL 时指该语言或其传统，L 的具体语义由本文定义。

**阅读指引**：§1–3 是设计的基础原理(rationale)；§4–8 是语言核心；§9–10 是验证核心；§11–13 是通用软件能力、保证与决策记录；§14 是研究索引。

## 1. 目标与非目标

L 面向需要演绎验证（一种形式化验证）的日常软件，而不局限于数值计算、GPU 或高可靠嵌入式软件。它试图让程序、数学规范、程序推导及证明共享一套简洁、可执行或可解释的形式表达语言；通过整体数据变换、非干涉纪律和结构化存储，减少验证问题本身的复杂度；通过编译器分析与专用证明规则，使开发者主要承担数学推理，而不承担求解器工程。

设计成功的标准不是最短代码或最高自动证明比例，而是：程序的关键正确性论证可以通过代码、结构化文字、纸笔或白板完成；同一论证可以直接转化为可检查的证明；模块的证明不因无关代码或求解器升级而失效；语言足以编写解析器、财务和业务规则、数据转换、容器及有外部交互的软件。

Memory safety is a mandatory language guarantee for every executable L program,
including programs with incomplete functional proofs. SCI, regions, array laws,
contracts, and checked proofs establish this guarantee together. The same facts
also support functional verification and safe optimization. An implementation
must reject an unsupported safety obligation or enforce a specified runtime
check before the operation. This is a design requirement; the current documents
do not establish an implemented or mechanically proved guarantee.

非目标：兼容传统 APL 的所有语义；保证任意正确程序都可自动验证；禁止所有动态存储、循环或递归；默认提供任意续延或共享内存并发；以全面的形式化验证作为原型的先决条件。

相关：Koka 的 minimal but general；Iverson 的 *Notation as a Tool of Thought*；Dijkstra、Gries 的 program calculation；Bird–Meertens formalism。[R1–R3]

## 2. 核心架构：四个机制，一种证明纪律

| 机制 | 负责的维度 | 不负责的维度 |
|---|---|---|
| CBPV（含代数数据类型、高阶函数） | 值、计算、求值与组合 | 资源所有权、行为正确性 |
| 数组演算 | 形状、秩、索引与整体数据变换 | 任意外部状态或控制效应 |
| 区域化代数效应 | 局部状态、外部操作、失败、控制 | 单靠效应行不能保证不干涉 |
| SCI 与结构化区域 | 权限、非干涉、生命周期、续延使用 | 任意数学后置条件 |
| Specification Logic（横切） | 行为契约、精化、程序演算与证明 | 不预设某个自动求解后端 |

这不是五套独立语言。CBPV 是统一的程序核心；数组是其中的值与具有数学语义的计算构造；效应是计算的行为接口；SCI 与区域是核心类型判断上的静态纪律；Specification Logic 是关于该核心语言的规范逻辑。

正交性是设计方向，不是已经证明的定理。特别是续延会捕获权限，数组视图会共享存储，区域退出会与异常交互。每种机制之间的组合必须有明确规则（见 §6–8）。

不另设对象运行时、独立异常机器、异步语法核心、可变数组的第二种值语义或通用隐式指针图。很多功能可作为库或派生构造表达，但「可表达」不意味着其性能、终止性和验证接口自动成立。

## 3. 共同表达语言与表面语法

### 3.1 英文名称优先，保留数组语义

L 保留 APL 的数组值、整体运算、秩提升、索引代数、高阶组合子及程序演算方法，但不要求源码采用 APL 字形或传统数学排版。程序、规范与证明共享表达式和数学语义；推理可以采用等式链，也可以采用结构化文字。推理能力来自语言的结构和定律，而非特定字形。

源码采用唯一规范语法：ASCII 标识符、英文名称与关键词、少量常见 ASCII 运算符；UTF-8 字符串和注释不受此限。标识符匹配 `[A-Za-z_][A-Za-z0-9_]*`，区分大小写；不对标识符进行 Unicode 兼容归一化。数学元语言、论文和工具展示可以使用 Unicode，但不引入第二套正式源码拼写。`map`、`sum`、`rank` 等是标准绑定，不是保留字；名称解析确定其身份，普通同名函数不自动获得标准定理。仅为真正的语法构造保留关键词，不为每个组合子增加特殊文法。

| 类别 | 规范拼写及含义 |
|---|---|
| 数值及基本类型 | `Bool`、`Nat`、`Integer`、`Real`、`I64`、`Int[w]`、`Word[w]`、`Unit`、`Never`；可执行范围见 §5.4 |
| 类型与形状 | `x: A`、`A -> B`、`A[n]`、`A[m,n]`；函数类型中的效应、使用约束见 §4、§7 |
| 产品与数组 | `(a, b)`、`(A, B)` 为产品值与类型；`()` 为单位值，`[a,b]` 为向量字面量，`[]` 为空向量（由上下文确定元素类型）；拼接用 `concat` |
| 绑定与状态 | `let x = e` 计算一次并绑定不可变值；`var x = e` 创建局部可变位置（可写 `var x: A = e`）；`x := e` 修改已有位置，需写权限；`let (a,b) = e` 解构产品 |
| 函数与计算 | `fn f(x: A) returns (r: B) ... do ... end`；`f(x)`；`fn(x: A) => e` 为匿名函数；`return e` 返回值 |
| 算术与关系 | `+ - * /`；`< <= > >=` 可按 §5 提升；`==` 是结构值相等（标量 Bool），`eq(a,b)` 是可提升的逐元素相等 |
| 逻辑 | `true`、`false`、`not`、`and`、`or`、`implies`、`iff`、`forall`、`exists`；数组布尔组合使用 `boolNot`、`boolAnd`、`boolOr` 和 `all`、`any` |
| 契约 | `requires P`、`ensures Q`、`fails e: E ensures R`、`total fn`、`old(e)`、`assert P`、`invariant P`、`decreases e` |
| 规格关系 | `equivalent(M,N)`、`independent(M,N)`、`refines(M,S)`；其计算/资源操作数是规格对象，不在比较时执行 |
| 效应 | `effects { ... }`、`effect`、`perform`、`handle`、`resume`、`thunk`、`force` |
| 证明 | `theorem`、`proof`、`calc`、`by`、`assume`、`have`、`show`、`induct`、`case`、`witness`、`end` |
| 注释 | `//` 到行末 |

### 3.2 应用、求值和表达式

函数接受一个值；`f(a,b)` 是向函数传递产品值的表面糖，`f()` 传递单位值。命名函数可直接接受多个显式参数；不引入隐式柯里化或偏应用。需要派生函数时使用普通函数值，例如 `fn(x: A) => f(a,x)`；捕获受 SCI 及区域纪律约束。`rank(f,1)`、`compose(f,g)` 是正常返回函数值的高阶组合子。静态形状参数用 `fn f[n: Nat](...)` 声明，可由实参推断或显式实例化；不把类型索引误作运行时普通实参。

产品分量可用 `.0`、`.1` 等零基投影访问。索引从 0 开始，`x[i]` 是标量索引，`x[I]` 是相应的 gather；形状、合法范围及 cell 规则见 §5。`-` 同时作为一元取负和二元减法。`add`、`sub`、`mul` 等普通函数绑定可作为高阶参数，遵循相同的标量数值语义。基本运算符具有常规优先级，按从紧到松排列：调用/索引/字段访问；一元 `-` 与 `not`；`* /`；`+ -`；比较与 `==`（不允许连写）；`and`；`or`；`implies`（右结合）；`iff`（不允许连写）。算术二元运算及 `and`、`or` 左结合。量词体延伸到当前公式边界，可用括号限定。复杂函数与数组操作统一用显式参数边界，不引入用户自定义中缀优先级。

`==` 只对具有已定义结构相等的类型有效，数组先比较形状，再逐项比较；结果是标量 Bool，不参与秩提升。它不比较函数行为、引用地址或资源身份。`eq(a,b)` 对可比较的 cell 按提升规则产生布尔值或布尔数组；`x > 0` 等比较也可提升。浮点的 IEEE 比较与结构相等不可混同；在浮点结构相等的观察模型确定之前，原型拒绝相应 `==`，不默认采用实数等式。逻辑等价、计算等价和资源非干涉分别使用 `iff`、`equivalent`、`independent`，不能与值相等混为一谈。

### 3.3 函数接口、契约与动态形状

函数接口按“函数头 → 契约 → `do` → 可执行体 → `end`”排列。`requires` 在入口解释，`ensures` 在正常返回时解释；重复条款取合取，省略 `requires` 等价于 `requires true`。`returns` 显式命名正常结果，结果名不在函数体入口或前置条件中绑定。`return` 的值由声明的类型检查。不存在隐式 `result` 名称。没有正常返回值时可省略 `returns`，结果类型为 Unit。

`returns exists k: Nat. (r: A[k])` 中 k 是本次正常返回产生的形状见证，不是入口参数。返回时根据形状构造存在包；调用者以 `let unpack (k, r) = f(x)` 解包，k 在该局部作用域中新鲜，不能未经重新打包逃出。失败条款不绑定正常结果或其见证。只有接口没有函数体的声明用 `signature fn ... end`，在模块接口或原语规范中出现；实现必须满足其规格，或作为明确的可信依赖报告。

以下例子采用数学 `Integer`，Bool 与 Integer 不作隐式转换：

```text
fn positives[n: Nat](x: Integer[n])
    returns exists k: Nat. (r: Integer[k])
    ensures k <= n
    ensures r == compress(x > 0, x)
    ensures all(r > 0)
do
    return compress(x > 0, x)
end

fn sumPositive[n: Nat](x: Integer[n])
    returns (s: Integer)
    ensures s == sum(compress(x > 0, x))
do
    return sum(max(0, x))
end
```

第一个例子规范稳定筛选，第二个例子展示规范与实现不同但共享数组表达式。空输入时 `sum([])` 为 0，`all([])` 为 true（元素类型由调用上下文确定）。两例无额外入口条件；数学整数的执行支持按 §5.4 决定。

| 类别 | 例中的内容 | 检查责任 |
|---|---|---|
| 输入类型约束 | `n: Nat`、`x: Integer[n]` | 调用实参必须满足类型与形状要求；n 可为 0 |
| 前置条件 | 省略，即 true | 调用者无需证明额外的入口命题 |
| 结果类型 | `exists k: Nat. Integer[k]` | 实现正常返回长度见证及对应向量；已有 `k >= 0` |
| 后置条件 | `k <= n`、结果等式、元素为正 | 实现须在正常返回时建立；调用者在正常返回后可使用 |

非空要求是实际的前置条件：

```text
fn first[n: Nat](x: Integer[n])
    returns (r: Integer)
    requires n > 0
    ensures r == x[0]
do
    return x[0]
end
```

调用者必须建立 `n > 0`；函数体据此证明索引合法。前置条件本身不定义运行时失败；需要动态检查的接口须另行规定失败出口。无额外入口要求也不表示必定正常返回。总性、失败和资源充足性见 §9.1。

### 3.4 规范是表达式语言的保守扩展

在逻辑中，已证明总、纯且在给定定义域内正常返回的程序表达式沿用其数学语义；部分函数只能在已建立定义域的上下文中使用。逻辑另有无界量词、数学整数/实数、旧状态、抽象模型和程序规格等 ghost 构造。量词写作 `forall i in D. P` / `exists i in D. P`（有界域），或 `forall i: T. P` / `exists i: T. P`（类型域）。不把任意布尔数组当作命题；用 `all` 或 `any` 形成标量 Bool，逻辑中的无界命题不要求可执行。

`old(e)` 表示当前函数调用入口对 e 的逻辑快照，不是旧内存地址的读取，且 e 必须在入口有定义。执行代码不得依赖 ghost 值。对于逻辑中的数学数组模型，书写组合子不意味着实际分配中间数组；数学等价也不自动授权有效应计算重排或改变资源耗尽行为。

相关：APL、J、K、q、Nial、BQN、Futhark；Iverson；Program Calculation、Algebra of Programming；Mathematics of Arrays（MoA）；Isabelle/Isar 的结构化证明。[R2–R4,R9,R19]

## 4. 核心语义：Call-by-Push-Value

### 4.1 值与计算

采用 CBPV 而非分别维护函数式与命令式两个核心。以下为数学元语言中的示意类型语法（不是 L 的源码拼写）：

```text
A, B ::= 𝟙 | 𝟘 | 𝔹 | 𝕀_w | 𝕎_w | ℤ | A × B | A + B
       | Array(A,s) | Ref(ρ,A,π) | Cap(r,π) | U_g C
       | α | ∃n.A
C    ::= F_ε A | A → C
```

`F_ε A` 是可能产生效应 ε 并返回 A 的计算，`U_g C` 是挂起计算的值（附使用约束 g）；`ρ` 为生命周期，`r` 为资源标识，`π` 为访问权限；`s` 是形状。效应注解位于返回计算上；函数值可表示为 `U_g(A → F_ε B)`。产品、和类型以及参数化递归数据类型承载记录、枚举、Option、Result 等。递归数据值的存储必须满足区域规则。

最小计算构造：`return`、`bind`、`force`、函数抽象及应用、和类型消去、递归/迭代、数组构造及组合子、区域引入、效应操作和处理。值构造包含变量、常量、产品、和类型、已构造数组、thunk、受限引用和能力。区分总计算、可能失败和可能发散；空外部效应行并不意味着总性。

核心等式（需满足类型、线性使用与语义前提）：

```text
bind (return v) k ≃ k v
force (thunk M)  ≃ M
bind M return    ≃ M
bind (bind M k) h ≃ bind M (λx. bind (k x) h)
```

这里的 `return`、`bind`、`force`、`thunk` 是 Core 构造的元语言名称；L 源程序使用 §3 的绑定、应用和控制构造展开到它们。这些等式使用计算等价 `≃`，前提包含相同的可观察行为。严格的源语言函数调用可由 CBPV 表达；延迟计算须显式或来自明确的控制构造。

### 4.2 纯度、被动性与局部状态

- **纯、总计算**：无外部可观察效应，在定义域中终止，可以解释为数学函数。
- **被动计算**：允许读取明确的可变资源，不写入它们；其结果可能依赖当前状态。
- **主动计算**：可以写入明确授权的资源或执行其他效应。

局部状态可以封装在纯函数内部。封装只消除对新鲜局部资源的效应；外部 I/O、发散和失败不会因为使用局部状态处理器而自动消失。局部引用、闭包、续延及其他能力不得逃逸或泄露局部状态身份。

相关：Idealized Algol、Reynolds、Levy 的 CBPV、Prism、runST。[R5–R8]

## 5. 数组演算与类型

### 5.1 逻辑数组模型

数组 `Array(A,s)` 是一对 `(s, f)`，其中 `s ∈ ℕ*`，`f : Index(s) → A`，`Index(s) = ∏ⱼ [0,sⱼ)`。这是数学模型的元语言；L 的表面类型写作 `A[s]`（s 为形状参数），固定秩也可写成 `A[m,n]`。秩为形状长度，元素数为形状各维乘积；零秩数组包含一个元素，任一维为零则为空数组。值相等指形状相同且元素逐一相等；物理布局、引用身份及是否共享缓冲区不属于数组值的数学含义。

默认规则数组、同质元素类型。记录与和类型可以作为元素。异构列表用和类型或产品；不规则嵌套优先使用显式存在形状、分段数组或索引表。逻辑数组不承诺具体的 AoS/SoA 或连续布局。

### 5.2 形状与秩

形状是类型索引；允许静态未知、运行时确定的自然数维度，以及显式存在形状。普通类型采用参数多态和受限依赖索引，不追求任意依赖类型的自动推断。

下面是类型方案的简写，`PureTotal[A -> B]` 在此仅描述函数参数的语义约束，并非要求新增一种源语言类型构造：

```text
matmul: forall A, m: Nat, n: Nat, k: Nat. (A[m,n], A[n,k]) -> A[m,k]
filter: forall A, n: Nat. (PureTotal[A -> Bool], A[n]) -> exists k: Nat. A[k]
```

其中 A 为元素类型参数，`matmul` 另需相应的标量运算接口；第二式的函数参数为总纯函数，结果契约包含 `k <= n`。`filter(p,x)` 可定义为 `compress(map(p,x),x)`。维度相等、线性边界由可判定片段处理；非线性形状关系可作为显式证明义务。运行时大小不是动态类型。

静态秩多态允许通过 frame/cell 分解提升函数：函数作用于规定秩的 cell，输出 frame 与结果 cell shape 的拼接。初始规则只接受相同 frame 或空 frame 的复制；复杂广播和轴匹配显式给出，不保留隐式填充规则。标量算术及比较的纯标量函数默认按该规则提升，例如 `x + 1`、`max(0,x)`、`x > 0`；普通用户函数默认按声明的参数类型直接应用，需要数组化时显式使用 `map` 或 `rank`，不隐式提升有外部效应的函数。无法确定一致 cell shape 时使用分段数组或存在形状，而不是静默填充。

### 5.3 数组构造的分层

下表的「核心」指需要直接的规范语义和证明规则，不要求每项都是不可派生的 λ 演算原语。名称是标准绑定，可由普通应用语法使用；编译器保留其已解析的组合子身份。

| 类别 | L 构造 | 关键语义 |
|---|---|---|
| 形状与索引 | `shape(x)`、`rankOf(x)`、`size(x)`、`iota(n)`、`indices(x)`、`tabulate(s,f)`、`x[I]` | 形状、秩、元素数、整数序列、合法索引域、按索引构造、gather |
| 变换 | `map(f,x)`、`rank(f,r)`、`compose(f,g)`、`outer(f,x,y)` | 显式提升、派生函数、组合、外积 |
| 布局与结构 | `take(k,x)`、`drop(k,x)`、`reshape(s,x)`、`transpose(x)`、`reverse(x)`、`concat(x,y)` | 合法切片、元素对应与拼接 |
| 递归与归约 | `foldl(f,e,x)`、`foldr(f,e,x)`、`reduce(op,x)`、`scan(op,x)`、`scanl(f,e,x)`、`repeat(f,n)`、受限 `fix` | 明确方向、基例、归纳规则 |
| 筛选与分区 | `compress(m,x)`、`filter(p,x)`、`partition(p,x)` | 稳定筛选、有序子序列及分区 |
| 更新 | `update(x,i,v)`、`scatter(x,I,v)`、`splitMut(a,k)` | 值更新、未修改位置保持、冲突规则、资源拆分 |
| 派生 | `sum`、`sums`、`product`、`all`、`any`、`minimum`、`maximum`、`grade`、`sort`、`group`、`join`、`segment`、`closure` | 常用归约、排序及关系操作的库定义和可复用定理 |

`map(f,x)` 将总纯函数应用于向量元素；更一般的 cell 提升用 `rank(f,r)` 产生函数值，例如 `rank(sum,1)(a)` 对矩阵各行求和。双参数 cell rank 可以用相应的 rank 产品表示，具体接口在完整秩多态子语言中固定。`compose(f,g)` 先应用 g 再应用 f；`repeat(f,n)` 产生重复应用 n 次的函数。普通函数应用不隐式偏应用；`foldl(f,e,x)` 等是固定产品参数接口。需要部分应用可用显式匿名函数。效应性遍历若支持，须有单独的顺序、资源和行为契约，不继承纯 Map 的全部定律。

`take/drop` 对向量要求 `0 <= k and k <= length(x)`，不发生越界填充；`reshape` 必须保持元素数及规定的线性次序。默认 `transpose(x)` 反转轴次序，显式轴置换使用单独接口（如 `permuteAxes(order,x)`），必须给出合法排列。Gather 必须证明索引有效或进行明确的运行时检查。Scatter 默认要求索引唯一；重复索引的顺序更新或按幺半群合并必须使用不同的明确接口。`compress(m,x)` 取掩码为 true 的元素并保持次序及重复次数；要求同长度布尔掩码。`filter` 为谓词筛选的派生构造。

`foldl(f,e,x)` 固定左向累积（`f(acc,element)`），`foldr(f,e,x)` 固定右折叠（`f(element,acc)`），空输入返回 e。`reduce(op,x)` 接受附结合律与双侧单位元证明的运算接口 op；数学意义以右折叠为基准，可在满足观察等价前提时保持元素顺序重新分组。`scan(op,x)` 产生各非空前缀的归约，空输入产生空向量；`scanl(f,e,x)` 包含初始值 e。`sum`、`product` 以相应右折叠及 0、1 为规范基准，`sums` 表示各非空前缀的 `sum`；`all`、`any` 对布尔向量归约，空输入分别为 true、false；更高秩的轴归约使用显式 rank 或轴接口。`minimum(x)` / `maximum(x)` 要求非空；二元 `min(a,b)` / `max(a,b)` 是逐 cell 比较运算，不以参数个数重载归约名称。checked 算术不得默认视为幺半群；改变中间求值顺序（包括将 `sums` 改成左扫描）须证明相关中间结果无溢出且行为一致。允许重排元素还需交换律及相应效应条件。

`select(m,a,b)` 只在已求值的两个值之间选择；其形状由数组规则决定。选择性求值用 `if P then M else N end`，P 为标量 Bool，只执行所选分支。它在 Core 中展开为 `Case`，不能用掩码乘法隐藏除零等定义域错误。一般守卫分支可派生为嵌套条件；必须覆盖所有情况或明确失败。

`fix` 不能默认保证终止。有限格上的单调迭代、良基索引遍历或有界重复可使用各自的终止定理；一般迭代要求终止度量或允许发散。原型可以先用显式循环实现，不必新增控制机制。

相关：APL/J/K/q/Nial/BQN、Remora、MoA、Futhark 的尺寸类型与唯一性类型、Mechanical Proofs in an Array-Combinator Language。[R4,R9,R10,R19]

### 5.4 数值、失败和总性

必须区分数学整数 `Integer`、有界 `Int[w]`、明确的模运算类型 `Word[w]`、定点/十进制和浮点；`Real` 初始仅为逻辑类型。`I64` 的取值范围为 `[−2⁶³,2⁶³−1]`，运算溢出产生明确失败；`Word[w]` 按模 2ʷ 运算。`Nat` 用于形状与逻辑量化，执行时的尺寸表示仍须检查界限。运行时的任意精度整数可以作为库实现，不能假设它无分配。所有边界、形状乘积和分配大小计算有明确溢出语义。机器整数运算默认检查失败，只有已证明安全才可消除检查。

浮点按规定 IEEE 754 行为，不默认享有数学实数结合律或分配律。NaN、无穷、舍入和有符号零影响等价规则。除零、越界、容量不足等失败有明确结果或效应，不允许未定义行为。

## 6. SCI：非干涉、权限与使用纪律

### 6.1 判断形式与资源粒度

采用现代 SCI 思想，不照搬原始 Algol call-by-name 的规则。核心类型判断可写作：

```text
Γ ; Δ ; R ⊢ M : F_ε A
```

`Γ` 为可共享值及稳定逻辑假设，`Δ` 为仿射/线性资源环境，`R` 为区域关系。捕获了独占权限的 thunk 或聚合值继承相应使用约束，不得仅因其表面类型是数组或函数就允许复制。

资源有标识及足迹；可读权限允许共享，独占可写权限不能与重叠的有效读写权限同时使用。读写集合 `Rd(M)`、`Wr(M)` 的静态近似必须健全。对于独立的存储访问，以下为非干涉的充分条件：

```text
Wr(M) ∩ (Rd(N) ∪ Wr(N)) = ∅
Wr(N) ∩ (Rd(M) ∪ Wr(M)) = ∅
```

其他效应、失败顺序、终止与观察轨迹需要单独判断，故存储非干涉不等同于完整计算交换律。顺序使用同一独占资源是允许的。

资源粒度从对象与记录字段开始，扩展至连续切片；复杂索引集合通过证明 `Disjoint` 和 `Injective` 取得权限。对视图 `(ρ,s,φ,π)`，足迹由底层资源与索引映射 φ 决定，不由变量名决定。可写视图默认要求 φ 单射。

### 6.2 借用与区域

```text
signature fn splitMut[r, rho, A, n: Nat](a: MutSlice[r,rho,A,0,n], k: Nat)
    returns (parts: (MutSlice[r,rho,A,0,k], MutSlice[r,rho,A,k,n]))
    requires k <= n
    ensures independent(parts.0, parts.1)
end
```

这里 `r`、`rho`、`A` 分别是资源、区域与类型参数，`n` 为形状参数；`.0` 与 `.1` 为产品投影。

这是原语 `splitMut` 的规格；`MutSlice` 中 r 标识底层资源，ρ 是生命周期，区间采用半开边界，两个结果都指向 a 的同一底层资源。`k=0` 和 `k=n` 允许一侧为空。在子权限有效期间，父权限暂停；子权限归还之后才能恢复。容量变化、移动或重新分配必须确保不存在仍可访问旧缓冲区的视图。只读快照或不可变值与读取可变位置的表达式不是同一个概念。

SCI 应提供可用于规范的非干涉判断，例如对 `independent(C,P)`（元语言 `C # P`），要求执行 C 不改变 P 所观察的资源（并满足断言定义域等条件）。这直接支持局部框架规则，而不需要在每个过程调用处重建整个堆。

### 6.3 使用约束

资源支持无限制、仿射（至多一次）、线性（恰好一次）等使用纪律；`noescape` 是生命周期约束而非使用次数。外部资源如打开的文件、事务必须通过明确的释放/转移协议，不能仅因仿射而静默丢弃。`noalloc`、`total`、`pure`、`independent` 相互区别；不设无限可扩展的 grade 算术为第一版要求。

相关：Reynolds SCI；SCI Revisited；Idealized Algol；Ada/SPARK ownership/anti-aliasing；linear/affine types；Prism coeffects。[R5,R8,R11]

### 6.4 Shared evidence for safety and functional correctness

SCI supplies the footprint and permission facts used by the specification
logic. The specification logic can establish mathematical premises needed by
SCI. Both operate on the same checked Core and resource identities:

| Established fact | Memory-safety use | Functional-verification use |
|---|---|---|
| Valid indices and an injective view mapping | Authorize a writable view within an owned allocation | Relate each update to its logical element |
| Disjoint physical footprints | Split an existing exclusive permission | Preserve the other footprint's assertions by the frame rule |
| A loop's prefix invariant | Prove access bounds and initialized coverage | Prove the computed prefix has the required value |
| A region outlives a reference | Permit access while the reference is usable | Keep the referenced abstract state well-defined |
| A continuation owns its captured permissions | Control resumption and cleanup | Prove the handler's normal and failure postconditions |

A proof of disjointness can justify splitting a permission that the caller
already owns. It cannot create ownership of an unrelated allocation. A proof
about array values cannot manufacture a live region, a reference, or a linear
capability. Permission introduction and transfer remain checked Core rules.

Facts about mutable resources name their state version and physical mapping.
A write invalidates dependent facts unless an established frame or preservation
rule retains them. A resize or move requires the absence of usable old views;
facts about the old layout do not authorize access to the new layout. Immutable
entry snapshots such as `old(e)` remain logical values after a state change.

## 7. 代数效应与处理器

### 7.1 操作、实例、规范

效应接口由操作签名组成；效应行包含具体资源/实例和操作族，支持行多态，具体的行代数须在核心形式化时固定。不同的 `State[rho]` 实例不可混同；处理器只能消除自己处理的实例。效应行描述可能发生的操作，不单独表达时序或状态关系。

```text
effect State[rho,A] do
    get: Unit -> A resume tail_once
    put: A -> Unit resume tail_once
end

effect Fail[E] do
    fail: E -> Never resume never
end

effect FileSystem[fs] do
    read: Path -> Bytes resume tail_once
end
```

`resume never` 表示 abortive，`resume tail_once` 表示正常路径恰好一次的尾恢复；恢复等级约束续延使用，不表示函数参数个数。操作应用例如 `perform state.get()`、`perform state.put(v)`、`perform fs.read(path)`，其中限定名解析到已绑定的效应实例及操作。`effects { ... }` 在函数接口声明可能发生的具体实例/操作族；局部封装可隐藏新鲜实例。效应行省略时可由检查器推导并固化到接口；初始实现可要求有效应接口显式标注。`effect` 只引入操作接口，失败出口和清理责任仍由协议规定。

操作和处理器是统一的扩展机制。状态、Reader、失败、日志和 I/O 不需要各自独立的控制语义。文件系统、时钟、随机数等外部交互使用显式能力；操作协议规定可观察结果、错误、状态及轨迹。真实外部实现是否满足协议是独立的精化证明或可信假设。

采用深处理器作为初始语义：恢复时重新安装对应处理器，未处理的操作向外传播。操作的行为规范和允许的恢复方式属于接口；处理顺序具有可观察意义，不假设任意两个处理器交换。

### 7.2 恢复纪律与栈安全

| 控制等级 | 允许行为 | 地位 |
|---|---|---|
| abortive | 不恢复；按语义退出并清理 | 核心 |
| tail-linear | 正常路径恰好一次、尾恢复 | 核心 |
| scoped one-shot | 至多一次、作用域内非尾恢复 | 后续扩展 |
| escaping / multi-shot | 逃逸或复制续延 | 不属默认核心 |

尾线性操作若另有失败路径，必须明确其失败出口和资源清理责任。续延携带捕获资源，必须检查恢复次数、生命周期及未恢复时的析构；one-shot 并不自动保证栈安全。通用 multi-shot 与独占资源不能无条件组合。将来若引入，须有控制流线性规则或明确的资源复制/隔离语义。

异常、局部状态语法、作用域处理器和顺序循环等由上述核心构造表达。处理器安装使用 `handle`，恢复使用 `resume`；完整 clause 文法留待独立规定。循环的基本形式见 §9.3，其余控制构造沿用同一套表达语言。生成器、async/await、backtracking 并非全部可在初始恢复子集上实现，因此暂缓，不以语法糖为由偷渡控制能力。

相关：Plotkin–Pretnar algebraic effects；Koka；Prism；Soundly Handling Linearity。[R1,R8,R12]

## 8. 栈优先与区域存储

语言承诺的是结构化生命周期，而不是所有值必须占用同一物理 LIFO 栈。词法区域默认随作用域退出释放，长寿命数据使用显式外层/调用者区域。引用不能比其区域活得更久；退出时保证清理（包括失败退出）。区域可容纳动态大小数组。任意动态对象图不作为默认表示，长期对象集合使用索引表、稳定 ID、分段数组或受控池。

函数返回数组遵循值语义；可在调用者指定的结果区域构造，或安全转移拥有的存储。局部区域不得通过返回值、闭包、续延或外部状态泄露引用。一个逻辑数组可由多个物理表示实现，但共享/视图必须遵守 SCI。

语义区分内存安全、资源耗尽与空间上界：不悬垂并不代表不会耗尽。普通配置允许显式 `ResourceExhausted`（可见行为）；严格配置另行证明空间/递归上界。优化若改变资源耗尽行为，只能在已证明资源充足、或明确不观察该资源差异的精化模型下主张等价。不能静默将资源失败视为不存在。

动态增长缓冲区不是无限对象；容量检查、视图失效与区域生命周期是其接口的一部分。多数据栈是可选实现，不是语言必需机制。通用 GC、任意生命周期堆分配及长期可逃逸续延不纳入初始核心。

相关：Algol 式栈存储；Tofte–Talpin region calculus；Ada/SPARK；Goose v4 draft。[R5,R11,R13]

### 8.1 Mandatory memory-safety contract

Every permitted access must refer to live storage, stay within its allocation
and logical view, use the correct type and alignment, and hold the required
permission. Every read must observe an initialized value. Moves, releases, and
continuation disposal must preserve these conditions for all remaining values.

| Obligation | Required treatment |
|---|---|
| Types, initialization, region escape, permission use, continuation use | Establish statically; reject when unsupported or unresolved |
| Index bounds, view bounds, shape products, allocation sizes and offsets | Prove, or check before access/allocation under a specified failure contract |
| Dynamic disjointness or injectivity used to split permissions | Prove, or use an explicit checked constructor that issues child permissions only on success; the initial implementation may reject unsupported cases |
| Allocation capacity and execution-stack limits | Enforce a budget or a checked allocation mechanism; exhaustion must preserve memory safety |
| Release and failure unwinding | Follow the checked ownership and cleanup protocol on every defined exit |

A checked operation can fail safely. Proving that it never fails is a stronger
property supported by the same reasoning system. Runtime checks are mandatory
until their conditions have been established from admissible evidence. A build
mode cannot disable those checks while leaving the obligations unresolved.
An interface that requires failure-free execution must prove the checks succeed.

The source language has no ordinary operation for fabricating a reference from
an integer, reinterpreting arbitrary bytes as a typed value, or bypassing region
and permission checks. Low-level primitives and external adapters have explicit
trusted interfaces under §12.1. Ordinary source code has no unchecked escape
from the memory-safety contract.

### 8.2 Initialization, construction, and publication

Source bindings and mutable locations receive initialized values before use.
Array constructors establish every element of the published array. The initial
source language exposes no uninitialized array or arbitrary read of spare
buffer capacity. An empty array is initialized without constructing an element.

An implementation may construct a value in private uninitialized storage. It
must track the initialized fields or elements and publish the value only after
construction succeeds. Partial failure cleans up exactly the initialized owned
parts and releases the unfinished allocation. It must neither inspect nor
destroy uninitialized bytes. Construction of affine or linear elements also
tracks their ownership; copying their storage does not duplicate permission.

For a buffer, logical length covers initialized elements and does not exceed
capacity. An append initializes new elements before publishing the increased
length. A failing append retains the previously published contents and disposes
of newly constructed owned elements according to its protocol. Reserve and
resize specify their commit point and the state preserved on failure. Physical
size, alignment, and offset calculations use checked arithmetic before pointer
formation or allocation.

### 8.3 Lifetime transitions and failure cleanup

A region reset is permitted only after its live borrows have ended and every
owned value in the released extent has been transferred or disposed of. Returned
arrays live in the caller's result region or in safely transferred storage.
Resetting scratch storage cannot invalidate a published result.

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
skip remaining memory cleanup or cause a second release. The initial core admits
only cleanup protocols that meet these rules.

An abortive handler cannot retain a reference or capability into a discarded
region. Captured linear resources must be transferred or cleaned up when their
continuation is abandoned. Tail-once resumption transfers the captured
permissions back to the resumed computation; it does not copy them.

Regions bound reclamation to their lifetime. They do not establish a useful
peak-space bound for a long-lived region. Memory safety permits resource
exhaustion and safe failure. Space bounds, absence of exhaustion, and application
identity properties such as detecting a reused table ID require additional
contracts.

## 9. Specification Logic：行为规范与程序演算

### 9.1 逻辑接口

保留 Reynolds Specification Logic 的核心思想：程序片段与过程可作为规范的对象，Hoare triple、表达式等价与非干涉是规范语言中的构造，可由逻辑联结词与量化组合。这里采用现代 CBPV/资源模型下的重建，而非宣称原始逻辑可不经修改地应用于效应处理器。

```text
⦃P⦄ M ⦃Q⦄       部分正确性（正常返回时 Q 成立）
[P] M [Q]         完全正确性（指定前提下终止并满足 Q）
M # P             M 不改变 P 的观察
M ≃ N             在指定观察模型下的计算等价
S ⊑ M             实现 M 精化规范 S
```

失败、外部效应与发散应在行为模型中显式区分。一般计算规格使用正常后置条件 `Qok(v,σ')`、失败后置条件 `Qerr(e,σ')` 和初始状态 `σ`；未捕获异常不能因只验证正常返回而被误报为「完全正确」。总性和正常返回保证可单独声明。状态包含必要的抽象资源，轨迹在规范需要时建模。

上表为逻辑的数学元语言，不是源码语法。L 的接口在 `do` 之前使用 `requires P`、`ensures Q` 和 `fails e: E ensures R`；e 仅在 R 内绑定，R 在相应失败出口解释。正常 `ensures` 不能排除失败；省略失败条款不提供额外无失败保证。要排除指定失败需证明 `fails e: E ensures false`，并覆盖全部可能失败类别。`total fn` 在入口条件成立时，要求函数及其传递调用的函数终止，并证明执行路径上的源语言运行时检查，例如下标、形状和 `I64` 溢出检查。显式失败可以作为终止出口。要保证正常返回并满足后置条件，还需排除显式失败并证明 `ensures`。这些证明以资源充足为前提，后端表示上限仍由运行时检查。资源耗尽政策见 §8。中间断言、循环不变量和终止度量使用 `assert`、`invariant`、`decreases`。

对同一观察模型和总/部分正确性解释，定义精化方向：`refines(M,S)`（元语言 `S ⊑ M`）当且仅当对相关后置条件 Q，`wp(S,Q) ⇒ wp(M,Q)`。`wp` 的具体定义应区分总正确性与部分正确性（后者可用 wlp）。

标准顺序规则：

```text
wp(return v,Q) = Q(v)
wp(bind M k,Q) = wp(M,λv.wp(k(v),Q))
```

上述是省略状态参数的表示。操作和处理器有对应的规格解释；处理器的验证必须建立其公开协议，而非仅仅验证效应行消失。相关：Dijkstra predicate transformers、Dijkstra Monads for All。[R14]

SCI 支持以下框架原则（数学元语言）：

```text
⦃P⦄ C ⦃Q⦄    C # R
------------------
⦃P ∧ R⦄ C ⦃Q ∧ R⦄
```

高阶过程参数可具有行为契约、资源捕获和调用纪律。规范应支持私有表示、抽象状态和模块不变式；调用者只依赖公开规格。分离逻辑可用于复杂容器和内存池的内部证明，不作为普通用户必须使用的第二套程序语言。

### 9.2 证明是演算，而非搜索脚本

证明语言首先支持等式链、蕴含链、定理应用、全称引入、存在见证、分类讨论、归纳、循环不变量与精化。英文结构化证明与普通代码共享表达式；不要求把所有论证压缩成数学符号。例：

```text
theorem positiveSum[n: Nat](x: Integer[n]):
    sum(compress(x > 0, x)) == sum(max(0, x))
proof
    calc
        sum(compress(x > 0, x))
        == sum(select(x > 0, x, 0)) by auto
        == sum(max(0, x)) by auto
    end
end
```

`calc` 中每个 `== ... by lemma` 建立前一项与当前项的等式，检查首尾与目标一致；也支持同质的 `implies` 和 `iff` 链。链中每步都是合法的逻辑表达式；不靠不受控的混合关系传递。此定理在精确整数及稳定筛选条件下成立，包含空向量。

结构化证明可用 `assume` 引入当前目标允许的假设，`have P by lemma` 建立中间命题，`show P by lemma` 关闭相应目标，`induct` / `case` 提供归纳和分类结构，`witness` 给出存在见证。`assume` 不是任意引入未证明事实的接口；外部公理必须显式报告。普通引理使用 `by name` 或 `by name(args)`；参数可由检查器有限匹配，不要求用户控制搜索。完整证明文法及定理绑定细节可随核心规则逐步确定。证明步骤应具有独立数学含义，不能依赖某个 SMT 的 trigger、展开次数或搜索顺序。

相关：Isabelle/Isar、Lean/Dafny calculational proofs、Dijkstra/Gries。[R3,R19]

### 9.3 路径、归纳与程序推导

**路径复杂性**：将逐元素分类写为掩码和分区，可把最坏情况下 2ⁿ 种分支选择统一为关于任意布尔数组的定理。现代 VC 生成器也能避免直接枚举路径；数组语言的特殊优势在于保留了可应用代数定理的源级结构，而不是从 CFG 重新发现它。数组化不会消除输入空间的指数规模或一般逻辑搜索的复杂性。

对固定左折叠，定义前缀不变量：

```text
s == foldl(f, e, take(i, x)) and 0 <= i and i <= n
```

由 `foldl` 的递推等式推导初始化和更新，终止时 i=n 即得到目标规范。对满足 `h(concat(u,v)) == combine(h(u),h(v))` 的幺半群同态（combine 为结合运算），还可以采用剩余工作不变量 `combine(s,h(drop(i,x))) == h(x)`。后者不一定唯一确定 s，实际证明按需要保留更强的前缀关系。

Map、Fold、Scan、Filter、Partition 等应拥有结构化证明规则。归约的安全性证明归约为基例及一步保持；扫描的状态轨迹可以是 ghost 数组，无须执行时物化。任意 while 的不变量发现不保证自动化；允许用户提供前缀、区间、分区、排列或其他语义不变量。

显式循环示例（精确整数）：

```text
fn sumPositiveLoop[n: Nat](x: Integer[n])
    returns (r: Integer)
    ensures r == sum(max(0, x))
do
    var i: Nat = 0
    var s: Integer = 0
    while i < n
        invariant 0 <= i and i <= n
        invariant s == sum(max(0, take(i, x)))
        decreases n - i
    do
        s := s + max(0, x[i])
        i := i + 1
    end
    return s
end
```

`while` 的不变量在入口与每轮正常回边成立；终止度量在要求总性时须良基严格下降。循环可解释为受控递归，保留其证明结构。此例用前缀规范推导初始化及一步更新；不是由 SMT 猜测不变量。编译器降低数组组合子产生的循环由库/编译变换承担其正确性，不要求应用开发者重复提供不变量。

例：余额变化向量 d，初始余额 b，精确整数下：

```text
let prefixes = concat([0], sums(d))
calc
    all(b + prefixes >= 0)
    iff minimum(b + prefixes) >= 0 by allNonnegative
    iff b + minimum(prefixes) >= 0 by minTranslation
    iff b >= -minimum(prefixes) by arithmetic
end
```

这是所有前缀余额（包含初始状态）非负的充要条件，也是按该序列执行无条件加法更新的最弱初始余额条件；没有包含机器溢出、容量或外部事务失败。具体实现循环使用 `balance == b + sum(take(i,d))`。由扫描语义得到安全性，而不需枚举执行路径。

相关：Bird–Meertens、Gries/Dijkstra、Backhouse program construction、Flanagan–Saxe compact VC generation。[R3,R15]

## 10. 性质演算与自动验证契约

### 10.1 共享数学事实

数组、效应和资源定律是统一的规范基础。编译器与验证器应能共享形状、索引范围、单射、双射、排列、有序、分区、子序列、非干涉等事实，但这些不是未经证明的优化器标志。

典型性质传播（数学元语言中的推理规则）：

```text
Sorted(x)                     ⇒ Sorted(filter(p,x))
Permutation(i,n)              ⇒ Multiset(x[i])=Multiset(x)
Injective(f) ∧ Injective(g)    ⇒ Injective(compose(f,g))
Partition(I,J,D)              ⇒ I∩J=∅
```

适用条件（稳定筛选、全序、索引有效、函数定义域等）必须明确。`I∩J=∅` 只有结合相同存储基址及正确物理索引映射才可授权两个独占切片。所有关于可变状态的事实需绑定对应的状态版本，不能跨越破坏它的写效应。

数组等式优先使用外延性：证明相同形状，取任意合法索引 i，化简对应元素等式。Map、索引变换、布尔代数与多项式恒等式适合正规化；Fold/Scan、Filter、排序等需要专用定理和归纳。没有任意数组程序的通用可判定正规形。

### 10.2 分层自动化

| 层 | 典型义务 | 期望保证 |
|---|---|---|
| 静态纪律 | 类型、形状统一、SCI、区域、效应 | 在明确子片段内可判定、局部、可预测 |
| 演算逻辑 | 数组定律、结构归纳、属性传递、局部 WP | 自动优先，失败显示数学子目标 |
| 完整规格 | 高阶契约、任意数学命题、复杂精化 | 健全的显式证明，不保证完全自动化 |

不提供用户级 SMT trigger、fuel、seed 等搜索参数。可以提供明确的定理应用或归纳指示，不能把更换全局重写顺序、启发式优先级等变成用户的日常负担。自动传播的属性集合和规则应有限、可解释；任意用户定理不会因导入模块而无条件进入全局搜索。

求解器不是语义定义的一部分；未解决的证明不能当作成功。成功证明应具有可检查证据或明确的可信假设，并尽可能稳定重放。无关模块的改变不应使仍然适用的证明失效。优化证明失败可以退回保守实现；静态规范失败必须报告未证明，不得默默降级为成功。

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
evaluating it must itself be safe. Unbounded or ghost conditions cannot be used
as runtime guards. External entry points follow the same admission rule.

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
| 局部变量、赋值、for/while | 区域状态、bind、递归 | 权限及不变量、必要时终止度量 |
| 错误处理、清理、Reader、日志 | 代数效应与处理器 | 协议、恢复等级、顺序语义 |
| 泛型集合、排序、表格、树和图 | 参数多态与数组/索引关系 | 逻辑模型、索引有效性与表示不变量 |
| 模块、接口、抽象数据类型 | 静态封装与行为契约 | 模块化验证、表示独立性 |
| SIMD、分块并行 | 数组组合子及非干涉 | 代数律、资源独立及观察等价 |
| 文件、网络、服务循环 | 能力效应、递归、资源协议 | 环境假设；服务允许不终止 |
| 生成器、异步、actor | 受限控制效应（后续） | 必须先扩展恢复/任务生命周期模型 |

这里的模块机制是语义上的封装设施，不是可执行计算的新增原语。`trait`、`law`、推导等接口可以在参数多态、高阶值与规格量化上实现；第一版不需要复杂的类型类实例搜索。

借鉴 Co-dfns/BQN 的数组化数据表示：树采用 parent/depth vector，图采用 edge table/CSR，表采用等长列，长期身份采用稳定 ID 与索引映射。索引安全与身份安全不同：压缩或重排之后旧下标可能失效，必要时引入表版本或 generation counter。允许普通 ADT，不强制所有算法物化为密集数组。

例：父向量 p 满足 `p[i] == i` 或 `depth[p[i]] < depth[i]`。迭代 `q := q[q]` 的不变量是数学上的 q = p^(2^k)（函数复合的幂，初始 q=p），当跳跃跨度达到最大深度时，每个元素到达其根。这个例子说明数据表示本身可以降低控制流与证明复杂性；不能直接推广到最近满足谓词的祖先查询。

相关：Co-dfns、BQN、Datalog/关系代数、有限格与数据流分析。[R17,R18]

## 12. 可观察语义、保证和可信边界

语言必须给出一个统一的可观察行为模型：正常结果、规定的失败、发散，以及外部效应轨迹和公开资源状态。布局、内部局部状态和未逃逸存储通常不可观察，但不得借此忽略显式失败或外部效果顺序。

长期应建立以下元理论，而非假定它们已成立：

1. 核心类型保持与进展（包含有意失败和未处理效应的明确分类）。
2. 形状与索引安全：已建立定义域的操作不发生越界。
3. 区域与权限安全：无悬垂访问、非法重复使用、错误续延逃逸。
4. SCI 非干涉健全性及局部框架规则；在更强条件下的计算交换。
5. 规范逻辑和效应解释的健全性；证明规则与可观察行为一致。
6. 编译转换语义保持或精化，特别是原地更新、融合、区域退出、异常及资源清理。

保证分级：`type-safe`、`proved`（指定规格已证明）、`runtime-checked`（特定义务运行时检查）、`assumed`（明确可信假设）、`unproved`。完整验证报告须标明哪些性质已证明、哪些未证明，及外部模型/编译器/运行时等信任边界。证明不是对规范本身是否正确或完整的保证。

### 12.1 Safety theorem and trusted boundary

The target memory-safety theorem is preservation of a joint invariant over
typed values, live regions, initialized storage, permissions, and continuation
ownership. Starting from an admitted program and a valid external interface
state, every execution step preserves that invariant, including transitions to
specified safe failures. Each finite prefix of a diverging execution must
preserve it too.

The theorem covers bounds, initialization, valid typed access, lifetime safety,
and single ownership of release obligations. Its premises include the contracts
of trusted primitives and external adapters. Those interfaces must validate or
guarantee layouts, lengths, lifetimes, ownership transfer, and callback behavior
before values enter checked L code. Native code that violates an adapter's
contract violates the theorem's premises and must be identified in the report.

The compiler, primitive implementations, allocator, cleanup machinery, and
target platform initially form part of the trusted computing base. Generating
C adds obligations for pointer provenance, alignment, arithmetic, and C object
lifetimes. Rechecking a transformed Core establishes structural validity;
preserving the joint invariant and source observations also requires correct
lowering and optimization. Formalization can reduce this trusted base in stages.

`type-safe`, `proved`, and `runtime-checked` describe aspects of the evidence;
they are not selectable levels of memory safety. Every executable artifact
must meet §8.1 and report the dependencies used to do so. Deferred functional
goals remain visible as `unproved`. The current design has not yet proved the
joint invariant, its preservation, or the correctness of the implementation.

## 13. 决策记录与范围冻结

| 决策 | 结论 |
|---|---|
| 名称 | L；APL 指数组语义、演算与编程方法论的来源 |
| 表面语法 | 唯一英文 ASCII 规范语法；`let`、`var`、`:=`、显式产品参数调用、前置接口契约、结构化证明；UTF-8 字符串和注释 |
| 求值与结合 | 左到右严格求值，常规算术优先级、算术左结合；归约方向独立定义 |
| 相等与逻辑 | `==` 结构相等，`eq` 逐元素相等；标量短路逻辑与数组逻辑分开，计算等价/非干涉/精化为规格构造 |
| 核心语义 | CBPV + 产品/和/高阶函数 + 数组 + 区域化效应 |
| 数组模型 | 值语义、规则数组、静态形状约束与有限秩多态 |
| 资源模型 | SCI、词法区域、独占写、共享读 |
| Memory safety | Mandatory for every executable program; SCI, regions, contracts, proofs, and runtime guards share one safety argument (§6.4, §8.1–8.3, §10.3, §12.1) |
| Handler | 深处理器；abortive/tail-linear 初始核心 |
| 验证 | Specification Logic + 演算式证明；后端无关 |
| 自动化 | 性质传播、正规化、结构归纳优先；无用户级 solver tuning |
| 存储 | 结构化生命周期；物理多栈、arena、布局不属于源语义 |
| 常规语言特性 | 优先作为派生构造；性能或控制能力不足时不得假装是糖 |
| 暂缓 | multi-shot、任意并发、完整依赖推断、普遍证明综合、无界资源保证 |

仍需形式化的关键问题：区域化效应和捕获权限的联合规则；abort 与线性资源清理；带存在形状的秩提升；可观察资源失败与优化精化；高阶规格的语义以及总性边界。表面语法细节（尤其完整 handler clause、证明块与模块文法）、命名、完整原语集合和标准库 API 可后续修订，但不得改变这些已确定的语义原则而不记录理由。

## 14. 研究依据与阅读索引

下列资料是设计依据或进一步阅读线索，不表示其作者提出了本文的组合设计，也不表示本文已复现其结果。

- **[R1]** Daan Leijen / Koka：[The Koka Programming Language，Minimal but General](https://koka-lang.github.io/koka/doc/book.html)；[Row-polymorphic effect types](https://www.microsoft.com/en-us/research/publication/koka-programming-with-row-polymorphic-effect-types/)。
- **[R2]** Kenneth E. Iverson：[Notation as a Tool of Thought](https://www.jsoftware.com/papers/tot1.htm)；APL、J、K、BQN。关键词：array notation、rank、tacit programming。
- **[R3]** Richard Bird、Oege de Moor：[Algebra of Programming](https://ora.ox.ac.uk/objects/uuid%3Abb2438d9-a3e5-490c-b783-ede826998209)；Bird–Meertens formalism；Dijkstra、Gries、Backhouse：program calculation、program construction、predicate transformers。
- **[R4]** Lenore Mullin：A Mathematics of Arrays、ψ-calculus、denotational/operational normal forms；[相关综述](https://doi.org/10.3390/math14091479)。
- **[R5]** John C. Reynolds：Idealized Algol、Specification Logic、[Syntactic Control of Interference (1978)](https://doi.org/10.1145/512760.512766)；R. D. Tennent：[Semantical Analysis of Specification Logic](https://www.lfcs.inf.ed.ac.uk/reports/86/ECS-LFCS-86-5/)。
- **[R6]** O'Hearn、Tennent 等：Syntactic Control of Interference Revisited；linear logic、passivity、possible-world semantics。
- **[R7]** Paul Blain Levy：[Call-by-Push-Value（作者主页与著作）](https://pblevy.github.io/)；CBPV stack machine、value/computation distinction。
- **[R8]** Stephen Diehl：[Prism](https://www.stephendiehl.com/posts/prism/)；typed effects、coeffects、local state、resumption grades。Prism 为概念验证语言，其引用计数、回放和其他工程机制不直接成为本语言要求。
- **[R9]** Remora：[The Semantics of Rank Polymorphism](https://arxiv.org/abs/1907.00509)；[Futhark](https://futhark-lang.org/)：size-dependent types、uniqueness、array fusion。
- **[R10]** Hinnerskov、Schenck、Oancea：[Mechanical Proofs in an Array-Combinator Language (2024)](https://pldi24.sigplan.org/details/ARRAY-2024-papers/12/Mechanical-Proofs-in-an-Array-Combinator-Language)；[Verifying Properties of Index Arrays (2025)](https://arxiv.org/abs/2506.23058)；[Verifying Array Properties in Pure Data-Parallel Programs (PLDI 2026)](https://doi.org/10.1145/3808304)。主要针对纯数据并行程序，并非本语言完整验证的现成方案。
- **[R11]** [Ada/SPARK User's Guide](https://docs.adacore.com/spark2014-docs/html/ug/en/)；参数反别名、ownership、contracts、flow analysis；Tofte、Talpin：[Region-Based Memory Management](https://www.sciencedirect.com/science/article/pii/S0890540196926139)。
- **[R12]** Plotkin、Pretnar：[Handling Algebraic Effects](https://lmcs.episciences.org/705)；Tang 等：[Soundly Handling Linearity (POPL 2024)](https://doi.org/10.1145/3632896)；effect protocols、control-flow linearity。
- **[R13]** Wouter van Oortmerssen：[Goose Specification v4 draft](https://aardappel.github.io/goose/docs/goose_spec.html)。借鉴多数据栈和结构化动态值，不要求全程序编译或复制其别名语义。
- **[R14]** [Dijkstra Monads for All](https://arxiv.org/abs/1903.01237)；effectful specification logic、Hoare-style predicate transformers。
- **[R15]** Flanagan、Saxe：Avoiding Exponential Explosion: Generating Compact Verification Conditions (2001)；Gries：The Science of Programming；loop invariant by generalization。
- **[R16]** Abstract interpretation；Array Property Fragment；Refinement Reflection / Proof by Logical Evaluation；Mariposa；Trigger Selection Strategies to Stabilize Program Verifiers；proof by reflection；Alethe / Carcara。
- **[R17]** Aaron W. Hsu：[A Data Parallel Compiler Hosted on the GPU (2019)](https://scholarworks.iu.edu/dspace/items/3ab772c9-92c9-4f59-bd95-40aff99e8c7a)；[Co-dfns versus BQN's implementation](https://mlochbaum.github.io/BQN/implementation/codfns.html)。编译器表示与静态分析的先例，不等同于已全面验证的编译器或通用演绎验证语言。
- **[R18]** [Soufflé Datalog](https://souffle-lang.org/docs/)；relational static analysis、monotone dataflow analysis、finite lattices、proof provenance。

- **[R19]** Nial（Nested Interactive Array Language）、q/K：英文数组原语与整体数组编程；Futhark：命名数组组合子；Isabelle/Isar、Lean/Dafny `calc`：结构化证明及演算式证明。借鉴记号与证明组织方式，不继承它们的动态类型、求值顺序或求解器接口。
