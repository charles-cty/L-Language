# L 语言实现：最小可行编译器与演绎验证器

**Version 0.5 · Implementation plan · 2026-12-10**

**规范来源**：[语言设计](language-design.md)（以下简称 D）。  
**范围**：原型的代码组织、IR、分析、验证、运行时、测试及迭代计划。

**Current scope:** Lean/Rocq semantic models and mechanization are deferred.
The active implementation uses OCaml checks, explicit proof records, local SMT,
and integration/differential tests. The compiler and its proof rules remain
declared trusted dependencies. Lean and Rocq are not project dependencies.
See the [README](../README.md) for executable commands and the implemented
subset. This document retains the wider plan; an item here is not evidence that
the current compiler supports it.

This document specifies the prototype implementation plan. The repository now
contains a working subset; the mechanisms and guarantees in D remain the target.
L source, OCaml representations, Datalog rules, and C runtime interfaces are
identified separately. Examples of implementation interfaces in this plan do not
establish that every planned feature is implemented. See
[implementation status](implementation-status.md) for the remaining work.

**阅读指引**：§1–4 给出最小实现主干；§5–6 是 Datalog 分析与验证的重点；§7–8 是运行时与纵向样例；§9–11 是信任、测试及交付路线。

## 1. 实现原则与初始选择

语言的核心应小而通用，实现也应如此。不要为每种性质创建一个大型子系统，不要先构建通用 proof framework、编译器插件框架、增量数据库、完整依赖类型系统或 GPU 后端。先建立一个可运行、可验证、有清楚信任边界的纵向原型。

| 部件 | 初始选择 | 不急于做的事 |
|---|---|---|
| 编译器宿主 | OCaml 5；ADT、穷尽模式匹配、模块接口；Dune 构建 | 自举、同时维护另一套宿主实现 |
| 解析 | ASCII tokenizer（UTF-8 字符串与注释）+ 递归下降／Pratt；按 D §3 解析 | 完整 APL 兼容与通用语法框架 |
| 语义核心 | 小型带类型的 CBPV ADT | 同时维护多个完整 IR |
| 关系分析 | Soufflé Datalog，通过 TSV 进出 | 自建 Datalog 引擎、增量分析数据库 |
| 形状和类型 | 双向检查、简单统一、显式维度参数 | 完整 HM/依赖/秩/效应联合推断 |
| 验证 | 确定性重写、属性规则、WP；cvc5 处理剩余简单 VC | 通用 ATP、无限 e-graph 搜索、用户 trigger |
| 执行 | 参考解释器；随后 C11 输出 | LLVM/MLIR、GPU、JIT、多后端 |
| 存储 | 词法 arena + 调用者结果区 | Goose 式全程序多栈分配优化 |
| 证明证据 | 小型规则/定理应用记录，逐步加入证书 | 首日全编译器机械化证明 |

选择 OCaml 的依据是编译器的主要工作：用代数数据类型表达语法与证明树，用穷尽模式匹配检查每种构造，用 `.mli` 隐藏已检查 Core 的构造入口，并用不可变数据结构支持变换和局部推理。项目用 Dune 构建和测试，依赖由 opam 管理，在 Linux/WSL 下直接运行。F# 也适合 ADT 与模式匹配；若将来有明确的 .NET 集成需求，可重新评估宿主选择。当前路线统一采用 OCaml。

OCaml 的 GC、整数溢出、异常及原生效应处理器均属于宿主实现。L 的执行语义由显式 Core 机器、区域状态和失败值规定；L handler 初期由该机器解释。原型的执行数值先支持 `Bool` 和 `I64`，数学 `Integer` 用于逻辑。OCaml `int` 不用作 L 的 64 位整数；`Int64` 只承担存储，checked 运算在返回结果前检查溢出。逻辑常量和精确运算采用 Zarith；参考解释器可先以精确结果检查 i64 范围。除零、最小负数除以 −1、尺寸乘积及转为宿主数组长度都须明确检查。源码类型 `Bool`、`I64`、`Integer` 对应同名内部构造，保留各自类型身份。

可以额外实现一个明确标记的 `Integer` 任意精度解释执行类型，但 C 后端未支持时应拒绝原生编译。字符串、Record、Result、缓冲区按实际示例逐步添加。编译器内部错误与 L 程序的失败分别报告，不能把任意 OCaml 异常转换成源程序成功或可恢复失败。

Datalog 优先用于有限关系上的分析和性质传播；它不是用来直接表达全部高阶类型、算术、归纳和代码生成的万能语言。

## 2. 一条简单的语义主干

```text
L source (.l, UTF-8)
       │
       ▼
parse / resolve / elaborate
       │
       ▼
structurally checked CBPV Core + obligations
       │
       ├─ emit finite facts ──► Soufflé ──► derived facts
       │                                  │
       │◄──────── check / attach evidence ─┘
       │
       ├─ proof elaboration / WP / residual SMT
       │
       ▼
execution admission: static evidence + required runtime guards ─► report
       │
       ├─ admitted Core ─► reference interpreter
       ▼
conservative lowering / validate obligations ─► C11 + small region runtime
```

验证和执行使用同一 Core。Datalog 关系表是 Core 的分析投影，不是第二套独立语义。第一版无需将所有分析或验证变换成列式表示，也无需为每个 pass 设计新 IR。解释器和 C 发射器处理相同已检查节点；优化后的 Core 或 lowered IR 应重新检查结构合法性，但仅重新类型检查不代表语义保持已证明。

建议将 L 工具命名为 `lc`，提供以下命令。命令行选项属于工具接口：

```text
lc check file.l               # Check types, shapes, permissions, and effects
lc prove file.l               # Check contracts and report proof status
lc audit file.l               # Audit entry constraints for contradiction
lc run file.l                 # Interpret with runtime safety checks
lc build file.l -o program    # Emit C and invoke the system compiler
lc dump-core file.l           # Inspect checked Core
lc dump-facts file.l          # Inspect analysis facts
```

`check` establishes the structural rules and checks whether every safety
obligation is discharged or covered by a specified runtime guard. It reports
which guards remain. `prove` returns nonzero for required unproved contracts.
`run` and `build` both require execution admission and functional proofs.
An explicit `--development` option
may defer functional goals, but cannot defer safety admission, trust an unproved
contract, or remove required guards. Diagnostics expose mathematical obligations
and their dependencies without requiring users to tune the solver.

`audit` checks entry feasibility independently of body proof admission. It
reports `inconsistent` when a scalar relaxation of the entry constraints and
source domains has no model. A model after omitting unsupported constraints
remains `undetermined`. See [entry audits](entry-audit.md) for the supported
exact fragment, CLI policy, and evidence boundary.

### 2.1 One admission rule for all execution paths

SCI, initialization, region, and continuation checks establish the structural
part of D §8.1. Array reasoning, local WP, and contract proofs establish the
remaining mathematical premises. Their evidence is shared across safety,
functional verification, and optimization.

The abstract checked-Core interface distinguishes structural validity from
permission to execute. The interpreter and emitter accept only an admitted
artifact. Admission checks each obligation's dependencies and any required
guard. A guard must dominate the operation it protects, fail before the unsafe
action, and refer to the correct resource and state version. Its failure edge
must be present in the effect and cleanup model. Source `requires` clauses
retain their proof obligation; only explicitly checked interfaces provide a
dynamic alternative.

Every transformation preserves or re-establishes these conditions. An earlier
admission result cannot be attached to changed code without validation. A failed
optimization falls back to an admitted conservative implementation. An
unsupported safety obligation blocks execution in every build mode.

## 3. 代码组织

```text
l-language/
  dune-project
  bin/
    dune
    main.ml             lc entry point
  lib/
    dune
    syntax.ml           ASCII tokens, UTF-8 spans, parser
    core.ml             value/computation ADTs, typed binders
    core.mli            abstract checked Core and inspection interface
    elaborate.ml        names, types, shapes, effects, permissions
    interpret.ml        explicit reference machine
    facts.ml            finite relational projection, import
    prove.ml            obligations, proof rules, rewriting, WP
    smt.ml              SMT-LIB encoder, subprocess interface
    lower.ml            explicit loops, destinations, cleanup
    emit_c.ml           C11 emitter
  analysis/
    analysis.dl         call, region, flow, property dependencies
  runtime/              C regions, bounds, checked arithmetic, I/O shim
  stdlib/               L array primitives and contracts (.l)
  tests/
    dune
    test_positive_sum.ml
    cases/              L programs: accepted, rejected, differential cases
```

模块数量只是责任划分，不需要插件、事件总线、服务进程或多层中间件。初期一个进程中顺序执行，各阶段传递普通不可变数据结构；Soufflé/cvc5 使用临时目录和子进程。用 `dune build` 构建宿主工具，`dune runtest` 运行测试；这与 `lc build` 编译 L 程序是两个阶段。以一个简单函数完整贯通为起点，再扩展语法与分析。

### 3.1 原语表

每个内建原语在 `lib/operator.ml` 的 `describe` 表中只占一行：拼写、参数个数、能否作为回调名（`map(sum,xs)`），以及 `map` 的回调是否允许使用它。类型检查器直接读 `arity` 和 `total`，不再在每个分支重写参数个数；`builtin_of_name`、`is_callback` 也由同一张表派生。表是全匹配，新增一个构造子而忘记填行是编译错误。

新增原语仍然要改四个地方：表中一行、`core.ml` 的类型规则、`interpret.ml` 的求值、`lower.ml` 的 C 发射；有证明语义时再加 `prove.ml`。这三处实现不能合并：类型规则依赖 Core 的环境和期望类型，求值是延续机，降级发射 C 语句。能合并的是它们共同依赖的知识——名字、元数、分类——现在只有一份。`tests/operator_table.ml` 对每个原语验证多一个和少一个参数都被拒绝，并验证拼写回环，因此表和检查器不会各自漂移。

### 3.2 英文语法、契约和证明的解析边界

词法层只识别 D §3 定义的 ASCII 标识符、关键词、数字与常见标点，UTF-8 字符串和 `//` 注释按原样保留。source span 记录原始字节偏移；诊断再计算行列。复合 token 最长匹配，例如 `:=`、`==`、`<=`、`>=`、`->`、`=>`。不引入 Unicode 符号，输入法别名或兼容 Parser。标准数组名称是普通标识符；只有解析后的标准绑定 ID 才能触发数组原语及其定理。

表达式采用固定优先级的递归下降或 Pratt parser：调用、索引、字段投影优先；再按 D §3.2 的一元、乘除、加减、比较、布尔和逻辑层次处理。算术左结合，`implies` 右结合；比较连写拒绝。`f(a,b)` 解析为普通调用及产品参数，`f()` 为单位参数；`(a,b)` 与 `[a,b]` 分别为产品与向量。函数位置、参数、普通操作数、产品和向量元素从左到右求值；`and/or/implies` 的可执行标量短路语义降为 `Case`，不能先求两侧。`==` 结构比较不生成提升；`eq`、其他受支持的标量原语则按类型/形状 elaboration 提升。

类型、量词、接口和证明使用各自的解析入口。函数头 `fun f[n: Nat](x: Array[A,n]) => ...` 绑定参数；`requires`、`ensures`、`fails e: E ensures R` 全在 `do` 前记录，`end` 结束函数。`total fun` 为函数及其传递调用的函数增加终止和源语言运行时检查的证明义务。显式 `Fail` 出口单独检查 `fails`。`signature fun ... end` 是无函数体的接口声明，仅允许在相应模块/原语规范位置。`old(e)`、`equivalent`、`independent`、`refines` 在规格 AST 中处理，不当作先执行参数的普通调用。体内 `let`、`var`、`:=` 和 `return` 分别展开为绑定、局部位置、写操作和返回计算。

类型与形状约束进入类型环境，前置条件进入入口证明上下文，后置条件作为待证目标；正常结果名与存在见证不能用于入口或失败条款。调用处先实例化参数并建立前置条件，正常返回后才引入结果及后置条件。`let unpack (k,r) = f(x)` 打开存在包并引入局部新鲜 k；检查逃逸与重新打包。D §3 的 `first` 为边界例：长度 1 可建立 `n > 0`，长度 0 不可，长度未知则保留义务。

`theorem ... : P proof ... end` 及 `calc`、`by` 等解析为带源位置的证明 AST。先支持 `calc` 同质关系链、显式引理引用与 `assert`；随后扩展 `have/show/assume`、归纳和见证。未支持构造明确拒绝，不能当作可信公理。`while ... invariant ... decreases ... do ... end` 保留循环规格。效应声明读取 `resume never` 或 `resume tail_once`，先支持固定处理器模板，完整 handler clause 文法不阻塞首批数组例子。

第一版优先固定秩、显式 `map(f,x)` 和常用标量提升（例如 `x > 0`），逐步支持一般 `rank(f,r)`。为验证和优化保留标准绑定的 Core 组合子，不因表面写法是普通函数调用而过早降低成递归。

## 4. Core 表示与 elaboration

### 4.1 保留可证明的高层结构

```text
Value:
  Var(id) | Literal(v) | Pair(v,w) | Inject(tag,v)
  | ArrayValue(shape,elements) | Thunk(body,captures) | Capability(id)

Comp:
  Return(v) | Bind(id,M,N) | Force(v)
  | Lambda(param,body) | Apply(fun,arg) | Case(v,branches)
  | ArrayOp(op,args,shape,cell_rank)
  | Region(id,body) | Perform(instance,op,args) | Handle(M,H)
  | Loop(init,step,condition,contract) | Rec(...)
```

这是 D §4 的 CBPV 结构的工程简化，采用中立的构造名表示；实际实现为 OCaml 的互递归 variant 和 record。模式匹配必须覆盖所有构造；以 `.mli` 隐藏 checked Core 的构造权限，并由检查入口返回抽象类型。该封装防止绕过检查，具体的类型与资源健全性仍需证明。`Lambda` 属计算类别，源层函数值经 `Thunk` 表示；循环可理解为受控递归的保留结构。数组组合子保留到完成性质传播和验证之后再降低，避免将数组代数提前变成 CFG 循环。

每个 binder、表达式、区域、效应实例使用唯一整数 ID，并保留 source span。每个计算附带类型、形状、效应摘要、捕获资源；声明保存前后置条件。纯度/总性分别记录；不要用一个 `pure` 布尔值同时表示无效应、可复制与终止。

### 4.2 检查流程

1. 名称绑定与模块接口解析；引入唯一 binder/region/effect IDs。
2. 双向类型检查；优先使用明确的函数签名和局部统一，存在形状在局部解包。
3. 形状约束求解：简单等式、常量折叠与区间；剩余线性约束作为局部 VC。
4. 资源环境检查：顺序传递独占权限，分支比较权限出口，检查捕获和作用域退出。
5. 效应行检查：初期使用规范化的有限集合及显式效应行参数；为不同实例分配 ID，handler 仅移除自己的实例。
6. 生成数组与命令义务；保持已验证契约和后续分析可见的结构。

Before execution admission, check definite initialization on every reachable
path, ownership transfer on moves, and cleanup for all failure edges. Prove
safety premises or retain the explicit guards specified by the operation's
interface. Use the same proof engine and resource facts for functional goals.
Record which goals actually authorize an access, permission split, or removed
check so that their full evidence dependencies can be validated.

类型推断失败时要求补充类型或维度，而非把完整类型推断变成 SMT 问题。第一版优先固定秩、常用标量提升和显式 `map(f,x)`（Core `Map`），稳定后增加常见秩提升。任意动态切片可以先保守拒绝或通过显式 `splitMut(a,k)` 得到权限，不必实现通用别名分析。

### 4.3 SCI 的最小直接算法

对每个资源维护 `Available` / `SharedRead(k)` / `ExclusiveChild` / `Consumed` 等状态；这里 k 是当前已知共享借用数或相应的静态借用集合。借用只在明确的词法边界内有效；作用域退出归还权限，条件两支的正常出口必须有相容的资源状态，异常出口则检查清理义务。通过 `splitMut` 构造具有区间足迹的子资源，冻结父权限。Thunk 捕获独占权限则被标为仿射/线性，依 D 的约束转移。

不要让一个 Datalog 关系 `NoConflict` 替代整个线性上下文检查。仿射使用次数和分支出口需要结构化判断；Datalog 适合补充调用、捕获、足迹传播、潜在冲突分析与解释。

Track initialization separately from permission availability. A writable
allocation can contain private uninitialized slots without granting permission
to read or publish them. The first implementation requires initialized source
bindings; primitive constructors track an initialized prefix or field set.
Control-flow joins retain only initialization facts valid on every incoming
path. A move invalidates the source ownership even if its bytes remain present.

Use base-allocation identity, region identity, extent, and index mapping when
checking a view. A change to storage or its mapping invalidates dependent
evidence. Record cleanup ownership in computation frames, including captured
continuations. Returning a borrow restores its parent after child permissions
end, with the post-exit state specified by the operation's contract.

## 5. Co-dfns 风格的关系投影

The executable relation schema and its evidence boundaries are documented in
[analysis.md](analysis.md). The implementation includes function-relative
resource substitution, closure flow, lexical regions, and mutable value versions.

### 5.1 从 ADT 导出列式事实

Co-dfns 与 BQN 的经验说明，扁平节点表可大幅简化批量查询。但语义树仍用 ADT，首版只导出有限关系即可。每次分析从不可变 Core 快照生成：

| 关系 | 含义 |
|---|---|
| `Node(n,kind)`、`Child(p,ordinal,c)` | 语法树结构，区分有序子节点 |
| `Def(b,n)`、`Use(n,b)` | binder 定义与使用 |
| `Call(f,g)`、`LocalRead(f,r)`、`LocalWrite(f,r)` | 调用及对具体资源的直接访问 |
| `RegionParent(child,parent)`、`Capture(closure,r)` | 区域关系与捕获 |
| `Grade(out,input)`、`Gather(out,input,index)` | 保留数组组合子的语义结构 |
| `Filter(out,input,mask)`、`Map(out,input,fn)` | 数组数据流 |
| `Point(p)`、`Edge(p,q)` | 必要时导出的有限控制流 |
| `ValueVersion(v,region,epoch)` | 可变值在某个程序点的观察版本 |

ID 只代表该次快照；运行时的实际数组索引和编译期 IR 节点 ID 是两回事。数组长度未知时不枚举所有可能元素；分析对象是符号表达式、区间及其有限 ID，而非所有运行时取值。

不要为调用图构造密集 n² 矩阵；Soufflé 的关系索引已经能提供直接、稀疏的求值机制。若规模确实需要，再考虑真正的 SoA 表或数据并行分析器。

### 5.2 Datalog：调用与效果摘要

以下示例为 Soufflé 风格规则，省略文件输入输出声明。假设资源 ID 已绑定到调用环境中的规范化抽象资源，未知调用已由公开契约产生保守的读写摘要：

```datalog
.type Fn = number
.type Res = number
.decl Call(caller:Fn, callee:Fn)
.decl LocalRead(f:Fn, r:Res)
.decl LocalWrite(f:Fn, r:Res)
.decl MayRead(f:Fn, r:Res)
.decl MayWrite(f:Fn, r:Res)
MayRead(f,r)  :- LocalRead(f,r).
MayWrite(f,r) :- LocalWrite(f,r).
MayRead(f,r)  :- Call(f,g), MayRead(g,r).
MayWrite(f,r) :- Call(f,g), MayWrite(g,r).
```

递归调用自然经有限关系不动点闭合。对于参数化资源，必须在导出阶段按实际参数进行替换，或扩展为 `CallSite` 和 `Actual` 映射关系；不可直接把被调用者局部资源 ID 当作调用者的同一资源。模块私有局部效应的隐藏由已检查的封装规则决定，不能依赖简单传递闭包消去。

资源冲突使用可能重叠关系而非仅仅 ID 相等：

```datalog
.decl MayOverlap(a:Res, b:Res)
.decl Pair(f:Fn, g:Fn) // 待检查独立性的一对计算
.decl Conflict(f:Fn, g:Fn)
Conflict(f,g) :- Pair(f,g), MayWrite(f,a), MayRead(g,b), MayOverlap(a,b).
Conflict(f,g) :- Pair(f,g), MayWrite(g,a), MayRead(f,b), MayOverlap(a,b).
Conflict(f,g) :- Pair(f,g), MayWrite(f,a), MayWrite(g,b), MayOverlap(a,b).
```

`MayOverlap` 必须是可靠的上近似：已知不同底层对象/已证分离区间可排除重叠，未知则保守包含。只有读写摘要和重叠关系对这对计算都完整且健全时，缺少 `Conflict` 才可用于建立「无存储冲突」。还需由 Core 检查权限、失败及其他效应；没有找到冲突不等于可安全交换或并行。

### 5.3 Datalog：数组性质传播

先把少量已知定理作为传递规则，不引入全局的 SMT 量词公理。下例中 `Grade` 表示已检查全序契约的 grade 操作；`Gather` 与 `Filter` 只在形状及定义域已建立时导出，所有 ID 对应不可变 SSA 值或确定的状态快照。

```datalog
.type Val = number
.decl Grade(i:Val, x:Val)
.decl Gather(y:Val, x:Val, i:Val)
.decl Filter(y:Val, x:Val, mask:Val)
.decl PermutationOf(i:Val, x:Val)
.decl Injective(i:Val)
.decl Sorted(x:Val)
.decl Subsequence(y:Val, x:Val)
.decl SameBag(x:Val, y:Val)

PermutationOf(i,x) :- Grade(i,x).
Injective(i)       :- PermutationOf(i,x).
Sorted(y)          :- Grade(i,x), Gather(y,x,i).
SameBag(y,x)       :- PermutationOf(i,x), Gather(y,x,i).
Subsequence(y,x)   :- Filter(y,x,m).
Sorted(y)          :- Subsequence(y,x), Sorted(x).
Subsequence(z,x)   :- Subsequence(z,y), Subsequence(y,x).
```

这里所有 `Sorted` 默认使用相同的内建全序。泛型比较器版本应携带比较器 ID 与其全序证明；不能仅因一个序列对某种比较器有序，就推出其对任意比较器有序。上述 `PermutationOf` 绑定特定输入，为简化的充分条件，并非单射、排列的全部规则。

对依次定义的 `let a = grade(x)`、`let b = x[a]`、`let c = compress(b > 0,b)`，规则即可得到 `Sorted(b)`、`SameBag(b,x)`、`Sorted(c)`、`Subsequence(c,b)`。剩余的正数性质由 Filter 谓词定理检查。没有扫描原数组长度，没有枚举执行路径。

### 5.4 Datalog：逃逸依赖与数据流

```datalog
.decl RegionParent(child:Res, parent:Res)
.decl Ancestor(child:Res, ancestor:Res)
Ancestor(c,p) :- RegionParent(c,p).
Ancestor(c,a) :- RegionParent(c,p), Ancestor(p,a).
```

这可以辅助验证「存储所依赖的区域比引用存活更久」，但还需要 `Capture`、返回值的传递依赖和能力封装信息。对于 CFG 活跃性分析，可用：

```datalog
.type Pt = number
.decl Edge(p:Pt, q:Pt)
.decl UseAt(p:Pt, v:Val)
.decl DefAt(p:Pt, v:Val)
.decl LiveIn(p:Pt, v:Val)
.decl LiveOut(p:Pt, v:Val)
LiveOut(p,v) :- Edge(p,q), LiveIn(q,v).
LiveIn(p,v)  :- UseAt(p,v).
LiveIn(p,v)  :- LiveOut(p,v), !DefAt(p,v).
```

该例适用于已正确建模 use/def 的程序点图，且 `DefAt` 为固定的输入关系，否定是分层的。若使用 SSA φ 节点，必须将 φ 使用放在对应入边上或进行等价建模；异常/清理边也必须纳入 CFG。第一版暂不复用缓冲区时，可先完全不做活跃性分析。

### 5.5 规则引擎的边界与证据

- 只在有限、显式的 ID 域上迭代；Soufflé 的算术扩展可能生成无限域，不能把其一般扩展误认为总是终止。
- `May*` 是上近似；`Proved*` 是具有证据的充分事实。缺少 `ProvedP` 不是 `¬P`；缺少 `MayP` 只有在相关分析完整健全时才可解释为不可能。
- 递归不动点优先使用单调规则；否定只对较早层的固定关系使用。不在无明确格语义的循环中混用聚合、否定和未知值。
- 第一版每次分析重算整个当前模块。Core 一旦改变，重新导出关系；不要先构建复杂事实失效系统。
- Soufflé provenance 可辅助解释推导；它不能单独证明关系规则对源语言语义健全。必需规范应使用已验证规则或把规则解释器/分析器列入 TCB。后续独立检查器可检查规则实例和输入事实。

相关：Co-dfns（列式 AST、parent vector）、BQN、Soufflé Datalog、finite-lattice dataflow analysis；Futhark 2025/2026 的索引性质推导。见 §12。

## 6. 验证器：保留结构，尽量不调用 SMT

### 6.1 证明义务的简单表示

```text
Goal {
  id, origin_span,
  context: typed assumptions / resource facts,
  proposition: logical AST,
  kind: Shape | Bounds | Overflow | Contract | Termination | Effect | ...,
  safety_use: bool,
  dependencies: evidence IDs,
  disposition: Established | Guarded(guard_id) | Pending
}
Evidence = Rule(name, args, premises) | ExplicitLemma(...) | SMTResult(...)
```

每个目标具有独立上下文；只包含当前过程的前置条件、局部有效事实、显式调用契约及所需定理。量词引入、数组外延性、归纳与 case 直接生成子目标，不将所有标准库定理作为全局公理塞进 SMT。

`safety_use` records that execution depends on the goal; it is independent of
the mathematical goal kind. A contract or loop invariant can support both
safety and functional correctness. `Guarded` means that a specified check
establishes the condition on its success path; it does not mean the condition
holds unconditionally or that the program cannot fail.

Apply D §10.3 to the transitive evidence dependencies. Unproved contracts and
experimental assumptions cannot establish safety goals, even through an
intermediate theorem or a cached result. Trusted primitive contracts come from
an explicit toolchain dependency list, not from a source-level `assumed` label.
Accepted trusted SMT results name the encoder and solver as dependencies;
`unknown`, timeout, and unavailable evidence leave a goal pending. An unsupported
certificate must not be silently treated as a checked certificate.

At a call, instantiate the contract and establish its precondition before using
its postcondition. A guarded precondition supplies evidence only on the success
edge of an explicitly checked interface. Recursive proofs use a checked
recursive proof rule. The admission pass must reject circular declaration-only
evidence and any assumed claim used to suppress a safety check.

初版不需要实现完整 Specification Logic 内核。先支持一阶函数/过程契约、局部非干涉、纯数组公式、有限的显式演算证明。高阶契约可先显式实例化；无法检查的构造应拒绝或标记未支持，不能当作公理默认通过。

### 6.2 固定的小型证明流程

```text
prove(goal):
    1. typecheck and normalize goal/context
    2. try exact match against established facts
    3. use a syntax-directed rule (extensionality, map/fold/filter...)
    4. use local deterministic rewrites / simple arithmetic normalization
    5. apply explicit lemma or induction supplied in source
    6. if residual belongs to supported scalar fragment: call SMT
    7. otherwise report the remaining mathematical obligation
```

这不是穷举搜索。每个规则要么减少结构度量，要么生成明显的有限子目标；不能通过互逆规则无限展开。可设置实现者控制的固定内部预算，但源语言不暴露 trigger/fuel。初版没有 e-graph、自动 tactic 搜索、SMT portfolio 或任意递归展开策略。

### 6.3 具体重写与数组外延性

以 L 记号表述证明规则：`map(f,map(g,x)) == map(compose(f,g),x)` 仅在函数定义域、终止及纯度等条件成立时使用；组合 `compose(f,g)` 表示先 g 后 f。`(x[I])[J] == x[I[J]]` 检查合法索引。`transpose(transpose(x)) == x` 适用于默认反转轴次序的转置；显式轴排列须使用逆置换。规则检查后可按指定方向正规化 Core。`calc` 的每一步生成独立数学义务；不把 `by` 编译成全局 SMT trigger。`==` 先检查可比较的结构类型，再使用外延性；`eq` 保留逐元素数组语义。定长 reshape 的索引正规化初期限制为能直接检查的形状与排列。证明中的值等式若用于执行优化，另需满足 §7.4 的失败和资源前提。

对数组等式先比较形状，再引入新鲜索引变量 i 和有效索引假设，逐项化简。诸如 `2 * (a+b) == (2*a)+(2*b)` 的精确整数证明归约为一个标量恒等式；使用多项式规范化或可信算术证书，不必把数组等式交给 SMT 进行外延性搜索。

需要证明任意位置的 `filter` 元素与输入的关系时，不应尝试简单的仿射索引化简；使用稳定子序列定理或显式位置映射。尚无已证定理的组合子保守返回未解决目标。

### 6.4 WP、循环及 handler

以符号执行/谓词转换处理 `return`、`bind`、`case` 与局部状态。使用共享表达式节点和显式逻辑绑定，分支归并时使用条件表达式或结构化蕴含，避免将后续 VC 复制到每条路径。以契约替代调用体；调用时建立前置条件、引入新鲜结果/状态及后置条件，非干涉框架保留不受写影响的事实。

显式循环生成初始化、保持、退出三类义务；若要求总性，再生成终止度量非负与严格下降。失败出口及正常返回保证单独处理。`map/fold/filter/scan` 的降低循环不要求应用程序员写不变量；首先作为标准库/编译变换的可信实现契约，随后为降低模板提供证明。

内建效应规范初期仅包含局部 get/put、Reader、Fail、极少数 I/O 操作。WP 带正常/错误出口；未处理效应由公开操作协议解释。处理器须检查 return clause、各 operation clause、恢复等级和协议；在完整 handler 规格支持之前，仅允许受支持的模板参与功能验证。无证明模板的 handler 不能因为类型检查通过而被报告为已验证。

### 6.5 SMT 后端只接受小而明确的目标

首版支持无量词布尔逻辑、线性整数算术、少量无解释函数和位向量（按需求）。数组 `select/store` 如需使用，限制在无量词、已明确的局部目标。不要给 SMT 递归数组函数和通用归纳公理，不默认用 solver 表达资源权限。

使用一个 cvc5 子进程接口输出 SMT-LIB2：对于目标 Γ ⇒ P，检查 `Γ ∧ ¬P`。`unsat` 代表编码下目标成立；`sat` 是该编码的模型，只有能映射回真实源语义时才作为程序反例；`unknown`/超时为未证明。若上下文不一致导致证明空真，至少提供前置条件可满足性/不可达警告的检查途径。

首先保证 SMT 编码正确：机器 i64 采用精确的有符号界限及运算定义，不能直接拿无界整数求值代替 checked arithmetic。算术等式用于 i64 时，必须为所有相关中间运算补充定义域/无溢出条件，或转入明确的位向量/数学提升模型。

开发阶段允许明确标注的可信 SMT 结果；之后为支持片段采用 cvc5 的 Alethe/ALF 等证书与独立检查器（例如 Carcara 支持的 Alethe 子集）。证书无法重建就不标记 `certificate-checked`。不需要同时集成多个求解器。

The prototype now supports optional [Alethe certificate bundles](smt-certificates.md)
for captured residual SMT queries. Carcara checks each proof against its exact
problem. Fixed RARE rewrite schemas, VC generation, and L proof rules remain
trusted. Certificate replay checks the stored proofs first and supplies only exact
checked queries to the verifier. This path requires Carcara and does not start
cvc5. Whole-source proof trees remain open.

## 7. 参考解释器、C 后端与栈优先运行时

### 7.1 参考解释器

以小型环境与显式计算帧解释 Core，保存区域、权限检查的调试信息及外部操作记录。数组先使用简单平坦缓冲区（shape + elements），逻辑索引与物理偏移分开。所有尺寸计算和访问检查边界。

对 tail-linear 处理器可在解释器中将操作实现为按动态处理器环境查找的请求及尾恢复。以 OCaml ADT 表示机器状态和续延帧，用尾递归驱动循环执行小步，避免 L 的递归和恢复深度直接消耗宿主调用栈。L 的显式区域预算、容量失败及清理状态由机器维护；宿主 GC 的回收时机不参与这些判断。处理 clause 在正确的处理器作用域中执行，未处理操作向外转发，深恢复时重新安装对应 handler；abort 放弃相应续延并按语言规则清理区域和线性资源。优先实现固定的 state/reader/fail 模板，再扩展用户定义处理器。

解释器是参考执行实现，不是已形式化的语义 oracle；以文档中的操作规则和测试验证它。将来可用 Lean/Rocq 模型提供更强的参考语义。

### 7.2 C11 发射器

直接将 Core 降低为少量显式指令/语句：赋值、调用、条件、循环、区域 enter/exit、返回与失败清理。C 的参数及操作数求值顺序不保证符合 L；先按 Core 左到右顺序生成显式临时绑定，再调用 C 函数或计算运算，不将多个有效应计算直接拼入 C 实参表达式。数组原语使用普通 C 循环。函数按返回值或输出参数实现；动态数组返回采用 destination passing。

建议运行时接口（伪 C）：

```c
RegionMark region_mark(Region *r);
ResultPtr  region_alloc(Region *r, size_t bytes, size_t align);
void       region_reset(Region *r, RegionMark mark);

Status filter_i64(Region *dst, SliceI64 x, Mask m, VecI64 *out);
```

这里 `dst` 由调用者提供，`out` 携带长度、容量及数据指针。先检查输入长度与容量上界，再分配；失败时按约定回滚未提交的结果分配，保证不会留下非法状态。

C 发射需要避免有符号整数溢出、非法指针运算、未初始化读取、大小乘积溢出与不满足对齐的访问；不要依赖 C 未定义行为。所有错误经显式状态码传播，使用简单的 cleanup 标签（或统一的作用域退出机制）。不要第一版用 `setjmp/longjmp` 实现任意 handler，避免绕过资源清理。

直接 evidence passing 可实现已支持的 tail-linear handler 模板；一般用户定义 clause 若尚无正确的 C lowering，应拒绝原生编译并标明解释器支持范围。不能把任意 tail-linear handler 简化成不考虑作用域、结果变换和 cleanup 的普通回调。

Before forming a C address, establish the allocation extent, index range,
initialized range, alignment, and checked byte offset. Treat zero-length arrays
explicitly: their descriptors must not require dereferencing or performing
invalid arithmetic on a null data pointer. C layouts and helper routines must
respect object lifetime and pointer provenance as well as logical indices.

Native recursive calls also need an enforced stack budget or an explicit-frame
lowering. A depth counter is sufficient only when the backend establishes a
conservative frame-space bound and reserves space for failure cleanup. Host
stack overflow must not become an unchecked memory fault. Backends without a
safe strategy reject the affected execution path.

### 7.3 Region：先用 arena，不必复制 Goose 的多栈

每个函数拥有 scratch 区域 mark，结果进入调用者指定的区域。固定小值使用 C 局部变量；动态数组使用受容量限制的 bump arena 或分块 arena。退出局部区批量释放/重置；独立长寿命区域或调用者区域由拥有者管理。分块由宿主分配器提供是实现细节，不开放任意源级堆分配接口。

初期可让结果与 scratch 使用独立 arena，避免在同一物理 bump 栈中交错分配导致 reset 误释放结果。明确大小限制、容量失败与分配回滚。数组返回不允许指向已经 reset 的 scratch 存储。可增长容器先采用有容量上限的 `Buffer`，需要扩容时要求独占且无存活视图；简单实现允许在所属区域重新分配并复制，旧空间到区域退出才释放。不要声称这种实现有良好的无界长期内存上界。

后续如出现性能需求，再测量固定地址多数据栈、临时缓冲区复用、融合及虚拟地址预留。第一版不需要调用图决定数据栈数量，不需要 GC，也不需要通用引用计数。

Array construction maintains private storage, an initialized prefix or field
set, and ownership records. Publish the descriptor and new logical length only
at the specified commit point. If construction fails, release initialized
owned elements exactly once and reset only the unfinished allocation's storage.
Do not reset allocations that have already been committed to the caller.

Prepare cleanup metadata before acquiring a resource, or roll back acquisition
if metadata preparation fails. Memory cleanup uses existing records and needs
no allocation or resumable user operation. Failure unwinding continues through
all required cleanup even when an external release operation reports an error;
that operation's protocol specifies ownership and error propagation. The same
rules apply to region exit and abandoned continuations. Fault injection must
exercise failures between acquisition, initialization, publication, and release.

### 7.4 只实施可解释的优化

优先次序：常量折叠 → 已证明安全的边界检查消除 → 纯 map 融合 → 目标区传递 → 有独占证据的原地更新。优化失败则使用朴素实现。

优化规则需有明确前提，特别是：不改变失败/效应次序，不复制独占资源，维持区域寿命。若资源耗尽是可观察的，改变分配策略需要先保证资源充足或采用 D §8 的明确精化模型。首版允许完全不开启改变分配规模的优化，以减少语义证明负担。不要因为有类型检查或性质标志就声称优化已形式化验证。

## 8. 一个完整的纵向示例

以 `Grade → Gather → Filter` 为首批集成测试。使用已实现的整数比较语义；数组大小为运行时参数。

```text
fun positiveSorted[n: Nat](x: Array[I64,n])
    => exists k: Nat. (r: Array[I64,k])
    ensures k <= n
    ensures sorted(r)
    ensures all(r > 0)
    ensures r == compress(sort(x) > 0, sort(x))
do
    let i = grade(x)
    let y = x[i]
    return compress(y > 0, y)
end
```

处理顺序：

| 阶段 | 最小可观察结果 |
|---|---|
| elaboration | `i : Array[Index[n],n]`，`y: Array[I64,n]`，结果包 `exists k: Nat. Array[I64,k]`；后置条件在解包的 `r: Array[I64,k]` 下检查 |
| Datalog | `PermutationOf(i,x)`、`Sorted(y)`、`Sorted(r)` |
| 定理应用 | Filter 的长度与谓词定理；按 grade 定义的 sort 等价 |
| 证明报告 | 四项后置条件各有来源；资源/容量失败单独说明 |
| C lowering | grade 索引数组、gather 循环、filter 输出目标区 |
| 测试 | 空输入、重复元素、全负、零、极值、容量耗尽 |

这里 `sort(x)` 定义为 `x[grade(x)]`，排序比较为整数全序；`sorted(r)` 表示 `forall i in iota(k). forall j in iota(k). i < j implies r[i] <= r[j]`，因此空向量和单元素向量也有序。整数比较没有溢出，但分配尺寸仍要检查。`I64` 是运行时有界整数；`k <= n` 使用逻辑形状变量，`sorted` 与数组等价是规范性质。规范内的 `sort(x)` 使用纯数学模型，不因书写多次而要求执行多次排序或分配。四项正常后置条件不承诺分配必定成功，容量失败仍单独报告。无需要求 SMT 猜测排序、排列或筛选规律；若 Grade/Filter 实现仍属可信标准库，则报告其契约为可信依赖，而非声称整条链已经端到端证书化。

第二个纵向例子采用 parent vector 压缩（D §11），验证父索引合法、重编号交换图及深度下降。第三个例子采用 `splitMut` + 两个独立写入，验证权限冻结、回收和状态框架。第四个例子采用文件/Fail，检查错误退出是否释放资源。

## 9. 证明证据、可信边界与稳定性

### 9.1 不要将原型冒充完整的 verified compiler

阶段性信任模型：

| 级别 | 接受依据 | 必须报告的可信边界 |
|---|---|---|
| checked | Structural checks and execution admission pass; required guards retained | Frontend, admission checker, any safety proof backend or trusted primitives used, execution backend and runtime |
| proved (trusted backend) | 规格目标由内建规则或 SMT 解决 | VC 生成、规则、SMT 编码/求解器、原语实现契约 |
| certificate-checked | 支持的证明证书独立检查成功 | 证书检查器、语义翻译与未证库 |
| end-to-end verified（长期） | 已证源语言逻辑、翻译/运行时及对应目标 | 明确剩余平台、FFI 与环境假设 |

这是实现报告字段，不是源语言新增的类型。`runtime-checked`、`assumed`、`unproved` 分别标记单项义务；不得以 `checked` 代替功能正确性。证书检查不自动证明 VC 生成器正确，类型保持也不自动证明优化语义保持。

For each executable artifact, report the safety obligations established
statically, the runtime guards retained, and the trusted dependencies. List
deferred functional obligations separately. A trusted native adapter must
specify and enforce valid descriptors, layouts, lifetimes, ownership, and
callback discipline. Native implementations with no admitted adapter cannot
be called by ordinary L code. The safety claim is conditional on the stated
toolchain, runtime, platform, and adapter contracts.

### 9.2 简单的持久化证明

初版输出 JSON 报告和每个定理应用的结构化证据：目标、规则名、实例化参数、前提及其来源。可以先用现有程序自身检查有限规则，明确它处于 TCB。后续对规则定理采用 Lean/Rocq 机械化，并将证明记录转换为其可检查证明项；不必自行设计完整的依赖类型证明内核。

最小缓存可为每个函数记录：规范化 Core、公开接口、实际依赖的定理及规则/语义版本的哈希，以及证明证据。先重查证据，再考虑复用；无独立证据的 SMT 成功缓存只能作为开发加速，不应伪装成可重放证书。初版按模块全量重算即可；如果尚未实现缓存，保持接口局部且证明上下文最小，为后续稳定复用留出空间。

诊断分别表示：真实反例、缺少前提、未支持的逻辑片段、搜索未解决、运行时检查仍需保留。对于 `Sorted` 无法传播，应告诉用户哪一项有序性或比较器前提未建立，而非要求调整触发器。

## 10. 测试：实现正确性和研究假设分开

### 10.1 必须具备的测试

| 类别 | 正反例重点 |
|---|---|
| 解析与语义 | ASCII token 与 UTF-8 字节位置、`let` / `var` / `:=`、接口契约作用域、存在解包、证明链；优先级、左到右求值、短路、结构/逐元素相等、空数组、rank 0、定义域 |
| 类型与形状 | 运行时维度、存在形状、广播不匹配、非法 reshape |
| SCI | 重叠切片、同一资源重复独占、分支资源不一致、借用逃逸 |
| Handler | 尾恢复次数、abort 清理、嵌套处理器遮蔽、未处理效应 |
| 算术与存储 | 极值、溢出、分配大小乘积、容量失败、结果区与 scratch 隔离 |
| 逻辑 | 错误后置条件不能通过；未知不当成功；不一致前提提示 |
| Datalog | 调用闭包、资源替换、动态调用保守性、属性前提及状态版本 |
| 后端 | 解释器/C 差分测试，结果、失败与规定的外部轨迹一致 |

Safety admission needs the following integration cases. Test the same policy
through `check`, `run`, development builds, and normal builds. Functional-policy
differences must not change the safety decision.

| Case | Required outcome |
|---|---|
| Checked array access at 0, n-1 for n>0, n, and an empty array | Valid indices succeed; invalid indices fail before address formation; no guard is removed without evidence |
| An unproved function claims its returned index is in range | Its claim cannot justify unchecked access; retain an allowed guard or reject |
| A user axiom implies a false bound through a helper theorem | Track the dependency and deny safety authorization |
| A proved invariant depends on a mutable value that is then changed | Invalidate the dependent access or split evidence unless preservation is established |
| Split at 0, n, and n+1; access parent during a valid split | Empty child slices are valid; invalid boundary is rejected or explicitly checked; suspended-parent access is rejected |
| Resize with a live view; use a moved or escaped value | Reject before execution |
| Fail before the first element, midway, and just before publication | Publish no partial array; clean up only initialized owned elements, exactly once |
| Fail an append after constructing some new elements | Preserve the old published length and contents; dispose of the new owned elements |
| Abort a continuation that holds a borrow and a resource | Return the borrow and discharge resource cleanup once; reject retained references into discarded regions |
| Cleanup metadata or result allocation exhausts its budget | Preserve existing values; unwind without needing fresh memory |
| Reset scratch after returning a dynamic array | Returned storage remains valid; result and scratch lifetimes remain distinct |
| Shape-byte multiplication or native stack budget exceeds its limit | Report the specified resource/size failure before unsafe allocation, address formation, or call |
| C backend executes empty arrays and partial-construction failures | Agree with interpreter outcomes and traces; run with address and undefined-behavior sanitizers in backend tests |

These cases test enforcement. The general guarantee requires the joint
invariant and preservation arguments specified in D §12.1.

测试由 OCaml 测试可执行程序组成，用 Dune 的 `test` stanza 接入 `dune runtest`。主要检查完整的解析→检查→证明或执行链；C 后端加入后，对同一 L 程序比较解释器与原生执行的结果、失败和轨迹。以有限小数组穷举及可复现的结构化随机输入检查性质；需要自动缩减反例时再接入 QCheck。对每个优化规则生成小输入对照样本，检查启用与禁用优化的结果及观察轨迹。小模型穷举适合发现错误重写、索引和别名规则中的缺陷，普遍正确性仍由规则证明承担。

语法边界与语义回归测试：

| 测试 | 预期 |
|---|---|
| `10-3-1` / `2+3*4` | 6 / 14 |
| `f(log(1),log(2))`，产品及向量的有效应分量 | 先记录 1，再记录 2；函数位置更早求值；解释器与 C 后端顺序一致 |
| `false and badBool()`、`if false then badInt() else 0 end` | 相应的 `badBool()` / `badInt()` 不执行；`select` 不享有该惰性 |
| `sum([])`、`all([])`（有类型上下文） | 0、true；`minimum([])` 不满足定义域 |
| `[1,2] == [1,3]` / `eq([1,2],[1,3])` | false / `[true,false]`；数组比较结果不能直接当标量守卫 |
| `foldl(sub,0,[1,2])` / `foldr(sub,0,[1,2])` | -3 / -1（数学整数）；归约方向不随表面结合规则改变 |
| 普通局部函数 `map` 等名称遮蔽 | 不将普通同名绑定识别为内建 Map 定理 |
| `splitMut(a,0)` / `splitMut(a,n)` | 合法空切片；越界不能通过前置条件，动态检查版本明确失败 |
| `=> exists k: Nat. ...` | 入口或失败条款引用 k 被拒绝；解包见证不能未经重新打包逃逸 |
| 契约与规格 | 不把后置条件当作入口假设；`old(e)` 在入口取逻辑快照；计算等价不是值相等；`assume` 不得引入任意公理 |
| ASCII 词法 | Unicode 数学源码 token 拒绝；UTF-8 字符串及注释正常读取，诊断位置正确 |

数学整数模型与 checked i64 模型分别检查，包括仅在中间步骤溢出的表达式、归约重新分组、失败或资源不足改变观察结果等情况。对 `sum/sums` 的 checked 优化单独验证其所有相关中间运算，而非只比较最后结果。

### 10.2 研究评价

不要只统计 L 代码行数或编译器吞吐量。采用相同规格、相同错误模型，比较传统循环/指针表示、数组表示和性质传播版本。适合的案例：稳定筛选、前缀余额、树压缩、词法/CSV 解析、权限规则、动态缓冲区、文件错误退出。

记录：人工数学引理/不变量数量、求解器专用注解数量（目标为零）、不经过 SMT 的目标比例、残余 VC 的量词情况、首次验证及重放时间、无关修改后的稳定性、峰值内存与执行成本。与 Dafny、SPARK、Verus 等对照时必须使用等强规格，不能以验证更少性质换取更高通过率。

## 11. 实现顺序与验收条件

阶段按可用功能递增，不预设工期和人员规模。每阶段只引入当前示例实际需要的机制。

| 阶段 | 交付 | 验收条件 |
|---|---|---|
| 0：语义样机 | 最小 CBPV Core、解释器、整数/布尔/向量 | 小步行为明确，空输入与错误可重现 |
| 1：数组证明 | map/fold/scan/filter/gather、显式形状、有限规则、局部 SMT | 正数和、前缀余额、筛选性质通过；错误版本不通过；无 trigger |
| 2：关系分析 | Soufflé 事实导出、属性/调用/资源分析、树变换示例 | Grade→Gather→Filter 自动传播；分析不依赖运行时枚举；保守未知 |
| 3：局部状态与资源 | SCI、region、局部 state、Reader/Fail、限定 handler | 切片分离、逃逸拒绝、局部状态封装、错误清理通过测试 |
| 4：可执行软件 | C11 发射、arena/destination、记录/Result、少量 I/O | 解释器/C 差分一致；可运行解析器、文件转换器等案例 |
| 5: Evidence and replay | Explicit rule records, replay checks, reports of trusted dependencies | Changed premises invalidate evidence; unsupported certificates remain unproved |

Every stage enforces safety admission for the subset it executes. Unsupported
regions, handlers, or native recursion remain rejected until their safety rules
and runtime support exist. Stage 5 strengthens the evidence for enforcement
already required in earlier stages.

Develop and test the safety invariants in the same order: initialized array
values and checked access; SCI permissions, views, and region lifetimes;
continuation ownership and failure cleanup; then lowering and runtime behavior.
Keep implementation components in the trusted-base report. Mechanical proofs
of these invariants and a Lean/Rocq semantic model are deferred.

阶段 0–2 的精确整数数组例子可使用 Zarith 实现的 `Integer` 参考解释模式；尚未实现时仅验证其逻辑模型，并使用另行证明无溢出的 I64 用例完成执行测试。C 后端不承诺执行任意精度 Integer。阶段 0–2 可用内建 state 的接口占位，但不得宣称完整 CBPV+SCI+handlers 已实现。阶段 3 仍然不需要 multi-shot；阶段 4 不需要全程序存储规划。原型优先建立可检验的证明成本优势，之后再选择是否投入完整秩多态、更多处理器、模块化编译、资源上界、原地更新及更高效的后端。

### 11.1 明确暂缓的工程

不自建 SMT、Datalog、完整证明助手或通用 e-graph；不先实现 GPU 编译、通用 GC、引用计数优化、复杂虚拟地址多栈、完整自举、IDE、包管理器、分布式证明缓存。若实际样例需要再加入。不把未来扩展设计成当前每个节点都必须携带的复杂接口。

### 11.2 最先应写的四个文件/测试

首个语义切片从 `core.ml`（少量 ADT 节点）、`interpret.ml`（显式机器）、`prove.ml`（数组定理/局部 WP）与 `test_positive_sum.ml` 开始，配最小 Dune 配置和 Core 接口。该测试可先直接构造 Core，核对正数求和的数学等式及 checked i64 的溢出义务；这时只报告 Core 样机可用。随后补充 `syntax.ml` 与 `elaborate.ml`，用 D §3 的英文 ASCII 源程序跑通解析到证明和执行的集成测试，再添加 `facts.ml`、`analysis.dl` 和属性传播。在引入第一个状态资源例子时同步加入 SCI 与区域检查。

## 12. 实现参考与借鉴范围

与设计文档的研究索引互补，以下主要针对实现技术：

- [Soufflé 文档](https://souffle-lang.org/docs/)、[Datalog tutorial](https://souffle-lang.github.io/tutorial)、[provenance](https://souffle-lang.github.io/provenance)：直接采用关系规则、固定点和推导解释。Soufflé 不是一般定理证明内核。
- [Co-dfns 博士论文](https://scholarworks.iu.edu/dspace/items/3ab772c9-92c9-4f59-bd95-40aff99e8c7a)、[BQN 对比](https://mlochbaum.github.io/BQN/implementation/codfns.html)：扁平节点与索引变换，首先用于 Core 的分析投影，不必初始重写整个编译器。
- [Futhark 索引验证 (2025)](https://arxiv.org/abs/2506.23058)、[PLDI 2026 工作](https://doi.org/10.1145/3808304)：属性推导、索引函数与算术判定；仅迁移与当前数组子语言匹配的规则。
- [Prism](https://www.stephendiehl.com/posts/prism/)、[Koka](https://koka-lang.github.io/koka/doc/book.html)：checked Core、效果证据传递及处理器编译；不复制复杂回放、引用计数和构建系统。
- [Goose v4 draft](https://aardappel.github.io/goose/docs/goose_spec.html)：数据栈、结构化动态值；原型采用更简单的 arena 与目的地传递。
- [cvc5 proof production](https://cvc5.github.io/docs-ci/docs-main/proofs/proofs.html)、[Alethe](https://cvc5.github.io/docs-ci/docs-main/proofs/output_alethe.html)、Carcara：局部 SMT 证明证书；需检查具体格式及理论支持。
- Nial、q、Futhark：英文数组组合子；Isabelle/Isar、Lean/Dafny `calc`：结构化证明语法。
- Lean / Rocq / Isabelle、proof by reflection、translation validation、abstract interpretation、compact VCs：按实际需要引入，优先验证核心规则而不是建立庞大平台。

## 13. 实现边界总结

设计文档规定 L 的数学语义与保证；本实现文档选定 OCaml、Dune、Soufflé、cvc5、C11 和 arena 作为当前实现路线。这些工程选择与 L 的源语义分别定义。更换宿主、Datalog 引擎、求解器或物理存储不应改变 L 的可观察行为或使正确的数学证明失效。

最小原型的价值在于用尽量少的代码验证一条假设：数组表示、结构化语义和编译器性质分析能否实际减少普通程序的证明工程。先验证这条假设，再追求更全面、更快、更自动的工具链。
