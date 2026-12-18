# L 编译器与演绎验证器

[语言设计](language-design.md)（下称 D）定义源语言语义。本文说明编译器的架构和正确性条件。文中的中间表示和推理规则使用示意记法，具体接口见相应模块。可执行范围、构建和命令行用法见 [README](../README.md#implemented-scope)。

## 1. 实现原则

| 部件 | 实现 |
|---|---|
| 前端 | OCaml 5、Dune、ASCII 记号与 UTF-8 源位置，双向类型检查和显式维度参数 |
| 语义表示 | 带类型的 Core 与共享的 [CBPV 执行表示](cbpv.md) |
| 关系分析 | [Soufflé Datalog](analysis.md)，以有限关系表示调用、捕获和资源足迹 |
| 验证 | [验证条件生成](vcgen.md)、条件重写、归纳搜索和 cvc5 剩余算术查询 |
| 执行 | 参考解释器和 C11 后端，词法区域、调用者结果区与显式清理 |
| 证明证据 | 可重放的规则推导和可选的 [SMT 证书](smt-certificates.md) |

OCaml 的垃圾回收、异常和原生效应处理器不规定 L 的行为。两个执行后端遵守 L 的求值顺序、区域状态和失败语义。`I64` 运算逐步检查溢出，尺寸乘积和宿主数组长度转换也须检查。解释器通过 Zarith 支持任意精度 `Integer`，C 后端拒绝这种执行类型。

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
       ├─ emit finite facts ──► Soufflé ──► analysis report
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

验证和执行使用同一 Core。Datalog 关系表是 Core 的分析投影。分析结果不能单独授权消除运行时检查。变换后的程序仍须满足结构检查和执行准入条件。

常用的 `lc` 命令如下。

```text
lc check file.l               # Check types, shapes, permissions, and effects
lc prove file.l               # Check contracts and report proof status
lc audit file.l               # Audit entry constraints for contradiction
lc run file.l                 # Interpret with runtime safety checks
lc build file.l -o program    # Emit C and invoke the system compiler
lc dump-core file.l           # Inspect checked Core
lc dump-facts file.l -o facts # Export analysis facts
```

`check` establishes the structural rules and checks whether every safety
obligation is discharged or covered by a specified runtime guard. It reports
which guards remain. `prove` returns nonzero for required unproved contracts.
`run` and `build` both require execution admission and functional proofs.
Use `--development` to defer functional goals and unproved named-function
guarantees for `div` and `trap`. Static admission checks, including those for
call preconditions and erased claims, and all runtime guards still apply.
Diagnostics expose mathematical obligations and their dependencies without
requiring users to tune the solver.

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

[前端](../lib/syntax.ml) 解析源码和证明命令，[模块系统](../lib/modules.ml) 解析导入和接口。[Core](../lib/checked.ml) 检查类型、形状、效应与权限，并通过[抽象接口](../lib/core.mli)限制已检查程序的构造。[规范化](../lib/normal.ml) 固定求值顺序，供[解释器](../lib/interpret.ml)、[原生后端](../lib/lower.ml)与[验证条件生成器](../lib/vcgen.ml)使用。[证明器](../lib/prove.ml) 检查证据与准入条件。[事实导出](../lib/facts.ml) 和[关系规则](../analysis/analysis.dl)描述程序的静态关系。

### 3.1 原语与派生定义

[操作表](../lib/operator.ml) 的 `describe` 提供源名称、元数和回调属性。[操作表测试](../tests/operator_table.ml) 检查名称往返与错误元数。源接口可以保留独立名字，对应的执行定义按下表分层。

| 源接口 | 语义依据 |
|---|---|
| `Result`、`Reader`、`Fail`、`FileSystem` | [prelude](../stdlib/prelude.l) 中的普通和类型与效应声明。默认文件实例通过[词法环境](custom-effects.md#default-host-instance)传递，[Host](../lib/host.ml) 负责宿主适配 |
| `var`、赋值、`while` | 单元素独占位置与有序读写，循环保留入口、不变量、回边、下降量和退出义务 |
| buffer、view、split | [存储与区间权限](../lib/storage.ml) 和[容器操作定义](../lib/container.ml)，经 `Region`、`Lend`、`Access` 执行 |
| 标量运算、数组构造和观察 | 区分标量定义域与数组提升。`iota`、`tabulate`、`size`、`shape`、`rankOf`、`reshape` 和 [rank](rank.md) 保留形状、坐标和求值规则 |
| `map`、`foldl`、`foldr`、`scanl` | 检查[回调](closures.md)的定义域、结果形状及所需总性证据 |
| 结构、筛选、排序与归约 | CBPV 的 `Construct` 和 `Reduce` 分别使用[数组构造计划](derived-arrays.md)和[有序折叠](derived-reductions.md)。执行与定义域检查共享描述，逻辑观察仍有可信规则 |
| `ancestorAt`、`ancestor` | prelude 中的透明定义调用 `orbitAt` 和 `visitsWithin`。[有界迭代](../lib/finite_iteration.ml) 先检查整表，零步也不例外。[森林定理](parent-vectors.md)由 L 源码证明 |

构建时嵌入的 prelude 由普通解析器读取。修改后须重新构建，其摘要参与程序指纹、模块证据与缓存键。可替换的[重写理论](rewriting.md#standard-theory)由 `L_STDLIB` 选择。链接时还要检查[独立编译凭据](separate-modules.md)中的工具链和运行时身份。

### 3.2 英文语法、契约和证明的解析边界

词法层只识别 D §3 定义的 ASCII 标识符、关键词、数字与常见标点，UTF-8 字符串和 `//` 注释按原样保留。source span 记录原始字节偏移；诊断再计算行列。复合 token 最长匹配，例如 `:=`、`==`、`<=`、`>=`、`->`、`=>`。不引入 Unicode 符号，输入法别名或兼容 Parser。标准数组名称是普通标识符；只有解析后的标准绑定 ID 才能触发数组原语及其定理。

表达式按固定优先级解析。调用、索引、字段投影优先；再按 D §3.2 的一元、乘除、加减、比较、布尔和逻辑层次处理。算术左结合，`implies` 右结合；比较连写拒绝。`f(a,b)` 传两个实参，`f()` 不传实参，`f(())` 传一个单位值；`(a,b)` 与 `[a,b]` 分别为产品与向量。函数位置、参数、普通操作数、产品和向量元素从左到右求值；`and/or/implies` 的可执行标量短路语义降为 `Case`，不能先求两侧。`==` 结构比较不生成提升；`eq`、其他受支持的标量原语则按类型/形状 elaboration 提升。

类型、量词、接口和证明使用各自的解析入口。函数头 `fun f[n: Nat](x: Array[A,n]) => ...` 绑定参数；`requires`、`ensures`、`on instance.operation(payload) ensures R` 全在 `do` 前记录，`end` 结束函数。排除 `div` 和 `trap` 分别增加终止和源级安全义务。请求与响应按操作协议验证，逃逸中止使用对应的 [操作出口契约](failure-contracts.md)。`signature fun ... end` 是无函数体的接口声明，仅允许在相应模块/原语规范位置。`old(e)` 表示规格中的入口快照。`independent(a,b)` 是检查借用树中两条不相交路径的原语。模块接口的行为精化由[公开转发函数](module-refinement.md)检查。体内 `let`、`var`、`:=` 和 `return` 分别展开为绑定、局部位置、写操作和返回计算。

类型与形状约束进入类型环境，前置条件进入入口证明上下文，后置条件作为待证目标；正常结果名与存在见证不能用于入口或失败条款。调用处先实例化参数并建立前置条件，正常返回后才引入结果及后置条件。`let unpack (k,r) = f(x)` 打开存在包并引入局部新鲜 k；检查逃逸与重新打包。D §3 的 `first` 为边界例：长度 1 可建立 `n > 0`，长度 0 不可，长度未知则保留义务。

`theorem ... : P proof ... end` 及 `calc`、`by` 等解析为带源位置的证明 AST。证明块支持 `calc`、显式引理引用、`have/show/assume`、归纳和见证。未支持的证明构造不能引入公理。`while ... invariant ... decreases ... do ... end` 保留循环规格。效应族可以声明[每实例协议状态](handler-contracts.md)。每个操作声明请求和响应类型，并可用 `requires`、`resumes`、`modifies` 指定请求前提、响应保证和资源修改范围。响应类型 `!` 表示该操作没有续延，其余操作至多恢复一次。

## 4. Core 表示与 elaboration

### 4.1 保留可证明的高层结构

```text
ValueType = Data(type) | U(parameters, CompType, effects)
CompType  = F(ValueType)
Value     = Variable | Temporary | Number | Boolean | Unit | Thunk(parameters, body)
Comp      = Return(value) | Bind(id, producer, body) | Execute(instruction)
          | Case | MatchSum | Quantify | Block | Snapshot | Handle | ResumeScope
Instruction = Force(value, args) | Call | Read | Perform | Resume | ...
```

[CBPV 程序](cbpv.md) 保存带类型的函数签名、计算块、契约和证明义务。函数值由 `Thunk` 表示，`Force` 传入实参并执行其计算体。循环和区域保留为块内语句。解释器和原生后端直接消费通过准入检查的同一个程序。证明器从规范化计算重建逻辑规则需要的表达式，保留原有编号和源位置。源语法仍用于定理展开、模块信息和证书指纹。

### 4.2 检查流程

1. 名称绑定与模块接口解析；引入唯一 binder/region/effect IDs。
2. 双向类型检查先固定命名函数签名，再逐个检查函数体。局部绑定可从初始化式综合类型，匿名函数可从上下文取得参数类型。泛型实参在调用处求解，存在形状在局部解包。
   [一阶 kind 检查](../lib/kind.ml)区分类型、维度索引、约束和效果。[隐式模块](implicit-evidence.md)和效果实例共用行成员与缺失判定。检查器在进入 CBPV 前将字典展开为方法参数，将效果证据展开为带身份的实例参数。
3. 形状约束求解：简单等式、常量折叠与区间；剩余线性约束作为局部 VC。
4. 资源环境检查：顺序传递独占权限，分支比较权限出口，检查捕获和作用域退出。
5. 命名函数省略效应行表示纯函数。调用只使用声明的效应行。效应标签保留实例 ID 和重复次数，处理器仅移除自己处理的实例。
6. 生成数组与命令义务；保持已验证契约和后续分析可见的结构。

Before execution admission, check definite initialization on every reachable
path, ownership transfer on moves, and cleanup for all failure edges. Prove
safety premises or retain the explicit guards specified by the operation's
interface. Use the same proof engine and resource facts for functional goals.
Record which goals actually authorize an access, permission split, or removed
check so that their full evidence dependencies can be validated.

类型推断失败时要求补充类型或维度，而非把完整类型推断变成 SMT 问题。[秩提升](rank.md) 使用固定 cell 秩和逐次调用的 frame 形状。

### 4.3 权限检查

资源身份由绑定和分配决定。存储权限为所有者（`Owner`）或带根身份和分割路径的区间（`Interval`）。同一资源的两个独占借用必须来自可证明分离的子树。借用期间挂起父权限，作用域退出时恢复。条件分支的正常出口须有相容的权限状态，异常出口须履行清理义务。

普通闭包可以捕获不可变快照，不能保留独占权限或外层可变位置。[局部借用闭包](borrowed-arrows.md#scoped-resource-bindings) 通过隐藏参数取得访问权，局部权限包在展开时消去。[带借用的操作请求](custom-effects.md#borrowed-requests) 只在尾恢复前交出访问权，并检查处理器重入是否可能造成重叠访问。

不要让一个 Datalog 关系 `NoConflict` 替代整个线性上下文检查。仿射使用次数和分支出口需要结构化判断；Datalog 适合补充调用、捕获、足迹传播、潜在冲突分析与解释。

Track initialization separately from permission availability. A writable
allocation can contain private uninitialized slots without granting permission
to read or publish them. L requires initialized source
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

编译器用代数数据类型（algebraic data type）表示语义树，从不可变 Core 快照导出有限关系。节点 ID 只在该快照内有效。数组长度未知时，分析符号表达式与区间，无需枚举运行时元素。完整字段见[关系表](analysis.md#structure-and-values)。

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

递归调用自然经有限关系不动点闭合。[资源摘要](analysis.md#regions-and-resource-summaries)在调用处替换借用实参，并为被调用者的私有分配点建立相对调用者的身份。模块私有局部效应的隐藏由已检查的封装规则决定，不能依赖简单传递闭包消去。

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

该例适用于已正确建模 use/def 的程序点图，且 `DefAt` 为固定的输入关系，否定是分层的。若使用 SSA φ 节点，必须将 φ 使用放在对应入边上或进行等价建模；异常/清理边也必须纳入 CFG。原生后端的[活跃性分析](native-slots.md)用于复用局部值描述符，不授权复用数组存储。

### 5.5 规则引擎的边界与证据

- 只在有限、显式的 ID 域上迭代；Soufflé 的算术扩展可能生成无限域，不能把其一般扩展误认为总是终止。
- `May*` 是上近似；`Proved*` 是具有证据的充分事实。缺少 `ProvedP` 不是 `¬P`；缺少 `MayP` 只有在相关分析完整健全时才可解释为不可能。
- 递归不动点优先使用单调规则；否定只对较早层的固定关系使用。不在无明确格语义的循环中混用聚合、否定和未知值。
- Core 一旦改变，重新导出关系并计算分析结果。
- Soufflé provenance 可辅助解释推导；它不能单独证明关系规则对源语言语义健全。必需规范应使用已验证规则或把规则解释器/分析器列入 TCB。

相关：Co-dfns（列式 AST、parent vector）、BQN、Soufflé Datalog、finite-lattice dataflow analysis；Futhark 2025/2026 的索引性质推导。见 §11。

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

### 6.2 重写与归纳搜索

[条件重写](rewriting.md#proof-search-and-replay)在已有事实下化简目标，递归检查条件、形状和定义域。结构化证明中的 `by auto` 使用有界的 Boyer–Moore 瀑布式搜索（waterfall）。分支、合取和蕴含产生的局部目标重新进入化简流程。仍未解决时，可以从已验证的递归方程构造[归纳方案](inductive-proofs.md#induction-from-definitions)，尝试泛化或选择自然数归纳变量。每个分支及其专化前提都必须通过检查。搜索耗尽时目标保持未证。

例如，标准库的[鸽巢原理](inductive-proofs.md#changing-the-induction-hypothesis)将表参数泛化，用压缩后的表实例化归纳假设。检查器只需要通用的归纳、数组和算术规则。

### 6.3 具体重写与数组外延性

以 L 记号表述证明规则：`map(f,map(g,x)) == map(compose(f,g),x)` 仅在函数定义域、终止及纯度等条件成立时使用；组合 `compose(f,g)` 表示先 g 后 f。`(x[I])[J] == x[I[J]]` 检查合法索引。`transpose(transpose(x)) == x` 适用于默认反转轴次序的转置；显式轴排列须使用逆置换。规则检查后可按指定方向正规化 Core。`calc` 的每一步生成独立数学义务；不把 `by` 编译成全局 SMT trigger。`==` 先检查可比较的结构类型，再使用外延性；`eq` 保留逐元素数组语义。定长 reshape 的索引正规化要求形状和坐标条件可验证。证明中的值等式若用于执行优化，另需满足 §7.4 的失败和资源前提。

对数组等式先比较形状，再引入新鲜索引变量 i 和有效索引假设，逐项化简。诸如 `2 * (a+b) == (2*a)+(2*b)` 的精确整数证明归约为一个标量恒等式；使用多项式规范化或可信算术证书，不必把数组等式交给 SMT 进行外延性搜索。

需要证明任意位置的 `filter` 元素与输入的关系时，不应尝试简单的仿射索引化简；使用稳定子序列定理或显式位置映射。尚无已证定理的组合子保守返回未解决目标。

### 6.4 WP、循环及 handler

以符号执行/谓词转换处理 `return`、`bind`、`case` 与局部状态。使用共享表达式节点和显式逻辑绑定，分支归并时使用条件表达式或结构化蕴含，避免将后续 VC 复制到每条路径。以契约替代调用体；调用时建立前置条件、引入新鲜结果/状态及后置条件，非干涉框架保留不受写影响的事实。

显式循环生成初始化、保持、退出三类义务；若要求总性，再生成终止度量非负与严格下降。失败出口及正常返回保证单独处理。数组组合子生成的循环由编译器负责，应用程序无需重复提供不变量。

[验证条件生成器](vcgen.md) 区分正常与中止出口，跟踪直接请求和恢复，并使用已建立的调用契约。无法检查的处理器行为保留未证明义务。具体限制见[效应行](effect-rows.md)和[失败契约](failure-contracts.md)。

### 6.5 SMT 后端只接受小而明确的目标

剩余标量目标编码为无量词线性整数算术（QF_LIA）。数组、归纳和资源权限判断由 L 的规则处理。

使用一个 cvc5 子进程接口输出 SMT-LIB2：对于目标 Γ ⇒ P，检查 `Γ ∧ ¬P`。`unsat` 代表编码下目标成立；`sat` 是该编码的模型，只有能映射回真实源语义时才作为程序反例；`unknown`/超时为未证明。若上下文不一致导致证明空真，至少提供前置条件可满足性/不可达警告的检查途径。

首先保证 SMT 编码正确：机器 i64 采用精确的有符号界限及运算定义，不能直接拿无界整数求值代替 checked arithmetic。算术等式用于 i64 时，必须为所有相关中间运算补充定义域/无溢出条件，或转入明确的位向量/数学提升模型。

The verifier supports optional [Alethe certificate bundles](smt-certificates.md)
for captured residual SMT queries. Carcara checks each proof against its exact
problem. Fixed RARE rewrite schemas, VC generation, and L proof rules remain
trusted. Certificate replay checks the stored proofs first and supplies only exact
checked queries to the verifier. This path requires Carcara and does not start
cvc5. Whole-source proof trees remain open.

## 7. 参考解释器、C 后端与栈优先运行时

### 7.1 参考解释器

以小型环境与显式计算帧解释 Core，保存区域、权限检查的调试信息及外部操作记录。数组使用平坦缓冲区（shape + elements），逻辑索引与物理偏移分开。所有尺寸计算和访问检查边界。

解释器用显式续延帧和蹦床（trampoline）执行调用与处理器。请求按动态实例身份选择子句，深恢复重新安装被挂起的处理器。中止会放弃对应续延并清理它持有的资源。宿主垃圾回收的时机不影响 L 的预算和清理判断。

### 7.2 C11 发射器

直接将 Core 降低为少量显式指令/语句：赋值、调用、条件、循环、区域 enter/exit、返回与失败清理。C 的参数及操作数求值顺序不保证符合 L；先按 Core 左到右顺序生成显式临时绑定，再调用 C 函数或计算运算，不将多个有效应计算直接拼入 C 实参表达式。数组原语使用普通 C 循环。函数按返回值或输出参数实现；动态数组返回采用 destination passing。

以[运行时](../runtime/l_runtime.h)中的 `l_compress` 为例，调用者提供执行上下文、结果区域、掩码和输入向量。函数先检查长度相等，再统计掩码为真的位置数，按此长度分配结果并依次复制选中元素。长度不匹配时先报告形状错误，分配失败时不会发布部分结果。

[原生控制机](../lib/native_machine.ml) 用显式活动记录实现跨调用请求和仿射恢复。尾恢复直接转移控制，非尾恢复保留子句的后续计算。处理器的分隔符与捕获值保持到作用域退出。支持的尾调用可以转交结果空间与借用清理责任，适用条件见[效应行与尾调用](effect-rows.md)。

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

### 7.3 区域存储与清理

每个函数的临时区与调用者指定的结果区分离，返回数组不得指向已重置的临时存储。区域退出时批量清理。扩容 `Buffer` 要求独占且无存活视图，在所有者的区域内分配并复制。旧空间可以保留到区域退出，因此逻辑长度不能用作物理内存上界。见[区域](regions.md)和[分配失败测试](allocation-failures.md)。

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

优化须保持失败与效应次序、独占访问和区域寿命。若资源耗尽可观察，改变分配策略需要先保证资源充足或采用 D §8 的明确精化模型。当前执行保留运行时保护，后端间的差分测试不能给出普遍的语义保持证明。

## 8. 从排序到稳定筛选

[positive_sorted.l](../examples/positive_sorted.l) 先计算 `order = grade(x)`，再按 `values = x[order]` 收集元素，返回 `compress(values > 0, values)`。例如，输入 `[3,-1,3,0,2]` 得到 `[2,3,3]`，两个 3 都保留。

`grade` 给出有序下标排列，按它收集的向量等于 `sort(x)`。稳定筛选保留相对顺序，结果长度见证 `k` 满足 `k <= n`。[有序性](ordering.md)既可写成 `sorted(r)`，也可用任意一对合法下标的比较表示。空和单元素向量都满足该条件。规范中出现的 `sort(x)` 不要求执行时再排序一次。正常后置条件描述结果，分配失败仍单独报告。

## 9. 证明证据、可信边界与稳定性

### 9.1 可信计算基

结构检查和执行准入允许程序在保留必要保护的条件下执行。功能正确性还要求指定契约的义务通过。证明依赖前端、验证条件生成、L 推理规则和所用的求解后端。执行还依赖原语实现、代码生成器、运行时和平台。

For each executable artifact, report the safety obligations established
statically, the runtime guards retained, and the trusted dependencies. List
deferred functional obligations separately. A trusted native adapter must
specify and enforce valid descriptors, layouts, lifetimes, ownership, and
callback discipline. Native implementations with no admitted adapter cannot
be called by ordinary L code. The safety claim is conditional on the stated
toolchain, runtime, platform, and adapter contracts.

### 9.2 证明报告与重放

[证明规则和报告](vcgen.md#proof-rules)记录目标、实例化参数、前提及其推导。重放检查程序指纹和规则版本，并重新运行 L 验证器。可选的独立检查只覆盖捕获的算术查询，整个 L 报告保持 `certificate_checked: false`。模块缓存与链接的依赖检查见[独立编译](separate-modules.md)。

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

用 `dune runtest` 运行解析、检查、证明和执行测试。有限枚举和可复现的结构化输入用于检查重写、索引和别名规则。解释器与原生执行对照结果、失败和外部轨迹。原生测试还覆盖清理路径、分配失败以及地址和未定义行为检查。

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

[稳定筛选](../benchmarks/README.md)和[森林根查找](../benchmarks/forest-roots/README.md)分别给出了相同契约下的两种实现及测量命令。

## 11. 实现参考与借鉴范围

与设计文档的研究索引互补，以下主要针对实现技术：

- [Soufflé 文档](https://souffle-lang.org/docs/)、[Datalog tutorial](https://souffle-lang.github.io/tutorial)、[provenance](https://souffle-lang.github.io/provenance)：直接采用关系规则、固定点和推导解释。Soufflé 不是一般定理证明内核。
- [Co-dfns 博士论文](https://scholarworks.iu.edu/dspace/items/3ab772c9-92c9-4f59-bd95-40aff99e8c7a)、[BQN 对比](https://mlochbaum.github.io/BQN/implementation/codfns.html)：扁平节点与索引变换，用于 Core 的分析投影。
- [Futhark 索引验证 (2025)](https://arxiv.org/abs/2506.23058)、[PLDI 2026 工作](https://doi.org/10.1145/3808304)：属性推导、索引函数与算术判定；仅迁移与当前数组子语言匹配的规则。
- [Prism](https://www.stephendiehl.com/posts/prism/)、[Koka](https://koka-lang.github.io/koka/doc/book.html)：checked Core、效果证据传递及处理器编译；不复制复杂回放、引用计数和构建系统。
- [Goose v4 draft](https://aardappel.github.io/goose/docs/goose_spec.html)：数据栈、结构化动态值；原型采用更简单的 arena 与目的地传递。
- [cvc5 proof production](https://cvc5.github.io/docs-ci/docs-main/proofs/proofs.html)、[Alethe](https://cvc5.github.io/docs-ci/docs-main/proofs/output_alethe.html)、Carcara：局部 SMT 证明证书；需检查具体格式及理论支持。
- Nial、q、Futhark：英文数组组合子；Isabelle/Isar、Lean/Dafny `calc`：结构化证明语法。
