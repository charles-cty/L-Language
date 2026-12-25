# L 语言特性清单：设计、实现与边界

实现与测试基线为 `899260c`（2026-12-17）。有关特性组合的取舍见[设计张力](feature-design-tensions.md)。

本清单记录 L 的功能、适用条件及支持范围。条目编号用于交叉引用。

## 阅读方式与证据范围

**已实现**表示已有实现和使用或测试证据。**部分实现**表示支持所列片段。**设计目标**和**未来要求**记录后续设计方向。**未支持**标注当前的功能状态。

各条目给出执行和验证的适用条件。附录索引覆盖 73 份文档、36 个 `lib/*.ml` 文件、93 个测试及辅助 ML 文件和 28 份标准库源码。仓库另有 92 份[示例源码](../examples/)。

源码入口、执行定义和证明规则可以处在不同层。例如 `sum` 通过标准库泛型函数提供，标准数值实例使用 CBPV 中共享的有序归约，证明层保留相应的高层观察。详见[核心与派生能力](language-design.md#111-核心与派生能力的划分)。

## 分类导航

| 类别 | 范围 |
|---|---|
| SYN | 词法、表达式与源码组织约定 |
| VAL | 基本值、数值、相等与失败语义 |
| DATA | 产品、记录、和类型与模式匹配 |
| TYPE | 参数多态、类型推断、形状索引与兼容性 |
| FUN | 函数、闭包、绑定、状态与控制流 |
| ARR | APL 数组模型、形状、cell/frame 与组合子 |
| EFF | effect 声明、实例、行、handler 与恢复 |
| RES | SCI、借用、区域、buffer、初始化与清理 |
| MOD | ML 启发的模块、签名、抽象与独立编译验证 |
| SPEC | 契约、规格表达式、总性与执行准入 |
| PROOF | 证明语言、定理、量词与归纳 |
| THEORY | 数组、状态、领域算法与高阶行为的证明支持 |
| AUTO | 自动化、证据、重放、缓存与信任边界 |
| LIB | 普通 L 标准库及数学模型 |
| HOST | 文件、字节、宿主边界与资源限制 |
| TOOL | 用户可见命令与构建产物 |
| IMPL | 编译执行结构、分析与已有优化 |
| NEXT | 已提出但未实现、明确暂缓或未支持的能力 |

## SYN：词法、表达式与源码约定

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| SYN-01 | ASCII 标识符与英文关键词 | 已实现；名字为字母/下划线开头，后续可含数字；不提供 APL 字形作为第二套源码语法。 |
| SYN-02 | 字符串、注释与源码位置 | 已实现；字符串/注释可含 UTF-8 字节；`//` 单行注释；记录字节范围、行列。字符串不是 Unicode 字符序列 API。 |
| SYN-03 | 字面量 | 已实现；十进制整数、Bool、字符串、unit、向量、产品和记录；空向量通常需类型上下文。 |
| SYN-04 | 字符串转义 | 已实现；换行、回车、制表、NUL、反斜线、双引号；未提供一般 Unicode escape。 |
| SYN-05 | 运算符优先级与结合性 | 已实现；常规算术优先级，`implies` 右结合；拒绝比较连写；无用户定义优先级机制。 |
| SYN-06 | 显式调用与参数边界 | 已实现；`f(a,b)`、`f()`；零参数、unit 参数、产品参数彼此区分；没有隐式柯里化（currying）。 |
| SYN-07 | 索引与投影 | 已实现；`x[i]`、多坐标索引、gather、`.0` 产品投影、`.field` 记录字段。 |
| SYN-08 | 条件与短路表达式 | 已实现；`if ... then ... else ... end`；`and/or/implies` 短路；`select` 是严格求值的另一项操作。 |
| SYN-09 | 块表达式（block expression） | 已实现；`do ... end` 顺序执行并产生末表达式；无结果为 unit；`return` 结束最近值块/函数体。 |
| SYN-10 | 词法绑定、遮蔽与限定名 | 已实现；普通标准操作名可被局部绑定遮蔽；模块成员通过 `::`；内建类型及 Result 构造另有保留规则。 |
| SYN-11 | 单一程序/规格表达式语言 | 部分实现；逻辑使用相同表达式结构并扩展量词、`old` 和证明语法；规格上下文有纯度、定义域与资源限制。 |

依据：[语法/解析器](../lib/syntax.ml)、[语言设计 §3](language-design.md#3-共同表达语言与表面语法)、[块表达式](value-blocks.md)。测试：[integration](../tests/integration.ml)、[value_blocks](../tests/value_blocks.ml)、[cbpv](../tests/cbpv.ml)。

## VAL：基本值、数值、相等与失败

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| VAL-01 | `Bool` 与 `()` | 已实现；标量 Bool 与 unit；Bool 不隐式转换为整数。 |
| VAL-02 | `Nat` | 已实现；形状、索引及自然数计算；减法须结果非负；native 尺寸/数值表示有显式上限。 |
| VAL-03 | `I64` | 已实现；有符号 64 位整数，逐步检查溢出；除零及有符号除法边界显式失败。 |
| VAL-04 | `Integer` | 部分实现；解释器执行精确整数，证明中使用数学整数；native 拒绝可执行 Integer 类型/操作，已擦除的 Integer 定理不等同于执行。 |
| VAL-05 | `String` | 已实现；字符串字面量、值复制、相等、文件路径和错误载荷；无完整文本处理标准库。 |
| VAL-06 | `Bytes` | 已实现；翻译为动态长度 Nat 向量；类型本身不保证元素 ≤255，文件/CSV 等边界另行检查。 |
| VAL-07 | 底类型（bottom type）`!` | 已实现；无正常返回；终止型操作无恢复值；类型兼容允许 Bottom 出现在期望结果位置。没有 Top 类型。 |
| VAL-08 | 数值运算与转换 | 已实现；`+ - * /`、比较、`min/max`、`toInteger` 等；不提供一般隐式数值提升链。 |
| VAL-09 | 结构相等（structural equality） | 整值 `==/!=` 通过 `Eq` 解析，返回标量 Bool。标准数组实例先比较形状，再比较元素。抽象类型可由可见的 `Eq` 实例提供相等操作。 |
| VAL-10 | 逐 cell 相等与布尔数组 | 已实现；通过 `rank` 逐元素应用 `eq`、`boolNot/boolAnd/boolOr`，比较运算符支持提升。以 `all/any` 归约为 Bool。 |
| VAL-11 | 中止型操作、源级故障与资源耗尽 | 中止型操作可由 handler 处理，库函数也可用 Result 返回错误。除零、溢出、越界等源级故障由 `trap` 描述，触发时终止执行。宿主预算和分配耗尽走运行时资源失败路径。 |
| VAL-12 | 可观察行为 | 设计目标及实现约定；结果、失败、发散、外部操作和公开状态；预算/资源耗尽可观察；两后端不保证相同步数预算处失败。 |

依据：[设计 §5、§12](language-design.md)、[运行时](../runtime/l_runtime.h)、[解释器](../lib/interpret.ml)、[数值测试](../tests/arithmetic.ml)、[失败路径](allocation-failures.md)。

## DATA：产品、记录、和类型与匹配

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| DATA-01 | 产品类型（product type） | 已实现；异构产品、嵌套产品、位置投影；可承载普通函数值、数组、记录及和类型。 |
| DATA-02 | 命名记录 | 已实现；名义类型（nominal type）身份、字段构造及投影；字段表达式按源码顺序求值；不支持单字段赋值。 |
| DATA-03 | 泛型记录 | 已实现；类型参数与 Nat 维度参数、嵌套实例、phantom 参数身份；构造依赖期望类型，无构造器显式类型实参语法。 |
| DATA-04 | 记录不变量 | 部分实现；构造时证明，定义模块内可使用；描述不可变记录值，不是任意全局可变对象的不变量系统。 |
| DATA-05 | 名义和类型（sum type） | 已实现；泛型枚举、无载荷/单载荷/产品载荷构造器，保留未使用类型参数身份。 |
| DATA-06 | `Option` 等用户定义数据类型 | 已实现。普通和类型声明可以定义 `Option` 等非递归数据类型。 |
| DATA-07 | 标准和类型 `Result[A,E]` | 已实现。[prelude](../stdlib/prelude.l) 声明 `Ok(A)` 与 `Err(E)`，保留源码名称和推断规则。Core、匹配、证明与两个后端共用普通和类型表示。 |
| DATA-08 | 穷尽模式匹配（exhaustive pattern matching） | 已实现；所有分支必须出现且唯一，分支可换序；选中分支才求值；支持嵌套 match 表达式。 |
| DATA-09 | 复杂模式 | 未支持；无 wildcard、模式守卫、直接嵌套模式；可通过多层 match 表达部分功能。 |
| DATA-10 | 嵌套值与形状检查 | 已实现；记录/产品/数组/和类型递归检查形状；只检查当前活动构造器载荷。 |
| DATA-11 | 递归数据类型 | 未支持；经数组、函数、记录和泛型间接递归的声明也拒绝；普通递归函数不受此结论限制。 |
| DATA-12 | 权限作为数据 | 未支持；buffer、slice 权限及 effect 实例不能作为普通记录字段、和类型载荷或任意泛型实参。 |

依据：[记录](records.md)、[泛型记录](generic-records.md)、[和类型](sums.md)、[值数组](value-arrays.md)。测试：[records](../tests/records.ml)、[generic_records](../tests/generic_records.ml)、[sums](../tests/sums.ml)、[value_arrays](../tests/value_arrays.ml)。

## TYPE：多态、推断、索引与兼容性

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| TYPE-01 | 命名函数的参数多态（parametric polymorphism） | 已实现。函数体按刚性参数检查。直接调用和期望箭头中的命名函数各自实例化。类型参数可声明能力约束，如 `[T:Add]`。 |
| TYPE-02 | 双向类型检查与局部推断 | 检查器使用期望类型和实参确定函数实例、构造器与维度。无类型约束的数值字面量默认为 I64。具备完整类型信息后解析隐式方法。 |
| TYPE-03 | 局部绑定多态 | 部分实现。未注解的不可变 lambda 绑定及其直接别名可泛化推断出的外层 effect 行尾，每次读取重新实例化。值类型、捕获的实例和刚性行尾保持固定。 |
| TYPE-04 | 显式调用证据与类型应用 | 调用方括号可传入 effect 实例和隐式模块证据。名义类型应用可显式给出类型及维度，函数的值类型参数由上下文推断。 |
| TYPE-05 | 形状参数多态 | 已实现；`n:Nat`、常量维度、稳定 Nat 绑定和动态维度身份；不是任意依赖类型（dependent type）演算。 |
| TYPE-06 | 形状见证（shape witness） | 已实现；从数组/产品/记录的保证存在位置恢复维度；可选载荷、phantom 参数或函数签名不能充当唯一运行时见证。 |
| TYPE-07 | 存在形状（existential shape） | 部分实现；`exists k:Nat` 返回长度、`let unpack` 解包动态向量；非一般任意存在包/多维依赖包。 |
| TYPE-08 | 动态形状兼容 | 已实现。固定秩的动态轴长通过证明或运行时 shape guard 匹配，静态形状冲突会报错。 |
| TYPE-09 | effect-row 多态 | 已实现。支持 `[r:Effect]`、开放箭头、逐次调用实例化及行约束，如 `where r: !div`（见 EFF-11、EFF-16）。 |
| TYPE-10 | frame 多态 | 已实现专门 `Ranked` 值；每次应用可改变 frame rank；cell rank 固定；非一般量化秩变量。 |
| TYPE-11 | 类型兼容规则 | 检查器双向核对值类型和箭头，允许底类型出现在表达式结果位置，为动态形状生成 guards，并统一潜在 effect 行。闭合箭头的内建标签可按 EFF-13 放宽。 |
| TYPE-12 | 类型别名与等式 | 已实现模块层 `alias type`、manifest equation 和 sharing；不是一般高阶类型函数或高阶种类（higher-kinded type）系统。 |
| TYPE-13 | 种类与能力约束 | 类型参数取完全应用的类型，维度和 effect 行参数分别具有 Nat 和 Effect 种类。能力头与参数化字典使用一阶匹配。正约束要求方法证据，负约束要求证明能力缺失。 |
| TYPE-14 | Structural `Copy` | The checker infers copy requirements and checks explicit `T:Copy` bounds. Separate interfaces must publish the required bounds. |

依据：[泛型函数](generic-functions.md)、[双向检查](../lib/checked.ml)、[隐式证据](implicit-evidence.md)、[effect row 实现](../lib/effect_row.ml)、[rank](rank.md)、[模块](separate-modules.md)。测试：[generic_functions](../tests/generic_functions.ml)、[effect_rows](../tests/effect_rows.ml)、[ranked_values](../tests/ranked_values.ml)、[separate_modules](../tests/separate_modules.ml)。

## FUN：函数、闭包与控制流

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| FUN-01 | 命名函数、lambda 与箭头 | 已实现；显式参数/结果接口，lambda 参数有类型，结果由上下文或函数体决定；纯/有效应箭头。 |
| FUN-02 | 一等函数（first-class function） | 已实现；传参、返回、选择、聚合存储、动态应用、函数返回函数；不是只有直接命名调用。 |
| FUN-03 | 不可变闭包捕获 | 已实现；捕获值及必要维度见证；返回/跨 region 后仍有效，native 通过目标区域复制。 |
| FUN-04 | 可变位置和资源捕获 | 普通闭包可在 buffer 或 slice 作用域内创建并捕获不可变快照。捕获外层可变位置、权限或经 effect 间接访问冲突或未知的资源会被拒绝。局部 `let borrow` 函数另见 RES-11。 |
| FUN-05 | effect 实例捕获 | 潜在效应行（latent effect row）与实例身份约束作用域。闭包保留创建时取得的 `files` 实例，后续安装同名 handler 不会重绑它。 |
| FUN-06 | 命名函数与高阶参数适配 | 已实现。局部注解、高阶实参、记录字段和返回表达式的箭头类型可实例化命名泛型函数。各数组组合子按自己的 cell 类型、effect 和总性规则检查回调。 |
| FUN-07 | `let`、`var` 与赋值 | 已实现。不可变绑定保存值，局部可变位置使用单元素独占存储。`:=` 需要写权限。 |
| FUN-08 | 分支、循环与提前返回 | 已实现；语句/表达式条件、`while`、块返回、match；无一般 source `for`、`break`、`continue` 语法。 |
| FUN-09 | 直接、相互和间接递归的执行 | 已实现；解释器 trampoline 与 native 控制机；终止证明是单独的受限能力。 |
| FUN-10 | 直接递归的终止证明 | 部分实现。检查器以标量 Nat 参数的声明顺序构造字典序下降度量。 |
| FUN-11 | 尾调用与构造器下尾调用 | 部分实现；支持直接/相互/间接尾调用、部分构造/concat 目标传递；有活跃 handler 等条件限制，非全语言无条件保证。 |
| FUN-12 | 严格求值顺序 | 已实现；函数位置和参数、字段、操作数左到右；短路/选中分支例外来自明确控制语义。 |
| FUN-13 | [Affine functions](affine-values.md) | An `affine fn` can be called once on each path. Capturing an affine value makes the closure affine. |

依据：[闭包](closures.md)、[块](value-blocks.md)、[VC](vcgen.md)、[effect row 与尾执行](effect-rows.md)。测试：[closures](../tests/closures.ml)、[proper_tail](../tests/proper_tail.ml)、[function_blocks](../tests/function_blocks.ml)。

## ARR：APL 数组系统

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| ARR-01 | 有形状的数组值模型 | 已实现；规则数组、同质元素、值语义；逻辑模型为 shape 与合法坐标到值的映射；不承诺特定 AoS/SoA 布局。 |
| ARR-02 | 固定秩、动态轴长 | 已实现；任意受支持固定秩、零轴长度、运行时维度与 shape guards。 |
| ARR-03 | 标量、零秩数组、空数组 | 已实现且有区别；零秩数组有一个元素；任一零轴为空数组；标量不是零秩数组。 |
| ARR-04 | 普通值元素与嵌套数组 | 已实现；产品、记录、和类型、Result、闭包及数组；嵌套数组不自动增加外层 rank；资源权限不能作为元素。 |
| ARR-05 | 嵌套动态长度 | 部分实现。`Array[Bytes,n]` 等嵌套值可存放不同长度的内层向量。 |
| ARR-06 | 向量字面量、按坐标构造 | 已实现；`[...]`、`iota`、`tabulate`；多维通过 tabulate/reshape 等构造；tabulate 各坐标严格 row-major 求值。 |
| ARR-07 | 坐标索引与 gather | 已实现；零秩 unit 索引、高秩坐标产品、向量源上的索引数组 gather；不是任意维度任意高级索引。 |
| ARR-08 | 标量操作提升（lifting） | prelude 为指定能力声明逐点数组派生。普通用户函数可通过 `map` 或 `rank` 显式应用到元素或 cell。 |
| ARR-09 | `map` | prelude 用 `tabulate` 定义向量映射。回调箭头要求空 effect 行。 |
| ARR-10 | `rank` 的 cell/frame 分解 | 已实现；尾部轴构成 cell；每参数一个非负常量 cell rank；支持多个参数与混合 cell rank。 |
| ARR-11 | frame 对齐与复制 | 已实现；非空 frame shape 必须相等，空 frame shape 可复制；不支持 singleton-axis 广播等任意 broadcasting。注意空 shape 与含零轴的 frame 不同。 |
| ARR-12 | rank 结果形状 | 部分实现；共同 frame 拼接结果 cell axes；结果 cell 必须有预先可知的统一形状；输入依赖的变长结果受限。 |
| ARR-13 | 空 frame 与空 cell | 已实现；零 frame extent 不调用 callback；非空 frame 中的空 cell 仍调用；即使 frame 为空也需检查 cell 接口形状。 |
| ARR-14 | 一等 `Ranked` 派生函数 | 已实现；保存、传递、返回、捕获、放入聚合；每调用独立 frame；标准/generic callback 的保存常需期望类型。 |
| ARR-15 | 有序 fold 与 scan | 已实现；`foldl/foldr/scanl`，结构化累加器和递归形状检查；scan 包含 seed；空输入不执行 callback。 |
| ARR-16 | 数值/布尔归约 | `sum/product/sums/minimum/maximum` 通过 prelude 能力约束选择运算，`all/any` 归约 Bool 向量。`sum/product` 右折叠，`sums` 对各非空前缀求和。最值要求非空，标准定宽数值运算保留中间溢出检查。 |
| ARR-17 | 结构与轴变换 | 已实现；take/drop/concat/reverse、向量到固定秩 reshape、反转全部轴的 transpose、常量轴排列 permuteAxes。 |
| ARR-18 | 筛选、选择、排序 | 已实现稳定 compress、严格 select、grade/sort/sorted。排序接口依赖 `Ord`，可使用自定义类型的实例，grade 保持相等元素的相对顺序。 |
| ARR-19 | 不可变更新 | 已实现；update、scatter；scatter 支持高秩坐标集合，要求目标坐标唯一，检查失败顺序明确。 |
| ARR-20 | 数组原语目录与一等性 | 附录 A 列出 29 项源码原语及回调标志。prelude 泛型函数的普通箭头适配见 FUN-06。 |

依据：[数组操作](array-operations.md)、[值数组](value-arrays.md)、[rank](rank.md)、[scatter](scatter.md)、[轴置换](axis-permutations.md)、[有序 folds](ordered-folds.md)、[原语实现目录](../lib/operator.ml)。执行与证明测试分别覆盖，见文末索引。

## EFF：代数效应、实例、行与 handler

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| EFF-01 | 用户 effect 家族声明 | 已实现。家族具有名义身份，可声明类型参数、多个带请求和响应类型的操作，以及每实例的协议状态。 |
| EFF-02 | 标准 effect 声明 | [prelude](../stdlib/prelude.l) 中的 `Reader`、`Fail` 和 `FileSystem` 与用户声明使用相同的操作协议和双向类型检查。构建时嵌入标准源码，协议参与模块指纹。 |
| EFF-03 | 显式实例参数与调用实参 | 已实现；同一家族可有多个实例，调用显式传入；实例不是普通可存储值。 |
| EFF-04 | 动态新鲜实例身份 | 已实现；递归/嵌套安装区分运行时实例；handler 只处理自己的实例。 |
| EFF-05 | `perform` 与多操作分派 | 已实现；按实例及操作分派、请求/响应类型与形状检查；操作子句顺序不决定操作身份。 |
| EFF-06 | 深处理器（deep handler） | 已实现；恢复时保留对应 handler，其他实例请求传播；包含 return clause。 |
| EFF-07 | 终止型操作（abortive operation） | 已实现；响应 `!`，没有续延；可以将失败转为普通结果并触发清理。 |
| EFF-08 | 仿射恢复（affine resumption） | 已实现；普通响应最多 resume 一次，可丢弃；允许非尾 resume 和不同 handler answer type。 |
| EFF-09 | Explicit affine continuations | `get(k)` and `put(x,k)` bind the continuation. `k(value)` consumes it. [Async](async.md) uses scoped storage for delayed resumption. |
| EFF-10 | 潜在 effect 行 | 箭头记录潜在的实例请求、发散 `div` 和源级故障 `trap`。省略函数或箭头注解时允许 `div` 和 `trap`，实例请求须由接口声明。lambda 的行可结合函数体和上下文推断。 |
| EFF-11 | 开放/闭合行及行参数 | 支持 `effects {e}`、`effects {e\|r}` 和 `[r:Effect]`。行参数在定义处刚性，在调用处实例化。约束可要求或排除实例、指定家族，或排除内建标签 `div`、`trap`。 |
| EFF-12 | 行身份、重复和消去 | 已实现；保留 scoped label 身份与重复层，handler 消去一层；实例别名替换有合并规则。 |
| EFF-13 | 箭头行统一与计算权限 | 闭合箭头按实例身份和标签重数统一，期望闭合箭头可接受较少的内建标签。开放行通过可解的行尾统一。函数体另按声明行检查计算权限。 |
| EFF-14 | handler 与资源交互 | 操作可用 `modifies {}` 保护外层资源，或用 `modifies {request}` 允许写入借用请求。直接借用请求将 buffer 或可变切片的独占权限交给子句，并在尾恢复时归还。 |
| EFF-15 | handler 的行为验证 | 支持实例私有标量状态、安装时不变量与答案谓词。验证涵盖抽象分派、恢复、普通返回、中止、丢弃续延和非尾恢复后的子句。未知高阶调用按公开契约及保守的状态摘要处理。 |
| EFF-16 | 词法实例证据 | 默认 `files` 和受 `where r:Family[T]` 约束的调用从词法环境取得实例身份。多项匹配报歧义，可用显式实例实参选定。 |
| EFF-17 | 操作契约 | 操作的 `requires` 约束请求。`resumes` 可关联请求、响应以及分派前后的协议状态。中止型操作通过 handler 答案和函数边界契约描述其出口。 |

依据：[effect rows](effect-rows.md)、[自定义 effect](custom-effects.md)、[实例](effect-instances.md)、[操作契约](failure-contracts.md)、[handler 契约](handler-contracts.md)、[行实现](../lib/effect_row.ml)。测试：[affine_effects](../tests/affine_effects.ml)、[effect_rows](../tests/effect_rows.ml)、[multi_effects](../tests/multi_effects.ml)、[generic_effects](../tests/generic_effects.ml)、[effect_protocols](../tests/effect_protocols.ml)。

## RES：资源、SCI、区域和 buffer

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| RES-01 | SCI 非干涉纪律（Syntactic Control of Interference） | 部分实现；专用资源身份、读写/捕获冲突与独占借用；不是一般可声明的线性/共效应类型系统。 |
| RES-02 | Lexical regions | Blocks and iterations have implicit regions. `region name do ... end` adds an explicit region. `store q:T do ... end` owns its elements. |
| RES-03 | Cross-region values | [Native arrays](native-memory.md) support direct construction, record transfer on return and independent destination copies. |
| RES-04 | 顺序清理与失败退出 | 已实现；正常退出、return、abort、丢弃续延和 terminal failure 清理；不是通用用户析构器/defer 协议。 |
| RES-05 | `splitMut` | 已实现作用域构造；可变向量或既有 slice 分成半开区间子权限；切点合法性必须静态准入；0/n 边界可产生空片。 |
| RES-06 | 借用期间父权限暂停 | 已实现；禁止父访问、观察、第二次重叠借用及容量变化；退出归还权限。 |
| RES-07 | 嵌套 split 与身份 | 已实现；路径携带 root 和 split identity，不同借用代次不混同。 |
| RES-08 | `independent` | 部分实现；识别同一 split 树上分叉的不相交路径；不是任意资源、任意数学区间的独立性判定。 |
| RES-09 | slice 访问与修改 | 已实现；相对索引、viewLength、viewWrite、fill、values 快照；边界检查与根存储身份关联。 |
| RES-10 | 命名函数 borrowed 参数 | 已实现；`borrow mut Buffer[T]`、`borrow mut MutSlice[T]` 直接参数、转发与递归；别名/重叠在调用时检查。 |
| RES-11 | 借用箭头与局部权限包 | 支持 `fn(borrow mut Buffer[A])->()` 等一等函数接口，元素可用标量类型参数。调用时借入，返回函数不携带权限。`let borrow` 可局部打包不相交权限或创建带隐藏借用参数的函数，二者均不可逃逸。 |
| RES-12 | scoped buffer | 容量与已初始化前缀分开。具体元素为 Bool、Nat、I64 或 Integer，Integer 仅解释执行。局部位置、所有者和区间共用[存储机制](../lib/storage.ml)，[容器操作](../lib/container.ml)按其定义展开。 |
| RES-13 | append 与容量不足 | 已实现；tryAppend 接受向量，成功发布完整新增前缀；容量不足返回 false 且不修改内容；其他失败另有规则。 |
| RES-14 | reserve 与 truncate | 已实现；reserve 保留内容并扩容；truncate 只缩短已初始化前缀，保留容量供复用；不自动暴露旧尾部。 |
| RES-15 | snapshot 与 buffer view | 已实现；bufferValues 为不可变快照；bufferView 借出已初始化前缀，可进一步 split；二者生命周期不同。 |
| RES-16 | 初始化与发布（publication） | 已实现相关运行时路径；构造完成前不发布数组/记录/结果，失败清理已获取存储；无一般用户可操作的未初始化值类型。 |
| RES-17 | 快照与值语义 | 已实现；后续 buffer/slice 写入不改变已取得快照；mutable array split 与 buffer view 的复制/共享路径不同。 |
| RES-18 | 状态行为与空 effect 行 | 显式 borrowed 参数可在 `effects {}` 下修改资源。箭头行描述请求、发散和源级故障，读写由借用权限及状态契约描述。 |
| RES-19 | 通用权限/coeffect 抽象 | 设计尚未形成完整实现；当前信息分布在类型、借用树、作用域、捕获及分析中，不能算作已有用户级 coeffect 多态。 |
| RES-20 | `splitMutChecked` | 已实现；形成视图前动态检查切点，可直接拆分 buffer 的已初始化前缀，也接受可变向量/slice；与 `splitMut` 的静态准入要求不同。 |
| RES-21 | 所有可执行程序的内存安全 | 语言设计的强制保证；当前以静态规则、准入、运行时检查及清理共同实现受支持片段；尚无覆盖全部实现的机械化安全定理。 |
| RES-22 | Read-only arguments | A named parameter of type `borrow T` can observe a direct binding. An affine borrowed value cannot be consumed or captured. |

依据：[regions](regions.md)、[buffers](buffers.md)、[buffer views](buffer-views.md)、[reuse](buffer-reuse.md)、[borrowed parameters](borrowed-parameters.md)、[借用箭头](borrowed-arrows.md)、[Core](../lib/core.ml)。测试见对应资源类文件。

## MOD：ML 启发的模块与独立验证

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| MOD-01 | 源模块与导入 | 已实现；文件导入、逻辑模块导入、别名与 `::`；导入不自动打开全部未限定名。 |
| MOD-02 | 嵌套结构与路径 | 已实现；嵌套 module、同文件多结构、别名路径、访问外层及先前 sibling；不是动态模块值。 |
| MOD-03 | 命名签名（signature） | 已实现；单独声明并检查，多实现可实现同一签名。 |
| MOD-04 | signature/structure inclusion | 已实现；`include` 组合接口和结构成员；循环/重复成员拒绝。 |
| MOD-05 | 导出与封装（sealing） | 已实现；module ascription 或逐项 signature/export；隐藏实现成员。 |
| MOD-06 | 抽象类型与名义身份 | 已实现；签名抽象类型、不同实现的独立身份、模块别名保持身份。 |
| MOD-07 | opaque record/sum | 已实现；隐藏构造、字段/匹配及表示相等；可含私有表示类型；结果打印屏蔽表示。 |
| MOD-08 | 类型共享（type sharing） | 已实现；`with type ... = ...`、多个约束、manifest equation、alias type；保留参数种类与个数。 |
| MOD-09 | 泛型/形状/effect 接口 | 已实现；重命名类型、维度、实例、结果和存在见证；公开接口不能泄露私有类型。 |
| MOD-10 | 带契约的接口 | 已实现。接口可声明 `requires`、`ensures`、`on`、借用参数和 effect 行。effect 声明的操作谓词与协议状态参与接口匹配。 |
| MOD-11 | 行为精化（behavioral refinement） | 支持减弱前置、加强正常结果与逸出请求的保证、减少计算 effect，由公开转发调用验证。 |
| MOD-12 | 私有表示不变量与公开观察 | 部分实现；构造证明私有不变量，客户只使用公开契约和定理；观察函数的可重复逻辑使用有受限条件。 |
| MOD-13 | proof-only model 函数 | 部分实现；纯、总、无前置/借用/effect 实例的数学观察；可用于后置和证明，不能作为运行时入口/断言/可执行前置。 |
| MOD-14 | 导出定理与私有证明 | 已实现；公开命题、私有辅助引理/表示；未证明或循环依赖不能成为已建立事实。 |
| MOD-15 | 独立接口产物 | 已实现；`.lmi` 描述类型等式、契约、定理声明及依赖，加载时重检；无 provider 源码也可检查 client。 |
| MOD-16 | 独立对象与已验证链接 | 已实现；`.lmo`、native object 和验证收据；匹配接口/依赖 digest，关闭所有 import 假设后执行。 |
| MOD-17 | 条件验证与实现替换 | 已实现；open unit 假设导入接口，provider 证明其承诺；同一接口下替换实现可复用 client；不是链接时自动判断任意逻辑蕴含。 |
| MOD-18 | 逻辑身份与物理文件分离 | 已实现独立模块路径；移动文件不改变逻辑模块身份；旧 relative source linking 路径仍存在。 |
| MOD-19 | functor、first-class module、递归模块 | 未支持（见 NEXT-01）。 |
| MOD-20 | 隐式模块与字典参数 | 已实现隐式签名、具体和参数化实例、词法搜索及显式消歧。求解以已确定的类型匹配实例头，递归依赖在实例头的组成类型上求解。选中的方法以字典参数传递。 |

依据：[modules](modules.md)、[separate modules](separate-modules.md)、[refinement](module-refinement.md)、[opaque records](opaque-records.md)、[opaque sums](opaque-sums.md)、[隐式模块](implicit-evidence.md)、[模块实现](../lib/modules.ml)、[产物与链接](../bin/artifact.ml)。测试：[modules](../tests/modules.ml)、[module_signatures](../tests/module_signatures.ml)、[separate_modules](../tests/separate_modules.ml)、[module_refinement](../tests/module_refinement.ml)、[implicit_evidence](../tests/implicit_evidence.ml)。

## SPEC：规格、契约、总性与执行准入

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| SPEC-01 | 前置/正常后置条件 | 已实现；重复条款合取；结果 binder 只属于正常后置；省略 requires 为 true。 |
| SPEC-02 | 逸出请求契约 | `on instance.operation(payload) ensures ...` 约束每次对应的逸出请求，覆盖可恢复和中止型操作。调用摘要按实际实例传递载荷及状态事实，适用于标准 `Fail` 和自定义操作。 |
| SPEC-03 | `old(e)` 入口状态 | 已实现；入口逻辑快照、必须在入口有定义；不在运行时代码中读取 ghost 值。 |
| SPEC-04 | `assert` | 已实现；可执行断言、证明义务和路径事实；与执行擦除的 `have` 不同。 |
| SPEC-05 | 循环不变量 | 已实现；初始化、正常回边保持和退出；保留未修改状态的 frame facts；不自动发现一般不变量。 |
| SPEC-06 | `decreases` 与循环总性 | 已实现；定义域、非负、严格下降；局部数学度量不包含宿主分配必成功的承诺。 |
| SPEC-07 | 终止与源级安全 | 显式行排除 `div` 时须证明终止，排除 `trap` 时须证明已求值操作均在定义域内。证明覆盖传递调用和安装的 handler，中止出口计作完成。宿主分配与执行预算由运行时检查。 |
| SPEC-08 | 部分正确性与完全正确性 | 已实现。WLP 约束正常返回的结果，完全正确性还需终止和定义域证据。 |
| SPEC-09 | 规格表达式的定义域 | 已实现；索引、shape、算术中间值、所有实际求值 callback 位置的义务不能被值化简抹掉。 |
| SPEC-10 | 有界量词 | 已实现；`forall/exists ... in ...`，iota 或有限向量域；逻辑推理及可执行量词各保留顺序/短路/定义域。 |
| SPEC-11 | 函数调用契约传播 | 部分实现；调用者证明前置，已建立后置约束 fresh result/state；递归依赖受专门规则控制。 |
| SPEC-12 | borrowed 状态契约 | 已实现支持片段；长度、容量、contents、old 快照、正常/失败出口与不相交片段保持。 |
| SPEC-13 | 高阶纯回调契约 | 支持行为前提、返回函数、聚合存储与数组回调。`effects {}` 通过箭头接口传递终止与源级安全保证。数组组合子可进一步要求回调的总性证据。 |
| SPEC-14 | 执行准入（admission） | 已实现；check/run/build 共享必须证明的调用前置、静态借用边界和擦除命题；抽象 token 防止绕过正常入口。 |
| SPEC-15 | development 模式 | 已实现；可延期部分功能/总性证明，保留运行时 guards；不能绕过必须静态成立的调用条件与擦除证明。 |
| SPEC-16 | 安全证据依赖 | 设计要求及现有准入实现；未证明后置、用户任意假设不能授权内存访问/权限构造；接口假设只有闭合链接后才支持执行。 |
| SPEC-17 | 入口可满足性审计 | 部分实现；audit 区分 inconsistent/satisfiable/undetermined，保留入口定义域；不把不可满足前置的 vacuous proof 当作可行输入。 |
| SPEC-18 | 纯、被动与主动计算 | 设计区分 pure、passive、active；允许局部状态封装、只读观察与授权写入。当前由 effect、资源/捕获规则和证明共同处理，没有对应的一般用户级三分类类型构造。 |
| SPEC-19 | 非干涉与框架原则（frame principle） | 设计以 Specification Logic 的观察保持关系组织；已实现借用区间/状态的特定 frame 规则，没有一般源码 `M # P` 判断语法。 |
| SPEC-20 | [普通函数的逻辑观察](library-observers.md) | 已验证的纯总函数可作为重写头，调用时检查定义域。支持条件前置、循环契约、直接递归、泛型和形状参数。只读借用的观察包含当前存储状态。函数和定理逐轮使用已建立的证据，循环依赖不能自证。 |

依据：[failure contracts](failure-contracts.md)、[borrowed contracts](borrowed-contracts.md)、[callback contracts](callback-contracts.md)、[VC](vcgen.md)、[entry audit](entry-audit.md)、[准入实现](../lib/prove.ml)。

## PROOF：证明语言与逻辑构造

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| PROOF-01 | theorem 声明 | 已实现；命题及 proof 块、模块导出、前向引用；循环或未建立的声明不提供证明。 |
| PROOF-02 | 泛型定理 | 已实现；刚性类型参数及维度参数，实例化保留类型/形状/定义域；不授予泛型值额外数值或相等操作。 |
| PROOF-03 | `calc` 演算链 | 已实现；检查每步和首尾、同类关系链；不是任意混合关系推理脚本。 |
| PROOF-04 | `assume/have/show` | 已实现；引入局部前提、中间命题、关闭目标；失败命题不会加入后续上下文。 |
| PROOF-05 | 嵌套局部证明 | 已实现；`have P proof ... end`，内部前提与见证不逃逸；成功结论才进入外层。 |
| PROOF-06 | 函数体中的擦除证明 | 已实现；`have P by ...` 和 proof block 静态准入后擦除；状态修改使旧事实失效。 |
| PROOF-07 | 定理显式/推断应用 | 已实现受限推断；`by name(args)` 或有限匹配 `by name`；保留类型、维度、实例化域。 |
| PROOF-08 | 自动证明名 | 已实现；`auto/arithmetic/reflexivity` 等进入受支持自动化；`by induction` 使用当前归纳假设；用户定理名优先。 |
| PROOF-09 | Boolean 分情况 | 已实现；`case P ... else ...`，条件定义域和两个分支均检查。 |
| PROOF-10 | 存在见证 | 已实现；`witness e` 证明域成员资格后证明谓词；不能凭 witness 引入任意假设。 |
| PROOF-11 | 有界存在前提消去 | 部分实现；引入作用域内逻辑见证，连接 universal 实例与非空事实；不是一般量词消去器。 |
| PROOF-12 | Nat 归纳 | 已实现；zero/successor、fresh predecessor、归纳假设作用域；其他绑定的类型不得不当地依赖被归纳参数。 |
| PROOF-13 | 带局部前提的归纳 | 已实现支持片段；依赖归纳变量的前提进入归纳命题，使用前驱假设前须证明其前驱前提。 |
| PROOF-14 | 向量族归纳 | 已实现；empty/append，同步泛化向量及长度，支持动态长度和结构化元素的受限族。 |
| PROOF-15 | 多向量同步归纳 | 已实现；先证明所选向量等长，再共同 empty/append；未选相关依赖类型可能导致拒绝。 |
| PROOF-16 | 自动归纳与归纳方案（induction scheme） | 支持指定目标的 `induct n by auto` 和自动选择的 `induct by auto`。搜索可利用已验证且可见的直接递归定义构造方案，按启发式选择 Nat 参数并强化累加器假设。 |
| PROOF-17 | 一般 ADT/依赖族/资源归纳 | 未支持；现有 Nat/vector 规则不能泛称完整归纳类型证明系统。 |
| PROOF-18 | 任意用户公理与一般 proof term | 未提供通用源码机制；现有假设来自局部证明规则、接口和明确可信实现；不是完整交互式定理证明器内核。 |
| PROOF-19 | 泛化（generalization）与实例化 | `induct n generalizing xs` 允许归纳步更换表。`by induction(table)` 重新检查实际参数、定义域和前驱前提。自动搜索也可以尝试更强命题，成功时记录推导。 |

依据：[structured proofs](structured-proofs.md)、[generic theorems](generic-theorems.md)、[function proofs](function-proofs.md)、[induction](inductive-proofs.md)、[vector induction](array-induction.md)、[guarded induction](guarded-induction.md)、[existential](existential-proofs.md)。

## THEORY：具体可验证的数学与程序行为

下表都是已实现的**受限证明片段**，不表示该领域任意命题都能自动证明。

| 编号 | 特性 | 当前支持及边界 |
|---|---|---|
| THEORY-01 | 标量算术与界限 | affine 化简、区间传播、相等同余（congruence）、QF_LIA；非线性目标只有可化简的子集。 |
| THEORY-02 | 数组外延性（extensionality） | 先相同 shape，再任意合法坐标元素相等；可递归处理可比较的结构化值。 |
| THEORY-03 | 有界 universal 实例与比较掩码 | 范围引入、目标相关实例、all/any/比较掩码；保留短路前缀定义域。 |
| THEORY-04 | map 的元素方程与组合 | 以 `tabulate` 的元素方程验证组合定理，保留 callback 各位置的源域与 shape。 |
| THEORY-05 | tabulate 的坐标方程 | 零秩、多维、空轴、产品坐标、结构化/嵌套结果；证明所有执行坐标的 callback 域。 |
| THEORY-06 | rank 的 cell/frame 方程 | 单/多参数、混合 rank、标量复制、数组/结构化结果；统一 result cell shape 和完整回调域。 |
| THEORY-07 | 高阶 callback 推理 | 行为前提、应用同余、存储 lambda 的源域、返回 callback；fold/tabulate/rank 各有支持路径。 |
| THEORY-08 | fold/scan 递推 | 左前缀/右后缀、scan 观察、结构化累加器字段；有限展开和符号义务；一般高阶终止未完成。 |
| THEORY-09 | sum/sums 的数学与机器整数模型 | exact Integer 定律、Nat 相关规则；I64 中间右折叠溢出另算，不能用最终数学结果抵消。 |
| THEORY-10 | reshape 与坐标线性化 | row-major 偏移、元素数、每轴界、坐标同余；一般非线性形状算术仍保守。 |
| THEORY-11 | 轴置换、transpose 与 reverse | 轴组合/逆、double transpose、reverse involution、prefix/suffix 对应；值等式不取消实际分配。 |
| THEORY-12 | update/scatter 与保持规则 | 修改点、其他点 frame；scatter 支持已知集合等受限模型，非任意符号集合归纳。 |
| THEORY-13 | 排序和 grade | sorted 定义、索引顺序、排序/排列相关性质；保留数据域、重复值和稳定性要求。 |
| THEORY-14 | stable selection | compress 长度/次序/重复，buffer 循环的精确选中/遗漏前缀等式；部分 witness 语义仍是可信规则。 |
| THEORY-15 | extrema 与前缀余额 | 非空 min/max 界、达到值、平移、prefix balance；有显式整数/溢出前提。 |
| THEORY-16 | parent vector 与森林 | `ancestorAt`、`ancestor` 是有限自映射迭代的透明定义。[ParentVectors](../stdlib/parent_vectors.l) 以 `noInjection` 和 `pigeonhole` 证明有限轨道重复，结合深度下降证明森林稳定性。 |
| THEORY-17 | match 的证明与状态分支 | 已知/符号构造器、活动载荷、每分支状态及失败；未选臂不会凭空产生执行义务。 |
| THEORY-18 | buffer 的符号状态 | capacity、initialized contents、append 成败、reserve、truncate、snapshot 与旧状态。 |
| THEORY-19 | 借用 frame 与失败状态 | 保留不相交片段和未传入 buffer，传播已建立正常/失败后置；未知 effect 可使状态信息失效。 |
| THEORY-20 | 内容循环与前缀不变量 | 初始化/保持/退出、未修改字段、prefix copy、选择分支；不是任意循环自动推断。 |
| THEORY-21 | 私有表示上的模块化证明 | 客户使用公开模型/契约/定理，不展开私有字段；open unit 的证明带接口假设。 |

依据：对应专题文档及 [proof rule 枚举](../lib/proof_rule.ml)、[证明器](../lib/prove.ml)、[标准定理库](../stdlib/rewrite.l)。各专题测试同时含正例和反例；文件索引见附录。

## AUTO：自动化、证明证据与可信边界

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| AUTO-01 | 验证条件生成（verification condition generation） | 已实现；CBPV 上 WP/WLP，调用/循环/分支/域统一生成 obligation。 |
| AUTO-02 | 分支状态共享 | 已实现支持片段；guarded scalar/aggregate/array/buffer state，避免部分分支组合膨胀；不兼容状态保留独立路径。 |
| AUTO-03 | 条件重写（conditional rewriting） | 已实现；已证明 `rewrite theorem`，先证 premises，再替换；有限预算、定向规则和循环防护。 |
| AUTO-04 | 重写扩展边界 | 支持一阶值表达式和已验证的普通函数观察。局部简单定义可按需展开一步，跨模块依赖公开契约和导出定理。只读资源观察受状态约束。 |
| AUTO-05 | 局部事实与自动分情况 | 已实现；局部蕴含、等式、有限分支搜索、保留 premise evidence；无 e-graph 全局饱和。 |
| AUTO-06 | 专题理论与可信边界 | 数组观察、排序、状态、有限迭代方程和一般归纳仍依赖可信实现。鸽巢原理和森林界由 L 源码证明。 |
| AUTO-07 | cvc5 残余算术 | 已实现；QF_LIA、相关假设筛选、单次验证查询缓存；unknown/timeout/unsupported 不算成功。 |
| AUTO-08 | 用户求解器调参 | 设计明确不提供日常 trigger/fuel/seed 接口；用户可明确给定理、case、归纳和中间命题。 |
| AUTO-09 | 证明报告与诊断 | 报告包含源码位置、目标、假设、规则、实例化和依赖，支持 JSON、verbose 和 debug 输出。 |
| AUTO-10 | 普通 replay | 已实现；检查源码/规则身份并重跑可信验证器；不是仅验证小证明项。 |
| AUTO-11 | 独立 SMT 证书 | 部分实现；捕获的 unsat 查询用 Alethe/Carcara 检查，支持子集及固定可信 rewrite schema；不覆盖全部 L 推导。 |
| AUTO-12 | 无 solver 的证书 replay | 已实现支持子集；重新生成查询并用已检查证书对照，不启动 cvc5；L→query 翻译仍可信。 |
| AUTO-13 | 增量/持久证明缓存 | 部分实现；内存 non-SMT goal cache、磁盘 SMT certificate cache；重检上下文/证据，不跳过类型/准入检查。 |
| AUTO-14 | 安全、功能证明与 runtime guard | 已实现分级策略；未证功能目标可在指定 development 路径保留，安全义务需合法静态证据或规定 guard；目前保留 guards。 |
| AUTO-15 | 可信计算基（trusted computing base） | 已明确；前端、VC、L 规则、普通模式 solver、代码生成、原语、allocator/cleanup/平台等；不是 verified compiler。 |
| AUTO-16 | 语言元理论机械化 | 尚无覆盖整个语言和编译器的安全性、逻辑健全性与语义保持证明。 |
| AUTO-17 | Boyer–Moore 瀑布式搜索（waterfall） | 结构化 `by auto` 在化简、等式代换、分解、假设筛选、分支、泛化与归纳之间递归搜索。每轮共享 64 次底层求解调用，每个子句每类最多尝试 4 个候选。失败不发布引理。 |

依据：[VC](vcgen.md)、[rewriting](rewriting.md)、[SMT certificates](smt-certificates.md)、[证明规则](vcgen.md#proof-rules)、[证明输出](../bin/proof_output.ml)、[certificate](../lib/certificate.ml)、[SMT](../lib/smt.ml)。

## LIB：标准库、数学模型和应用能力

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| LIB-01 | Sequence | 已实现普通 L 库；length/at/append/replace/slice，部分精确值契约有 Nat 专门接口。 |
| LIB-02 | Set | 已实现有限宇宙 Bool 向量模型；contains/insert/remove/union/intersect/difference/subset/cardinality；不是任意元素哈希集合。 |
| LIB-03 | Map | 已实现有限 Nat key 宇宙、Missing/Present 槽；泛型 get/put/remove，Nat 便利接口；不是任意 key Map。 |
| LIB-04 | Multiset | 已实现有限宇宙计数向量；计数、添加/删除、计数相加、max/min 并交、截断差和 cardinality。 |
| LIB-05 | CSV parser 与 encoder | 已实现 L 库；字节解析、带位置错误、opaque Table、layout/inspect、规范编码与输出容量错误；不负责字符编码验证。 |
| LIB-06 | CSV 文件规范化 | 已实现；先读/解析/完整编码再写目标；错误分层；写入后宿主失败可能留下部分文件。 |
| LIB-07 | 数组定理库 | 已实现；shape、map、rank、tabulate、axis、reshape、reverse、extrema、ordering、结构化 fold/value array 等；完整文件列于附录。 |
| LIB-08 | 通用证明重写库 | `rewrite.l` 包含普通定理和定向重写定理。`reduction_laws.l` 给出七个归约的定义定理。值定理本身不授权改变求值顺序或预算。 |
| LIB-09 | 高阶契约示例库 | 已实现 callbacks/callback_folds/callback_grids/callback_rank；展示普通模块接口承载受支持的高阶行为前提。 |
| LIB-10 | 数组化领域表示与案例 | 示例与基准覆盖 parent/depth vector、prefix balance、stable selection 和森林求根。 |
| LIB-11 | prelude 能力与泛型运算 | 标准库声明算术、顺序、相等与转换能力，提供标准标量实例及逐点或结构派生。向量归约和排序提供普通 L 泛型实现，标准实例可使用共享原语。 |
| LIB-12 | [Stackless tasks](async.md) | The Async effect and a generic FIFO queue support cooperative scheduling, yield, await and cancellation on scope exit. |

依据：[数学模型](math-models.md)、[CSV](csv.md)、[stdlib](../stdlib/dune)、[examples](language-examples.md)。库与编译器内建操作分别列出，避免把二者混成一个 builtin 列表。

## HOST：宿主操作与运行时限制

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| HOST-01 | 默认文件实例 | `files` 标签引用词法作用域中的 `FileSystem` 实例，可通过 handler 替换。调用、独立模块和闭包传递实例证据。缺省时由[宿主适配器](../lib/host.ml) 对接操作系统，直接调用宿主文件操作的函数声明 `effects {files,div,trap}`。 |
| HOST-02 | 终止型文件操作 | 已实现 read/write，String path 与 Bytes；宿主 regular file、路径/NUL、字节范围等检查。 |
| HOST-03 | 可恢复文件操作 | 已实现 tryRead/tryWrite 返回 Result；I/O 错误可恢复，资源耗尽等不因此全部可恢复。 |
| HOST-04 | 文件资源清理 | 已实现；读写/close 失败和后续分配失败清理描述符；发生 close error 不表示此前外部写入未发生。 |
| HOST-05 | 通用 FFI/网络/用户宿主能力注册 | 未支持通用源码接口；文件能力是当前特定路径。 |
| HOST-06 | 步数与逻辑分配预算 | 已实现；`--steps/--elements`；累计逻辑数组/值分配并非全部 host heap；后端步数尺度不同。 |
| HOST-07 | native 资源边界 | 已实现；检查分配、形状乘积、表示范围、深值复制上限及启动 stack 条件；有明确 ResourceExhausted。 |
| HOST-08 | native 平台与数值范围 | 当前 Linux/POSIX、C11/GCC-compatible 工具链；不支持 native Integer，不承诺各平台资源限制完全一致。 |

依据：[README](../README.md)、[文件测试](../tests/io.ml)、[运行时](../runtime/l_runtime.h)、[allocation failures](allocation-failures.md)、[closures](closures.md)。

## TOOL：命令、产物与开发模式

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| TOOL-01 | `check` | 已实现；类型/结构与必须的准入义务，不等价于全部功能契约都已证明。 |
| TOOL-02 | `prove` | 已实现；检查证明义务，结构化结果与规则依赖。 |
| TOOL-03 | `audit` | 已实现入口可行性审计；结果 schema 独立于 proof replay。 |
| TOOL-04 | `replay` | 已实现普通重跑及可选 SMT certificate 路径。 |
| TOOL-05 | `run` | 已实现解释执行；选择公开 entry 和参数适配，默认要求相关策略下全部证明。 |
| TOOL-06 | `build` | 已实现生成 native 可执行文件；支持 development/sanitize/runtime override。 |
| TOOL-07 | `interface/compile/link` | 已实现独立模块工作流；接口、对象、验证收据和闭合链接；不是 source-only 全程序拼接的别名。 |
| TOOL-08 | `dump-core` | 已实现 checked/normalized Core 检视。 |
| TOOL-09 | `dump-facts/analyze` | 已实现事实输出与 Soufflé 分析；结果不自动授权内存重用或并行。 |
| TOOL-10 | `--entry/--arg` | 已实现；临时适配器同样类型检查、证明调用前置和检查公开名称；不是绕过准入的宿主传值口。 |
| TOOL-11 | `--reachable-only` | 已实现；限制指定 entry 可达证明/编译范围，整个程序准入仍有检查；不是模块假设自动关闭。 |
| TOOL-12 | 报告、缓存及安装 | 已实现 JSON、verbose/debug、certificates、proof-cache、可选工具路径和 share 数据安装；无现有 IDE/LSP/包解析器能力承诺。 |

依据：[命令解析](../bin/main.ml)、[artifact](../bin/artifact.ml)、[README](../README.md)。测试：[cli](../tests/cli.ml)、[entry_audit](../tests/entry_audit.ml)、[certificates](../tests/certificates.ml)、[separate_modules](../tests/separate_modules.ml)。

## IMPL：实现结构、分析与优化

| 编号 | 特性 | 状态与具体边界 |
|---|---|---|
| IMPL-01 | checked、normalized 与 admitted Core | 双向检查产生带稳定身份和证明义务的程序。准入接受抽象的规范化程序，并向执行端提供经检查的凭证。 |
| IMPL-02 | CBPV（Call-by-Push-Value）规范化 | 自包含的规范化程序保存函数签名、计算块、契约、证明命令与义务。准入、验证条件生成、解释器、native 后端和 `dump-core` 共用这些计算块。 |
| IMPL-03 | 高层观察与派生执行 | CBPV 的 `Construct` 和 `Access` 分别表达[数组构造](derived-arrays.md)与容器访问。[向量归约](derived-reductions.md)和排序执行 prelude 函数体，通过能力字典调用数值或排序方法。 |
| IMPL-04 | 解释器 trampoline | 已实现；调用、恢复、预算、明确失败，不把 L 递归直接等同宿主栈递归。 |
| IMPL-05 | C statement AST 与 native 控制机 | 已实现；左到右临时变量、显式 activation/dispatch、跨模块调用和恢复。 |
| IMPL-06 | 闭包转换与字典传递 | 闭包保存有限代码身份和环境。泛型函数复用擦除后的实现。隐式方法通过普通参数传递，调用保留实例 shape guards。 |
| IMPL-07 | destination arena 与 scratch | 已实现；结果/临时区域分离，callback 临时存储回收，形状元数据所有权。 |
| IMPL-08 | 关系投影（relational projection） | 已实现；节点/绑定/模块、值版本、调用/闭包流、actual/formal、资源/区域/读写/请求、数组性质。 |
| IMPL-09 | Soufflé 保守分析 | 已实现；context-insensitive may-analysis、未知调用保留 unknown；不等同值相等或安全证书。 |
| IMPL-10 | native 局部 slot 分配 | 已实现特定直接 C 路径；CFG liveness 与 interference coloring；控制机使用 frame fields；不复用 source buffer 权限。 |
| IMPL-11 | 尾执行与 destination builders | 部分实现；识别模式下尾调用/构造器/concat 优化，保持 shape checks 与源分配预算策略。 |
| IMPL-12 | In-place updates | [Native access analysis](../lib/native_access.ml) permits selected updates of private vectors and nested vector paths after the last use of an old version. Runtime guards and logical charges remain active. |
| IMPL-13 | 差分、负例与故障测试基础 | 已实现测试设施；解释器/native、独立有限模型、ASan/UBSan、分配/文件故障、预算和依赖失效；测试不替代元理论证明。 |

依据：[CBPV](cbpv.md)、[analysis](analysis.md)、[native slots](native-slots.md)、[规范化实现](../lib/normal.ml)、[lower](../lib/lower.ml)、[native machine](../lib/native_machine.ml)、[测试组织](../tests/dune)。

## NEXT：未来要求、设计目标与未支持边界

此表汇总待扩展能力与设计问题。

| 编号 | 能力 | 性质及当前状态 |
|---|---|---|
| NEXT-01 | ML functor 与其类型身份规则 | 未支持；完整模块方向需要讨论，尚未选定 applicative/generative 等细节。 |
| NEXT-02 | 隐式模块的扩展 | 当前实现支持只含纯方法的能力签名。带契约或独立泛型参数的方法是待设计的扩展。 |
| NEXT-03 | 闭合箭头的可替换性 | 当前按实例标签统一，并允许在闭合上下文放宽 `div` 和 `trap`。是否允许固定实例请求行的放宽是设计议题，见 T10。 |
| NEXT-04 | 通用资源/捕获/coeffect 表达 | 设计议题；当前为 SCI/region/borrow 的具体实现子集，无统一用户级资源多态。 |
| NEXT-05 | 高阶种类与局部值类型泛化 | 一般高阶种类、局部值类型泛化和完整 Hindley–Milner 推断属于扩展方向。现有局部行尾泛化见 TYPE-03，一阶能力约束见 TYPE-13。 |
| NEXT-06 | 完整依赖类型与递归 ADT | 未支持。当前类型设施见 TYPE-05～08 和 DATA-05～06。 |
| NEXT-07 | 一般秩参数、动态 cell rank、任意广播 | 未支持；现有 fixed cell rank + per-call frame 是更小片段。 |
| NEXT-08 | 通用 effectful 高阶契约 | 当前协议验证支持请求与响应谓词、私有状态、不变量和答案摘要。高阶接口上的通用协议、请求顺序和次数属于待扩展的规格范围。 |
| NEXT-09 | 一般终止、依赖归纳与自动不变量 | 已有 Nat 下降、向量族归纳、从受限递归定义生成方案及显式不变量。任意互递归、依赖族和一般自动不变量仍未支持。 |
| NEXT-10 | 完整独立 L 证明检查 | 现有独立检查覆盖捕获的 SMT 查询子集，完整的 L 推导检查是后续方向。 |
| NEXT-11 | 语义与健全性机械化 | 未实现。当前证明机制使用 L 的重写、归纳和残余算术检查，详见 AUTO-10～17。 |
| NEXT-12 | 通用并发、multi-shot、GPU、自举 | 设计范围外/暂缓；不是现有实现特性。 |
| NEXT-13 | 通用 FFI、网络、资源池 | 未实现；文件和词法 arena/buffer 不能代表这些能力已存在。 |
| NEXT-14 | 全面静态消除检查、fusion/原地化 | 设计/优化方向，现有规则和 facts 不构成这些优化已完成的证据。 |
| NEXT-15 | 程序等价/精化的通用源码证明接口 | 设计和模块 refinement 有相关概念，但未发现一般 `equivalent/refines` 可执行/证明原语接口；不能仅凭早期说明算作已支持。 |
| NEXT-16 | 浮点、实数、复数与可扩展数值重载 | 当前没有对应源码数值类型/通用重载协议；APL 启发不意味着继承 APL 的全部数值域与原语。 |

## 跨特性组合

| 组合 | 当前结论 |
|---|---|
| 函数值 × 不可变捕获 × 返回 | 支持，包含捕获数组与维度见证的目标区域转移。 |
| 函数值 × 可变位置/buffer/slice | 作用域内可以创建与资源无关的闭包或捕获快照。显式借用箭头可逃逸，依赖隐藏借用参数的局部函数只能在权限有效时调用。 |
| 函数值 × effect 实例 | 普通实例受作用域约束，默认文件实例也由创建时的词法环境决定。 |
| 泛型 × 权限 | 可对借用参数的元素类型做标量泛化，也能泛型传递借用箭头。权限本身不可作为可复制的泛型值。 |
| effect payload × 权限 | 直接借用请求仅允许在尾恢复时归还。一般请求载荷和响应不能存储权限。 |
| 空 effect 行 × borrowed 写入 | 显式借用的写权限及状态变化由参数和契约描述。 |
| map × 命名函数/存储 lambda | 空 effect 行由普通箭头检查，支持闭包、别名和投影。 |
| Ranked × generic/module/aggregate | 支持受限 cell interface 和 per-call frame；不是一般 rank quantification。 |
| 数组 × 结构化值 | 执行广泛支持；证明须另检查字段、active payload、nested shape 与 callback 域。 |
| 高阶 callback × 总性 | 形参可声明 `effects {}`，调用点检查传入的箭头及其证据。 |
| 抽象模块 × 定理 | 公开命题与契约可用，私有表示不能由 client 直接访问。 |
| 独立编译 × effect/closure | 已有 native ABI/控制机路径；仍需契约、身份与闭合链接。 |
| value equation × 优化 | 证明相等不自动允许消除失败、重排 I64 中间运算或改变可观察分配行为。 |
| SMT certificate × 源语言正确性 | 只独立检查捕获的 SMT 子问题，翻译及 L 规则仍可信。 |

## 附录 A：完整源码原语、操作符和特殊操作入口

下表由 `Operator.describe` 的当前 29 个条目提取，并补充用途分类。“callback 名”记录 `Operator.is_callback` 标志。回调使用处按上下文检查类型及总性。`splitMut/splitMutChecked/bufferView`、索引、文件操作和语法构造不在这 29 项之内，单独列在表后。

| 名称 | 元数 | 类别 | callback 名 | 语义摘要 |
|---|---|---|---|---|
| `bufferCapacity` | 1 | RES | 否 | 观察 capacity |
| `bufferLength` | 1 | RES | 否 | 观察 initialized length |
| `bufferReserve` | 2 | RES | 否 | 保留内容并按需扩容 |
| `bufferTruncate` | 2 | RES | 否 | 缩短 initialized prefix、保留容量 |
| `bufferValues` | 1 | RES | 否 | 不可变内容快照 |
| `compress` | 2 | ARR | 否 | 同长度 Bool 掩码稳定筛选 |
| `concat` | 2 | ARR | 否 | 向量连接 |
| `drop` | 2 | ARR | 否 | 合法范围内删除向量前缀 |
| `fill` | 2 | RES | 否 | 填充独占 slice |
| `foldl` | 3 | ARR | 否 | f(acc,element)，左到右 |
| `foldr` | 3 | ARR | 否 | f(element,acc)，右到左 |
| `independent` | 2 | RES | 否 | 同一借用树分叉路径的独立性检查 |
| `iota` | 1 | ARR | 否 | 0 到 n-1 的 Nat 向量 |
| `permuteAxes` | 2 | ARR | 否 | 常量轴排列 |
| `rankOf` | 1 | ARR | 是 | 轴数 |
| `rank` | 2 | ARR | 否 | 按显式 cell rank 构造派生可调用值 |
| `reshape` | 2 | ARR | 否 | 向量按 row-major 重排成固定秩，保持元素数 |
| `scanl` | 3 | ARR | 否 | 包含 seed 的左扫描 |
| `scatter` | 3 | ARR | 否 | 唯一目标坐标的值更新 |
| `shape` | 1 | ARR | 是 | 各轴长度的 Nat 向量 |
| `size` | 1 | ARR | 是 | 全部元素数；不是固定指首轴长度 |
| `tabulate` | 2 | ARR | 否 | 以形状和 callback 按坐标构造 |
| `take` | 2 | ARR | 否 | 合法范围内取向量前缀 |
| `transpose` | 1 | ARR | 是 | 反转所有轴次序 |
| `tryAppend` | 2 | RES | 否 | 向 buffer 追加向量；容量不足返回 false |
| `update` | 3 | ARR | 否 | 单坐标不可变更新 |
| `values` | 1 | RES | 否 | slice 不可变快照 |
| `viewLength` | 1 | RES | 否 | slice 相对长度 |
| `viewWrite` | 3 | RES | 否 | slice 相对坐标写入 |

另有以下源码入口：

| 类别 | 完整入口/范围 | 说明 |
|---|---|---|
| 二元操作符 | `+ - * / < <= > >= == != and or implies iff` | 对应 `Operator.binary`；短路与严格操作区分。 |
| 一元操作符 | `-`、`not` | 标量数值取负、逻辑非；数组规则依检查器支持。 |
| 量词 | `forall`、`exists` | 有界域，独立于普通 builtin 表。 |
| 文件操作 | `files.read/write/tryRead/tryWrite` | 标准 FileSystem 协议，缺省实现见 Host。 |
| 索引 | 点索引、多坐标、gather、slice 索引 | 解析/类型检查按 source 类型选择操作，不是普通函数名。 |
| 借用入口 | `borrow splitMut(...) as (...) do ... end` | scoped statement；不能仅按普通二元库函数理解。 |
| 动态借用入口 | `borrow splitMutChecked(...) as (...) do ... end` | 先检查切点再形成子权限；另支持直接借用 buffer。 |
| buffer view 入口 | `borrow bufferView(...) as ... do ... end` | scoped statement；与 bufferValues 快照不同。 |
| 存储作用域 | `region ... do`、`buffer ... capacity ... do` | 独立 statement 入口。 |
| 标准 effect 操作 | `Reader.get`、`Fail.fail` | 通过具体实例调用 prelude 声明的操作。 |
| 标准 Result 构造 | `Ok`、`Err` | 普通和类型构造与匹配。 |
| 透明迭代定义 | `ParentVectors::ancestorAt(p,i,k)`、`ParentVectors::ancestor(p,i,j)` | ParentVectors 通过 `foldl` 和 `iota(size(parent))` 定义。 |
| 内部操作 | Apply、RankValue、RankCallback、ViewAt | 编译器内部操作。 |

## 附录 B：文档、实现、测试和库覆盖索引

索引列出各文件涉及的类别。可运行示例见 [examples](../examples/)。

### B.1 文档（73 份）

| 文档 | 主要分类 |
|---|---|
| [allocation-failures.md](allocation-failures.md) | VAL / HOST / IMPL |
| [analysis.md](analysis.md) | IMPL |
| [array-induction.md](array-induction.md) | PROOF |
| [array-operations.md](array-operations.md) | ARR |
| [axis-permutations.md](axis-permutations.md) | THEORY / ARR |
| [borrowed-arrows.md](borrowed-arrows.md) | RES / FUN / EFF |
| [borrowed-contracts.md](borrowed-contracts.md) | SPEC / THEORY |
| [borrowed-parameters.md](borrowed-parameters.md) | RES |
| [buffer-contracts.md](buffer-contracts.md) | SPEC / THEORY |
| [buffer-reuse.md](buffer-reuse.md) | RES |
| [buffer-views.md](buffer-views.md) | RES |
| [buffers.md](buffers.md) | RES |
| [callback-contracts.md](callback-contracts.md) | SPEC / THEORY |
| [callback-folds.md](callback-folds.md) | SPEC / THEORY |
| [callback-rank.md](callback-rank.md) | SPEC / THEORY |
| [callback-tabulation.md](callback-tabulation.md) | SPEC / THEORY |
| [cbpv.md](cbpv.md) | FUN / IMPL |
| [closures.md](closures.md) | FUN / IMPL |
| [content-loops.md](content-loops.md) | SPEC / THEORY |
| [csv.md](csv.md) | LIB |
| [custom-effects.md](custom-effects.md) | EFF |
| [derived-arrays.md](derived-arrays.md) | ARR / IMPL / THEORY |
| [derived-reductions.md](derived-reductions.md) | ARR / IMPL / THEORY |
| [effect-instances.md](effect-instances.md) | EFF |
| [effect-rows.md](effect-rows.md) | EFF |
| [entry-audit.md](entry-audit.md) | AUTO / TOOL |
| [existential-proofs.md](existential-proofs.md) | PROOF |
| [extrema.md](extrema.md) | THEORY / ARR |
| [failure-contracts.md](failure-contracts.md) | SPEC / THEORY |
| [feature-design-tensions.md](feature-design-tensions.md) | 全类别 |
| [function-proofs.md](function-proofs.md) | PROOF |
| [generic-functions.md](generic-functions.md) | TYPE / DATA |
| [generic-records.md](generic-records.md) | TYPE / DATA |
| [generic-theorems.md](generic-theorems.md) | PROOF |
| [guarded-induction.md](guarded-induction.md) | PROOF |
| [handler-contracts.md](handler-contracts.md) | EFF / SPEC |
| [implicit-evidence.md](implicit-evidence.md) | TYPE / EFF / MOD |
| [inductive-proofs.md](inductive-proofs.md) | PROOF |
| [language-design.md](language-design.md) | 全类别 |
| [language-examples.md](language-examples.md) | 全类别 |
| [language-feature-inventory.md](language-feature-inventory.md) | 全类别 |
| [language-implementation.md](language-implementation.md) | 全类别 |
| [library-observers.md](library-observers.md) | SPEC / PROOF / AUTO |
| [match-proofs.md](match-proofs.md) | THEORY / ARR |
| [math-models.md](math-models.md) | LIB |
| [module-refinement.md](module-refinement.md) | MOD |
| [modules.md](modules.md) | MOD |
| [native-slots.md](native-slots.md) | FUN / IMPL |
| [opaque-records.md](opaque-records.md) | MOD |
| [opaque-sums.md](opaque-sums.md) | MOD |
| [ordered-folds.md](ordered-folds.md) | THEORY / ARR |
| [ordering.md](ordering.md) | THEORY / ARR |
| [parent-vectors.md](parent-vectors.md) | THEORY / ARR |
| [pointwise-proofs.md](pointwise-proofs.md) | THEORY / ARR |
| [rank.md](rank.md) | ARR |
| [records.md](records.md) | TYPE / DATA |
| [regions.md](regions.md) | RES |
| [reshape-proofs.md](reshape-proofs.md) | THEORY / ARR |
| [reversal.md](reversal.md) | THEORY / ARR |
| [rewriting.md](rewriting.md) | AUTO / TOOL |
| [scatter.md](scatter.md) | ARR |
| [separate-modules.md](separate-modules.md) | MOD |
| [smt-certificates.md](smt-certificates.md) | AUTO / TOOL |
| [stable-selection.md](stable-selection.md) | THEORY / ARR |
| [structured-folds.md](structured-folds.md) | THEORY / ARR |
| [structured-proofs.md](structured-proofs.md) | PROOF |
| [structured-rank.md](structured-rank.md) | THEORY / ARR |
| [structured-tabulation.md](structured-tabulation.md) | THEORY / ARR |
| [sums.md](sums.md) | TYPE / DATA |
| [value-array-proofs.md](value-array-proofs.md) | THEORY / ARR |
| [value-arrays.md](value-arrays.md) | TYPE / DATA |
| [value-blocks.md](value-blocks.md) | SYN / FUN |
| [vcgen.md](vcgen.md) | AUTO / TOOL |

### B.2 实现入口

同目录 `.mli` 为相应抽象接口；`dune` 为构建组织，不额外计成语言特性。

| 实现文件 | 主要分类 |
|---|---|
| [array_plan.ml](../lib/array_plan.ml) | ARR / IMPL |
| [audit.ml](../lib/audit.ml) | SPEC / TOOL |
| [cbpv.ml](../lib/cbpv.ml) | IMPL / FUN / EFF |
| [certificate.ml](../lib/certificate.ml) | AUTO |
| [checked.ml](../lib/checked.ml) | TYPE / ARR / RES / EFF / SPEC |
| [container.ml](../lib/container.ml) | RES / IMPL |
| [core.ml](../lib/core.ml) | TYPE / ARR / RES / EFF / SPEC |
| [diagnostic.ml](../lib/diagnostic.ml) | SYN / TOOL |
| [effect_row.ml](../lib/effect_row.ml) | TYPE / EFF |
| [elaborate.ml](../lib/elaborate.ml) | SYN / TYPE / PROOF |
| [emit_c.ml](../lib/emit_c.ml) | IMPL |
| [evidence.ml](../lib/evidence.ml) | TYPE / MOD / EFF |
| [facts.ml](../lib/facts.ml) | IMPL |
| [host.ml](../lib/host.ml) | HOST / EFF |
| [interpret.ml](../lib/interpret.ml) | VAL / FUN / ARR / EFF / RES / HOST |
| [kind.ml](../lib/kind.ml) | TYPE / MOD |
| [linear.ml](../lib/linear.ml) | AUTO |
| [logic_term.ml](../lib/logic_term.ml) | SPEC / AUTO |
| [lower.ml](../lib/lower.ml) | IMPL / ARR / EFF / RES |
| [modules.ml](../lib/modules.ml) | MOD |
| [native_machine.ml](../lib/native_machine.ml) | IMPL / FUN / EFF |
| [native_slots.ml](../lib/native_slots.ml) | IMPL |
| [normal.ml](../lib/normal.ml) | IMPL / FUN / EFF |
| [operator.ml](../lib/operator.ml) | VAL / ARR / RES |
| [proof_rule.ml](../lib/proof_rule.ml) | PROOF / THEORY / AUTO |
| [proof_symbol.ml](../lib/proof_symbol.ml) | SPEC / THEORY |
| [prove.ml](../lib/prove.ml) | SPEC / PROOF / THEORY / AUTO |
| [rewrite.ml](../lib/rewrite.ml) | AUTO |
| [smt.ml](../lib/smt.ml) | AUTO |
| [smt_term.ml](../lib/smt_term.ml) | AUTO |
| [storage.ml](../lib/storage.ml) | RES / IMPL |
| [syntax.ml](../lib/syntax.ml) | SYN / 全源码构造 |
| [temp.ml](../lib/temp.ml) | TOOL / IMPL |
| [vcgen.ml](../lib/vcgen.ml) | SPEC / AUTO |
| [bin/main.ml](../bin/main.ml) | TOOL |
| [bin/artifact.ml](../bin/artifact.ml) | MOD / TOOL |
| [bin/proof_output.ml](../bin/proof_output.ml) | AUTO / TOOL |
| [support/embed_source.ml](../support/embed_source.ml) | LIB / IMPL |
| [runtime/l_runtime.h](../runtime/l_runtime.h) | VAL / ARR / RES / HOST |
| [runtime/l_machine.h](../runtime/l_machine.h) | FUN / EFF / IMPL |
| [analysis/analysis.dl](../analysis/analysis.dl) | IMPL / ARR / RES / EFF |

### B.3 测试入口（93 个 ML 文件，含辅助设施）

| 测试文件 | 主要分类 |
|---|---|
| [affine_effects.ml](../tests/affine_effects.ml) | EFF |
| [affine_values.ml](../tests/affine_values.ml) | FUN, TYPE, RES |
| [async.ml](../tests/async.ml) | LIB, EFF, RES |
| [allocation_faults.ml](../tests/allocation_faults.ml) | HOST / RES / IMPL |
| [analysis.ml](../tests/analysis.ml) | IMPL |
| [arithmetic.ml](../tests/arithmetic.ml) | VAL / AUTO |
| [array_induction.ml](../tests/array_induction.ml) | PROOF |
| [array_operations.ml](../tests/array_operations.ml) | ARR |
| [array_plans.ml](../tests/array_plans.ml) | ARR / IMPL |
| [array_rank_proofs.ml](../tests/array_rank_proofs.ml) | ARR / THEORY |
| [axis_proofs.ml](../tests/axis_proofs.ml) | ARR / THEORY |
| [bidirectional.ml](../tests/bidirectional.ml) | TYPE |
| [borrowed_arrows.ml](../tests/borrowed_arrows.ml) | RES / EFF / FUN |
| [borrowed_contracts.ml](../tests/borrowed_contracts.ml) | SPEC / THEORY |
| [borrowed_parameters.ml](../tests/borrowed_parameters.ml) | RES |
| [buffer_contracts.ml](../tests/buffer_contracts.ml) | SPEC / THEORY |
| [buffer_reuse.ml](../tests/buffer_reuse.ml) | RES |
| [buffer_views.ml](../tests/buffer_views.ml) | RES |
| [buffers.ml](../tests/buffers.ml) | RES |
| [callback_contracts.ml](../tests/callback_contracts.ml) | SPEC / THEORY |
| [callback_folds.ml](../tests/callback_folds.ml) | SPEC / THEORY |
| [callback_rank.ml](../tests/callback_rank.ml) | SPEC / THEORY |
| [callback_tabulation.ml](../tests/callback_tabulation.ml) | SPEC / THEORY |
| [cbpv.ml](../tests/cbpv.ml) | FUN / IMPL |
| [certificates.ml](../tests/certificates.ml) | AUTO / TOOL |
| [cli.ml](../tests/cli.ml) | TOOL |
| [closures.ml](../tests/closures.ml) | FUN / IMPL |
| [content_loops.ml](../tests/content_loops.ml) | SPEC / THEORY |
| [core_boundary.ml](../tests/core_boundary.ml) | FUN / EFF / HOST / SPEC |
| [csv.ml](../tests/csv.ml) | LIB |
| [custom_effects.ml](../tests/custom_effects.ml) | EFF |
| [derived_reductions.ml](../tests/derived_reductions.ml) | ARR / THEORY / IMPL |
| [effect_instances.ml](../tests/effect_instances.ml) | EFF |
| [effect_protocols.ml](../tests/effect_protocols.ml) | EFF / SPEC / MOD |
| [effect_rows.ml](../tests/effect_rows.ml) | EFF |
| [entry_audit.ml](../tests/entry_audit.ml) | AUTO / TOOL |
| [existential_proofs.ml](../tests/existential_proofs.ml) | PROOF |
| [extrema.ml](../tests/extrema.ml) | THEORY / ARR |
| [failure_contracts.ml](../tests/failure_contracts.ml) | SPEC / THEORY |
| [forest_comparison.ml](../tests/forest_comparison.ml) | THEORY / LIB |
| [function_blocks.ml](../tests/function_blocks.ml) | PROOF / FUN |
| [function_proofs.ml](../tests/function_proofs.ml) | PROOF |
| [generic_effects.ml](../tests/generic_effects.ml) | EFF / TYPE |
| [generic_functions.ml](../tests/generic_functions.ml) | TYPE / DATA |
| [generic_records.ml](../tests/generic_records.ml) | TYPE / DATA |
| [generic_theorems.ml](../tests/generic_theorems.ml) | PROOF |
| [guarded_induction.ml](../tests/guarded_induction.ml) | PROOF |
| [harness.ml](../tests/harness.ml) | IMPL / 测试基础 |
| [implicit_evidence.ml](../tests/implicit_evidence.ml) | TYPE / EFF / MOD |
| [inductive_proofs.ml](../tests/inductive_proofs.ml) | PROOF |
| [integration.ml](../tests/integration.ml) | 全类别 |
| [io.ml](../tests/io.ml) | HOST |
| [match_proofs.ml](../tests/match_proofs.ml) | THEORY / ARR |
| [module_refinement.ml](../tests/module_refinement.ml) | MOD |
| [module_signatures.ml](../tests/module_signatures.ml) | MOD |
| [modules.ml](../tests/modules.ml) | MOD |
| [multi_effects.ml](../tests/multi_effects.ml) | EFF |
| [multi_rank_proofs.ml](../tests/multi_rank_proofs.ml) | ARR / THEORY |
| [native_arrays.ml](../tests/native_arrays.ml) | ARR / IMPL |
| [native_slots.ml](../tests/native_slots.ml) | FUN / IMPL |
| [normalized_program.ml](../tests/normalized_program.ml) | IMPL / SPEC |
| [observer_contracts.ml](../tests/observer_contracts.ml) | SPEC / AUTO |
| [opaque_records.ml](../tests/opaque_records.ml) | MOD |
| [opaque_sums.ml](../tests/opaque_sums.ml) | MOD |
| [operator_table.ml](../tests/operator_table.ml) | ARR / RES / VAL |
| [ordered_folds.ml](../tests/ordered_folds.ml) | THEORY / ARR |
| [ordering.ml](../tests/ordering.ml) | THEORY / ARR |
| [parent_vectors.ml](../tests/parent_vectors.ml) | THEORY / ARR |
| [pointwise.ml](../tests/pointwise.ml) | THEORY |
| [proper_tail.ml](../tests/proper_tail.ml) | FUN / EFF / IMPL |
| [property.ml](../tests/property.ml) | ARR / VAL / IMPL |
| [rank.ml](../tests/rank.ml) | ARR |
| [rank_proofs.ml](../tests/rank_proofs.ml) | ARR / THEORY |
| [ranked_values.ml](../tests/ranked_values.ml) | ARR / TYPE / FUN |
| [records.ml](../tests/records.ml) | TYPE / DATA |
| [regions.ml](../tests/regions.ml) | RES |
| [reshape_proofs.ml](../tests/reshape_proofs.ml) | ARR / THEORY |
| [reversal.ml](../tests/reversal.ml) | THEORY / ARR |
| [rewriting.ml](../tests/rewriting.ml) | AUTO / TOOL |
| [scatter.ml](../tests/scatter.ml) | ARR |
| [separate_modules.ml](../tests/separate_modules.ml) | MOD |
| [stable_selection.ml](../tests/stable_selection.ml) | THEORY / ARR |
| [storage_protocols.ml](../tests/storage_protocols.ml) | RES / FUN |
| [structured_folds.ml](../tests/structured_folds.ml) | THEORY / ARR |
| [structured_proofs.ml](../tests/structured_proofs.ml) | PROOF |
| [structured_rank.ml](../tests/structured_rank.ml) | THEORY / ARR |
| [structured_tabulation.ml](../tests/structured_tabulation.ml) | THEORY / ARR |
| [sums.ml](../tests/sums.ml) | TYPE / DATA |
| [synchronized_induction.ml](../tests/synchronized_induction.ml) | PROOF |
| [tabulation_proofs.ml](../tests/tabulation_proofs.ml) | ARR / THEORY |
| [value_array_proofs.ml](../tests/value_array_proofs.ml) | THEORY / ARR |
| [value_arrays.ml](../tests/value_arrays.ml) | TYPE / DATA |
| [value_blocks.ml](../tests/value_blocks.ml) | SYN / FUN |
| [vcgen.ml](../tests/vcgen.ml) | AUTO / TOOL |
| [waterfall.ml](../tests/waterfall.ml) | PROOF / AUTO |

C 故障注入辅助另见 [allocation_tracker.c](../tests/allocation_tracker.c) 和 [allocation_tracker_probe.c](../tests/allocation_tracker_probe.c)。

### B.4 标准库源文件（28 份）

名称索引包含公开声明和私有辅助。各模块通过 signature 和 export 声明公开 API。

| 源文件 | 定义/定理名称 |
|---|---|
| [array_laws.l](../stdlib/array_laws.l) | `positiveSum`, `sumAppend`, `sumPrefixStep`, `positivePrefixStep`、`distributeTwice`、`mapComposition` |
| [async.l](../stdlib/async.l) | `Future`, `Async`, `yield`, `await`, `runAll` |
| [array_rank_laws.l](../stdlib/array_rank_laws.l) | `shiftRows` |
| [axis_laws.l](../stdlib/axis_laws.l) | `cycleInverse`, `transposeOrder` |
| [callback_folds.l](../stdlib/callback_folds.l) | `left`, `right`, `prefixes` |
| [callback_grids.l](../stdlib/callback_grids.l) | `grid`, `direct` |
| [callback_rank.l](../stdlib/callback_rank.l) | `cells`, `paired` |
| [callbacks.l](../stdlib/callbacks.l) | `boundedValue`, `atLeast`, `collect`, `shifted` |
| [csv.l](../stdlib/csv.l) | `Table`, `Error`, `parse`, `layout`, `inspect`, `encode`, `classify`, `publish`, `scan`, `encodeField` |
| [csv_io.l](../stdlib/csv_io.l) | `Error`, `normalize` |
| [extrema_laws.l](../stdlib/extrema_laws.l) | `minimumBound`, `maximumBound`, `allNonnegative`, `minTranslation`, `maxTranslation` |
| [map.l](../stdlib/map.l) | `Entry`, `get`, `put`, `remove`, `readWrite`, `frame`, `empty`, `getNat`, `putNat`, `removeNat` |
| [multi_rank_laws.l](../stdlib/multi_rank_laws.l) | `difference` |
| [multiset.l](../stdlib/multiset.l) | `empty`, `count`, `insert`, `remove`, `addCounts`, `cardinality`, `commute`, `union`, `intersect`, `difference` |
| [ordering_laws.l](../stdlib/ordering_laws.l) | `definition`, `selected` |
| [ordering.l](../stdlib/ordering.l) | `grade`, `sort` |
| [prelude.l](../stdlib/prelude.l) | `Result`, `Reader`, `Fail`, `FileSystem`, `Add`, `Sub`, `Mul`, `Div`, `Neg`, `Ord`, `Eq`, `FromInteger`, `ToInteger`, `sum`, `product`, `sums`, `minimum`, `maximum`, `sorted`, `lawfulOrder`, `add`, `sub`, `mul`, `min`, `max`, `eq`, `toInteger`, `boolNot`, `boolAnd`, `boolOr`, `all`, `any`, `select`, `map`, `reverse` |
| [queue.l](../stdlib/queue.l) | `push`, `pop` |
| [parent_vectors.l](../stdlib/parent_vectors.l) | `walkRange`, `origin`, `nextStep`, `stepRange`, `composeSteps`, `renameSteps`, `strictlyBelow`, `pigeonhole`, `boundedPower`, `visitsPower` |
| [rank_laws.l](../stdlib/rank_laws.l) | `rowSums` |
| [reduction_laws.l](../stdlib/reduction_laws.l) | `sumDefinition`, `productDefinition`, `allDefinition`, `anyDefinition`, `minimumDefinition`, `maximumDefinition`, `prefixDefinition`, `minimumLeFirst`, `maximumGeFirst`, `minimumLeItem`, `maximumGeItem` |
| [reshape_laws.l](../stdlib/reshape_laws.l) | `rowMajorSix` |
| [reversal.l](../stdlib/reversal.l) | `length`, `twice`, `prefix`, `reversed` |
| [rewrite.l](../stdlib/rewrite.l) | `chooseSmaller`, `chooseLarger` |
| [sequence.l](../stdlib/sequence.l) | `length`, `at`, `append`, `replace`, `slice`, `readAppend`, `readReplace`, `atNat`, `appendNat`, `replaceNat`, `sliceNat` |
| [set.l](../stdlib/set.l) | `empty`, `contains`, `insert`, `remove`, `union`, `intersect`, `difference`, `subset`, `idempotent`, `cardinality` |
| [shape_lemmas.l](../stdlib/shape_lemmas.l) | `length`, `productLengths`, `boundedPositions` |
| [structured_fold_laws.l](../stdlib/structured_fold_laws.l) | `Summary`, `summarize` |
| [structured_grid.l](../stdlib/structured_grid.l) | `Cell`, `grid` |
| [structured_rank_laws.l](../stdlib/structured_rank_laws.l) | `Pair`, `pairValues` |
| [tabulation_laws.l](../stdlib/tabulation_laws.l) | `shiftMatrix` |
| [value_array_laws.l](../stdlib/value_array_laws.l) | `Point`, `rebuild`, `compose` |
