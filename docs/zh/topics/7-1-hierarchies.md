# 7.1 类型类层级

数学对象很少孤立出现：有加法的地方通常先有零，有群的地方先有幺半群。Lean 把这种「先有」写成 `extends`，一族类型类于是自动长成一棵树。

先看一个可直接运行的例子：`double 3` 得 `6`，`double (2 * 5 : Int)` 得 `20`，同一个 `double`、同一个 `+`，落到两种不同的加法上。**类型类是一份「这个类型支持哪些操作」的清单，实例是清单中的一行**；用的时候不指明哪一行，Lean 按类型自己去查。

第 2.3 节讲的是最小用法——`structure` 打包数据，`class` 打包公理，`instance` 登记实现。这一章往下走一层：当类与类之间有父子关系、当同一个类型挂着多份实现时，实例搜索凭什么选得对。

三句话可以先记住：

- `[C α]` 是隐式参数，不是注解；
- `class` 就是会被实例搜索的结构，`extends` 就是父类字段的投影；
- 实例搜索是一项带优先级的匹配，匹配的目标由类型注解决定。

## 7.1.1 从参数到实例

纸面上写「设 $\alpha$ 上有一个加法」，这句话在 Lean 里不是注释，而是一个参数。

$$
\texttt{double} : \{\alpha : \mathrm{Type}\} \to [\texttt{Add}\ \alpha] \to \alpha \to \alpha
$$

方括号里的 `Add α` 是一个结构类型的值，它随身带着一个二元运算。写法 $a + a$ 只是 `Add.add a a` 的记法，`+` 这个符号本身不带任何算法。

```lean
-- 加法不是原语：它是实例参数里的一个字段
#check @Add.add
#check @inferInstance

def double {α : Type} [Add α] (a : α) : α := a + a

#check @double
```

- `@Add.add` 的类型是 `{α : Type} → [Add α] → α → α → α`：运算在方括号参数里，不在 `α` 里；
- `@inferInstance` 的形状 `{α : Sort u} → [i : α] → α` 把「实例就是自动填上的参数」写在了明处；`Sort u` 是类型所在的层级，`Type` 自身也有类型，`u` 是层号，此处读作「任意一层」；
- `#check @double` 把藏起来的两层摊开——`α` 与 `Add α` 都在，只是平时不用写。

同一个 `double` 用在不同的类型上，落到不同的实例：

```lean
#eval double 3                -- 6
#eval double (2 * 5 : Int)    -- 20

-- 同一个记号，落到不同实例上
#check (inferInstance : Add Nat)
#check (inferInstance : Add Int)
```

- `double 3` 与 `double (2 * 5 : Int)` 走的是两条不同的 `Add` 实例，`+` 因而落到不同实现；
- 两次 `#check` 打印的都是 `inferInstance`，但后面的类型注解不同，搜索的目标也就不同；
- `Add String` 在核心库里并不存在（实测 `failed to synthesize`），`+` 不是对所有类型都有意义。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 「设 $\alpha$ 上有加法」是一条前提 | `{α : Type} [Add α]`，方括号即实例参数 |
| $x + y$ 是某个二元运算的应用 | `@Add.add`，字段 `add : α → α → α` |
| 具体是哪个运算由类型决定 | 类型注解 `(inferInstance : Add Nat)` |
| 把自动填上的参数显式写出来 | `#check @double` |

## 7.1.2 定义类与注册实例

`class` 与 `structure` 的区别只有一句：`class` 会被登记进实例库，`structure` 不会。字段写法完全一样。

$$
\texttt{MyZero}\ \alpha := \{\, \texttt{zero} : \alpha \,\}
$$

注册实例，就是把这样一条结构值挂到某个具体类型上；此后再要「$\alpha$ 的零元」，Lean 自己去取。

```lean
-- 类型类：会被实例搜索的结构
class MyZero (α : Type) where
  zero : α

instance : MyZero Nat where
  zero := 0

#check @MyZero.zero
#synth MyZero Nat

def myZeroOf (α : Type) [MyZero α] : α := MyZero.zero

#eval myZeroOf Nat            -- 0
example : myZeroOf Nat = 0 := rfl
```

- `class ... where` 的每个字段都是一条义务，`instance ... where` 逐个兑现；
- `#synth MyZero Nat` 打印出 `instMyZeroNat`：实例有名字，可以被搜到、也可以在报错里认出来；
- `myZeroOf` 里写的不是 `0` 而是 `MyZero.zero`，所以它对任何 `[MyZero α]` 都成立；
- 最后一行用 `rfl` 就够，因为实例的字段直接就是 `0`，两边定义上相等。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 定义「带零元的类型」 | `class MyZero (α : Type) where zero : α` |
| 声明 $\mathbb{N}$ 是这样一个类型 | `instance : MyZero Nat where zero := 0` |
| 对任意这样的类型谈它的零元 | `def myZeroOf (α : Type) [MyZero α] : α := MyZero.zero` |
| 检查某个实例是否已登记 | `#synth MyZero Nat` |

## 7.1.3 类的继承

**继承就是把父类的字段原样搬进子类，再添自己的字段。**所以子类实例一交出来，父类那一半自动齐了。

幺半群比「有零元」多一条运算（一个运算，配单位元律与结合律），群又比幺半群多一条逆元。纸面上说「在……的基础上再加……」，Lean 里就是 `extends`：

$$
\texttt{MyAddMonoid}\ \alpha \ \text{extends}\ \texttt{MyZero}\ \alpha,
\qquad
\texttt{MyMonoid}\ \alpha \ \text{extends}\ \texttt{MyAddMonoid}\ \alpha
$$

三层叠起来就是图 7.1-1 的链。

```lean
-- 三层：MyZero → MyAddMonoid → MyMonoid
class MyAddMonoid (α : Type) extends MyZero α where
  add : α → α → α
  add_zero : ∀ a, add a zero = a

class MyMonoid (α : Type) extends MyAddMonoid α where
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)

instance : MyMonoid Nat where
  zero := 0
  add := Nat.add
  add_zero := Nat.add_zero
  add_assoc := Nat.add_assoc
```

- `extends` 把父类字段并进来，所以 `add_zero` 里的 `zero` 不必再声明一次；
- 注册 `MyMonoid Nat` 时要把父类字段一并交出（`zero`），子类字段则用 `Nat.add_assoc` 这类现成定理填；
- 一条 `instMyMonoidNat` 覆盖三层，父类实例由它派生，不必再手写 `MyAddMonoid Nat`。

<figure markdown="span">
  <img src="../assets/figures/f26-class-hierarchy.svg" alt="三层类型类 MyZero、MyAddMonoid、MyMonoid，箭头标 extends">
  <figcaption>图 7.1-1　三层类型类：MyZero 记零元，MyAddMonoid 加一条运算与零元律，MyMonoid 再加结合律；箭头由子类指向父类，一条子类实例同时充当两级父类</figcaption>
</figure>

图里读两件事：

- 每个类框只写自己新增的字段，父类字段由 `extends` 带进来；
- 箭头向上，方向是「子类 → 父类」，与 `#check` 里 `toMyAddMonoid` 的方向一致。

父类字段在子类的实例上是一个投影：

```lean
-- 父类是投影：toMyAddMonoid、toMyZero
#check @MyMonoid.toMyAddMonoid
#check @MyAddMonoid.toMyZero
#synth MyAddMonoid Nat

example (a : Nat) : MyAddMonoid.add a MyZero.zero = a :=
  MyAddMonoid.add_zero a

example (a b c : Nat) :
    MyAddMonoid.add (MyAddMonoid.add a b) c =
      MyAddMonoid.add a (MyAddMonoid.add b c) :=
  MyMonoid.add_assoc a b c
```

- `toMyAddMonoid : [MyMonoid α] → MyAddMonoid α` 就是「从子类取出父类」，每个 `extends` 自动生成一个；
- `#synth MyAddMonoid Nat` 打印 `instMyMonoidNat.toMyAddMonoid`：父类实例是从子类实例算出来的；
- 7.1.2 的 `MyZero Nat` 与这条派生路径同时存在，`#synth` 仍取直接登记的那条，两条路径互不干扰；
- 两条 `example` 一条用父类定律、一条用子类定律，都不用指定实例——括号里的类型已经把目标说清。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 幺半群在零元之上再加一条运算 | `class MyAddMonoid extends MyZero α`，新字段 `add` |
| 子类可以直接引用父类字段 | `add_zero : ∀ a, add a zero = a` 里的 `zero` |
| 从子类回到父类 | `MyMonoid.toMyAddMonoid`、`MyAddMonoid.toMyZero` |
| 注册子类时补齐整条链 | `instance : MyMonoid Nat where zero := … add := …` |
| 父类实例由子类实例派生 | `#synth MyAddMonoid Nat` 得 `instMyMonoidNat.toMyAddMonoid` |

## 7.1.4 实例解析与优先级

**实例搜索就是拿着一个目标（比如 `Add Nat`）去清单里找匹配的一行**，如同按接口名找实现；找到不止一行时，才由优先级决定。

同一个类型允许挂多份实现：同一个 $\mathbb{N}$ 既可以按十进制打印，也可以按别的格式打印。搜索时怎么选？先比优先级，`priority` 数字大的先试。

$$
\texttt{instance (priority := 100)} : \texttt{Pretty}\ \mathbb{N}
\quad\text{胜过}\quad
\texttt{instance (priority := 50)} : \texttt{Pretty}\ \mathbb{N}
$$

```lean
-- 同一类型的两份实例：优先级高的胜出
class Pretty (α : Type) where
  pretty : α → String

instance (priority := 100) : Pretty Nat where
  pretty n := "nat:" ++ toString n

instance (priority := 50) : Pretty Nat where
  pretty n := "low:" ++ toString n

#eval Pretty.pretty 7            -- "nat:7"
```

- 两份同类型的实例并不报错，清单里一条都不少，冲突留到搜索那一刻才解决；
- `#eval` 得到 `"nat:7"`，说明 `priority := 100` 那份被选中；
- 优先级只在同一个搜索目标上比较，`Pretty Nat` 与 `Pretty Int` 互不相干。

换成另一种类型，结果由注解而不是写法决定：

```lean
-- 类型注解先定死 α，搜索才有唯一目标
instance : Pretty Int where
  pretty n := "int:" ++ toString n

#check (inferInstance : Pretty Nat)
#eval Pretty.pretty (7 : Nat)    -- "nat:7"
#eval Pretty.pretty (7 : Int)    -- "int:7"
```

- 数字字面量默认落到 `Nat`，写成 `(7 : Int)` 才走另一条实例；
- `#check (inferInstance : Pretty Nat)` 只报告「这个类型上有实例」，不展示实现细节；
- 想看完整搜索过程，可以临时打开 `set_option trace.Meta.synthInstance true`，它会打出每一步尝试。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 同一个结构可以有多套实现 | 两条 `instance : Pretty Nat` |
| 有冲突时按优先级取一个 | `instance (priority := 100)` 胜过 `:= 50` |
| 结果由类型决定，不由写法决定 | `Pretty.pretty (7 : Nat)` 与 `(7 : Int)` |
| 只想确认实例存在 | `#check (inferInstance : Pretty Nat)` |

## 7.1.5 常见坑

到这一步，三种坑最常见：结果类型不在搜索目标里（`outParam`）、`simp` 不展开实例、以及命题型实例 `DecidableEq`。

先看第一种。`Encode α β` 里 $\beta$ 是结果类型，调用时只知道 $\alpha$，`β` 要靠找到的实例反推；**`outParam` 标的就是这种「不进搜索目标、从输出里读」的参数**：

```lean
-- β 不在搜索目标里，所以要标成 outParam
class Encode (α : Type) (β : outParam (Type)) where
  encode : α → β

instance : Encode Nat String where
  encode n := "n" ++ toString n

#check @Encode.encode
#eval Encode.encode 42           -- "n42"
```

- 调用 `Encode.encode 42` 时只已知 `α = Nat`，`β` 还悬着，`outParam` 允许先定 `α`、再由找到的实例反推 `β`；
- `#check` 的输出里 `{β : outParam Type}` 仍是隐式参数，只是它不参与「找哪条实例」的判断；
- 去掉 `outParam`，`#eval Encode.encode 42` 会报 `synthInstanceFailed`：`β` 只能从上下文猜。

第二种坑是 `simp` 与实例展开。实例字段不在默认 simp 集合里，`def` 也不会被主动展开：

```lean
-- simp 不展开实例，除非把字段名交给它
example (a : Nat) : MyAddMonoid.add a MyZero.zero = a := by
  simp [MyAddMonoid.add_zero]

example : myZeroOf Nat = 0 := by
  simp [myZeroOf, MyZero.zero]
```

- 单写 `simp` 在这两条上都会报 `made no progress`，因为它拿不到可用的重写规则；
- 把字段名或定义名放进 `simp [...]` 才展开，这一点与 6.1.1 处理 `FSet.mem` 时一样；
- 另一个相关坑是循环实例：`instance : MyZero Nat := inferInstance` 指向自己，在声明处就被拒（实测 `synthInstanceFailed`）。

第三种是命题型实例。`DecidableEq`、`Decidable` 也是实例，只是它们产出的是「怎么判定」，而不是数据：

```lean
-- 命题型实例：判定过程本身也是实例
#synth DecidableEq Nat
#check (inferInstance : Decidable (3 = 3))
example : decide (3 = 3) = true := rfl
#eval ([1, 2, 1] : List Nat).count 1     -- 2
```

- `decide` 靠 `Decidable` 实例把命题算成 `Bool`，所以「$3 = 3$」能被直接判定；
- `List.count` 要的是 `[BEq α]`——可比较，而不是可证明，两者是不同的类；
- 命题里一旦出现 `def`，`Decidable` 就合成不出来，得先用 `simp` 或 `unfold` 摊开。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 结果类型不由搜索目标决定 | `outParam`，`{β : outParam Type}` |
| 判定「$3 = 3$」需要一个过程 | `Decidable (3 = 3)`、`DecidableEq Nat` |
| 可比较与可证明是两件事 | `List.count` 要 `[BEq α]`，`decide` 要 `Decidable` |
| 定义挡住了实例展开 | `simp [myZeroOf, MyZero.zero]` |
| 实例指向自己 | 递归的 `instance` 在声明处报错 |

## 7.1.6 小结与练习

这一章的三句话：

1. `[C α]` 是隐式参数：`#check @double` 一摊开就能看见 `α` 与 `Add α` 两层；
2. `class` 是会被实例搜索的结构，`extends` 生成 `toXxx` 投影，一条子类实例覆盖整条链；
3. 实例搜索按优先级取，目标由类型注解决定；结果类型不在目标里时用 `outParam`。

练习（都只需要核心库，只给提示）：

1. 给 `Bool` 注册 `MyZero` 实例（零元取 `false`），再证明 `myZeroOf Bool = false`（提示：实例字段就是 `false`，`rfl` 直接过）。
2. 定义 `class MyNeg (α : Type) extends MyZero α where neg : α → α`，在 `Int` 上注册（提示：`zero := 0`，`neg := Int.neg`；`#synth MyNeg Int` 会打印 `instMyNegInt`，`MyNeg.neg (3 : Int)` 用 `rfl` 可验）。
3. 让 `Pretty` 支持列表：`instance [Pretty α] : Pretty (List α)`（提示：`pretty xs := "[" ++ String.join (xs.map Pretty.pretty) ++ "]"`；`String.join` 只是拼接，不插分隔符，`#eval Pretty.pretty [1, 2]` 会得到 `[nat:1nat:2]`）。
4. 在 7.1.4 的例子上加一条 `instance (priority := 200) : Pretty Nat`，解释 `#eval Pretty.pretty 7` 为什么变了（提示：优先级数字更大者胜，与声明顺序无关）。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
