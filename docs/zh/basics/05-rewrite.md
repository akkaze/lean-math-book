# 3.2 重写、结构与泛化

第 3.1 章解决的是「算」，这一章解决另一半：把已知等式代进去、把已知定理套上去，等这两个动作练熟之后，再把视角抬到结构与类型类。

## 3.2.1 重写：把等式当成改写规则

一条等式 $x + 0 = x$ 在纸面上是「事实」，在 Lean 里是「改写规则」（图 3.2-1）：

<figure markdown="span">
  <img src="../assets/figures/f08-rw.svg" alt="rw 把目标里的 x + 0 换成 x">
  <figcaption>图 3.2-1　rw 的实质：按等式替换子表达式</figcaption>
</figure>

```lean
import Mathlib

example (x : ℕ) : x + 0 = x := by
  rw [Nat.add_zero]
```

`rw [Nat.add_zero]` 在目标里找到匹配 `?n + 0` 的部分，替换成 `?n`，目标随即变成 `x = x`，自动关闭。

重写可以作用在假设上：

```lean
example (a b : ℕ) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h
```

`at h` 表示只改假设 `h`，目标不动。这个用法在「先把条件整理干净，再决定怎么走」时特别常见。

## 3.2.2 方向与多次重写

等式是有方向的。`rw [h]` 把左边换成右边，`rw [← h]` 反过来：

```lean
example (a b : ℕ) (h : a = b) : b = a := by
  rw [← h]
```

也可以一次写多条，Lean 按顺序执行：

```lean
example (a b : ℕ) : a + 0 + b = a + b := by
  rw [Nat.add_zero]
```

注意 `rw` 默认只重写**第一处匹配**。如果目标里有多个 `x + 0`，要写 `rw [Nat.add_zero, Nat.add_zero]`，或者干脆用 `simp` 让它反复改写。

!!! note "rw 与 simp 的分工"

    `rw` 精确、可控、只走一步；`simp` 粗暴、自动、跑到不动为止。写可维护的证明时，优先考虑 `rw`，只在「收尾清理」时用 `simp`。

## 3.2.3 套用定理：`exact` 与 `apply`

如果手上正好有一条类型完全匹配的项，`exact` 一步结束：

```lean
example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

如果定理的结论比目标更「宽」，就用 `apply` 把目标换掉（图 3.2-2）：

<figure markdown="span">
  <img src="../assets/figures/f09-apply.svg" alt="apply 把目标 Q 换成 P">
  <figcaption>图 3.2-2　apply 把目标从 Q 退回 P，然后逐个击破</figcaption>
</figure>

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

`apply` 的规则是：**用定理的结论去匹配当前目标，把定理的前提变成新的目标**。如果定理有多个前提，会一次生成多个子目标，此时用 `·` 分节处理：

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply le_trans
  · exact h₁
  · exact h₂
```

## 3.2.4 `have` 与 `show`：把证明写成段落

长证明需要中间结论。`have` 声明一条局部事实，声明完就要证：

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  have h : a ≤ b := h₁
  exact le_trans h h₂
```

更常见的用法是「先算出中间值，再代入」：

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by
  have h' : x = 3 - 1 := by linarith
  linarith
```

`show` 则是反过来：把目标改写成定义相等（但表述更清楚）的形式，方便下一步：

```lean
example (n : ℕ) : n + 0 = n := by
  show n = n
  rfl
```

这两个例子在纸面上的动作，与上面的代码一一对应：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 先由 $x + 1 = 3$ 算出 $x = 3 - 1$ | `have h' : x = 3 - 1 := by linarith`，立一条局部事实 |
| 再代入 $3 - 1 = 2$，得 $x = 2$ | 第二次 `linarith` 收尾 |
| 目标 $n + 0 = n$ 与 $n = n$ 定义相等，换一种写法更清楚 | `show n = n` 换写目标，`rfl` 关闭 |

## 3.2.5 自动化策略：先试再读

有三类目标几乎占了练习题的九成，它们各有专用策略：

| 目标形态 | 策略 | 说明 |
| --- | --- | --- |
| 线性算术（`ℕ`、`ℤ`、`ℚ`、`ℝ` 上的 `+ - *` 常数倍与不等） | `linarith` | 把假设线性组合，推出矛盾或结论 |
| 整数/自然数上的线性算术含 `%`、`/`、`∣` | `omega` | 处理整除与取模更稳 |
| 多项式恒等式 | `ring` | 两边展开成标准形再比较 |
| 正性 | `positivity` | 平方、绝对值、指数等 |

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by linarith

example (x y : ℝ) (h₁ : x ≤ y) (h₂ : y < x) : False := by linarith

example (n : ℕ) (h : n ≥ 3) : n ≥ 2 := by omega

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

example (x : ℝ) : 0 < x ^ 2 + 1 := by positivity
```

这些策略不是「万能证明器」：`linarith` 不懂乘法，`ring` 不懂不等式，`positivity` 不懂减法。**先看目标属于哪一类，再挑策略**，比乱试快得多。

## 3.2.6 一次完整的协作

真实证明里，上面这些手段是混着用的。下面这条把「重写 + 算术」串起来：

```lean
example (a b : ℝ) (h : a + b = 0) : a = -b := by
  have h' : a = -b := by linarith
  exact h'

example (n : ℕ) (h : n + 1 = 5) : n = 4 := by
  omega
```

第一条其实 `linarith` 一步就够，`have` 写出来只是展示结构；第二条展示了 `omega` 在自然数上的便利——它知道 `+ 1` 不会溢出，也不会像 `linarith` 那样在 `ℕ` 的减法上犯难。

把这两条证明的纸面推理逐行展开：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 由 $a + b = 0$ 移项，得 $a = -b$ | `have h' : a = -b := by linarith` |
| 这个中间结论正是目标，直接交出去 | `exact h'` |
| 由 $n + 1 = 5$ 两边减 $1$，得 $n = 4$ | `omega` |

## 3.2.7 练习

1. 用 `rw` 证明 `example (a b : ℕ) (h : a = b) : a * 2 = b * 2`。
2. 用 `apply` 证明：若 `a ∣ b` 且 `b ∣ c`，则 `a ∣ c`（提示：`dvd_trans`）。
3. 用 `have` 重写第 2 题，把中间结论显式命名，并比较两种写法的可读性。
4. 判断下面每条该用哪个策略，然后验证：
   `(x : ℝ) (h : x ^ 2 + 1 = 0) : False`、`(n : ℕ) : n % 2 < 2`、`(a b : ℤ) : (a - b) ^ 2 ≥ 0`。

把重写与套用练熟之后，视角可以再抬高一层：不再针对 `Nat`、`ℝ` 这样的具体类型，而是把公理打包成类型类，让一条定理对所有实例同时生效。

## 3.2.8 结构：把数据打包

第 1.2 章已经见过 `structure`。它回答「这个类型由什么组成」：

```lean
import Mathlib

structure Point where
  x : Int
  y : Int
```

有了字段，就可以在结构上定义运算：

```lean
def Point.add (p q : Point) : Point :=
  ⟨p.x + q.x, p.y + q.y⟩

def origin : Point := ⟨0, 0⟩

#eval Point.add ⟨1, 2⟩ ⟨3, 4⟩    -- { x := 4, y := 6 }
```

如果想直接写 `p + q`，需要给 `Point` 注册一个 `Add` 实例：

```lean
instance : Add Point where
  add := Point.add

#eval (⟨1, 2⟩ : Point) + ⟨3, 4⟩  -- { x := 4, y := 6 }
```

`instance` 的作用是告诉 Lean：「以后看到 `Point` 上的 `+`，就用这个实现」。这就是类型类机制的入口。

## 3.2.9 `variable`：把参数提到前面

每次都写 `(α : Type) [AddMonoid α]` 很啰嗦。`variable` 声明一次，后面自动带上：

```lean
variable {α : Type} [AddMonoid α]

example (a : α) : a + 0 = a := add_zero a
```

两种括号的区别是关键：

| 写法 | 含义 | 调用时 |
| --- | --- | --- |
| `(a : α)` | 显式参数 | 必须传 |
| `{α : Type}` | 隐式参数 | 由 Lean 从上下文推断 |
| `[AddMonoid α]` | 实例参数 | 由类型类合成自动填入 |

所以 `add_zero a` 看起来只传了一个参数，实际上 `α` 与 `AddMonoid α` 都被自动补上了。

## 3.2.10 类型类：把公理打包

结构和类型类的分工可以用图 3.2-3 说清：

<figure markdown="span">
  <img src="../assets/figures/f15-struct.svg" alt="结构与类型类的对照">
  <figcaption>图 3.2-3　结构回答「由什么组成」，类型类回答「满足哪些公理」</figcaption>
</figure>

`AddMonoid α` 打包了这些内容：一个加法 $+$、一个零元 $0$，以及结合律 $(a + b) + c = a + (b + c)$ 与单位律 $a + 0 = 0 + a = a$。于是：

```lean
example (a b : α) : a + 0 + b = a + b := by
  rw [add_zero]
```

这条证明对 `ℕ`、`ℤ`、`ℝ`、`Point` 同时成立——只要它们注册了 `AddMonoid` 实例。**这就是「泛化」的全部含义：把具体类型换成类型变量，把具体性质换成类型类约束。**

## 3.2.11 更强的结构：交换幺半群

如果再加一条交换律 $a + b = b + a$，就得到 `AddCommMonoid`：

```lean
variable {β : Type} [AddCommMonoid β]

example (a b : β) : a + b = b + a := add_comm a b
```

`ℕ`、`ℤ`、`ℝ` 都是交换幺半群。注意 `add_comm` 在 `AddMonoid` 下**不可用**——因为一般幺半群的加法不交换。**约束越强，能用的定理越多**，这是读 Mathlib 时判断「该写哪个类型类」的依据。

## 3.2.12 群：多一条逆元公理

群在幺半群的基础上再加一条：每个元素都有逆元。三条公理是结合律 $(ab)c = a(bc)$、单位元 $1a = a1 = a$、逆元 $aa^{-1} = a^{-1}a = 1$（图 3.2-4）：

<figure markdown="span">
  <img src="../assets/figures/f17-group.svg" alt="群的三条公理与 Lean 中的写法">
  <figcaption>图 3.2-4　群的三条公理，以及它们在 Lean 里如何被一个类型类概括</figcaption>
</figure>

```lean
variable {G : Type} [Group G]

example (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

example (a : G) : a⁻¹⁻¹ = a := inv_inv a
```

注意这里没有 `[CommGroup G]`，所以结论对非交换群也成立，$(ab)^{-1} = b^{-1}a^{-1}$ 里两个因子的顺序必须倒过来。如果换成交换群，就可以写成 $(ab)^{-1} = a^{-1}b^{-1}$。

群论里第一道像样的练习是「由 $ab = 1$ 推出 $a = b^{-1}$」。它的证明只用重写，正好检验第 3.2.1 节起的重写：

```lean
example (a b : G) (h : a * b = 1) : a = b⁻¹ := by
  calc
    a = a * 1 := by rw [mul_one]
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel]
    _ = (a * b) * b⁻¹ := by rw [mul_assoc]
    _ = 1 * b⁻¹ := by rw [h]
    _ = b⁻¹ := by rw [one_mul]
```

每一步都只用了一条引理，顺序不能乱：先把 `1` 换成 `b * b⁻¹`，再结合，再用假设把 `a * b` 换成 `1`。**这种「按目标形状挑引理」的能力，就是从这一章开始真正建立起来的。**

这五步在纸面上要写的话，与 `calc` 的每一行一一对应：

| 纸面推理 | Lean 策略 |
| --- | --- |
| $a = a \cdot 1$：乘单位元不改变元素 | `calc` 首行末尾的 `rw [mul_one]` |
| $1 = b \cdot b^{-1}$，把这个 $1$ 换掉 | `rw [mul_inv_cancel]` |
| $a \cdot (b \cdot b^{-1}) = (a \cdot b) \cdot b^{-1}$，用结合律重新分组 | `rw [mul_assoc]` |
| 由假设 $a \cdot b = 1$，把括号里的乘积换成 $1$ | `rw [h]` |
| $1 \cdot b^{-1} = b^{-1}$：左乘单位元不改变元素 | `rw [one_mul]` |

## 3.2.13 为什么值得这样组织

如果你写过没有类型类的证明助手，会知道「对每个具体类型重证一遍」有多痛苦。类型类的价值在于：

1. **定理只证一次**。`mul_inv_rev` 证一次，所有群共享。
2. **接口稳定**。你写的引理只要假设 `[Group G]`，别人换成矩阵群、置换群都能直接用。
3. **可发现**。写 `exact?` 时，Lean 会按当前的类型类实例搜索可用引理。

代价是每次 `#check` 都会看到一堆方括号参数。习惯之后，方括号读作「这里需要一个代数结构」，而不是噪音。

!!! tip "不要在本书里陷进群论"

    群论本身是一门大课（正规子群、商群、群作用）。本书只用它当**类型类的示例**：会写 `[Group G]` 下的证明、看得懂 `mul_inv_rev` 就够了。想深入的话，Mathlib 里有完整的 `GroupTheory` 目录。

## 3.2.14 练习

1. 给 `Point` 注册 `Zero` 与 `Neg` 实例，使它成为 `AddCommGroup` 的一部分（只要求注册成功，公理证明可以用 `sorry` 占位并说明原因）。
2. 在 `[Group G]` 下证明 `example (a b : G) (h : a * b = 1) : b = a⁻¹`。
3. 在 `[AddCommMonoid β]` 下证明 `example (a b c : β) : a + b + c = c + b + a`。
4. 解释为什么 `add_comm` 不能用在只有 `[AddMonoid α]` 的上下文里，并举一个反例（提示：矩阵乘法）。
