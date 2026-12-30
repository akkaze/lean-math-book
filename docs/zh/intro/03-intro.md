# 2.1 从纸面到 Lean

前两章的代码都活在纯 Lean 里：没有实数，没有极限，也没有求和号。真正的数学需要 Mathlib。这一章做一件事——把一句纸面上的数学，逐字翻译成一个 Lean 命题，并解释翻译过程中每一步为什么这样写。

## 2.1.1 Mathlib 是什么

Mathlib 是 Lean 的数学库，包含从自然数到代数几何的大量内容，全部经过机器检查。它的规模决定了你不能「读完全部再动手」，只能按需检索：知道某个概念叫什么、在哪个文件、用什么名字。

创建一个带 Mathlib 的项目：

```bash
lake new analysis math
cd analysis
lake update           # 拉取 Mathlib 源码
lake exe cache get    # 下载预编译的 olean，避免本地重编译几小时
lake build
```

`lake exe cache get` 是关键一步。Mathlib 从源码编译需要非常久，而官方为每个版本提供了预编译产物，下载只需几分钟。

之后每个文件的第一行写：

```lean
import Mathlib
```

第一次导入会慢一些（Lean 要把大量已编译文件读进内存），之后就正常了。

## 2.1.2 先问类型，再写证明

拿到一个新概念，第一步永远是 `#check`：

```lean
import Mathlib

#check Nat.add_comm     -- Nat.add_comm (n m : ℕ) : n + m = m + n
#check Real.sqrt        -- Real.sqrt : ℝ → ℝ
#check Finset.sum       -- Finset.sum : Finset ?α → (?α → ?β) → ?β
```

输出里的 `?α`、`?β` 是待定的类型变量，Lean 会在你使用时自动推断。这些名字本身也说明了 Mathlib 的命名习惯：

- `Nat.add_comm`：命名空间 `.` 模块名，`add` 是运算，`comm` 是性质；
- `Real.sqrt`：类型在前，函数在后；
- `Finset.sum`：对象在前，操作在后。

记住这套词根，比背具体名字有用得多：`_comm`、`_assoc`、`_zero`、`_one`、`_inv`、`_le`、`_lt`、`_mono`、`_subset`。

## 2.1.3 命题即类型

把数学命题翻成 Lean，本质上是一次「逻辑 → 类型」的词典替换：

| 纸面写法 | Lean 写法 | 直观含义 |
| --- | --- | --- |
| 若 $P$ 则 $Q$ | `P → Q` | 输入 `P` 的证明，输出 `Q` 的证明 |
| 对任意 $x$ 有 $P(x)$ | `∀ x, P x` | 对每个 `x` 给出 `P x` 的证明 |
| 存在 $x$ 使 $P(x)$ | `∃ x, P x` | 给出 `x` 和它的证明，打包成对 |
| $P$ 且 $Q$ | `P ∧ Q` | 一对证明 |
| $P$ 或 $Q$ | `P ∨ Q` | 二者之一的证明，附带「是哪边」的标记 |
| 非 $P$ | `¬P`，即 `P → False` | 从 `P` 推出矛盾 |
| $P$ 当且仅当 $Q$ | `P ↔ Q` | 一对互相推出的函数 |

这张表是全书的核心。它解释了为什么第 1.2 章讲「每个项都有类型」：因为**证明就是项**，命题就是项的类型。

这个对应叫 Curry–Howard 对应，你不需要记住这个名字，只需要习惯「证明一个蕴含 = 写一个函数」。

## 2.1.4 把一句话翻译成命题

假设纸面上写着：

> 对任意实数 $x$，若 $x^2 = 2$，则 $x \ne 0$。

逐段翻译：

1. 「对任意实数 $x$」→ `∀ x : ℝ,`
2. 「若 $x^2 = 2$」→ `x ^ 2 = 2 →`
3. 「则 $x \ne 0$」→ `x ≠ 0`

合起来：

```lean
example : ∀ x : ℝ, x ^ 2 = 2 → x ≠ 0 := by
  intro x hx h
  rw [h] at hx
  norm_num at hx
```

这里有三步拆解：

- `≠` 就是 `¬ (x = 0)`，也就是 `x = 0 → False`；
- `intro x hx` 之后，上下文里有 `x : ℝ` 与 `hx : x ^ 2 = 2`，目标是 `x ≠ 0`；
- 再 `intro h` 就得到 `h : x = 0`，目标变成 `False`。

这个「一层层剥开」的过程，就是把纸面文字变成目标状态的过程。**翻译不是一次完成的，而是在 `intro` 中逐步显露的。** 把上面这段翻译与证明拆成两栏：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 「对任意实数 $x$」——设 $x$ 是任意的 | `intro x`，把 $x$ 放进上下文 |
| 「若 $x^2 = 2$」——把它记作假设 | `intro hx`，得到 `hx : x ^ 2 = 2` |
| 「则 $x \ne 0$」，也就是「若 $x = 0$ 则矛盾」 | `intro h`，目标从 `x ≠ 0` 变成 `False` |
| 把 $x = 0$ 代进 $x^2 = 2$ | `rw [h] at hx`，`hx` 变成 `0 ^ 2 = 2` |
| 而 $0^2 = 2$ 不成立，矛盾 | `norm_num at hx`，目标随之关闭 |

## 2.1.5 一条能跑通的定理

下面这条定理完整地走完了一次翻译与证明：

```lean
import Mathlib

theorem add_comm_example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

三个值得注意的细节：

- `theorem` 与 `def` 的语法完全一样，只是习惯上用 `theorem` 标注意图；
- `(a b : ℕ)` 里的 `a`、`b` 会成为隐式参数，调用时不必显式传；
- `exact Nat.add_comm a b` 说明：**这个定理在库里的名字与它一模一样**，几乎不用自己证。

再看一条稍微需要动手的：

```lean
example (a b : ℕ) (h : a = b) : a + 1 = b + 1 := by
  rw [h]
```

- `rw [h]` 把目标里的 `a` 换成 `b`（或反过来），目标变成 `b + 1 = b + 1`；
- 两边一模一样，目标就自动关闭。

重写是第 3.2 章的主题，这里先有个印象。

这两条定理的纸面推理，对应到 Lean 是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 两个自然数的和与顺序无关，这是已知结论，直接引用 | `exact Nat.add_comm a b` |
| 由 $a = b$，两边同时加 $1$，得 $a + 1 = b + 1$ | `rw [h]`，目标剩 `b + 1 = b + 1`，自动关闭 |

## 2.1.6 sorry：诚实地留下缺口

写大证明时，常见做法是先搭骨架，把难的子目标用 `sorry` 占位：

```lean
theorem hard_step (n : ℕ) : n + 0 = n := by
  sorry
```

Lean 会接受这个文件，但每条 `sorry` 都会产生一条警告，并且 `#print axioms hard_step` 会显示它依赖 `sorryAx`。这意味着：

- 用它来推进结构是合理的；
- 用它来「假装证完了」是不合理的——警告会一直跟着你。

!!! warning "不要把 sorry 当成 sorry 的许可证"

    一个含 `sorry` 的定理不能用于发表，也不能声称「已验证」。本书后面偶尔会用 `sorry` 标出超出篇幅的步骤，都会明确写出「此处省略」。

## 2.1.7 路线图

至此你已经具备读后面所有章节的最小工具集。后面的各章分属不同部分，每一部分解决一类问题——图 2.1-1 画的是前四部分的分工：

<figure markdown="span">
  <img src="../assets/figures/f06-roadmap.svg" alt="前四部分路线图">
  <figcaption>图 2.1-1　前四部分的分工：基础、翻译、计算与重写、逻辑</figcaption>
</figure>

建议的读法是**一条竖线走到底**：

- 第 3.1 章的计算，会用在第 3.2 章的重写与第 3.3 章的类型类里；
- 第 4.1 章的全称量词，会在第 4.4 章的收敛证明里再次出现；
- 而那条收敛证明，把到此为止的各章全部用一遍。

## 2.1.8 练习

1. 把「对任意正整数 $n$，存在正整数 $m$，使 $m > n$」翻译成 Lean 命题，并证明它（提示：`use n + 1`，然后 `omega`）。
2. 用 `#check` 找出 `Nat.mul_comm`、`Nat.add_assoc`、`Nat.mul_add` 的类型，抄下它们的完整签名。
3. 把「函数 $f : \mathbb{R} \to \mathbb{R}$ 在 $x_0$ 处连续」用 `ContinuousAt` 写出来，并对比 `#check ContinuousAt` 的输出。
4. 给下面这个命题填空：`example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by ...`，用 `nlinarith` 或 `positivity` 试试。
