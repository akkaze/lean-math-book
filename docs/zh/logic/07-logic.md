# 4.1 逻辑

数学证明里出现频率最高的两个结构，是「若……则……」和「对任意……」。在 Lean 里它们是同一种东西：函数。这一章把这两个结构拆到能条件反射的程度。

## 4.1.1 蕴含就是一个函数

`P → Q` 的证明，是一个「输入 `P` 的证明、输出 `Q` 的证明」的函数。这解释了三条看起来奇怪的规则：

- 证明 `P → Q`，就是假设 `P` 并证明 `Q`（`intro`）；
- 使用 `h : P → Q`，就是把它作用到一个 `P` 的证明上（`h hp`）；
- 如果目标恰好是 `Q`，而你有 `h : P → Q`，那么可以「退回去」证 `P`（`apply h`）。

<figure markdown="span">
  <img src="../assets/figures/f10-impl.svg" alt="蕴含的引入与消去">
  <figcaption>图 4.1-1　蕴含的两条规则：引入（intro）与消去（应用）</figcaption>
</figure>

图 4.1-1 的左右两栏正好是这两个方向：左边 `intro h` 把 $P$ 变成假设、目标退到 $Q$；右边要么 `exact h h_p` 直接得到 $Q$，要么 `apply h` 把目标 $Q$ 退回 $P$。

## 4.1.2 三件套：`intro`、`apply`、`exact`

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  exact h hp
```

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

```lean
example (P Q : Prop) : P → Q → P := by
  intro hp _
  exact hp
```

三者的关系可以这样记：`intro` 往上下文里加东西，`apply` 把目标往后推，`exact` 收尾。**任何一条蕴含证明，都是这三个动作的排列组合。**

注意第三个例子里 `intro hp _`：`_` 表示「这个假设我不用，也别给它起名」。如果两个都起名而只用了一个，Lean 会给出 unused variable 警告——不影响正确性，但好证明不留这种警告。

## 4.1.3 把蕴含串起来

数学里常见的「传递性」在 Lean 里就是函数复合：

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R := by
  intro hp
  exact h₂ (h₁ hp)
```

用 `apply` 写会更贴近「倒推」的思路：

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (hp : P) : R := by
  apply h₂
  apply h₁
  exact hp
```

两种写法等价，选哪个取决于你脑子里是「正向推」还是「倒着推」。**倒着推通常更快**，因为它从目标出发，每步都清楚知道要什么。

再看一个带否定的例子（`¬P` 就是 `P → False`，所以它也是蕴含）：

```lean
example (P Q : Prop) (h : P → Q) : ¬Q → ¬P := by
  intro hnq hp
  exact hnq (h hp)
```

这就是「逆否命题」，但注意：这里证的是「若 `¬Q` 则 `¬P`」，方向与原命题相反，所以不需要经典逻辑。

这一段的三条证明，纸面上的走法与 Lean 的策略是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 要证「$P$ 蕴含 $R$」，先设 $P$ | `intro hp` |
| 由 $P$ 与「$P$ 蕴含 $Q$」得到 $Q$ | `h₁ hp` |
| 由 $Q$ 与「$Q$ 蕴含 $R$」得到 $R$ | `exact h₂ (h₁ hp)` |
| 倒着走：要证 $R$ 只需 $Q$，要证 $Q$ 只需 $P$ | `apply h₂`，再 `apply h₁`，最后 `exact hp` |
| 逆否：设「$Q$ 不成立」与 $P$，后者给出 $Q$，与前者冲突 | `intro hnq hp`，`exact hnq (h hp)` |

## 4.1.4 全称量词是依赖函数

`∀ n : ℕ, P n` 的证明，是一个「对每个 `n` 给出 `P n` 的证明」的函数。两条规则与蕴含完全平行（图 4.1-2）：

<figure markdown="span">
  <img src="../assets/figures/f11-forall.svg" alt="全称量词的引入与使用">
  <figcaption>图 4.1-2　全称量词：intro 取任意元素，应用则代入具体值</figcaption>
</figure>

```lean
example : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
```

引进来的 `n` 是**任意的**：你不能对它的值做任何假设。这正好对应数学里「设 $n$ 为任意自然数」。

使用一条全称命题，就是把它作用到具体值上：

```lean
example (f : ℕ → ℕ) (h : ∀ n, f n = n + 1) : f 3 = 4 := by
  rw [h]
```

`rw [h]` 会自动把 `h` 作用到 `3` 上（Lean 推断出需要的实例是 `h 3`），把 `f 3` 改写成 `3 + 1`；剩下的 `3 + 1 = 4` 是定义相等，重写会顺手用 `rfl` 收尾。

如果要把 `h` 永久特化，用 `specialize`：

```lean
example (h : ∀ n : ℕ, n + 0 = n) : 3 + 0 = 3 := by
  specialize h 3
  exact h
```

`specialize h 3` 把上下文里的 `h` 替换成 `h : 3 + 0 = 3`。它在长证明里能让目标状态更干净，但也会让你失去 `h` 的通用性——用之前想清楚。

## 4.1.5 三个常见错误

1. **`intro` 的顺序错了。** 目标是 `P → Q → R` 时，`intro hq hp` 得到的是 `hq : P`、`hp : Q`，名字和直觉不符，后面会处处别扭。
2. **对不是蕴含的目标 `intro`。** 目标是 `P ∧ Q` 时，`intro` 会报错；合取要用 `constructor`（第 4.1.15 节）。
3. **把 `∀ n, P n` 和 `P n` 搞混。** 前者是函数，后者需要先有一个具体的 `n`。看到 `unknown identifier` 时，先检查是不是漏了 `intro`。

## 4.1.6 一次完整的例子

把蕴含与全称放在一起，证一条关于单调性的小命题：若 $\forall n,\ f(n) \le g(n)$，则 $f(n) \le g(n) + 1$。

```lean
example (f g : ℕ → ℕ) (h : ∀ n, f n ≤ g n) (n : ℕ) : f n ≤ g n + 1 := by
  have h' : f n ≤ g n := h n
  omega
```

目标里有 `∀ n` 出现在假设位置，用 `h n` 把它特化；剩下的交给 `omega`。这条证明的结构值得记住：**先用 `have` 把需要的那一条从全称命题里取出来，再交给算术策略。**

| 纸面推理 | Lean 策略 |
| --- | --- |
| 题设是「对一切 $n$，$f(n) \le g(n)$」，这是一条全称命题 | 假设写作 `h : ∀ n, f n ≤ g n` |
| 取 $n$ 这一个特例，得 $f(n) \le g(n)$ | `have h' : f n ≤ g n := h n` |
| 由 $f(n) \le g(n)$ 与 $g(n) \le g(n) + 1$ 得 $f(n) \le g(n) + 1$ | `omega` |

## 4.1.7 练习

1. 证明 `example (P Q : Prop) : (P → Q) → (¬Q → ¬P)`。
2. 证明 `example (P : Prop) : P → ¬¬P`，并解释为什么反向 `¬¬P → P` 需要经典逻辑。
3. 证明 `example (f : ℕ → ℕ) (h : ∀ n, f n = n) : f 7 = 7`，分别用 `rw` 与 `specialize` 写一遍。
4. 用 `have` 把下面这条证明拆成两步：`example (f : ℕ → ℕ) (h : ∀ n, f (f n) = n) : ∀ n, f (f (f n)) = f n`。

存在命题要求你「拿出一个东西」，否定命题要求你「从假设推出矛盾」。这两件事看起来不同，实际上共享同一套骨架：给出见证，或者消灭假设。

## 4.1.8 证明存在：给出见证

要证 `∃ n, P n`，唯一的办法是拿出一个具体的 `n`，再证明 `P n`（图 4.1-3）：

<figure markdown="span">
  <img src="../assets/figures/f12-exists.svg" alt="存在量词的引入与使用">
  <figcaption>图 4.1-3　证明存在要给见证，使用存在要把见证取出来</figcaption>
</figure>

```lean
example : ∃ n : ℕ, n > 5 := by
  use 6
  norm_num
```

`use` 之后，目标从 `∃ n, n > 5` 变成 `6 > 5`。也可以直接构造这个「对」：

```lean
example : ∃ n : ℕ, n ^ 2 = 49 := ⟨7, by norm_num⟩
```

两种写法等价。`⟨7, by norm_num⟩` 揭示了存在类型的本质：它是**依赖对**，第一个分量是见证，第二个分量是「关于这个见证的证明」。

见证不一定是常数，也可以是算出来的：

```lean
example (a : ℕ) : ∃ n : ℕ, n > a := by
  use a + 1
  omega
```

## 4.1.9 使用存在：`obtain` 与 `rcases`

假设里有 `h : ∃ n, P n` 时，可以用 `obtain` 把它拆成两部分：

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by omega⟩
```

`obtain ⟨n, hn⟩ := h` 之后，上下文里多了 `n : ℕ` 与 `hn : n > 100`，而 `h` 消失。`rcases` 是同一件事的另一种写法：

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, by omega⟩
```

两者可以互换。习惯上：**`obtain` 读起来像「取出」，`rcases` 在要连续拆多个假设时更紧凑**（`rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩` 可以合并成一行）。

## 4.1.10 否定就是蕴含

`¬P` 不是新东西，它是 `P → False` 的记号（图 4.1-4）：

<figure markdown="span">
  <img src="../assets/figures/f13-neg.svg" alt="否定的定义与两种用法">
  <figcaption>图 4.1-4　¬P 展开成 P → ⊥：证明它要假设 P，使用它要提供 P</figcaption>
</figure>

```lean
example : ¬ (0 = 1) := by
  intro h
  norm_num at h
```

`intro h` 得到 `h : 0 = 1`，目标是 `False`；`norm_num at h` 发现 `h` 本身不可能，直接关闭目标。

反过来，如果手上有 `h : ¬P` 与 `hp : P`，把它们一拼就得到 `False`：

```lean
example (P : Prop) (hp : P) (hnp : ¬P) : False := hnp hp
```

这就是矛盾本身。有了 `False`，任何命题都成立（爆炸原理）；下一节用 `exfalso` 把它接到任意目标上。

## 4.1.11 `exfalso` 与反证法

当目标不是 `False`、但你手上已经有了矛盾时，用 `exfalso` 把目标换成 `False`：

```lean
example (P Q : Prop) (hp : P) (hnp : ¬P) : Q := by
  exfalso
  exact hnp hp
```

如果连矛盾都还没有，就要用反证法。`by_contra h` 假设目标的否定，并把目标变成 `False`：

```lean
example (P : Prop) : ¬¬P → P := by
  intro h
  by_contra hp
  exact h hp
```

!!! warning "反证法不是免费的"

    `by_contra` 需要经典逻辑（`Classical`），它在 Mathlib 里默认可用。但在 intuitionistic 的语境下 `¬¬P → P` 不成立。写证明时如果发现自己反复用 `by_contra`，先想想是不是把命题写反了——很多「需要反证」的题，其实直接 `intro` 更短。

## 4.1.12 把三者合起来

下面这条命题同时用到存在、否定与算术策略：**自然数没有最大值**。

```lean
example : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  intro h
  obtain ⟨N, hN⟩ := h
  have h' : N + 1 ≤ N := hN (N + 1)
  omega
```

步骤是：

1. `intro h`：假设存在这样的 `N`（因为 `¬` 是蕴含）；
2. `obtain`：把存在拆成具体的 `N` 与它的性质 `hN`；
3. `hN (N + 1)`：把全称命题用到 `N + 1` 上；
4. `omega`：从 `N + 1 ≤ N` 推出矛盾。

这几步几乎覆盖了所有「不存在……」类命题的证明模板。把上面的文字推理与 Lean 动作对上：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 设这样的最大值 $N$ 存在（否定就是蕴含） | `intro h` |
| 把 $N$ 与「所有 $n$ 都满足 $n \le N$」取出来 | `obtain ⟨N, hN⟩ := h` |
| $N + 1$ 也在「所有 $n$」之中，所以 $N + 1 \le N$ | `have h' : N + 1 ≤ N := hN (N + 1)` |
| 而 $N + 1 \le N$ 不可能 | `omega` |

## 4.1.13 练习

1. 证明 `example : ∃ n : ℕ, n ^ 2 + n = 6`（提示：`use 2`）。
2. 证明 `example : ¬ ∃ n : ℕ, n ^ 2 = 2`（提示：先 `obtain`，再对 `n` 分类讨论奇偶；用 `nlinarith` 处理算术）。
3. 证明 `example (P : Prop) : ¬(P ∧ ¬P)`。
4. 证明 `example (P Q : Prop) (h : P → Q) (hnq : ¬Q) : ¬P`，并说明它和第 4.1.3 节的逆否命题是同一条。

前面几节的联结词都是「一层」的：一个蕴含、一个全称。真实命题往往由多个联结词嵌套而成，下面这张表把它们的引入与消去一次列清。

## 4.1.14 一张表

几乎所有联结词问题都能靠这张表解决：

| 联结词 | 引入 | 消去 / 使用 |
| --- | --- | --- |
| $P \land Q$ | `constructor` | `h.1`、`h.2`，或 `cases h` |
| $P \lor Q$ | `Or.inl h`、`Or.inr h` | `cases h`（分两支） |
| $P \to Q$ | `intro h` | `apply h`，或 `h h_p` |
| $P \leftrightarrow Q$ | `constructor` | `h.mp`，或 `h.mpr` |
| $\neg P$ | `intro h` | `exact h h_p` |
| $\bot$ | （没有） | `exfalso`，或 `contradiction` |

规律很清楚：**引入用「构造」，消去用「拆解」**。合取与双向蕴含用 `constructor`，析取要指明是哪一边。

## 4.1.15 合取

证明 `P ∧ Q`，就是把两个证明打包：

```lean
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq
```

使用它，就是取分量：

```lean
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

example (P Q : Prop) (h : P ∧ Q) : P := h.1
```

`h.1` 与 `h.2` 是最常用的写法；`cases h with | intro hp hq => ...` 也能拆，但在只有两个分量时没必要。

## 4.1.16 析取

证明 `P ∨ Q` 要说明是哪一边：

```lean
example (P Q : Prop) (hp : P) : P ∨ Q := Or.inl hp

example (P Q : Prop) (hq : Q) : P ∨ Q := Or.inr hq
```

使用 `P ∨ Q` 必须**分两种情况讨论**，因为你还不知道是哪边：

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
```

`rcases h with hp | hq` 里的 `|` 就是分支。写成 `cases` 的完整形式是：

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
```

两种写法等价。**只要目标里出现析取，先想「会不会要分类讨论」；只要假设里出现析取，几乎一定要 `rcases`。**

## 4.1.17 双向蕴含

`P ↔ Q` 是一对函数：`P → Q` 与 `Q → P`。所以证明它要证两次：

```lean
theorem and_swap (P Q : Prop) : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩
```

使用它时，`h.mp` 是 `P → Q`，`h.mpr` 是 `Q → P`：

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := h.mp hp

example (P Q : Prop) (h : P ↔ Q) : Q ↔ P := ⟨h.mpr, h.mp⟩
```

`P ↔ P` 不需要证明，库里有 `Iff.rfl`：

```lean
example (P : Prop) : P ↔ P := Iff.rfl
```

!!! note "rw 也能用 ↔"

    `h : P ↔ Q` 同样可以 `rw [h]`：它会把你目标里的 `P` 换成 `Q`。这是把「等价」当成「改写规则」用，第 3.1 章的重写机制在这里直接复用。

## 4.1.18 德摩根律

把表用熟的标志，是能不看提示写出嵌套联结词的证明。以德摩根律为例：

```lean
example (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)
```

反向也需要，而且要用到「从 `False` 推出任何东西」：

```lean
example (P Q : Prop) : ¬P ∧ ¬Q → ¬(P ∨ Q) := by
  rintro ⟨hnp, hnq⟩ hpq
  rcases hpq with hp | hq
  · exact hnp hp
  · exact hnq hq
```

`rintro` 是 `intro` 与 `rcases` 的合并：它一次拆开合取假设，并把析取按分支处理。**在复杂的逻辑证明里，`rintro` 能省掉大量样板。**

德摩根律两个方向上的纸面推理，对应到策略是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 假设「$P$ 或 $Q$ 不成立」，要证「$P$ 不成立且 $Q$ 不成立」 | `intro h`，再 `constructor` 分成两个目标 |
| 若 $P$ 成立，就与「$P$ 或 $Q$」冲突 | `intro hp`，`exact h (Or.inl hp)` |
| 若 $Q$ 成立，同样冲突 | `intro hq`，`exact h (Or.inr hq)` |
| 反方向：设 $P$、$Q$ 都不成立，又设「$P$ 或 $Q$」 | `rintro ⟨hnp, hnq⟩ hpq`，一次拆开合取、引入析取 |
| 分两种情况，各与对应的否定冲突 | `rcases` 把 `hpq` 拆成两支，分别 `exact hnp hp`、`exact hnq hq` |

## 4.1.19 `tauto`

如果一条命题是**纯命题逻辑的重言式**（只涉及 `∧ ∨ → ¬ ↔`，不含具体数学内容），`tauto` 通常一步解决：

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

它不管量词，也不管算术。**先手写，卡住了再试 `tauto`**——直接依赖它学不到东西，但在大证明里收拾边角目标很省事。

## 4.1.20 练习

1. 证明 `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`，再试着用 `tauto` 证一遍。
2. 证明 `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`。
3. 证明 `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`，并说明哪一步用到了经典逻辑。
4. 证明 `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`，这条与第 4.1.18 节的德摩根律方向相反，注意区别。

联结词与量词都齐了，接下来就是第一次完整的分析证明：它不需要新工具，只需要把前面各节的东西按正确顺序摆好——定义、intro、见证、算术。

## 4.1.21 定义

实数序列 $(a_n)$ 收敛到 $L$，定义为：任给精度 $\varepsilon > 0$，都能找到一个起点 $N$，使得从 $N$ 之后的所有项都落在 $L$ 的 $\varepsilon$ 邻域里。图 4.1-5 把这三步画了出来。

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="ε-N 收敛定义的三步">
  <figcaption>图 4.1-5　ε-N 定义的三步：任给精度、找到起点、之后都靠近</figcaption>
</figure>

用公式写就是：

$$
\forall \varepsilon > 0,\ \exists N,\ \forall n \ge N,\ |a_n - L| < \varepsilon
$$

翻成 Lean 只需要把每个符号换成对应结构：

```lean
import Mathlib

def TendsTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε
```

对照第 2.1 章的词典：`∀` 是 `intro`，`∃` 是 `use`，`∀ n ≥ N` 是再一次 `intro n hn`。**定义写得对，证明的骨架就已经确定了一半。**

## 4.1.22 最简单的例子：常数列

```lean
example (c : ℝ) : TendsTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simpa using hε
```

三步对应定义的三层：

1. `intro ε hε`：取任意精度；
2. `⟨0, ...⟩`：起点取 `0` 就够，因为常数项到 `c` 的距离恒为 `0`；
3. `simpa`：把 `|c - c| < ε` 化简成 `0 < ε`，正好是假设。

这个例子的价值不在数学，而在于让你确认：**定义里的每个量词，在证明里都有固定的对应动作。** 摊成两栏就是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 任给精度 $\varepsilon > 0$ | `intro ε hε` |
| 存在一个起点：这里取 $N = 0$ 就够 | `refine ⟨0, fun n _ => ?_⟩` 给出见证，留下待证部分 |
| 起点之后每一项都满足 $\lvert c - c \rvert = 0 < \varepsilon$ | `simpa using hε` |

## 4.1.23 一个真正需要计算的例子

证 $a_n = \dfrac{1}{n+1}$ 收敛到 $0$：

```lean
example : TendsTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN' : 1 / ε < (n : ℝ) + 1 := by linarith
  have hmul : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN'
  push_cast
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  nlinarith [hmul]
```

难点全在「找 $N$」这一步，而 Lean 并不会帮你猜 $N$。策略是**先在纸上解出 $N$，再让 Lean 验证**：

1. 要 $\dfrac{1}{n+1} < \varepsilon$，等价于 $n + 1 > \dfrac{1}{\varepsilon}$；
2. 于是取 $N$ 为大于 $\dfrac{1}{\varepsilon}$ 的某个自然数，这个 $N$ 由 `exists_nat_gt` 提供；
3. 剩下的全是不等式变形，交给 `linarith` 与 `nlinarith`。

`exists_nat_gt` 是阿基米德性质的 Lean 形式：**任意实数都可以被某个自然数超过**。分析证明里几乎每一次「取足够大的 $N$」都用它。

上面这条证明的纸面推理与 Lean 动作对照：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 任给精度 $\varepsilon > 0$ | `intro ε hε` |
| 取一个大于 $\dfrac{1}{\varepsilon}$ 的自然数作起点 | `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)` |
| 固定 $n \ge N$，只需证 $\dfrac{1}{n+1} < \varepsilon$ | `refine ⟨N, fun n hn => ?_⟩` |
| 由 $n \ge N$ 得 $n + 1 > \dfrac{1}{\varepsilon}$ | `exact_mod_cast hn` 得 `hn'`，再用 `linarith` 得 `hN'` |
| 两边乘 $\varepsilon (n+1) > 0$，化成 $1 < (n+1)\varepsilon$ | `(div_lt_iff₀ hε).mp hN'` |
| 于是 $\dfrac{1}{n+1} < \varepsilon$，正是目标 | `push_cast`、`rw [sub_zero, abs_of_pos …]`、`rw [div_lt_iff₀ hpos]`，最后 `nlinarith [hmul]` |

## 4.1.24 极限可以相加

定义对了，定理就只是套路。下面证明两个收敛序列之和收敛：

```lean
theorem TendsTo.add {a b : ℕ → ℝ} {L M : ℝ}
    (ha : TendsTo a L) (hb : TendsTo b M) :
    TendsTo (fun n => a n + b n) (L + M) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : |a n - L| < ε / 2 :=
    hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : |b n - M| < ε / 2 :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  calc
    |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by
      rw [show a n + b n - (L + M) = (a n - L) + (b n - M) from by ring]
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
```

这条证明里出现了本章之后会反复用到的三个技巧：

- **对半分**：把 $\varepsilon$ 拆成 $\varepsilon/2 + \varepsilon/2$，让两个序列各自负责一半；
- **取两个起点的较大者**：`max N₁ N₂`，这样两边的不等式同时成立；
- **三角不等式**：`abs_add`，把「和的误差」拆成「误差之和」。

这三步是分析证明的标准动作。把它们记熟，比记住任何一条具体定理都有用。纸面与 Lean 的对应如下：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 对 $\varepsilon/2$ 分别用 $a$、$b$ 的收敛性 | `have hε2 : 0 < ε / 2`，再 `ha (ε / 2) hε2`、`hb (ε / 2) hε2` 各得一个起点 |
| 起点取两者较大者，两条不等式同时成立 | `refine ⟨max N₁ N₂, fun n hn => ?_⟩`，用 `le_max_left`、`le_max_right` 把 $n \ge \max(N_1, N_2)$ 传下去 |
| 把和的误差拆成误差之和（三角不等式） | `abs_add_le _ _` |
| 把两个 $\varepsilon/2$ 加起来，得 $\varepsilon$ | `linarith`，最后 `ring` 收尾 |

## 4.1.25 与 Mathlib 的接口

Mathlib 里的收敛用滤子写：

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

对序列，`Filter.Tendsto a atTop (𝓝 L)` 与我们的 `TendsTo a L` 等价。写成滤子形式的好处是同一套定义可以覆盖连续、可微、积分等所有极限概念；坏处是初学者看不出 $\varepsilon$ 与 $N$ 在哪。**本书先用 $\varepsilon$-$N$ 建立直觉，之后转到 Mathlib 时，你会知道那些滤子背后具体是什么。**

## 4.1.26 这一节为什么放在本部分的最后

因为它把前面所有内容都用了一遍：

| 用到的内容 | 出现位置 |
| --- | --- |
| 定义与类型（第 1.2 章） | `def TendsTo` |
| 蕴含与全称（第 4.1.1–4.1.7 节） | `intro ε hε`、`intro n hn` |
| 存在（第 4.1.8–4.1.13 节） | `refine ⟨N, ...⟩`、`obtain` |
| 重写与算术（第 3.1 章） | `rw`、`linarith`、`nlinarith` |
| 不等式与绝对值 | `abs_add_le`、`div_lt_iff₀` |

如果你能独立写完第 4.1.23 与 4.1.24 节，就已经具备读 *Mathematics in Lean* 后半部分与 Mathlib 分析目录的能力。

## 4.1.27 练习

1. 证明 $a_n = \dfrac{1}{(n+1)^2}$ 收敛到 $0$（提示：分母更大，可以放缩到 $\dfrac{1}{n+1}$）。
2. 证明 `TendsTo` 对常数倍封闭：若 $a_n \to L$，则 $c \cdot a_n \to cL$。
3. 证明 $a_n = \dfrac{n}{n+1}$ 收敛到 $1$（提示：先算 $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$）。
4. 用 `#check` 找出 Mathlib 中序列极限的四则运算定理，比较它们与第 4.1.24 节的证明思路。
