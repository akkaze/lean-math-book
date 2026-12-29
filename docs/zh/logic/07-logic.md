# 4.1 逻辑与量词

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
2. **对不是蕴含的目标 `intro`。** 目标是 `P ∧ Q` 时，`intro` 会报错；合取要用 `constructor`（第 4.2.2 节）。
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

前面几节的联结词都是「一层」的：一个蕴含、一个全称。真实命题往往由多个联结词嵌套而成，第 4.2 章用一张表把它们的引入与消去一次列清。
