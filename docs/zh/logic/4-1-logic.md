# 4.1 蕴含与全称量词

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

图 4.1-1 的左右两栏正好是两个方向：

- 左边「引入」：`intro h` 把 $P$ 变成假设，目标退到 $Q$；
- 右边「消去」第一条路：`exact h h_p` 把 `h` 作用到 `h_p` 上，一步得到 $Q$；
- 右边「消去」第二条路：`apply h` 把目标 $Q$ 退回 $P$，再单独证 $P$。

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

三者的关系可以这样记：

- `intro` 往上下文里加东西，对应第三个例子里的 `intro hp _`；
- `apply` 把目标往后推，对应第二个例子里把 $Q$ 换成 $P$；
- `exact` 收尾，对应第一个例子一句 `exact h hp`。

**任何一条蕴含证明，都是这三个动作的排列组合。**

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

- 左边「引入」：`intro n` 拿到一个任取的 `n`，目标退成 `P n`；
- 右边「使用」：`h a` 把全称命题用到具体的 `a` 上，得到 `P a`；
- `specialize h a` 是同一件事，但它把上下文里的 `h` 就地换成 `P a`。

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

这一行里其实有两件事：

- `rw [h]` 自动把 `h` 作用到 `3` 上（Lean 推断出需要的实例是 `h 3`），`f 3` 于是变成 `3 + 1`；
- 剩下的 `3 + 1 = 4` 是定义相等，重写会顺手用 `rfl` 收尾。

如果要把 `h` 永久特化，用 `specialize`：

```lean
example (h : ∀ n : ℕ, n + 0 = n) : 3 + 0 = 3 := by
  specialize h 3
  exact h
```

这一步的收益与代价要一起看：

- 收益：`specialize h 3` 把上下文里的 `h` 就地换成 `h : 3 + 0 = 3`，长证明里的目标状态更干净；
- 代价：`h` 的通用性没了，后面再要用别的取值就得重新引入——用之前想清楚。

## 4.1.5 三个常见错误

1. **`intro` 的顺序错了。** 目标是 `P → Q → R` 时，`intro hq hp` 得到的是 `hq : P`、`hp : Q`，名字和直觉不符，后面会处处别扭。
2. **对不是蕴含的目标 `intro`。** 目标是 `P ∧ Q` 时，`intro` 会报错；合取要用 `constructor`（第 4.3.2 节）。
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

蕴含与全称覆盖了「若……则……」与「对任意……」两件事，数学里另外两个高频结构是「存在」与「不成立」，第 4.2 章把它们也拆开：给出见证，或者从假设推出矛盾。
