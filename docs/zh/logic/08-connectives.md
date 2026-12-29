# 4.2 联结词与序列

第 4.1 章一次只处理一个量词，这一章把合取、析取、双向蕴含叠起来用，最后用它们写完序列收敛的证明。

## 4.2.1 一张表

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

## 4.2.2 合取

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

## 4.2.3 析取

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

## 4.2.4 双向蕴含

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

    `h : P ↔ Q` 同样可以 `rw [h]`：它会把你目标里的 `P` 换成 `Q`。这是把「等价」当成「改写规则」用，第 3.2 章的重写机制在这里直接复用。

## 4.2.5 德摩根律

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

## 4.2.6 `tauto`

如果一条命题是**纯命题逻辑的重言式**（只涉及 `∧ ∨ → ¬ ↔`，不含具体数学内容），`tauto` 通常一步解决：

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

它不管量词，也不管算术。**先手写，卡住了再试 `tauto`**——直接依赖它学不到东西，但在大证明里收拾边角目标很省事。

## 4.2.7 练习

1. 证明 `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`，再试着用 `tauto` 证一遍。
2. 证明 `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`。
3. 证明 `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`，并说明哪一步用到了经典逻辑。
4. 证明 `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`，这条与第 4.2.5 节的德摩根律方向相反，注意区别。

联结词与量词都齐了，接下来就是第一次完整的分析证明：它不需要新工具，只需要把前面各节的东西按正确顺序摆好——定义、intro、见证、算术。

## 4.2.8 定义

实数序列 $(a_n)$ 收敛到 $L$，定义为：任给精度 $\varepsilon > 0$，都能找到一个起点 $N$，使得从 $N$ 之后的所有项都落在 $L$ 的 $\varepsilon$ 邻域里。图 4.2-1 把这三步画了出来。

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="ε-N 收敛定义的三步">
  <figcaption>图 4.2-1　ε-N 定义的三步：任给精度、找到起点、之后都靠近</figcaption>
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

## 4.2.9 最简单的例子：常数列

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

## 4.2.10 一个真正需要计算的例子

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

## 4.2.11 极限可以相加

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

## 4.2.12 与 Mathlib 的接口

Mathlib 里的收敛用滤子写：

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

对序列，`Filter.Tendsto a atTop (𝓝 L)` 与我们的 `TendsTo a L` 等价。写成滤子形式的好处是同一套定义可以覆盖连续、可微、积分等所有极限概念；坏处是初学者看不出 $\varepsilon$ 与 $N$ 在哪。**本书先用 $\varepsilon$-$N$ 建立直觉，之后转到 Mathlib 时，你会知道那些滤子背后具体是什么。**

## 4.2.13 这一节为什么放在本部分的最后

因为它把前面所有内容都用了一遍：

| 用到的内容 | 出现位置 |
| --- | --- |
| 定义与类型（第 1.2 章） | `def TendsTo` |
| 蕴含与全称（第 4.1.1–4.1.7 节） | `intro ε hε`、`intro n hn` |
| 存在（第 4.1.8–4.1.13 节） | `refine ⟨N, ...⟩`、`obtain` |
| 重写与算术（第 3.2 章） | `rw`、`linarith`、`nlinarith` |
| 不等式与绝对值 | `abs_add_le`、`div_lt_iff₀` |

如果你能独立写完第 4.2.10 与 4.2.11 节，就已经具备读 *Mathematics in Lean* 后半部分与 Mathlib 分析目录的能力。

## 4.2.14 练习

1. 证明 $a_n = \dfrac{1}{(n+1)^2}$ 收敛到 $0$（提示：分母更大，可以放缩到 $\dfrac{1}{n+1}$）。
2. 证明 `TendsTo` 对常数倍封闭：若 $a_n \to L$，则 $c \cdot a_n \to cL$。
3. 证明 $a_n = \dfrac{n}{n+1}$ 收敛到 $1$（提示：先算 $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$）。
4. 用 `#check` 找出 Mathlib 中序列极限的四则运算定理，比较它们与第 4.2.11 节的证明思路。
