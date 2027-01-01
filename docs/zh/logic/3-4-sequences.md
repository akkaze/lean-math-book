# 3.4 序列与收敛

第 3.3 章把联结词一层层叠了起来，这一章用它们写第一次完整的分析证明：实数序列的 ε-N 收敛。

## 3.4.1 定义

先说人话：$a_n$ 收敛到 $L$，就是**要多近就能多近，只要 $n$ 足够大**。

- 要求误差不超过 $0.01$？总能找到一个起点，过了它就一直这么近；
- 改成 $0.0001$ 也一样，只是起点要往后挪；
- 所有精度都做得到，才叫收敛。

正式定义写成一句话：实数序列 $(a_n)$ 收敛到 $L$，指任给精度 $\varepsilon > 0$，都能找到一个起点 $N$，使得从 $N$ 之后的所有项都落在 $L$ 的 $\varepsilon$ 邻域里。

这里的 $\varepsilon$ 读作「艾普西龙」（epsilon），指「允许的最大误差」；$N$ 是项数，念成「从第 $N$ 项起」。$L$ 的 $\varepsilon$ 邻域就是离 $L$ 不到 $\varepsilon$ 的那一段，即满足 $|a_n - L| < \varepsilon$ 的项。

图 3.4-1 把这三步画了出来。

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="ε-N 收敛定义的三步">
  <figcaption>图 3.4-1　ε-N 定义的三步：任给精度、找到起点、之后都靠近</figcaption>
</figure>

- 任给精度：$\varepsilon > 0$ 是对方给的条件，你无权选择；
- 找到起点：$N$ 要由 $\varepsilon$ 算出来，这是证明里真正的工作量；
- 之后都靠近：$n \ge N$ 的每一项都必须满足 $|a_n - L| < \varepsilon$。

用公式写就是：

$$
\forall \varepsilon > 0,\ \exists N,\ \forall n \ge N,\ |a_n - L| < \varepsilon
$$

对应到 Lean，就是一行定义：

```lean
import Mathlib

def TendsTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε
```

对照第 1.3 章的词典，每个符号都对应一个固定动作：

- `∀ ε > 0` → `intro ε hε`；
- `∃ N` → `use`，或用 `refine ⟨N, ...⟩` 直接给见证；
- `∀ n ≥ N` → 再一次 `intro n hn`。

**定义写得对，证明的骨架就已经确定了一半。**

## 3.4.2 最简单的例子：常数列

```lean
example (c : ℝ) : TendsTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simpa using hε
```

三步对应定义的三层：

1. `intro ε hε`：取任意精度；
2. `⟨0, ...⟩`：起点取 `0` 就够，因为常数项到 `c` 的距离恒为 `0`；里面 `fun n _ => ?_` 的 `_` 表示「用不到 $n \ge 0$ 这个条件」，常数项确实用不到；
3. `simpa`：把 `|c - c| < ε` 化简成 `0 < ε`，正好是假设。

这个例子的价值不在数学，而在于让你确认：**定义里的每个量词，在证明里都有固定的对应动作。** 摊成两栏就是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 任给精度 $\varepsilon > 0$ | `intro ε hε` |
| 存在一个起点：这里取 $N = 0$ 就够 | `refine ⟨0, fun n _ => ?_⟩` 给出见证，留下待证部分 |
| 起点之后每一项都满足 $\lvert c - c \rvert = 0 < \varepsilon$ | `simpa using hε` |

## 3.4.3 一个真正需要计算的例子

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

先拿具体数字走一遍：要 $\dfrac{1}{n+1} < 0.01$，就是 $n + 1 > 100$，取 $N = 100$ 就够；要 $0.001$，就取 $N = 1000$。精度每缩小十倍，起点大致往后挪十倍——这就是「$N$ 由 $\varepsilon$ 算出来」的字面意思。把 $0.01$ 换成一般的 $\varepsilon$，同样的解法说明 $N$ 该取「大于 $1/\varepsilon$ 的某个自然数」。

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

## 3.4.4 极限可以相加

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
- **三角不等式**：`abs_add_le` 就是高中的 $\lvert x + y \rvert \le \lvert x \rvert + \lvert y \rvert$，把「和的误差」拆成「误差之和」。

这三步是分析证明的标准动作。把它们记熟，比记住任何一条具体定理都有用。纸面与 Lean 的对应如下：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 对 $\varepsilon/2$ 分别用 $a$、$b$ 的收敛性 | `have hε2 : 0 < ε / 2`，再 `ha (ε / 2) hε2`、`hb (ε / 2) hε2` 各得一个起点 |
| 起点取两者较大者，两条不等式同时成立 | `refine ⟨max N₁ N₂, fun n hn => ?_⟩`，用 `le_max_left`、`le_max_right` 把 $n \ge \max(N_1, N_2)$ 传下去 |
| 把和的误差拆成误差之和（三角不等式） | `abs_add_le _ _` |
| 把两个 $\varepsilon/2$ 加起来，得 $\varepsilon$ | `linarith`，最后 `ring` 收尾 |

## 3.4.5 与 Mathlib 的接口

Mathlib 里的收敛用滤子写：

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

对序列，`Filter.Tendsto a atTop (𝓝 L)` 与我们的 `TendsTo a L` 等价。

- **好处**：同一套定义可以覆盖连续、可微、积分等所有极限概念；
- **坏处**：初学者看不出 $\varepsilon$ 与 $N$ 在哪。

**本书先用 $\varepsilon$-$N$ 建立直觉，之后转到 Mathlib 时，你会知道那些滤子背后具体是什么。**

## 3.4.6 这一节为什么放在本部分的最后

因为它把前面所有内容都用了一遍：

| 用到的内容 | 出现位置 |
| --- | --- |
| 定义与类型（第 1.2 章） | `def TendsTo` |
| 蕴含与全称（第 3.1.1–3.1.7 节） | `intro ε hε`、`intro n hn` |
| 存在（第 3.2.1–3.2.6 节） | `refine ⟨N, ...⟩`、`obtain` |
| 重写与算术（第 2.2 章） | `rw`、`linarith`、`nlinarith` |
| 不等式与绝对值 | `abs_add_le`、`div_lt_iff₀` |

如果你能独立写完第 3.4.3 与 3.4.4 节，就已经具备读 *Mathematics in Lean* 后半部分与 Mathlib 分析目录的能力。

## 3.4.7 练习

1. 证明 $a_n = \dfrac{1}{(n+1)^2}$ 收敛到 $0$（提示：分母更大，可以放缩到 $\dfrac{1}{n+1}$）。
2. 证明 `TendsTo` 对常数倍封闭：若 $a_n \to L$，则 $c \cdot a_n \to cL$。
3. 证明 $a_n = \dfrac{n}{n+1}$ 收敛到 $1$（提示：先算 $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$）。
4. 用 `#check` 找出 Mathlib 中序列极限的四则运算定理，比较它们与第 3.4.4 节的证明思路。
