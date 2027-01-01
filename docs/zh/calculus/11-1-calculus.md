# 11.1 导数与微分

3.4.1 节起用 ε 与 N 把「靠近」写成一串不等式，第 10.1 章又把那串不等式抽象成了邻域。

这一章回到最初的那个商：$\tfrac{f(a+h)-f(a)}{h}$。导数就是它在 $h \to 0$ 时的极限，微分则是这个极限给出的线性近似。

本地只有核心库：`Real`、`HasDerivAt`、`Tendsto`、`Filter` 一个都没有（实测 unknown identifier）。所以本章在 `Rat` 上自建 ε-δ 版本的导数，定理照样证得出来；需要 Mathlib 的部分只做纸面对照，并写出对应的名字。

三句话先记住：

- 导数是差商的极限：$\forall \varepsilon>0,\ \exists \delta>0,\ 0<|h|<\delta \Rightarrow \left|\tfrac{f(x+h)-f(x)}{h}-f'(x)\right|<\varepsilon$；
- 微分是把 $f(x+h)$ 换成 $f(x)+f'(x)h$，余项比 $h$ 更快趋于零；
- 中值定理把「导数的符号」翻译成「函数的增减」，它的证明要用完备性，本章只在纸面上做。

## 11.1.1 差商与导数

先从高中画过的割线说起。$f(x)=x^2$ 上取 $P=(3,9)$ 与 $Q=(3+h,(3+h)^2)$，两点连线的斜率是

$$
\frac{(3+h)^2-9}{h}=\frac{6h+h^2}{h}=6+h
$$

$h=1$ 时斜率是 $7$，$h=0.1$ 时是 $6.1$，$h=0.001$ 时是 $6.001$：$h$ 越小，这条线越接近一条斜率为 $6$ 的直线。

- 这个斜率叫差商，含义是「$x$ 从 $3$ 走到 $3+h$，平均每单位 $x$ 让 $f$ 涨多少」；
- $h\to 0$ 时割线落到的那条直线叫切线，它的斜率 $6$ 就是 $f$ 在 $x=3$ 处的导数；
- 「一串数最终停在某个数附近」就是极限的全部内容，没人需要说出 $h$ 具体等于几。

导数把「一点处的变化率」写成极限：固定 $a$，让增量 $h$ 趋于零。

$$
f'(a) = \lim_{h \to 0} \frac{f(a+h)-f(a)}{h}
$$

分子是函数的增量，分母是自变量的增量，商的含义是「每单位自变量换来多少函数值」。这个商叫差商，它只用到四则运算，所以在 `Rat` 上就能写下。

要把「极限」落进 Lean，只需把 3.4.1 节的 ε-N 语句换成 ε-δ：把序列的下标 $n$ 换成有理数 $h$，把 $n \ge N$ 换成 $0 < |h| < \delta$。

差商有极限时，就说 $f$ 在 $a$ 处可微，并把这个极限记作 $f'(a)$；写不出极限就是不可微，$|x|$ 在 $0$ 处正是这种情形。

```lean
namespace Deriv

-- 差商
def slope (f : Rat → Rat) (a h : Rat) : Rat := (f (a + h) - f a) / h

-- 可导：差商的 ε-δ 极限
def HasDerivAt (f : Rat → Rat) (f' x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h ≠ 0 → h.abs < δ → (slope f x h - f').abs < ε

theorem hasDerivAt_const (c x : Rat) : HasDerivAt (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ _ => ?_⟩
  have h0 : slope (fun _ => c) x h - 0 = 0 := by
    rw [slope, Rat.sub_self]
    simp only [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.div_def,
      Rat.zero_mul]
  rw [h0, Rat.abs_zero]
  exact hε

theorem hasDerivAt_id (x : Rat) : HasDerivAt (fun y => y) 1 x := by
  intro ε hε
  refine ⟨1, by decide, fun h hh _ => ?_⟩
  have h0 : slope (fun y => y) x h - 1 = 0 := by
    rw [slope, Rat.add_comm x h, Rat.add_sub_cancel, Rat.div_def,
      Rat.mul_inv_cancel h hh, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact hε
```

- `slope f a h` 就是 $\tfrac{f(a+h)-f(a)}{h}$；单独起名字是为了后面反复引用，而不是每次都摊开写。
- `HasDerivAt f f' x` 说「$h$ 足够小时，差商与 $f'$ 相差小于 $\varepsilon$」，量词顺序与 3.4.1 节的收敛定义逐字对应。
- 常数函数的差商恒为 $0$，恒等函数的差商恒为 $1$：两条证明都只是把商化简成常数，再用 `Rat.abs_zero` 收尾。
- `h ≠ 0` 不能省：核心库把 $1/0$ 定义成 $0$，若允许 $h=0$，定义会被这一点的人为取值污染。

导数若存在就唯一：两串 ε-δ 语句压住的是同一个差商，只能压出同一个值。

$$
\left|f' - g'\right| \le \left|f' - q\right| + \left|q - g'\right| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon
$$

要把这条纸面推理搬进 Lean，先得补核心库缺的几件小工具：序的传递、绝对值的上下界、以及「两条不等式相加」。

```lean
-- 补丁：序传递与绝对值界

theorem lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun h => h1.2 (Rat.le_trans h2 h)⟩

theorem lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h2 ⊢
  exact ⟨Rat.le_trans h1 h2.1, fun h => h2.2 (Rat.le_trans h h1)⟩

theorem le_abs (x : Rat) : x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_refl
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_trans h (by simpa using Rat.neg_le_neg h)

theorem neg_le_abs (x : Rat) : -x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (by simpa using Rat.neg_le_neg h) h
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_refl

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hx := le_abs x
  have hy := le_abs y
  have hnx := neg_le_abs x
  have hny := neg_le_abs y
  rcases Rat.le_total (a := 0) (b := x + y) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hy)
      (Rat.add_le_add_right.mpr hx)
  · rw [Rat.abs_of_nonpos h, Rat.neg_add]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hny)
      (Rat.add_le_add_right.mpr hnx)

theorem neg_lt_of_abs_lt {x ε : Rat} (hε : 0 < ε) (h : x.abs < ε) : -ε < x := by
  rw [Rat.abs] at h
  split at h
  · rename_i hx
    have h1 : -ε < 0 := by
      rw [Rat.neg_lt_iff, Rat.neg_zero]
      exact hε
    exact lt_of_lt_of_le h1 hx
  · have h1 : -x < -(-ε) := by
      rwa [Rat.neg_neg]
    exact Rat.neg_lt_neg_iff.mp h1
```

- `lt_of_lt_of_le` 与 `lt_of_le_of_lt` 是补丁：核心库有 `Rat.le_trans`，却没有「小于接小于等于」的传递，只能借 `Rat.lt_iff_le_and_not_ge` 拆成两条不等式再拼。
- `abs_add_le` 就是三角不等式，写法与 10.1.1 节完全一样：按 $x+y$ 的符号分两支，用 `Rat.abs_of_nonneg`、`Rat.abs_of_nonpos` 收拾。
- `neg_lt_of_abs_lt` 把 $|x|<\varepsilon$ 翻译成 $-\varepsilon<x$：正支要先用 $0<\varepsilon$ 造出 $-\varepsilon<0$，负支要 `Rat.neg_neg` 与 `Rat.neg_lt_neg_iff` 对齐符号。
- 这几条都不是「数学内容」，而是把核心库缺的算术补齐；Mathlib 里它们分别叫 `lt_of_lt_of_le`、`abs_add`、`abs_lt`。

```lean
-- 补丁：两条「加一加」的合成

theorem add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  lt_of_lt_of_le (Rat.add_lt_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem add_lt_add_of_lt_of_lt {a b c d : Rat} (h1 : a < b) (h2 : c < d) :
    a + c < b + d :=
  add_lt_add_of_lt_of_le h1 (Rat.le_of_lt h2)
```

- `add_lt_add_of_lt_of_le` 是「小于 + 小于等于 = 小于」：先把右边那项加到两边，再用一次 `lt_of_lt_of_le` 接上。
- `add_lt_add_of_lt_of_lt` 是它的全严格版本，`Rat.le_of_lt` 一行转过去即可。
- 核心库没有 `add_lt_add`，所以「两个 ε/2 加起来」这件事必须自己拼一次。

还差三件：$2 = 1+1$ 的分解、对半、以及「两个数里较小者」。它们都是为了把 $\varepsilon$ 分成两份、把两个 $\delta$ 收成一个。

```lean
-- 补丁：2 的分解、对半、较小者与重排

theorem two_eq : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1

theorem two_mul (x : Rat) : (2 : Rat) * x = x + x := by
  rw [two_eq, Rat.add_mul, Rat.one_mul]

theorem half_pos {ε : Rat} (hε : 0 < ε) : 0 < ε / 2 := by
  rw [Rat.lt_div_iff (by decide : (0 : Rat) < 2), Rat.zero_mul]
  exact hε

theorem half_add_half (ε : Rat) : ε / 2 + ε / 2 = ε := by
  rw [Rat.div_def, ← Rat.add_mul]
  rw [show ε + ε = ε * 2 from by rw [two_eq, Rat.mul_add, Rat.mul_one]]
  rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]

theorem half_lt_self {δ : Rat} (hδ : 0 < δ) : δ / 2 < δ := by
  rw [Rat.div_lt_iff (by decide : (0 : Rat) < 2), Rat.mul_comm δ 2, two_mul]
  have h' : δ + 0 < δ + δ :=
    (Rat.add_lt_add_left (c := δ) (a := 0) (b := δ)).mpr hδ
  rwa [Rat.add_zero] at h'

theorem sub_add_sub_cancel (a b c : Rat) : (a - b) + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
  rw [show -b + (b + -c) = -c from by
    rw [← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]]

theorem add_sub_self (p q : Rat) : p + q - p = q := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc]
  rw [Rat.add_comm q (-p), ← Rat.add_assoc p (-p) q, Rat.add_neg_cancel,
    Rat.zero_add]

def minRat (a b : Rat) : Rat := if a ≤ b then a else b

theorem minRat_le_left (a b : Rat) : minRat a b ≤ a := by
  unfold minRat
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem minRat_le_right (a b : Rat) : minRat a b ≤ b := by
  unfold minRat
  split
  · rename_i h
    exact h
  · exact Rat.le_refl

theorem minRat_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < minRat a b := by
  unfold minRat
  split
  · exact ha
  · exact hb
```

- `two_eq` 用 `Rat.natCast_add` 得到 $2 = 1+1$：`2` 是 Nat 字面量，核心库不给这条分解，`decide` 也判不出来。
- `half_add_half` 是 $\tfrac{\varepsilon}{2}+\tfrac{\varepsilon}{2}=\varepsilon$：先 `Rat.div_def` 把除法拆成乘逆元，再用 `Rat.add_mul` 提出公因子。
- `minRat` 与 10.1.2 节取较小半径的那三个引理同源：合取两个「足够小」的 $\delta$ 时，总取较小的那个。
- `sub_add_sub_cancel` 与 `add_sub_self` 是两条重排：核心库没有 `ring`，`ac_rfl` 也只认加法不认减法，所以 $(a-b)+(b-c)=a-c$ 这类等式要手工 `rw` 出来。

有了这些工具，唯一性就是一次三角不等式。

```lean
-- 导数唯一：同一个函数在同一点的两个导数相等
theorem deriv_unique {f : Rat → Rat} {f' g' x : Rat}
    (h1 : HasDerivAt f f' x) (h2 : HasDerivAt f g' x) : f' = g' := by
  have key : ∀ ε, 0 < ε → (f' - g').abs < ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, h1'⟩ := h1 (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, h2'⟩ := h2 (ε / 2) (half_pos hε)
    have hd : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
    have hpos : 0 < minRat δ1 δ2 / 2 := half_pos hd
    have hne : minRat δ1 δ2 / 2 ≠ 0 := Rat.ne_of_gt hpos
    have hlt : minRat δ1 δ2 / 2 < minRat δ1 δ2 := half_lt_self hd
    have habs : (minRat δ1 δ2 / 2).abs = minRat δ1 δ2 / 2 :=
      Rat.abs_of_nonneg (Rat.le_of_lt hpos)
    have ha := h1' _ hne (by
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_left δ1 δ2))
    have hb := h2' _ hne (by
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_right δ1 δ2))
    have hlow : (f' - slope f x (minRat δ1 δ2 / 2)).abs < ε / 2 := by
      rw [← Rat.neg_sub (slope f x (minRat δ1 δ2 / 2)) f', Rat.abs_neg]
      exact ha
    have hsum : (f' - slope f x (minRat δ1 δ2 / 2)).abs
        + (slope f x (minRat δ1 δ2 / 2) - g').abs < ε := by
      have h := add_lt_add_of_lt_of_lt hlow hb
      rwa [half_add_half ε] at h
    have hle : (f' - g').abs ≤ (f' - slope f x (minRat δ1 δ2 / 2)).abs
        + (slope f x (minRat δ1 δ2 / 2) - g').abs := by
      rw [← sub_add_sub_cancel f' (slope f x (minRat δ1 δ2 / 2)) g']
      exact abs_add_le _ _
    exact lt_of_le_of_lt hle hsum
  have h0 : f' - g' = 0 := by
    have hle : (f' - g').abs ≤ 0 := by
      rw [← Rat.not_lt]
      intro hpos
      exact Rat.lt_irrefl (a := (f' - g').abs) (key _ hpos)
    rw [← Rat.abs_eq_zero_iff]
    exact Rat.le_antisymm hle Rat.abs_nonneg
  have hfin : f' - g' + g' = 0 + g' := by rw [h0]
  rwa [Rat.sub_add_cancel, Rat.zero_add] at hfin
```

- 见证取 $\delta=\min(\delta_1,\delta_2)/2$：它同时小于两个 $\delta$，又严格为正，这样两个导数假设能用在同一个 $h$ 上。
- `ha` 与 `hb` 把 $|f'-q|$ 换成 $|q-f'|$ 再用假设：`Rat.neg_sub` 加 `Rat.abs_neg` 只做符号搬家。
- `hle` 一步用 `sub_add_sub_cancel` 把 $f'-g'$ 拆成两段，`abs_add_le` 给出三角不等式；`hsum` 用 `add_lt_add_of_lt_of_lt` 与 `half_add_half` 收成 $\varepsilon$。
- 结尾由「对任意 $\varepsilon>0$ 都有 $|f'-g'|<\varepsilon$」推 $f'=g'$：`Rat.not_lt` 把结论换成反证，取 $\varepsilon=|f'-g'|$ 就与 `Rat.lt_irrefl` 撞车。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 差商 = 增量之比 | `def slope f a h := (f (a + h) - f a) / h` |
| 导数 = 差商的极限 | `HasDerivAt`，$\forall \varepsilon\,\exists \delta$，`h ≠ 0` 进定义 |
| $c$ 的导数为 $0$ | `hasDerivAt_const`，`Rat.sub_self` 加 `Rat.abs_zero` |
| $x$ 的导数为 $1$ | `hasDerivAt_id`，`Rat.mul_inv_cancel` |
| 导数唯一 | 三角不等式 + 对半，见 `deriv_unique` |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 差商 | `slope f a b`，另有 `dslope` |
| 可导 | `HasDerivAt f f' x` |
| 导函数 | `deriv f` |
| $h \to 0$ 的极限 | `Tendsto (slope f a) (𝓝[≠] a) (𝓝 f')` |
| 上面这条的等价形式 | `hasDerivAt_iff_tendsto_slope` 一类 |

## 11.1.2 求导法则

求导法则的作用是把复杂表达式的导数化归成简单表达式的导数。这一节按「线性、乘积、商、复合」的顺序给出四条，并把其中能落地的两条证掉。

线性有两条：和与常数倍。

$$
(f+g)'(x) = f'(x) + g'(x), \qquad (c\,f)'(x) = c\,f'(x)
$$

证明的骨架都一样：先把差商写成两块之和，再用三角不等式把两份误差分别压住。

$$
\frac{(f+g)(x+h)-(f+g)(x)}{h} = \frac{f(x+h)-f(x)}{h} + \frac{g(x+h)-g(x)}{h}
$$

```lean
-- 和与常数倍的导数
theorem hasDerivAt_add {f g : Rat → Rat} {f' g' x : Rat}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε / 2) (half_pos hε)
  have hd : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
  refine ⟨minRat δ1 δ2, hd, fun h hh hlt => ?_⟩
  have h1' := h1 h hh (lt_of_lt_of_le hlt (minRat_le_left δ1 δ2))
  have h2' := h2 h hh (lt_of_lt_of_le hlt (minRat_le_right δ1 δ2))
  have hnum : f (x + h) + g (x + h) - (f x + g x)
      = (f (x + h) - f x) + (g (x + h) - g x) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl
  have hs : slope (fun y => f y + g y) x h = slope f x h + slope g x h := by
    simp only [slope]
    rw [hnum]
    simp only [Rat.div_def]
    exact Rat.add_mul _ _ _
  have he : slope f x h + slope g x h - (f' + g')
      = (slope f x h - f') + (slope g x h - g') := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl
  rw [hs, he]
  have hle : ((slope f x h - f') + (slope g x h - g')).abs
      ≤ (slope f x h - f').abs + (slope g x h - g').abs := abs_add_le _ _
  have hlt : (slope f x h - f').abs + (slope g x h - g').abs < ε := by
    have h := add_lt_add_of_lt_of_lt h1' h2'
    rwa [half_add_half ε] at h
  exact lt_of_le_of_lt hle hlt

theorem hasDerivAt_const_mul (c x : Rat) : HasDerivAt (fun y => c * y) c x := by
  intro ε hε
  refine ⟨1, by decide, fun h hh _ => ?_⟩
  have hnum : c * (x + h) - c * x = c * h := by
    rw [Rat.mul_add]
    exact add_sub_self _ _
  have h0 : slope (fun y => c * y) x h - c = 0 := by
    rw [slope, hnum, Rat.mul_div_cancel hh, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact hε
```

- `hnum` 是纯加法重排：把 $-(f x+g x)$ 用 `Rat.neg_add` 拆开，再让 `ac_rfl` 按交换律对齐两侧。
- `hs` 说明差商对函数加法是线性的：`Rat.div_def` 把三个除法都换成乘逆元，`Rat.add_mul` 一步提出公因子。
- `he` 再把两个误差重新配对，最后 `hle`/`hlt` 用三角不等式和对半收尾，与 11.1.1 节的唯一性证明同一套骨架。
- `hasDerivAt_const_mul` 里 $c$ 乘进来后差商恒等于 $c$：`Rat.mul_add` 展开、`add_sub_self` 消掉 $c x$、`Rat.mul_div_cancel` 约掉 $h$。

乘积法则与链式法则本章不落地，只留纸面：两条的证明都要先把增量写成「两块之差」，乘积法则的中间项是 $f(x+h)g(x)$，链式法则的中间量是 $g(x+h)-g(x)$。

$$
(fg)'(x) = f'(x)g(x) + f(x)g'(x), \qquad (f\circ g)'(x) = f'(g(x))\,g'(x)
$$

纸面上这两条只需「加一项减一项」；Lean 里同样的重排要写成十几步 `rw`，因为核心库既没有 `ring`，也没有乘积的交换律实例给 `ac_rfl` 用。

连续的白话是「$x$ 只动一点，$f(x)$ 也只动一点」，图像上没有断开的地方。可微比连续更强：$|x|$ 在 $0$ 处连得好好的，但左侧割线斜率 $-1$、右侧 $1$，凑不出统一的切线，所以在那里不可微。

可导必连续：差商乘以 $h$ 就是函数的增量。

$$
f(x+h)-f(x) = \frac{f(x+h)-f(x)}{h}\cdot h
$$

右边是「有界的差商」乘「趋于零的 $h$」，所以趋于零。写下这条要先有 $|ab| = |a||b|$。

```lean
theorem abs_mul_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y).abs = x.abs * y.abs := by
  rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
    Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]

theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;>
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · exact abs_mul_of_nonneg hx hy
  · have hy' : 0 ≤ -y := by simpa using Rat.neg_le_neg hy
    have e : x * y = -(x * -y) := by rw [Rat.mul_neg, Rat.neg_neg]
    rw [e, Rat.abs_neg, abs_mul_of_nonneg hx hy', Rat.abs_neg]
  · have hx' : 0 ≤ -x := by simpa using Rat.neg_le_neg hx
    have e : x * y = -(-x * y) := by rw [Rat.neg_mul, Rat.neg_neg]
    rw [e, Rat.abs_neg, abs_mul_of_nonneg hx' hy, Rat.abs_neg]
  · have hx' : 0 ≤ -x := by simpa using Rat.neg_le_neg hx
    have hy' : 0 ≤ -y := by simpa using Rat.neg_le_neg hy
    have e : x * y = (-x) * (-y) := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [e, abs_mul_of_nonneg hx' hy', Rat.abs_neg, Rat.abs_neg]

-- 可导必连续
def ContinuousAt (f : Rat → Rat) (x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → (f (x + h) - f x).abs < ε

theorem continuousAt_of_hasDerivAt {f : Rat → Rat} {f' x : Rat}
    (hd : HasDerivAt f f' x) : ContinuousAt f x := by
  intro ε hε
  have hMpos : 0 < 1 + f'.abs := by
    have h1 : (1 : Rat) + 0 ≤ 1 + f'.abs :=
      Rat.add_le_add_left.mpr Rat.abs_nonneg
    have h2 : (0 : Rat) < 1 + 0 := by
      rw [Rat.add_zero]
      exact (by decide : (0 : Rat) < 1)
    exact lt_of_lt_of_le h2 h1
  obtain ⟨δ1, hδ1, h1⟩ := hd 1 (by decide : (0 : Rat) < 1)
  have hδ2 : 0 < ε / (1 + f'.abs) := by
    rw [Rat.lt_div_iff hMpos, Rat.zero_mul]
    exact hε
  refine ⟨minRat δ1 (ε / (1 + f'.abs)), minRat_pos hδ1 hδ2, fun h hlt => ?_⟩
  have e1 : h.abs < δ1 :=
    lt_of_lt_of_le hlt (minRat_le_left δ1 (ε / (1 + f'.abs)))
  have e2 : h.abs < ε / (1 + f'.abs) :=
    lt_of_lt_of_le hlt (minRat_le_right δ1 (ε / (1 + f'.abs)))
  by_cases hz : h = 0
  · rw [hz, Rat.add_zero, Rat.sub_self, Rat.abs_zero]
    exact hε
  · have hder := h1 h hz e1
    have hq : (slope f x h).abs < 1 + f'.abs := by
      have h1 := abs_add_le (slope f x h - f') f'
      rw [Rat.sub_add_cancel] at h1
      exact lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hder Rat.le_refl)
    have he : f (x + h) - f x = slope f x h * h := by
      rw [slope, Rat.div_mul_cancel hz]
    rw [he]
    calc (slope f x h * h).abs = (slope f x h).abs * h.abs := abs_mul _ _
      _ < (1 + f'.abs) * h.abs :=
        Rat.mul_lt_mul_of_pos_right hq (Rat.abs_pos_iff.mpr hz)
      _ < (1 + f'.abs) * (ε / (1 + f'.abs)) :=
        Rat.mul_lt_mul_of_pos_left e2 hMpos
      _ = ε := by
        rw [Rat.mul_comm (1 + f'.abs) (ε / (1 + f'.abs))]
        exact Rat.div_mul_cancel (Rat.ne_of_gt hMpos)
```

- `abs_mul` 按 $x$、$y$ 的符号分四支；`abs_mul_of_nonneg` 收拾两支都非负的情形，其余三支用 `Rat.neg_mul`、`Rat.mul_neg` 把符号搬出去。
- 差商有界是关键一步：`hq` 先用「$|q-f'|<1$」得到 $|q|<1+|f'|$，再用 `Rat.mul_lt_mul_of_pos_right` 把它乘上 $|h|$。
- 半径取 $\delta=\min\left(\delta_1,\varepsilon/(1+|f'|)\right)$：前一半保证差商有界，后一半保证 $|h|\cdot(1+|f'|)<\varepsilon$。
- $h=0$ 单独一支：此时 $f(x+0)-f(x)=0$，用 `Rat.add_zero` 与 `Rat.sub_self` 一行收掉。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 差商对加法线性 | `hs`：`Rat.div_def` + `Rat.add_mul` |
| 两个 ε/2 合成 ε | `add_lt_add_of_lt_of_lt` + `half_add_half` |
| 常数倍：差商恒为 $c$ | `hasDerivAt_const_mul`，`add_sub_self` |
| $\lvert ab\rvert=\lvert a\rvert\lvert b\rvert$ | `abs_mul`，按符号四分 |
| 可导 ⇒ 连续 | `continuousAt_of_hasDerivAt`，$\delta=\min\bigl(\delta_1,\varepsilon/(1+\lvert f'\rvert)\bigr)$ |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 和的导数 | `HasDerivAt.add` |
| 常数倍 | `HasDerivAt.const_mul` |
| 乘积法则 | `HasDerivAt.mul` |
| 商的导数 | `HasDerivAt.div` |
| 链式法则 | `HasDerivAt.comp` |
| 可导 ⇒ 连续 | `HasDerivAt.continuousAt` |

## 11.1.3 微分与线性近似

导数给出的是线性近似：把曲线在 $a$ 处换成它的切线，误差是高阶小量。

$$
f(a+h) = f(a) + f'(a)\,h + o(h)
$$

「$o(h)$」是一句量词：对每个 $\varepsilon>0$，只要 $|h|$ 足够小，余项就被 $\varepsilon|h|$ 压住。

拿 $f(x)=x^2$ 在 $x=3$ 验一遍：$(3+h)^2=9+6h+h^2$，前两项正好是 $f(3)+f'(3)h$，余项是 $h^2$。$h=0.1$ 时余项 $0.01$，只有 $|h|$ 的十分之一；$h=0.01$ 时只有百分之一——余项比 $h$ 缩得更快，这就是 $o(h)$ 的意思。

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="割线趋于切线：导数是差商的极限">
  <figcaption>图 11.1-1　割线 PQ 的斜率是差商；让 Q 沿曲线滑向 P，割线就落到 P 处的切线上</figcaption>
</figure>

这张图就是这一节的全部内容，三个元素一一对应：

- 割线 PQ 的斜率就是差商 $\tfrac{f(a+h)-f(a)}{h}$；
- 让 Q 沿曲线滑向 P，也就是 $h \to 0$，割线落到 P 处的切线；
- 这条切线的斜率就是 $f'(a)$，也是线性近似里的系数。

把「减去线性部分」写成谓词，就得到微分的现代定义：

$$
\left|f(x+h)-\bigl(f(x)+c\,h\bigr)\right| \le \varepsilon\,|h|
$$

它与 11.1.1 节的差商定义等价：两边同除 $|h|$ 就回到 $|\tfrac{f(x+h)-f(x)}{h}-c|\le\varepsilon$。

```lean
-- 一阶线性近似：f(x+h) = f x + c·h + o(h)
def HasLinApprox (f : Rat → Rat) (c x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ h, h.abs < δ → (f (x + h) - (f x + c * h)).abs ≤ ε * h.abs

theorem hasLinApprox_const (c x : Rat) : HasLinApprox (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  have h0 : c - (c + 0 * h) = 0 := by
    rw [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

theorem hasLinApprox_const_mul (c x : Rat) :
    HasLinApprox (fun y => c * y) c x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  have h0 : c * (x + h) - (c * x + c * h) = 0 := by
    rw [Rat.mul_add, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

-- 导数系数为零时，余项被 |h| 直接压住
theorem linApprox_zero_bound {f : Rat → Rat} {x : Rat}
    (h : HasLinApprox f 0 x) :
    ∃ δ, 0 < δ ∧ ∀ k, k.abs < δ → (f (x + k) - f x).abs ≤ k.abs := by
  obtain ⟨δ, hδ, hb⟩ := h 1 (by decide)
  refine ⟨δ, hδ, fun k hk => ?_⟩
  have hk' := hb k hk
  simpa [Rat.zero_mul, Rat.add_zero, Rat.one_mul] using hk'
```

- `HasLinApprox f c x` 把 $\mathrm{d}f = c\,\mathrm{d}x$ 写成「减去 $c h$ 后余项被 $\varepsilon|h|$ 压住」，比差商定义更适合推广到高维。
- 两条例子的余项都恒等于零：常数函数的系数是 $0$，$y \mapsto c\,y$ 的系数是 $c$，化简后都用 `Rat.sub_self` 收尾。
- `linApprox_zero_bound` 取 $\varepsilon=1$，把「余项是 $o(h)$」直接读成 $|f(x+h)-f(x)|\le|h|$：这就是导数为零时「局部几乎不动」的定量版本。
- 注意两条定义用的是同一个 $\varepsilon$，不需要再取 $\min$：线性近似的余项自带 $|h|$ 因子，误差已经随 $h$ 一起缩小。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 一阶展开 $f(x+h)=f(x)+f'(x)h+o(h)$ | `HasLinApprox f c x`，余项用 $\varepsilon\lvert h\rvert$ 压 |
| 余项是 $o(h)$ | `∀ ε > 0, ∃ δ, ...`，量词写在谓词里 |
| 常数函数的微分是 $0$ | `hasLinApprox_const` |
| $y \mapsto cy$ 的微分是 $c\,\mathrm{d}y$ | `hasLinApprox_const_mul` |
| 导数为零则局部几乎不动 | `linApprox_zero_bound`，取 $\varepsilon=1$ |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 小 o 记号 | `Asymptotics.IsLittleO`，记作 `=o[𝓝 0]` |
| 一阶展开 | `HasDerivAt` 加上 `HasDerivAt.isLittleO` 一类 |
| 微分记号 $\mathrm{d}f$ | `ContinuousLinearMap.smulRight 1 f'`，即 $h \mapsto f'\,h$ |
| 切线与函数值 | `HasDerivAt.tangentMap` 一类 |

## 11.1.4 中值定理

11.1.2 节的法则只告诉怎么算导数，不说明导数值能推出什么。中值定理是第一个反过来的结论：导数的符号决定函数的增减。

Rolle 定理是它的原型：两端取值相同，则中间某点的切线水平。

$$
f(a) = f(b) \implies \exists c \in (a,b),\ f'(c) = 0
$$

它的全部原料是「内部极值点处导数为零」：极值点两侧的差商符号相反，而差商有极限，所以极限只能是零。

$$
\frac{f(c+h)-f(c)}{h} \begin{cases} \ge 0, & h < 0 \\ \le 0, & h > 0 \end{cases}
\implies f'(c) = 0
$$

```lean
theorem sub_lt_of_neg_lt {a b e : Rat} (h : -e < a - b) : b - a < e := by
  have h' : -(a - b) < -(-e) := Rat.neg_lt_neg h
  rwa [Rat.neg_neg, Rat.neg_sub] at h'

-- 内部极大点
def LocalMax (f : Rat → Rat) (x : Rat) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → f (x + h) ≤ f x

-- 极大点处导数不能为正（Fermat 定理的一半）
theorem deriv_nonpos_of_localMax {f : Rat → Rat} {f' x : Rat}
    (hd : HasDerivAt f f' x) (hm : LocalMax f x) : f' ≤ 0 := by
  have key : ∀ ε, 0 < ε → f' < ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hd ε hε
    obtain ⟨δ2, hδ2, h2⟩ := hm
    have hd' : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
    -- 取一个既正、又比两个 δ 都小的增量
    let s : Rat := minRat δ1 δ2 / 2
    have hpos : 0 < s := half_pos hd'
    have hne : s ≠ 0 := Rat.ne_of_gt hpos
    have hlt : s < minRat δ1 δ2 := half_lt_self hd'
    have habs : s.abs = s := Rat.abs_of_nonneg (Rat.le_of_lt hpos)
    have hder : (slope f x s - f').abs < ε := by
      refine h1 s hne ?_
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_left δ1 δ2)
    have hmax : f (x + s) ≤ f x := by
      refine h2 s ?_
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_right δ1 δ2)
    -- 极大性让差商非正
    have hA : f (x + s) - f x ≤ 0 := by
      have hle : 0 ≤ f x - f (x + s) :=
        (Rat.le_iff_sub_nonneg (f (x + s)) (f x)).mp hmax
      have hneg : -(f x - f (x + s)) ≤ -(0 : Rat) := Rat.neg_le_neg hle
      rwa [Rat.neg_sub, Rat.neg_zero] at hneg
    have hq : slope f x s ≤ 0 := by
      rcases Rat.le_total (a := 0) (b := slope f x s) with hq0 | hq0
      · have hprod : slope f x s * s = f (x + s) - f x := by
          rw [slope, Rat.div_mul_cancel hne]
        have hzero : slope f x s * s = 0 :=
          Rat.le_antisymm (by rw [hprod]; exact hA)
            (Rat.mul_nonneg hq0 (Rat.le_of_lt hpos))
        have hzero' : slope f x s = 0 := by
          rcases Rat.mul_eq_zero.mp hzero with h' | h'
          · exact h'
          · exact absurd h' hne
        rw [hzero']
        exact Rat.le_refl
      · exact hq0
    -- 差商非正，导数只能更小
    have hlow : -ε < slope f x s - f' :=
      neg_lt_of_abs_lt (x := slope f x s - f') hε hder
    have h1' : f' - slope f x s < ε := sub_lt_of_neg_lt hlow
    have h2' : f' < ε + slope f x s := Rat.sub_lt_iff.mp h1'
    have h3' : ε + slope f x s ≤ ε + 0 := Rat.add_le_add_left.mpr hq
    have h4' : f' < ε + 0 := lt_of_lt_of_le h2' h3'
    rwa [Rat.add_zero] at h4'
  rw [← Rat.not_lt]
  intro hpos
  exact Rat.lt_irrefl (a := f') (key f' hpos)
```

- `sub_lt_of_neg_lt` 是一条符号补丁：把 $-\varepsilon<q-f'$ 翻成 $f'-q<\varepsilon$，靠 `Rat.neg_lt_neg` 两边取负。
- `LocalMax` 只说「附近的值都不超过 $f(x)$」，比「极大值」弱，但足够：证明只用到 $f(x+h)-f(x)\le 0$ 这一半。
- 增量取 $s=\min(\delta_1,\delta_2)/2$：它同时落进两个 $\delta$ 里，于是导数假设与极值假设能用在同一个点上。
- 结论是 $f'\le 0$：对 $h>0$ 的差商非正取极限。把 $f$ 换成 $-f$ 重复一次就得到 $0\le f'$，两半合起来正是 $f'=0$，即 Fermat 定理。

中值定理本身由 Rolle 定理经一次平移得到：把 $f$ 减去端点连线，两端就等高。

$$
\exists c \in (a,b),\quad f'(c) = \frac{f(b)-f(a)}{b-a}
$$

几何上，这句话说某点的切线与端点的割线平行。Lean 里它对应 `exists_deriv_eq_slope` 一类；证明要用「闭区间上连续函数取到最大值」，而最大值的存在性依赖完备性，核心库的 `Rat` 没有这条性质，所以本节只在纸面上走完。

它带来两条常用结论：导数恒正（或恒负）时函数严格单调，导数恒为零时函数在区间上是常数。两条都要先用 11.1.2 节的法则算出导数，再用中值定理把「导数符号」换成「函数值比较」。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 内部极大点处导数为零 | `deriv_nonpos_of_localMax` 给出 $f'\le 0$，对 $-f$ 重复得另一半 |
| 差商在极值点两侧异号 | `hq`：由 $f(x+h)\le f(x)$ 得差商非正 |
| 取极限后符号保持 | `lt_of_lt_of_le` 加 `Rat.add_le_add_left` |
| Rolle 定理 | 纸面：极值 + Fermat；Lean 需要完备性 |
| 拉格朗日形式 | 纸面：$f$ 减去端点连线 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| Rolle 定理 | `exists_deriv_eq_zero` |
| 拉格朗日形式 | `exists_deriv_eq_slope` |
| 导数恒正 ⇒ 严格增 | `strictMono_of_deriv_pos` 一类 |
| 导数恒零 ⇒ 常数 | `is_const_of_deriv_eq_zero` 一类 |
| 极值点导数为零 | `IsLocalMax.deriv_eq_zero` 一类 |

## 11.1.5 赋范空间与 Fréchet 导数

11.1.3 节把微分说成「减去一个线性映射后余项是 $o(h)$」。这句话本身就是 Fréchet 导数的定义：不除以 $h$，只用范数衡量余项。

一维时「线性映射」只剩下「乘一个常数」，所以两种定义重合。

$$
L(h) = c\,h, \qquad \left|f(x+h)-\bigl(f(x)+L(h)\bigr)\right| \le \varepsilon\,|h|
$$

把线性映射单独打包成一个结构，好处是「复合」与「相加」都能在结构层写好，不必每次回到函数。

```lean
-- 一维线性映射：乘一个常数
structure LinMap where
  toFun : Rat → Rat
  map_add : ∀ a b : Rat, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (c a : Rat), toFun (c * a) = c * toFun a

def linMul (c : Rat) : LinMap where
  toFun := fun h => c * h
  map_add := fun a b => Rat.mul_add c a b
  map_smul := fun c' a => by
    rw [← Rat.mul_assoc, Rat.mul_comm c c', Rat.mul_assoc]

-- Fréchet 导数：减去线性映射后余项是 o(h)
def HasFDerivAt (f : Rat → Rat) (L : LinMap) (x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ h, h.abs < δ → (f (x + h) - (f x + L.toFun h)).abs ≤ ε * h.abs

theorem hasFDerivAt_iff_hasLinApprox (f : Rat → Rat) (c x : Rat) :
    HasFDerivAt f (linMul c) x ↔ HasLinApprox f c x :=
  Iff.rfl
```

- `LinMap` 只有三个字段：函数本身、保加法、保数乘；`map_add` 与 `map_smul` 就是「线性」的全部内容。
- `linMul c` 是一维的线性映射：`map_add` 直接用 `Rat.mul_add`，`map_smul` 只是把两个常数换序。
- `HasFDerivAt` 与 `HasLinApprox` 只差「$L$ 是结构还是常数」，所以两者的等价是 `Iff.rfl`：定义展开后逐字相同。
- 这条 `Iff.rfl` 正是「`deriv` 与 `fderiv` 是同一个导数的两个接口」在 Lean 里的样子：换的是记账方式，不是内容。

一般赋范空间上，链式法则与一维同形：把两个连续线性映射复合起来，其余步骤照抄。

中值定理在无穷维不再成立：闭球不再紧，极值可能取不到。代之以中值不等式

$$
\lVert f x - f y \rVert \le C\,\lVert x - y \rVert
$$

它由「导数的范数有界」推出，证明只用积分或凸性，不要求极值存在。高阶导数则写成 $n$ 重连续多线性映射 `iteratedFDeriv`，11.1.6 节的泰勒公式正是用它写出来的。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 线性映射 = 保加法 + 保数乘 | `structure LinMap`，两个字段 |
| 一维线性映射就是乘常数 | `def linMul c`，`Rat.mul_add` |
| Fréchet 导数 = 减去线性映射后 $o(h)$ | `HasFDerivAt f L x` |
| 一维两种定义重合 | `hasFDerivAt_iff_hasLinApprox`，`Iff.rfl` |
| 链式法则复合线性映射 | 纸面：`HasFDerivAt.comp` |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 连续线性映射 | `ContinuousLinearMap` |
| Fréchet 导数 | `HasFDerivAt f L x` |
| 导映射 | `fderiv 𝕜 f x` |
| 一维退化 | `hasDerivAt_iff_hasFDerivAt` |
| 高阶导数 | `iteratedFDeriv 𝕜 n f x` |

## 11.1.6 泰勒公式与展开

一阶展开在 11.1.3 节已经够用，但当一阶导数为零、或者需要估计误差的阶时，就得逐阶往上加。

$$
f(a+h) = f(a) + f'(a)h + \frac{f''(a)}{2}h^2 + \cdots + \frac{f^{(n)}(a)}{n!}h^n + o(h^n)
$$

余项是 $o(h^n)$ 还是 $O(h^{n+1})$，决定了数值计算的精度与迭代的收敛速度；11.2.6 节的一致收敛估计也依赖这类界。

同一个 $f(x)=x^2$ 在 $x=3$ 只需展开到二阶：$9+6h+h^2$ 就是 $(3+h)^2$ 本身，余项为零。换成 $\exp$ 就不行了，$1+h+\tfrac{h^2}{2}+\cdots$ 后面永远还有项，只能靠余项估计说明「加到第几项够用」。

两种余项值得分清：

- Peano 形式只要求 $n$ 阶可导，余项写成 $o(h^n)$，适合判断「展开到第几阶够用」；
- Lagrange 形式要求 $n+1$ 阶可导，余项是 $\dfrac{f^{(n+1)}(c)}{(n+1)!}h^{n+1}$，其中 $c$ 落在 $a$ 与 $a+h$ 之间，适合给出显式误差界。

两种形式共用的骨架是「余项是 $o(h^n)$」这句量词，所以先把这句话单独写成谓词。

```lean
-- 余项是 o(h)
def IsLittleO (r : Rat → Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → (r h).abs ≤ ε * h.abs

-- 一阶展开：f(x+h) = p(h) + o(h)
def HasExpansion (f p : Rat → Rat) (x : Rat) : Prop :=
  IsLittleO (fun h => f (x + h) - p h)

theorem hasExpansion_iff_hasLinApprox (f : Rat → Rat) (c x : Rat) :
    HasExpansion f (fun h => f x + c * h) x ↔ HasLinApprox f c x := Iff.rfl

theorem hasExpansion_const (c x : Rat) :
    HasExpansion (fun _ => c) (fun _ => c) x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  change (c - c).abs ≤ ε * h.abs
  rw [Rat.sub_self, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

end Deriv
```

- `IsLittleO r` 只说「余项 $r(h)$ 被 $\varepsilon|h|$ 压住」，把阶数留给调用者，一阶展开就是它的第一个实例。
- `HasExpansion f p x` 把 $f(x+h)$ 与展开式 $p(h)$ 的差交给 `IsLittleO`，于是「泰勒公式」变成「找一个多项式 $p$ 使差是 $o(h^n)$」。
- `hasExpansion_iff_hasLinApprox` 又是 `Iff.rfl`：一阶展开与线性近似是同一个命题的两种写法。
- `hasExpansion_const` 是最小的例子：常数函数用它自己展开，余项恒为零，`Rat.mul_nonneg` 一行说明 $0\le\varepsilon|h|$。

常见展开里，$\exp x = \sum_{k\ge 0}\frac{x^k}{k!}$ 与 $\sin$、$\cos$ 的交替级数都要靠级数理论才写得干净，那正是第 11.2 章的内容：在 Lean 里用 `HasSum` 把展开式与函数值接起来。

一维与高维的统一靠 11.1.5 节的 `iteratedFDeriv`：$n$ 阶导数是一个 $n$ 重连续多线性映射，泰勒公式在赋范空间上因此保持同一个形状。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 一阶展开 | `HasExpansion`，即 `HasLinApprox` |
| 余项是 $o(h^n)$ | `IsLittleO`，把阶数留给调用者 |
| 常数函数的展开 | `hasExpansion_const`，余项为零 |
| 两种余项（Peano / Lagrange） | 纸面：条件不同，结论形状相同 |
| 展开式与函数值接起来 | 纸面：`HasSum`，见 11.2.4 节 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 泰勒多项式 | `taylor 𝕜 f x n` |
| 带余项的泰勒公式 | `taylor_within_apply` 一类 |
| 高阶导数 | `iteratedFDeriv 𝕜 n f x` |
| 指数与三角展开 | `Real.hasSum_exp`、`Real.hasSum_sin` 一类 |

导数、微分、中值定理与泰勒展开讲的都是函数在一点附近的局部行为；下一步要看的是整段区间上的累积效果，那是第 11.2 章的主题。

## 11.1.7 延伸阅读

- *Mathematics in Lean* 第 12 章（微分学）：[C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- Mathlib 的导数主文件是 [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean)；
- 割线斜率的辅助定义在 [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean)；
- 中值定理与导数的应用在 [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean)；
- 高维的 Fréchet 导数在 [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean)；
- 带余项的泰勒公式在 [`Mathlib/Analysis/Calculus/Taylor.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Taylor.lean)。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
