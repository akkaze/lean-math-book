# 10.1 拓扑

3.4.1 节起用 ε 与 N 把「靠近」写成了一串不等式。

这一章把那些不等式拆开来看：真正被用到的只有距离的三条性质，因此同一个说法可以搬到函数空间、矩阵空间，甚至离散的点集上。

本地只有核心库，`MetricSpace`、`TopologicalSpace`、`Filter`、`Real` 一个都没有（实测 unknown identifier）。所以本章在 `Rat` 上搭一套最小定义，定理照样证得出来；需要 Mathlib 的部分只做纸面对照，并写出对应的名字。

三句话先记住：

- 距离只需三条性质：自身为零、对称、三角不等式；
- 开集 = 每点都带一只装得下自己的球，任意并与有限交仍开；
- 连续 = 开集的原像仍开，紧 = 任意开覆盖都有有限子覆盖。

## 10.1.1 距离与度量空间

度量空间只是把「距离」当成唯一的工具。数轴上的距离就是 $|5-2|=3$；平面上 $(1,2)$ 与 $(4,6)$ 的距离是 $\sqrt{3^2+4^2}=5$；$d(x,y)$ 读作「$x$ 到 $y$ 的距离」。

度量空间把「距离」单独拎出来当数学对象：只保留三条公理，其余一概不管。

$$
d(x,x)=0, \qquad d(x,y)=d(y,x), \qquad d(x,z) \le d(x,y)+d(y,z)
$$

这样做的收益是，$\mathbb{R}$ 上的绝对值、$\mathbb{R}^n$ 上的欧氏距离、函数空间上的上确界距离都能套进同一个定义，后面关于开集与连续的定理只需证明一次。

核心库没有 `Real`（第 9.1 节实测过），也没有 `MetricSpace`。这里的距离落在 `Rat` 上，就是 $|x-y|$；但核心库没有全局的 `abs`，记法要写成 `x.abs`。

```lean
namespace Topo

-- 有理数上的不等式传递（核心库没有全局的 lt_of_lt_of_le）
theorem lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun h => h1.2 (Rat.le_trans h2 h)⟩

-- 绝对值压住自身与自身的相反数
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

-- 三角不等式：核心库没有 Rat.abs_add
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
```

- `lt_of_lt_of_le` 是补丁：核心库有 `Rat.le_trans`，却没有「小于接小于等于」的传递，只能借 `Rat.lt_iff_le_and_not_ge` 拆成两条不等式再拼。
- `le_abs` 与 `neg_le_abs` 是 $x \le |x|$ 与 $-x \le |x|$，两条都按 $x$ 的符号分情况，用 `Rat.abs_of_nonneg`、`Rat.abs_of_nonpos` 收拾。
- `abs_add_le` 就是三角不等式：$x+y$ 非负时化为 $x+y \le |x|+|y|$，负时先用 `Rat.neg_add` 把 $-(x+y)$ 拆成 $-x + -y$。
- 两式相加要拼两次 `Rat.add_le_add_left` 与 `Rat.add_le_add_right`：核心库没有 `add_le_add`，也没有 `nlinarith`。

距离本身与它的三条性质：

```lean
-- 距离：有理数上的绝对值
def dist (x y : Rat) : Rat := (x - y).abs

theorem dist_self (x : Rat) : dist x x = 0 := by
  rw [dist, Rat.sub_self, Rat.abs_zero]

theorem dist_comm (x y : Rat) : dist x y = dist y x := by
  rw [dist, dist, Rat.abs_sub_comm]

theorem dist_triangle (x y z : Rat) : dist x z ≤ dist x y + dist y z := by
  have e : (x - y) + (y - z) = x - z := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_assoc, ← Rat.add_assoc (-y) y (-z), Rat.neg_add_cancel,
      Rat.zero_add]
  rw [dist, dist, dist, ← e]
  exact abs_add_le (x - y) (y - z)

theorem dist_pos {x y : Rat} (h : x ≠ y) : 0 < dist x y := by
  rw [dist, Rat.abs_pos_iff]
  intro hz
  exact h (by rw [← Rat.sub_add_cancel (a := x) (b := y), hz, Rat.zero_add])
```

- `dist_self` 与 `dist_comm` 各是一条 `rw`：`Rat.sub_self`、`Rat.abs_zero`、`Rat.abs_sub_comm` 都是现成的。
- `dist_triangle` 先把 $x-z$ 改写成 $(x-y)+(y-z)$ 再用 `abs_add_le`；那步改写只能逐条用 `Rat.sub_eq_add_neg` 与 `Rat.add_assoc`，核心库没有 `ring`（实测 unknown tactic）。
- `dist_pos` 借 `Rat.abs_pos_iff` 把「距离为正」换成「差不为零」，反向一步要 `Rat.sub_add_cancel`，因为核心库没有 `sub_eq_zero`。

把三条性质打包成一个结构，就得到度量空间：

```lean
-- 度量空间：把三条性质打包成结构
structure Metric (α : Type) where
  dist : α → α → Rat
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

def ratMetric : Metric Rat where
  dist := dist
  dist_self := dist_self
  dist_comm := dist_comm
  dist_triangle := dist_triangle
```

- 三个字段名与 Mathlib 的 `MetricSpace` 一一对应：`dist_self`、`dist_comm`、`dist_triangle`。
- `ratMetric` 是「交作业」：把上一块刚证的三个定理原样填进字段，没有新证明。
- 换距离不必改后面任何定理：另交一个 `Metric`，开球与开集自动跟着变，这正是 10.1.2 要用的。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $d(x,x)=0$ | `dist_self`，`Rat.sub_self` 加 `Rat.abs_zero` |
| $d(x,y)=d(y,x)$ | `dist_comm`，`Rat.abs_sub_comm` |
| $d(x,z)\le d(x,y)+d(y,z)$ | 先证 `abs_add_le`，再改写成 $(x-y)+(y-z)$ |
| 度量空间 = 距离 + 三公理 | `structure Metric`，三个字段 |
| $\mathbb{R}$ 上的绝对值 | `Rat` 加 `Rat.abs`（核心库无 `Real`） |

## 10.1.2 开球、开集与邻域

开球是「到球心距离小于半径」的点集：

$$
B(c,\varepsilon) = \{\, x \mid d(c,x) < \varepsilon \,\}
$$

先看数轴上的例子：$(-1,1)$ 是开区间，随便挑一点比如 $0.5$，周围留一小圈还全在区间里；端点 $-1$ 不行，圈再小也有点跑到外面。

开集说的就是「每个点周围都留得下一小圈」。$B(c,\varepsilon)$ 读作「以 $c$ 为心、$\varepsilon$ 为半径的开球」，$\varepsilon$ 读作「epsilon」。

开集则是每个点都自带一只足够小的球：

$$
S \text{ 是开集} \iff \forall x \in S,\ \exists \varepsilon > 0,\ B(x,\varepsilon) \subseteq S
$$

「开」于是从一个形容词变成一串可以逐个检查的量词：先有一只球，球里所有点都还在集合内。

```lean
-- 开球：到球心的距离小于半径
def ball (c r : Rat) : Rat → Prop := fun x => dist c x < r

-- 开集：每点都带一个装得下自己的球
def IsOpen (s : Rat → Prop) : Prop :=
  ∀ x, s x → ∃ r, 0 < r ∧ ∀ y, ball x r y → s y

def IsClosed (s : Rat → Prop) : Prop := IsOpen (fun x => ¬ s x)

theorem ball_self {c r : Rat} (h : 0 < r) : ball c r c := by
  show dist c c < r
  rw [dist_self]
  exact h

theorem ball_mono {c r R : Rat} (h : r ≤ R) {y : Rat} (hy : ball c r y) :
    ball c R y := lt_of_lt_of_le hy h
```

- 开球与开集都写成谓词 `Rat → Prop`：核心库没有 `Set`，把集合当谓词用，是 6.1 节就定下的做法。
- `IsOpen` 里 $\exists r$ 在 $\forall y$ 之前，顺序不能互换：球必须先定下来，再要求球里每个点都留下。
- `ball_self` 与 `ball_mono` 后面反复要用：「取小球、再取回半径」的证明全靠这两条。
- `IsClosed` 只有一行：补集开即闭集，闭包与内部由此出发。

图 10.1-1 把开球与两类点画在了一起。

<figure markdown="span">
  <img src="../assets/figures/f28-open-ball.svg" alt="蓝盘是点 c 的 ε 球，盘内一点自带的小球整只落在盘里，盘边界上的点无论取多小的球都会探出盘外">
  <figcaption>图 10.1-1　开球与开集：蓝盘是 c 的 ε 球，盘内一点的自带小球整只留在里面，边界点上无论半径多小，球都探出盘外</figcaption>
</figure>

- 蓝盘是 $B(c,\varepsilon)$，虚线是半径，长度就是 $\varepsilon$。
- 绿球的球心落在盘内，离盘边还有富余，所以整只球都留在盘里——这正是开集对每个点的要求。
- 红圈的圆心在边界上，到球心的距离恰好等于 $\varepsilon$，任何正半径的球都有一段在盘外，所以边界点不算「自带球」。
- 判别「开」因此只有一句：在这一点画一只球，还在集合里就算。

任意并与有限交仍开，两种情形取见证的方式不同：

```lean
-- 两个半径里较小的那个（核心库没有 Rat 上的 min 引理）
def minR (a b : Rat) : Rat := if a ≤ b then a else b

theorem minR_le_left (a b : Rat) : minR a b ≤ a := by
  unfold minR
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem minR_le_right (a b : Rat) : minR a b ≤ b := by
  unfold minR
  split
  · rename_i h
    exact h
  · exact Rat.le_refl

theorem minR_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < minR a b := by
  unfold minR
  split
  · exact ha
  · exact hb
```

- 有限交要取两只球里较小的半径，所以先要一个「较小者」；`min` 本身能用，但配套引理（`min_le_left` 这一类）在核心库里找不到，只好自己写一份。
- `split` 直接把 `if a ≤ b` 拆成两支，`rename_i` 给假设起名，两支各用一条 `Rat` 引理。
- 三条引理正好对应三种用法：较小半径为正、它不超过左边、也不超过右边。

```lean
theorem isOpen_univ : IsOpen (fun _ : Rat => True) := by
  intro x _
  exact ⟨1, by decide, fun y _ => trivial⟩

theorem isOpen_inter {s t : Rat → Prop} (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (fun x => s x ∧ t x) := by
  intro x hx
  obtain ⟨r, hr, hr'⟩ := hs x hx.1
  obtain ⟨q, hq, hq'⟩ := ht x hx.2
  refine ⟨minR r q, minR_pos hr hq, fun y hy => ⟨?_, ?_⟩⟩
  · exact hr' y (ball_mono (minR_le_left r q) hy)
  · exact hq' y (ball_mono (minR_le_right r q) hy)

theorem isOpen_iUnion {ι : Type} {s : ι → Rat → Prop}
    (h : ∀ i, IsOpen (s i)) : IsOpen (fun x => ∃ i, s i x) := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨r, hr, hr'⟩ := h i x hi
  exact ⟨r, hr, fun y hy => ⟨i, hr' y hy⟩⟩
```

- `isOpen_univ` 的见证取 $r=1$：`by decide` 能判 $0<1$，因为两边都是整数字面量，`Rat` 的比较可以直接化开。
- `isOpen_inter` 的见证是 `minR r q`，两只球各用 `ball_mono` 收回一次，三条 `minR` 引理在这里一次用完。
- `isOpen_iUnion` 只用一次 `obtain` 把下标 $i$ 拿出来，球原样搬出去：任意并不要新半径。
- 两处的差别就在量词：并是「存在一个下标」，交是「同时属于两个」，所以一个搬见证、一个缩半径。

无限交不封闭。每个 $\left(-\tfrac{1}{n}, \tfrac{1}{n}\right)$ 都是开集，交起来却只剩单点：

$$
\bigcap_{n \ge 1} \left(-\tfrac{1}{n}, \tfrac{1}{n}\right) = \{0\}
$$

交集只剩 $\{0\}$ 的理由：任何非零的 $x$，只要 $n$ 足够大就有 $\tfrac{1}{n} < |x|$，于是 $x$ 被排除在外。

单点不是开集，因为任何球里都还有别的点。Lean 里要把这条算完，需要 Archimedean 性质（任给 $r>0$ 找到 $n$ 使 $\tfrac{1}{n}<r$），核心库只到 `Rat.floor`，本章不展开。

闭包与内部也只用球写：

$$
\overline{S} = \{\, x \mid \forall \varepsilon>0,\ B(x,\varepsilon)\cap S \ne \varnothing \,\},
\qquad
S^\circ = \{\, x \mid \exists \varepsilon>0,\ B(x,\varepsilon)\subseteq S \,\}
$$

| 纸面推理 | Lean 策略 |
| --- | --- |
| $B(c,\varepsilon)$ 是一族点 | `def ball c r : Rat → Prop` |
| 开集 = 每点带一只球 | `IsOpen s`，`∃ r` 在 `∀ y` 之前 |
| 有限交取较小半径 | `minR`，`minR_pos` 加两条 `minR_le` |
| 任意并搬出下标 | `isOpen_iUnion`，一次 `obtain` |
| 闭集 = 补集开 | `IsClosed s := IsOpen (fun x => ¬ s x)` |

## 10.1.3 从 ε-N 到邻域语言

3.4.1 节的 `TendsTo` 只用到了 $|a_n - L| < \varepsilon$，也就是「$a_n$ 落在 $L$ 的 $\varepsilon$ 球里」。

$$
a_n \to L \iff \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ a_n \in B(L,\varepsilon)
$$

把最后一句换成「落在某个邻域里」，收敛的定义就从 $\mathbb{R}$ 搬到任何度量空间，而证明骨架一字不改：量词的顺序、$N$ 与 $\varepsilon$ 的依赖关系都没有动。

邻域没有新东西：点 $L$ 的邻域就是「把 $L$ 周围一小圈整个包住」的集合，也就是装得下某只 $B(L,\varepsilon)$ 的集合。

```lean
-- 序列收敛：ε-N 版本
def Tendsto (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → dist (a n) L < ε

-- 用开球重述：只把 dist ... < ε 读成「落在球里」
theorem tendsto_iff_ball (a : Nat → Rat) (L : Rat) :
    Tendsto a L ↔
      ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ball L ε (a n) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by
      change dist L (a n) < ε
      rw [dist_comm]
      exact hN n hn⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hb : ball L ε (a n) := hN n hn
    change dist L (a n) < ε at hb
    rw [dist_comm]
    exact hb
```

- `∃ N : Nat, ∀ n : Nat` 必须标类型：核心库没有 `ℕ` 这个记法，单独写 `ℕ` 会被当成自动绑定的类型变量（实测 `unknown identifier`）。
- 两边各只是一次 `dist_comm`：球与不等式在定义上只差参数顺序，所以这条等价几乎是同义反复。
- 用 `change` 而不是 `rw [ball]`：`ball` 展开后是 `fun x => dist c x < r`，`change` 直接按定义对齐目标更稳。

有了这句改写，就能把收敛与开集接起来：

```lean
theorem Tendsto.eventually_mem {a : Nat → Rat} {L : Rat} (h : Tendsto a L)
    {s : Rat → Prop} (hs : IsOpen s) (hL : s L) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → s (a n) := by
  obtain ⟨r, hr, hr'⟩ := hs L hL
  obtain ⟨N, hN⟩ := h r hr
  refine ⟨N, fun n hn => hr' (a n) ?_⟩
  change dist L (a n) < r
  rw [dist_comm]
  exact hN n hn
```

- 证明只有两步：先用 $s$ 开取出 $L$ 处的一只球，再用收敛取出这只球对应的 $N$。
- 结尾的 `change` 加 `dist_comm` 与上一块同源：把「在球里」与「距离小于半径」对齐。
- 这条定理是 10.1.4 连续性与 10.1.6 紧性的公共接口：凡「最终留在里面」的论证都经过它。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $a_n \to L$ 是 ε-N 语句 | `def Tendsto a L`，量词原样抄 |
| 「距离小于 ε」= 「落在球里」 | `tendsto_iff_ball`，一次 `dist_comm` |
| 极限点所在的开集最终包含整个序列 | `Tendsto.eventually_mem` |
| 序列与球都不必提 $\mathbb{R}$ | 类型写 `Nat → Rat`，判据换 `Rat` 的引理 |

## 10.1.4 连续性：从 ε-δ 到开集原像

连续在高中就是「图像一笔画得下来，没有跳断」。换成不等式，就是说：想让输出差多少以内（$\varepsilon$），总能找到输入差多少以内（$\delta$）来保证。

例子 $f(x)=2x$ 在 $a$ 处连续：给定 $\varepsilon$ 取 $\delta=\varepsilon/2$，$|x-a|<\delta$ 就有 $|2x-2a|<2\delta=\varepsilon$，这正是下面那条式子在算的事。

在度量空间里，$\varepsilon$-$\delta$ 定义可以照抄：

$$
f \text{ 在 } a \text{ 连续} \iff \forall \varepsilon>0,\ \exists \delta>0,\ d(x,a)<\delta \Rightarrow d(f(x),f(a))<\varepsilon
$$

真正的升级是换一种说法：每个开集的原像仍是开集。

$$
f \text{ 连续} \iff \forall V,\ V \text{ 开} \Rightarrow f^{-1}(V) \text{ 开}
$$

这条定义里没有 $\varepsilon$，所以在没有距离的空间里也能用，10.1.8 会把它直接当作公理。

```lean
-- 一点处的 ε-δ 连续
def ContinuousAt (f : Rat → Rat) (a : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, dist x a < δ → dist (f x) (f a) < ε

def Continuous (f : Rat → Rat) : Prop := ∀ a, ContinuousAt f a

theorem continuousAt_id (a : Rat) : ContinuousAt (fun x => x) a := by
  intro ε hε
  exact ⟨ε, hε, fun x hx => hx⟩

theorem continuousAt_const (c a : Rat) : ContinuousAt (fun _ => c) a := by
  intro ε hε
  exact ⟨1, by decide, fun _ _ => by rw [dist_self]; exact hε⟩

theorem continuousAt_comp {f g : Rat → Rat} {a : Rat}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hg ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf δ₁ hδ₁
  exact ⟨δ₂, hδ₂, fun x hx => h₁ (f x) (h₂ x hx)⟩
```

- `∃ δ, 0 < δ ∧ ∀ x, ...` 里的括号要留住：δ 与它的正性是同时交出的，后面取半径时两样都要。
- `continuousAt_id` 的 δ 就取 ε；`continuousAt_const` 里 $f(x)$ 与 $f(a)$ 是同一个点，`dist_self` 一改写就结束。
- `continuousAt_comp` 只做「套两层」：外层把 ε 换成 δ₁，内层再把 δ₁ 换成 δ₂。

开集原像的方向是把这两层反过来用：

```lean
-- 开集的原像仍是开集
theorem continuous_preimage_open {f : Rat → Rat} (hf : Continuous f)
    {s : Rat → Prop} (hs : IsOpen s) : IsOpen (fun x => s (f x)) := by
  intro x hx
  obtain ⟨r, hr, hr'⟩ := hs (f x) hx
  obtain ⟨δ, hδ, hδ'⟩ := hf x r hr
  refine ⟨δ, hδ, fun y hy => hr' (f y) ?_⟩
  change dist x y < δ at hy
  change dist (f x) (f y) < r
  rw [dist_comm] at hy
  rw [dist_comm]
  exact hδ' y hy
```

- 关键一步是「取球再退回」：$V$ 在 $f(x)$ 处的球半径 $r$，退回成 $x$ 处半径 $\delta$ 的球，后者整只落在 $f^{-1}(V)$ 里。
- 两次 `change` 都是在球与不等式之间换写法，`dist_comm` 把 $d(x,y)$ 与 $d(y,x)$ 摆正，否则 `hδ'` 的参数顺序对不上。
- 反方向只需取 $V=B(f(a),\varepsilon)$：$f^{-1}(V)$ 开，于是有一只 δ 球落在里面，正是 ε-δ 定义。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 一点处连续：ε 给 δ | `ContinuousAt f a`，`∃ δ, 0 < δ ∧ …` |
| 恒等映射连续 | δ 取 ε，`exact ⟨ε, hε, fun x hx => hx⟩` |
| 常函数连续 | $f(x)=f(a)$，`rw [dist_self]` |
| 复合仍连续 | 两次 `obtain`，δ₁ 换 δ₂ |
| 开集原像开 | `continuous_preimage_open`，取球后退回 |

## 10.1.5 紧性：开覆盖定义

先记一句白话：紧就是「闭且有界」——既不会跑到无穷远，也不会漏掉自己的边界。

例子：$[0,1]$ 紧，$(0,1)$ 不紧（掉了两个端点）。开覆盖的说法把这件事换一种讲法：拿一族开集把集合盖住，能不能只用其中有限几个就盖住。

紧集的定义是「任意开覆盖都有有限子覆盖」：

$$
S \text{ 紧} \iff \forall \{U_i\}_{i \in I}\ \text{开},\ S \subseteq \bigcup_{i} U_i \Rightarrow \exists\, i_1,\dots,i_n,\ S \subseteq U_{i_1}\cup\cdots\cup U_{i_n}
$$

它看起来抽象，作用却非常具体：把局部信息压成整体信息。极值定理、一致连续性都从它出来。

在 $\mathbb{R}^n$ 里紧当且仅当有界闭，这是 Heine–Borel 定理；紧集的连续像仍紧，于是闭区间上的连续函数取到最大值。

「紧 ⇒ 闭」还要一条分离性：非 Hausdorff 空间里紧集可以不是闭集，10.1.8 会补上这个条件。

```lean
-- 开覆盖与紧性
def Covers {ι : Type} (U : ι → Rat → Prop) (s : Rat → Prop) : Prop :=
  ∀ x, s x → ∃ i, U i x

def IsCompact (s : Rat → Prop) : Prop :=
  ∀ {ι : Type} (U : ι → Rat → Prop), (∀ i, IsOpen (U i)) → Covers U s →
    ∃ t : List ι, ∀ x, s x → ∃ i, i ∈ t ∧ U i x

-- 紧集的连续像仍是紧集
theorem IsCompact.image {s : Rat → Prop} (hsc : IsCompact s) {f : Rat → Rat}
    (hf : Continuous f) : IsCompact (fun y => ∃ x, s x ∧ f x = y) := by
  intro ι U hU hcov
  have hU' : ∀ i, IsOpen (fun x => U i (f x)) := fun i =>
    continuous_preimage_open hf (hU i)
  have hcov' : Covers (fun i x => U i (f x)) s := fun x hx =>
    hcov (f x) ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := hsc (fun i x => U i (f x)) hU' hcov'
  exact ⟨t, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ht x hx⟩
```

- 「有限」用 `List ι` 记录：核心库没有 `Finset`（实测 unknown identifier），而下标列表足够表达「有限多个」，`i ∈ t` 照样可用。
- 开覆盖分两层写：`Covers U s` 只说「每点在某个 $U_i$ 里」，`IsCompact` 再要求这些下标能收进一张有限的表。
- `IsCompact.image` 的路线是「把覆盖拉回原像」：$V_i$ 开，所以 $f^{-1}(V_i)$ 开（10.1.4），原像盖住 $S$，取到一张有限下标表，同一张表又盖住像。
- 极值定理在纸面上就是这条的推论：连续像紧，而紧集在 $\mathbb{R}$ 中有最大元，最大值点因此存在。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 开覆盖：每点落在某个 $U_i$ 里 | `Covers U s := ∀ x, s x → ∃ i, U i x` |
| 有限子覆盖 | `∃ t : List ι, ∀ x, s x → ∃ i, i ∈ t ∧ U i x` |
| 覆盖拉回原像 | `continuous_preimage_open hf (hU i)` |
| 同一张下标表盖住像 | `obtain ⟨t, ht⟩` 之后原样复用 |
| 紧 ⇒ 闭要 Hausdorff | 纸面条件，10.1.8 补 |

## 10.1.6 紧性与序列

在度量空间里，紧性还有一个对分析更顺手的等价说法：

$$
S \text{ 序列紧} \iff \forall (a_n) \subseteq S,\ \exists\, n_1<n_2<\cdots,\ \exists L \in S,\ a_{n_k} \to L
$$

例子：在 $[0,1]$ 里随便取点，总能挑出一串收敛的，比如 $1,\ \tfrac{1}{2},\ \tfrac{1}{3},\dots$ 收敛到 $0$。

它的好处是 3.4.1 节起的 $\varepsilon$-$N$ 语言可以直接接手，不必再谈开覆盖。

两个方向里，「序列紧 ⇒ 紧」走反证：若某个开覆盖没有有限子覆盖，就能递归挑出一列点，每点都躲开前面有限只覆盖，这列点的极限点无处可放。

「紧 ⇒ 序列紧」要先有 Bolzano–Weierstrass，而核心库连 `Real` 都没有，更谈不上完备性，所以本节只把两种说法写成定义，并证一条能证的半边。

```lean
-- 序列紧：每个序列都有收敛子列，极限留在集合里
def SeqCompact (s : Rat → Prop) : Prop :=
  ∀ a : Nat → Rat, (∀ n : Nat, s (a n)) →
    ∃ (b : Nat → Nat) (L : Rat),
      (∀ n : Nat, n ≤ b n) ∧ (∀ n m : Nat, n < m → b n < b m) ∧ s L ∧
        Tendsto (fun n => a (b n)) L

theorem Tendsto.comp_subseq {a : Nat → Rat} {L : Rat} (h : Tendsto a L)
    {b : Nat → Nat} (hb : ∀ n : Nat, n ≤ b n) :
    Tendsto (fun n => a (b n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN (b n) (Nat.le_trans hn (hb n))⟩
```

- 定义里把 $n \le b(n)$ 直接写成条件，省掉「严格递增蕴涵 $n \le b_n$」那一步归纳，代价是多一条显然的合取项。
- `comp_subseq` 说明收敛沿子列保持：$N$ 不用改，因为 $b(n) \ge n$，第 $N$ 项之后的都够远。
- 这一步只需要 `Nat.le_trans` 把 $N \le n \le b(n)$ 接起来，与距离无关，所以对任何度量空间都成立。

紧集上还有一条孪生结论：连续函数一致连续。取每点处半径 $\delta_x/2$ 的球，这些球盖住紧集，有限子覆盖中最小半径就是全局的 δ。同一套「有限子覆盖挑出最小值」的论证，也给出了极值定理。

一般拓扑空间里没有序列可数这件事，遇到不可数覆盖时序列压不住，于是改用网或滤子。下一节先看滤子。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 序列紧：每列有收敛子列 | `SeqCompact s`，子列由 $b$ 给出 |
| 子列指标递增且不落后 | 条件 `∀ n, n ≤ b n` 与 `n < m → b n < b m` |
| 收敛沿子列保持 | `Tendsto.comp_subseq`，`Nat.le_trans` |
| 紧 ⇒ 序列紧要完备性 | 纸面结论，核心库无 Bolzano–Weierstrass |
| 紧集上连续 ⇒ 一致连续 | 有限子覆盖取最小半径 |

## 10.1.7 滤子：收敛的统一语言

上一节末尾留下了一个问题：序列不够用时拿什么替代。滤子给出两部分答案。

「最终都满足」被抽象成一族集合，它对超集与有限交封闭：

$$
X \in \mathcal{F},\qquad A \in \mathcal{F} \wedge A \subseteq B \Rightarrow B \in \mathcal{F},\qquad A,B \in \mathcal{F} \Rightarrow A\cap B \in \mathcal{F}
$$

「任意靠近」则抽象成邻域组成的滤子。两者一接，收敛就是一句话：

$$
\texttt{Tendsto}\ f\ l_1\ l_2 \iff \forall A \in l_2,\ f^{-1}(A) \in l_1
$$

于是 3.4.1 节的 $\lim_{n\to\infty} a_n = L$、$x \to a$ 时的函数极限、乃至 $h \to 0$，都写成同一个 `Filter.Tendsto`。

```lean
-- 滤子：对超集与有限交封闭的一族集合
structure Filter (α : Type) where
  sets : (α → Prop) → Prop
  univ_sets : sets (fun _ => True)
  sets_of_superset : ∀ {s t : α → Prop}, sets s → (∀ x, s x → t x) → sets t
  inter_sets : ∀ {s t : α → Prop}, sets s → sets t → sets (fun x => s x ∧ t x)

-- 邻域滤子：装得下某个球的所有集合
def nhds (x : Rat) : Filter Rat where
  sets := fun s => ∃ r, 0 < r ∧ ∀ y, ball x r y → s y
  univ_sets := ⟨1, by decide, fun _ _ => trivial⟩
  sets_of_superset := by
    intro s t hs hst
    obtain ⟨r, hr, hr'⟩ := hs
    exact ⟨r, hr, fun y hy => hst y (hr' y hy)⟩
  inter_sets := by
    intro s t hs ht
    obtain ⟨r, hr, hr'⟩ := hs
    obtain ⟨q, hq, hq'⟩ := ht
    refine ⟨minR r q, minR_pos hr hq, fun y hy => ⟨?_, ?_⟩⟩
    · exact hr' y (ball_mono (minR_le_left r q) hy)
    · exact hq' y (ball_mono (minR_le_right r q) hy)

def TendstoF (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ s, (nhds L).sets s → ∃ N : Nat, ∀ n : Nat, N ≤ n → s (a n)

theorem tendsto_iff_tendstoF (a : Nat → Rat) (L : Rat) :
    Tendsto a L ↔ TendstoF a L := by
  constructor
  · intro h s hs
    obtain ⟨r, hr, hr'⟩ := hs
    obtain ⟨N, hN⟩ := h r hr
    refine ⟨N, fun n hn => hr' (a n) ?_⟩
    change dist L (a n) < r
    rw [dist_comm]
    exact hN n hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ball L ε) ⟨ε, hε, fun y hy => hy⟩
    refine ⟨N, fun n hn => ?_⟩
    have hb : ball L ε (a n) := hN n hn
    change dist L (a n) < ε at hb
    rw [dist_comm]
    exact hb
```

- 三个字段就是三条封闭性：`univ_sets`、`sets_of_superset`、`inter_sets`，名字与 Mathlib 的 `Filter` 一致。
- `nhds x` 的 `sets` 就是 10.1.2 的「装得下某只球」；`inter_sets` 又一次落在 `minR` 上，开集与滤子在这里汇合。
- `tendsto_iff_tendstoF` 说明 ε-N 只是邻域滤子的特例：把 $s$ 取成 $B(L,\varepsilon)$ 就回到 10.1.3。
- 核心库没有 `Filter`，上面这份 `Filter` 是手写的对照件；Mathlib 里同一件事叫 `Filter.Tendsto u atTop (nhds L)`。

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 滤子 | `Filter α`，字段 `sets`、`univ_sets`、`inter_sets` |
| 邻域滤子 | `nhds a`，记作 `𝓝 a` |
| 序列的「最终」 | `atTop : Filter ℕ` |
| 序列收敛 | `Filter.Tendsto u atTop (nhds L)` |
| $h \to 0$ | `nhds 0` |

## 10.1.8 一般拓扑空间

把距离整个拿掉，剩下的只有「哪些子集叫开集」。拓扑空间就是给集合指定这样一族开集：

$$
\varnothing, X \in \tau,\qquad \bigcup_{i} U_i \in \tau,\qquad U, V \in \tau \Rightarrow U\cap V \in \tau
$$

10.1.4 节已经说明连续性可以只用开集原像表述，这一节把那个提法正式变成 `TopologicalSpace`。

度量给出一族开集，所以每个度量空间都自动是拓扑空间；反过来不成立。函数空间上的逐点收敛拓扑与一致收敛拓扑都由开集给出，却常常无法用同一条距离表达，这正是拓扑空间的用武之地。

```lean
-- 拓扑空间：只保留「哪些集合叫开集」
structure Topology (α : Type) where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ s t : α → Prop, IsOpen s → IsOpen t →
    IsOpen (fun x => s x ∧ t x)
  isOpen_sUnion : ∀ {ι : Type} (u : ι → α → Prop), (∀ i, IsOpen (u i)) →
    IsOpen (fun x => ∃ i, u i x)

-- 度量给出的拓扑
def ratTopology : Topology Rat where
  IsOpen := IsOpen
  isOpen_univ := isOpen_univ
  isOpen_inter := fun s t hs ht => isOpen_inter (s := s) (t := t) hs ht
  isOpen_sUnion := fun u hu => isOpen_iUnion (s := u) hu

end Topo
```

- 三个字段名照 Mathlib 的 `TopologicalSpace`：`isOpen_univ`、`isOpen_inter`、`isOpen_sUnion`，拓扑三公理一条不少。
- `ratTopology` 把 10.1.2 的三条定理原样填进字段：从度量到拓扑，定理变成了假设，证明没有变。
- 同一个名字在 10.1.2 里是定理、在这里是字段，这正是「度量空间 ⊂ 拓扑空间」在 Lean 里的样子。

一般空间里，连续与紧都只用开集重述：

$$
f \text{ 连续} \iff \forall V,\ V \text{ 开} \Rightarrow f^{-1}(V) \text{ 开},
\qquad
S \text{ 紧} \iff \text{任意开覆盖有有限子覆盖}
$$

10.1.6 节的序列刻画在这里一般不再等价，序列压不住不可数覆盖，要用滤子。

白话：任意两个不同的点，都能各画一个小圈，两圈不相交——数轴上取两个不同的数，各留出半个间距就够了。

还剩一条分离性。Hausdorff（$T_2$）说任意两点有不相交的邻域：

$$
\forall x \ne y,\ \exists U \ni x,\ \exists V \ni y,\ U \cap V = \varnothing
$$

它保证极限唯一，也是 10.1.5 节里「紧集为闭集」所缺的那个条件。

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 拓扑空间 | `TopologicalSpace X` |
| 开集 | `IsOpen U` |
| 连续 | `Continuous f`，开集原像开 |
| 紧 | `IsCompact s` |
| Hausdorff | `T2Space X` |
| 度量空间 | `MetricSpace X`，同时给出 `TopologicalSpace X` |

## 10.1.9 延伸阅读

- *Mathematics in Lean* 第 11 章（Topology）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- Mathlib 的 [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Basic.lean) 是拓扑空间的主文件；
- 度量空间本身在 [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean)；
- 积、商、子空间等构造在 [`Mathlib/Topology/Constructions.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Constructions.lean)；
- 连续性在 [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean)；
- 紧性在 [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean)。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
