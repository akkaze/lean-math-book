# 11.2 积分与级数

导数只是极限的一个特例；把极限用在分割求和上就得到积分，而求导与积分在微积分基本定理里互为逆运算。

级数是第三种用法：把无穷多次加法归结为一个极限。一旦每一项都换成函数，「同一个起点是否对所有点都够用」就成了必须回答的问题。

本地只有核心库：`Real`、`MeasureTheory`、`intervalIntegral`、`HasSum`、`Tendsto` 都不在（实测 unknown identifier）。所以本章在 `Rat` 上手写有限和、把定积分与级数写成 ε-δ 谓词，能证的都证掉；需要 Mathlib 的部分只做纸面对照。

三句话先记住：

- 积分 = 分割求和再取极限，$\int_a^b f = \lim \sum_k f(\xi_k)\,\Delta x_k$；
- 基本定理：$\int_a^b f' = f(b)-f(a)$，把面积算成原函数之差；
- 级数 = 部分和的极限，逐点收敛与一致收敛的差别只在一个量词的位置。

## 11.2.1 分割与黎曼和

先看一个不用极限的例子：$f$ 在 $[0,\tfrac12)$ 上等于 $1$、在 $[\tfrac12,1]$ 上等于 $3$，图像是两个并排的矩形，面积就是 $1\times\tfrac12+3\times\tfrac12=2$。

曲线下的面积没有这样简单，只能用矩形逼近。取 $f(x)=x$ 在 $[0,1]$ 上，四等分、每段用左端点的高，面积和是 $\tfrac14\bigl(0+\tfrac14+\tfrac12+\tfrac34\bigr)=\tfrac38$；八等分得 $\tfrac7{16}$，十六等分得 $\tfrac{15}{32}$，逐步接近 $\tfrac12$。

- 每段「高乘宽」是一个小矩形，分段常数的函数用有限个矩形就能算准；
- 一般曲线只能用矩形逼近，分得越细误差越小；
- 这些矩形面积之和就是黎曼和，它逼近的那个数就是积分。

把区间 $[a,b]$ 切成若干段，每段取一点算函数值，乘以段长，再求和：

$$
S = \sum_{k=0}^{n-1} f(\xi_k)\,\Delta x_k, \qquad \Delta x_k = x_{k+1}-x_k
$$

这就是黎曼和。分割不断加细时，如果这些和都趋于同一个数，那个数就是积分。

$$
\int_a^b f = \lim_{\max_k \Delta x_k \to 0} \sum_{k=0}^{n-1} f(\xi_k)\,\Delta x_k
$$

「加细」在纸面上是让最大段长趋于零；在 Lean 里最省事的版本是等距分割：段长统一取 $\Delta$，第 $k$ 个取样点取左端点 $a+k\Delta$。

核心库没有 `Finset`，所以有限和要手写递归，从 $0$ 项加到 $n$ 项。

```lean
namespace Integ

-- 有限和：手写递归，核心库没有 Finset
def sumRange (g : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumRange g n + g n

theorem sumRange_zero (g : Nat → Rat) : sumRange g 0 = 0 := rfl

theorem sumRange_succ (g : Nat → Rat) (n : Nat) :
    sumRange g (n + 1) = sumRange g n + g n := rfl

theorem sumRange_const (c : Rat) :
    ∀ n : Nat, sumRange (fun _ => c) n = (n : Rat) * c := by
  intro n
  induction n with
  | zero =>
    rw [sumRange_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  | succ m ih =>
    rw [sumRange_succ, ih, Rat.natCast_add, Rat.add_mul,
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]

theorem sumRange_add (g h : Nat → Rat) : ∀ n : Nat,
    sumRange (fun k => g k + h k) n = sumRange g n + sumRange h n := by
  intro n
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, sumRange_zero, Rat.zero_add]
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    ac_rfl
```

- `sumRange g n` 就是 $\sum_{k<n} g(k)$：两项递归定义，`sumRange_succ` 说明「多加一项」长什么样。
- `sumRange_const` 是 $\sum_{k<n} c = n\,c$：证明用归纳，唯一要小心的是把 $n+1$ 写成 $n$ 加 $1$，`Rat.natCast_add` 负责这一步。
- `sumRange_add` 说明有限和对函数加法是线性的：归纳之后只剩一次加法交换，`ac_rfl` 直接收掉。
- 注意这里没有任何「无穷」：所有和都是有限的，无穷只是后面取极限的事。

有了有限和，黎曼和只是「取样点的函数值乘段长」再求和。

```lean
-- 黎曼和：左端点取样，段长 Δ，共 n 段
def riemannSum (f : Rat → Rat) (a Δ : Rat) (n : Nat) : Rat :=
  sumRange (fun k => f (a + (k : Rat) * Δ) * Δ) n

theorem riemannSum_const (c a Δ : Rat) (n : Nat) :
    riemannSum (fun _ => c) a Δ n = (n : Rat) * (c * Δ) :=
  sumRange_const (c * Δ) n

theorem riemannSum_add (f g : Rat → Rat) (a Δ : Rat) (n : Nat) :
    riemannSum (fun x => f x + g x) a Δ n
      = riemannSum f a Δ n + riemannSum g a Δ n := by
  simp only [riemannSum, Rat.add_mul]
  exact sumRange_add _ _ n
```

- `riemannSum f a Δ n` 用左端点取样：第 $k$ 段是 $[a+k\Delta,\,a+(k+1)\Delta]$，高是 $f(a+k\Delta)$。
- `riemannSum_const` 直接引用 `sumRange_const`：常数函数的黎曼和就是 $n\cdot(c\Delta)$。
- `riemannSum_add` 先把 $(f+g)\Delta$ 拆成 $f\Delta+g\Delta$（`Rat.add_mul`），再套有限和的线性。
- 这两条合起来说明「黎曼和是线性的」，也就是积分线性的离散版。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 有限和 $\sum_{k<n} g(k)$ | `def sumRange`，两项递归 |
| $\sum_{k<n} c = nc$ | `sumRange_const`，归纳 + `Rat.natCast_add` |
| 和的线性 | `sumRange_add`，`ac_rfl` |
| 黎曼和 = 取样值乘段长 | `riemannSum f a Δ n`，左端点取样 |
| 黎曼和的线性 | `riemannSum_add`，`Rat.add_mul` |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 有限和 | `Finset.sum`、`Finset.range` |
| 分割与取样点 | `BoxIntegral` 的分割结构 |
| 黎曼积分 | `BoxIntegral.integral`、`MeasureTheory.integral` |
| 连续函数可积 | `intervalIntegrable_of_continuousOn` 一类 |

## 11.2.2 定积分与区间积分

把黎曼和推到极限，就得到定积分：它是「极限存在」这句话的总称。

$$
\forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\quad \left|\sum_{k=0}^{n-1} f(\xi_k)\Delta x_k - I\right| < \varepsilon
$$

可积的一句话概括是：不管怎么分段、每段取哪个点，这些和都趋于同一个数。取 $f(x)=3$、$[a,b]=[0,1]$ 试一下：每段矩形高 $3$，总宽 $1$，和恒等于 $3$，怎么分都一样。

Mathlib 把「在 $[a,b]$ 上积分」单独做成一套区间积分，记作 `∫ x in a..b, f x`；它与带测度的勒贝格积分通过截断相连。

Lean 里的定义要避开一个坑：等距分割的段长是 $\tfrac{b-a}{n}$，$n=0$ 时没有意义。所以用 $n+1$ 段，分母恒不为零。

```lean
-- 有理数除法：n * (c * (d / n)) = c * d
theorem mul_mul_div (c d n : Rat) (hn : n ≠ 0) : n * (c * (d / n)) = c * d := by
  rw [Rat.div_def, ← Rat.mul_assoc c d n⁻¹, ← Rat.mul_assoc n (c * d) n⁻¹,
    Rat.mul_comm n (c * d), Rat.mul_assoc (c * d) n n⁻¹,
    Rat.mul_inv_cancel n hn, Rat.mul_one]

theorem natCast_succ_ne_zero (n : Nat) : ((n + 1 : Nat) : Rat) ≠ 0 := by
  have h : 0 < ((n + 1 : Nat) : Rat) := by
    rw [Rat.natCast_pos]
    exact Nat.succ_pos n
  exact Rat.ne_of_gt h

-- 定积分：黎曼和的极限
def HasIntegral (f : Rat → Rat) (a b I : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (riemannSum f a ((b - a) / ((n + 1 : Nat) : Rat)) (n + 1) - I).abs < ε

theorem hasIntegral_const (c a b : Rat) :
    HasIntegral (fun _ => c) a b (c * (b - a)) := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have hn : ((n + 1 : Nat) : Rat) ≠ 0 := natCast_succ_ne_zero n
  have h : riemannSum (fun _ => c) a ((b - a) / ((n + 1 : Nat) : Rat)) (n + 1)
      = c * (b - a) := by
    rw [riemannSum_const]
    exact mul_mul_div c (b - a) ((n + 1 : Nat) : Rat) hn
  rw [h, Rat.sub_self, Rat.abs_zero]
  exact hε
```

- `mul_mul_div` 是除法补丁：$n\cdot\bigl(c\cdot\tfrac{d}{n}\bigr)=c\,d$，核心库没有 `ring`，只能把 `Rat.div_def` 展开后逐条换序。
- `natCast_succ_ne_zero` 说明 $(n+1)$ 作为有理数不为零：先用 `Rat.natCast_pos` 转成自然数的正性。
- `HasIntegral f a b I` 用 $n+1$ 段写极限：$\forall \varepsilon\,\exists N\,\forall n\ge N$，量词与 3.4.1 节的序列收敛一致。
- `hasIntegral_const` 把常数函数的积分算成 $c\,(b-a)$：黎曼和化简后与 $I$ 相等，余项为零。

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="用五个矩形的面积和逼近曲线下的面积">
  <figcaption>图 11.2-1　把区间分成五段、每段取左端点的高，矩形面积之和逼近曲线下的面积；分段越细，误差越小</figcaption>
</figure>

图里就是黎曼和的全部构造：

- 把区间分成若干段，每段取一点算函数值，乘以段长，得到一个小矩形；
- 五段矩形面积相加就是这个黎曼和，分段越细误差越小，取极限就得到 $\int_a^b f$；
- 矩形在曲线上方还是下方，决定了这个和是上限还是下限——「两边夹到一起」正是可积性的含义。

区间积分还有三条常用性质，都由黎曼和的线性与区间拼接直接读出：

- 线性：$\int_a^b (f+g) = \int_a^b f + \int_a^b g$，与 `riemannSum_add` 同一条思路；
- 区间可加：$\int_a^b f + \int_b^c f = \int_a^c f$，拼接点处的分割不贡献面积；
- 符号约定：$a > b$ 时规定 $\int_a^b f = -\int_b^a f$，于是可加性对任意三点都成立。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 定积分 = 黎曼和的极限 | `HasIntegral f a b I`，$\forall \varepsilon\,\exists N$ |
| 段长 $\tfrac{b-a}{n+1}$ 不为零 | `natCast_succ_ne_zero` |
| 常数函数的积分 | `hasIntegral_const`，余项为零 |
| 积分的线性 | 纸面：`riemannSum_add` 取极限 |
| 区间可加与符号约定 | 纸面：拼接与反向 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 区间积分 | `∫ x in a..b, f x`，即 `intervalIntegral` |
| 相邻区间相加 | `integral_add_adjacent_intervals` |
| 反向区间 | `integral_symm` |
| 与勒贝格积分相连 | `integral_of_le`、`integral_Ioc_eq_integral_Ioo` |
| 连续函数可积 | `IntervalIntegrable` |

## 11.2.3 基本定理的两个方向

基本定理有两句话，方向相反。

第一方向把积分还原成端点之差：

$$
\int_a^b f' = f(b)-f(a)
$$

第二方向把积分对上限求导，得到被积函数本身：

$$
\frac{\mathrm{d}}{\mathrm{d}x}\int_a^x f = f(x)
$$

第二方向只需要 $f$ 连续；第一方向还要求 $f'$ 在区间上可积，或者把条件换成绝对连续。

先拿具体数字走一遍第一方向：算 $\int_0^1 2x\,\mathrm{d}x$，取原函数 $x^2$（它的导数正是 $2x$），代入端点得 $1^2-0^2=1$，正是 $y=2x$ 在 $[0,1]$ 下那块三角形的面积。

两个方向都是「求和的差分等于端点之差」的连续版本。离散版本可以先证，它只需要望远镜求和。

$$
\sum_{k=0}^{n-1}\bigl(g(k)-g(k+1)\bigr) = g(0)-g(n)
$$

```lean
-- 差分求和：望远镜公式，基本定理的离散版
theorem sumRange_telescope (g : Nat → Rat) : ∀ n : Nat,
    sumRange (fun k => g k - g (k + 1)) n = g 0 - g n := by
  intro n
  induction n with
  | zero => rw [sumRange_zero, Rat.sub_self]
  | succ m ih =>
    rw [sumRange_succ, ih]
    simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
    rw [show -g m + (g m + -g (m + 1)) = -g (m + 1) from by
      rw [← Rat.add_assoc (-g m) (g m) (-g (m + 1)), Rat.neg_add_cancel,
        Rat.zero_add]]
```

- 望远镜求和的关键是「中间项两两抵消」：归纳步只剩 $(g(0)-g(m))+(g(m)-g(m+1))$，中间那一项自己消掉。
- 抵消那一步用 `Rat.neg_add` 与 `Rat.neg_add_cancel` 手工完成：核心库没有 `ring`，减法要先摊成加法。
- 结论写成 $g(0)-g(n)$ 而不是 $g(n)-g(0)$：差分的方向与区间积分的符号约定一致，$a>b$ 时积分取负。
- 连续情形把这个和换成积分、把差分换成导数，就是第一方向；中间缺的那一步是「黎曼和收敛到积分」，需要可积性。

在 Mathlib 里，第一方向叫 `integral_deriv_eq_sub` 或 `integral_eq_sub_of_hasDerivAt`：给定 $f$ 在区间上每点可导、$f'$ 可积，就能把积分写成 $f(b)-f(a)$。

用它算定积分只需两步：找原函数、代端点。这条定理之所以重要，是因为它是「面积」与「变化率」之间唯一的桥：面积是分割求和的极限，变化率是差商的极限，两者本来毫无关系。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 差分求和 = 端点差 | `sumRange_telescope`，归纳 + 抵消 |
| 中间项两两抵消 | `Rat.neg_add_cancel`，手工 `rw` |
| 积分 = 原函数之差 | 纸面：`integral_deriv_eq_sub` |
| 积分对上限求导 | 纸面：`integral_hasDerivAt_right` |
| 第二方向只要连续 | 纸面：连续即可积 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 第一方向 | `integral_deriv_eq_sub`、`integral_eq_sub_of_hasDerivAt` |
| 第二方向 | `integral_hasDerivAt_right` 一类 |
| 绝对连续版本 | `integral_eq_sub_of_absolutelyContinuous` 一类 |
| 原函数 | `Function.comp`、`deriv` 的组合，无单独类型 |

## 11.2.4 级数与部分和

级数不是「无限加下去」，而是部分和序列的极限。

先算一串最简单的：$1+\tfrac12+\tfrac14+\cdots$，部分和依次是 $1,\tfrac32,\tfrac74,\tfrac{15}8,\dots$，每加一项都把与 $2$ 的差距减半。「不断加下去会不会停在一个数附近」，问的正是这件事。

$$
\sum_{k\ge 0} a_k = s \iff \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ \left|\sum_{k<n} a_k - s\right| < \varepsilon
$$

左边只是一个记号，右边才是定义。11.2.1 节手写的 `sumRange` 正好就是部分和，所以级数在这套语言里几乎不需要新的概念。

```lean
-- 级数：部分和的极限
def HasSum (a : Nat → Rat) (s : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (sumRange a n - s).abs < ε

theorem sumRange_stable {a : Nat → Rat} {N : Nat}
    (h : ∀ k : Nat, N ≤ k → a k = 0) :
    ∀ d : Nat, sumRange a (N + d) = sumRange a N := by
  intro d
  induction d with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
    rw [Nat.add_succ, sumRange_succ, ih, h (N + m) (Nat.le_add_right N m),
      Rat.add_zero]

theorem hasSum_of_eventually_zero {a : Nat → Rat} {N : Nat}
    (h : ∀ k : Nat, N ≤ k → a k = 0) : HasSum a (sumRange a N) := by
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ := Nat.le.dest hn
  rw [← hd, sumRange_stable h, Rat.sub_self, Rat.abs_zero]
  exact hε
```

- `HasSum a s` 就是上面那行量词：部分和与 $s$ 的差被 $\varepsilon$ 压住，与 3.4.1 节的序列收敛完全同形。
- `sumRange_stable` 说「$N$ 项之后全为零，则部分和从第 $N$ 项起不再变」：归纳步用一条假设把新增项消掉。
- `hasSum_of_eventually_zero` 于是立刻成立：级数收敛到第 $N$ 个部分和，余项恒为零。
- `Nat.le.dest` 把 $N \le n$ 写成 $n = N + d$，这样归纳可以沿 $d$ 走，而不必对 $n$ 做分段讨论。

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="部分和逐项逼近极限 π²/6">
  <figcaption>图 11.2-2　部分和 sₙ 随 n 增大逐步逼近 π²/6：点列越来越接近虚线，收敛的正是这串部分和</figcaption>
</figure>

图读的是「收敛」本身：

- 每加一项就得到一个新的部分和 $s_n$，点列一个比一个更靠近虚线；
- 逼近的目标是 $\pi^2/6$，也就是级数的和；
- 「越来越接近同一点」正是 `HasSum` 的内容，本节把它写成部分和序列的极限。

两种收敛要分清：

- 绝对收敛：$\sum |a_k|$ 收敛，此时可以任意重排、任意分组；
- 条件收敛：$\sum a_k$ 收敛但 $\sum |a_k|$ 发散，交错调和级数 $\sum (-1)^k/(k+1)$ 是标准反例，重排会改变和。

比较判别法与 $p$-级数是判敛的常用工具：$\sum 1/k^p$ 收敛当且仅当 $p>1$。$p=1$ 的调和级数发散，$p=2$ 时和是 $\pi^2/6$——正是图 11.2-2 的那条虚线。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 级数 = 部分和的极限 | `HasSum a s`，$\forall \varepsilon\,\exists N$ |
| 部分和就是有限和 | 复用 `sumRange` |
| 有限项之后为零 ⇒ 收敛 | `hasSum_of_eventually_zero` |
| $N \le n$ 写成 $n=N+d$ | `Nat.le.dest` |
| 绝对收敛 ⇒ 收敛 | 纸面：三角不等式 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 级数收敛到 $s$ | `HasSum a s` |
| 可和 | `Summable a`，即 $\exists s,\ \texttt{HasSum}\ a\ s$ |
| $p$-级数 | `Real.summable_one_div_nat_rpow` |
| 几何级数 | `hasSum_geometric_of_lt_one` 一类 |
| 绝对收敛 | `Summable` 加 `‖·‖` |

## 11.2.5 函数项级数与逐点收敛

把每一项换成函数，就得到函数项级数；固定 $x$ 之后，它只是一个数项级数。

逐点收敛的定义正是这么写的：

$$
\forall x,\ \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ |u_n(x)-g(x)| < \varepsilon
$$

量词的顺序值得盯住：$N$ 在 $x$ 之后出现，所以 $N$ 可以依赖 $x$。

拿 $u_n(x)=x^n$ 试两个点：要让 $u_n(0.5)$ 小于 $0.01$，$n\ge 7$ 就够；要让 $u_n(0.99)$ 小于 $0.01$，得取到 $n\ge 459$。所需的起点随 $x$ 变，所以这里的 $N$ 必须能依赖 $x$。

```lean
-- 逐点收敛：起点 N 可以依赖 x
def PointwiseConv (u : Nat → Rat → Rat) (g : Rat → Rat) : Prop :=
  ∀ x, ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (u n x - g x).abs < ε
```

- `PointwiseConv u g` 把 $\forall x$ 放在最外层：先固定点，再谈收敛，起点 $N$ 因此可以随 $x$ 变。
- 定义里没有任何关于「所有 $x$ 一起」的要求，所以逐点收敛是很弱的条件。
- 把 `u n` 取成部分和 $\sum_{k<n} f_k$，就得到函数项级数的逐点收敛，与 11.2.4 节的 `HasSum` 只差一个 $\forall x$。

弱条件的代价是保不住好性质。反例在纸面上就有：$u_n(x) = x^n$ 在 $[0,1]$ 上逐点收敛到「$x<1$ 时为 $0$，$x=1$ 时为 $1$」，每个 $u_n$ 都连续，极限却不连续。

只有逐点收敛时，极限与积分、导数都不能随便交换：

- $\lim_n \int_0^1 u_n \ne \int_0^1 \lim_n u_n$ 可以发生，交换需要额外的一致估计；
- $\lim_n u_n' \ne (\lim_n u_n)'$ 也可以发生，导数是比函数值更敏感的量；
- 想换，就得把「对每个 $x$ 存在 $N$」升级成「存在一个 $N$ 对所有 $x$ 都行」，那是下一节的事。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 逐点收敛：先固定 $x$ | `PointwiseConv u g`，$\forall x$ 在最外层 |
| $N$ 可以依赖 $x$ | 量词顺序 $\forall x\,\forall\varepsilon\,\exists N$ |
| 函数项级数的逐点收敛 | 把 `u n` 换成部分和，加一个 $\forall x$ |
| 连续函数列可以收敛到不连续函数 | 纸面：$x^n$ 在 $[0,1]$ 上 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 逐点收敛 | `∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))` |
| 函数项级数 | `HasSum (fun k => f k x) (g x)`，逐点写 |
| 收敛半径 | `FormalMultilinearSeries.radius` 一类 |

## 11.2.6 一致收敛与交换极限

一致收敛要求同一个 $N$ 对所有 $x$ 都够用：把 $\exists N$ 提到 $\forall x$ 前面。

$$
\forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ \forall x,\ |u_n(x)-g(x)| < \varepsilon
$$

两行定义只差量词顺序，内容却差很远：一致收敛严格强于逐点收敛。

差别在上一节那两个点上就能看出来：$x=0.99$ 需要 $459$ 项，$x$ 再靠近 $1$ 还会更慢。任何固定的 $N$ 都挡不住某个更靠近 $1$ 的 $x$，所以 $x^n$ 在 $[0,1)$ 上逐点收敛到 $0$，却做不到「一个 $N$ 管所有 $x$」。

```lean
-- 一致收敛：同一个 N 对所有 x 都够用
def UniformConv (u : Nat → Rat → Rat) (g : Rat → Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ x, (u n x - g x).abs < ε

theorem pointwiseConv_of_uniformConv {u : Nat → Rat → Rat} {g : Rat → Rat}
    (h : UniformConv u g) : PointwiseConv u g := by
  intro x ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN n hn x⟩

end Integ
```

- `UniformConv u g` 把 $\exists N$ 放在 $\forall x$ 之前：一个起点管住所有点。
- `pointwiseConv_of_uniformConv` 只需把量词换个位置：先取 $N$，再对每个 $x$ 用它。
- 反方向不成立，$x^n$ 就是反例：要一致收敛到 $0$，取 $\varepsilon=\tfrac12$ 就找不到对所有 $x$ 都行的 $N$。
- 注意这条证明没有用到任何关于 $u$、$g$ 的信息，纯粹是量词的交换——这正是「一致」二字的全部含义。

一致收敛的收益是极限可以与连续、积分、导数交换：

- 连续函数列一致收敛，极限仍连续；
- 一致收敛时可以逐项积分，$\int \sum f_k = \sum \int f_k$；
- 逐项求导要更强：$f_k'$ 一致收敛且 $f_k$ 在某点收敛，才有 $(\sum f_k)' = \sum f_k'$。

Weierstrass 判别法（M-判别法）是判一致收敛最顺手的工具：若 $\sum_k \lVert f_k\rVert_\infty$ 收敛，则 $\sum_k f_k$ 一致收敛。

$$
\sum_{k\ge 0} \sup_x |f_k(x)| < \infty \implies \sum_{k\ge 0} f_k \text{ 一致收敛}
$$

它的证明只用「把上确界当常数」这一步：$|\sum_{k<n} f_k(x)| \le \sum_{k<n}\lVert f_k\rVert_\infty$，右边与 $x$ 无关。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 一致收敛：一个 $N$ 管所有 $x$ | `UniformConv u g`，$\exists N$ 在 $\forall x$ 之前 |
| 一致 ⇒ 逐点 | `pointwiseConv_of_uniformConv`，换量词 |
| 逐点 $\not\Rightarrow$ 一致 | 纸面：$x^n$ 在 $[0,1]$ 上 |
| 一致收敛保持连续 | 纸面：$\varepsilon/3$ 论证 |
| M-判别法 | 纸面：上确界当常数 |

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 一致收敛 | `TendstoUniformly u g atTop` |
| 一致收敛保持连续 | `TendstoUniformly.continuous` 一类 |
| M-判别法 | `tendstoUniformly_series_of_norm_bounded` 一类 |
| 逐项积分 | `intervalIntegral.integral_tsum` 一类 |
| 逐项求导 | `hasDerivAt_tsum_of_isUniform` 一类 |

## 11.2.7 延伸阅读

- *Mathematics in Lean* 第 13 章（积分与测度论）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- Mathlib 的区间积分主文件是 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)；
- 微积分基本定理本身在 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean)；
- 勒贝格积分的构造在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)；
- *Mathematics in Lean* 第 11 章（拓扑）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) 里的一致连续与一致空间，正是一致收敛所用的拓扑语言；
- 数项级数与 $p$-级数在 [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean)；
- 一致收敛下极限与导数交换在 [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean)；
- 无穷和的一般框架在 [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean)。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
