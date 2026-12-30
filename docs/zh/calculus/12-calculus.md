# 11.1 导数与微分

4.4.1 节起用 ε 与 N 把「靠近」写成一串不等式，第 10.1 章又把那串不等式抽象成了邻域。

这一章回到最初的那个商：$\tfrac{f(a+h)-f(a)}{h}$。导数就是它在 $h \to 0$ 时的极限，微分则是这个极限给出的线性近似。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 11.1.1 差商与导数

导数把「一点处的变化率」写成极限：固定 $a$，让增量 $h$ 趋于零，差商的极限就是 $f'(a)$。这一节要把这个定义写成 Lean 里可以展开的形式，并交代它与 4.4.1 节收敛定义的接口。

- 差商与导数在 Mathlib 中的定义（`HasDerivAt`、`deriv`），以及把「割线斜率」接到 `deriv` 上的 `slope`、`dslope` 两个辅助概念；
- 导数与 4.4.1 节 `TendsTo` 的关系：$h \to 0$ 是滤子意义下的极限，序列只是其中一条路径；
- 可导必连续、连续不一定可导，反例是 $x \mapsto |x|$ 在 $0$ 处。

## 11.1.2 求导法则

求导法则的作用是把复杂表达式的导数化归成简单表达式的导数。这一节按「线性、乘积、商、复合」的顺序给出四条法则，并说明它们在 Lean 里以什么形式被套用。

- 四条法则，以及每条法则的证明都要先把增量 $h$ 写成「两块之差」的技巧（乘积法则的中间项是 $f(x+h)g(x)$）；
- 初等函数的导数表：多项式、$\exp$、$\log$、$\sin$、$\cos$，以及 `simp` 能自动处理到什么程度；
- 链式法则在坐标变换里的用法，以及它与 11.1.3 节线性近似的联系。

## 11.1.3 微分与线性近似

导数给出的是线性近似：$f(a+h) \approx f(a) + f'(a)h$，误差比 $h$ 更快趋于零。这一节把「近似」写成一阶展开，并说明微分为何在高维时要换成线性映射。

- 一阶展开 $f(a+h) = f(a) + f'(a)h + o(h)$，以及它在 Lean 里写成小 o 记号的形式；
- 微分记号 $\mathrm{d}f = f'(a)\,\mathrm{d}x$ 的来源：它就是那条切线给出的线性函数；
- 从一维导数到 $\mathbb{R}^n$ 的 Fréchet 导数：高维时「除以 $h$」不再有意义，只能改成「减去一个线性映射后余项是 $o(h)$」。

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="割线趋于切线：导数是差商的极限">
  <figcaption>图 11.1-1　割线 PQ 的斜率是差商；让 Q 沿曲线滑向 P，割线就落到 P 处的切线上</figcaption>
</figure>

这张图就是这一节的全部内容，三个元素一一对应：

- 割线 PQ 的斜率就是差商 $\tfrac{f(a+h)-f(a)}{h}$；
- 让 Q 沿曲线滑向 P，也就是 $h \to 0$，割线落到 P 处的切线；
- 这条切线的斜率就是 $f'(a)$，也是 11.1.3 节线性近似里的系数。

## 11.1.4 中值定理

11.1.2 节的求导法则只告诉怎么算出导数，不说明导数值能推出什么。中值定理是第一个反过来的结论：导数的符号决定函数的增减。Rolle 定理是它的原型——两端取值相同则中间某点导数为零——拉格朗日形式则由它经一次平移得到。

- 极值点导数为零：内部极值点处 $f'(c) = 0$，这是 Rolle 定理的全部原料；
- 中值定理的几何表述：存在 $c \in (a,b)$ 使 $f'(c) = \dfrac{f(b) - f(a)}{b - a}$，即某点的切线与端点的割线平行，Lean 里对应 `exists_hasDerivAt_eq_slope`；
- 由它推出的两条常用结论：导数恒正（或恒负）时函数严格单调，导数恒为零时函数在区间上是常数；用的时候还要把 11.1.2 节的法则拿来算导数。

## 11.1.5 赋范空间与 Fréchet 导数

11.1.3 节把微分说成「减去一个线性映射后余项是 $o(h)$」，这句话本身就是 Fréchet 导数的定义：不除以 $h$，只用范数衡量余项。这一节讲清 `HasFDerivAt` 与 `fderiv`，并说明它退化到一维时正是 `HasDerivAt`。

- 与一维导数的关系：在 $\mathbb{R}$ 上 `HasDerivAt f f' x` 与 `HasFDerivAt f`（线性映射 $h \mapsto f' \cdot h$）等价（`hasDerivAt_iff_hasFDerivAt` 一类），所以 `deriv` 与 `fderiv` 是同一种导数的两个接口；
- 链式法则与 11.1.2 节的一维版本同形：把两个连续线性映射复合起来，其余步骤照抄；
- 中值不等式 $\lVert f x - f y \rVert \le C \lVert x - y \rVert$：无穷维时中值定理本身不成立（闭球不再紧、极值也取不到），只能退一步用不等式代替等式；
- 高阶导数 `iteratedFDeriv`：把 $n$ 阶导数看成 $n$ 重连续多线性映射，11.1.6 节的泰勒公式正是用它写出来的。

## 11.1.6 泰勒公式与展开

一阶展开在 11.1.3 节已经够用，但当一阶导数为零、或者需要估计误差的阶时，就得逐阶往上加。泰勒公式把 $f$ 写成多项式加余项，Lean 里对应的入口是 `taylor_within_apply` 一类的带余项形式。

- 为什么分析里要逐阶逼近：余项是 $o(h^n)$ 还是 $O(h^{n+1})$，决定了数值计算的精度与迭代的收敛速度，11.2.6 节的一致收敛估计也依赖这类界；
- 两种余项：Peano 形式只要求 $n$ 阶可导，余项写成 $o(h^n)$；Lagrange 形式要求 $n+1$ 阶可导，余项是 $\dfrac{f^{(n+1)}(c)}{(n+1)!} h^{n+1}$，其中 $c$ 落在 $a$ 与 $a+h$ 之间；
- 常见展开：$\exp x = \sum_{k \ge 0} \dfrac{x^k}{k!}$，以及 $\sin$、$\cos$ 的交替级数，在 Lean 里用 `HasSum` 把展开式与函数值接起来；
- 一维与高维的统一：11.1.5 节的 `iteratedFDeriv` 让泰勒公式在赋范空间上保持同一个形状。

导数、微分、中值定理与泰勒展开讲的都是函数在一点附近的局部行为；下一步要看的是整段区间上的累积效果，那是第 11.2 章的主题。

## 11.1.7 延伸阅读

- *Mathematics in Lean* 第 12 章（微分学）：[C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- Mathlib 的导数主文件是 [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean)；
- 割线斜率的辅助定义在 [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean)；
- 中值定理与导数的应用在 [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean)；
- 高维的 Fréchet 导数在 [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean)。
