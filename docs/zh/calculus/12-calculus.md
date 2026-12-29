# 11.1 微积分

4.1.21 节起用 ε 与 N 把「靠近」写成一串不等式，第 10.1 章又把那串不等式抽象成了邻域。这一章回到最初的那个商：$\tfrac{f(a+h)-f(a)}{h}$。导数就是它在 $h \to 0$ 时的极限，微分则是这个极限给出的线性近似。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 11.1.1 差商与导数

导数把「一点处的变化率」写成极限：固定 $a$，让增量 $h$ 趋于零，差商的极限就是 $f'(a)$。这一节要把这个定义写成 Lean 里可以展开的形式，并交代它与 4.1.21 节收敛定义的接口。

- 差商与导数在 Mathlib 中的定义（`HasDerivAt`、`deriv`），以及把「割线斜率」接到 `deriv` 上的 `slope`、`dslope` 两个辅助概念；
- 导数与 4.1.21 节 `TendsTo` 的关系：$h \to 0$ 是滤子意义下的极限，序列只是其中一条路径；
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

导数只是极限的一个特例；把极限用在分割求和上就得到积分，而求导与积分在微积分基本定理里互为逆运算。

## 11.1.4 分割与黎曼和

把区间 $[a,b]$ 切成若干段，每段取一点算函数值再乘以段长，然后求和。这一节说明这个和怎样在分割不断加细时稳定下来，以及它与第 12.1 章勒贝格积分的关系。

- 分割、取样点与黎曼和的定义，以及「加细分割时和趋于同一个值」的准确表述；
- 闭区间上的连续函数黎曼可积，并且黎曼积分与勒贝格积分相等；
- 为什么先有测度再谈积分：勒贝格积分把「段长」换成测度，把「分段常值」换成简单函数。

## 11.1.5 定积分与区间积分

Mathlib 把「在 $[a,b]$ 上积分」单独做成一套区间积分，记作 `∫ x in a..b, f x`，它与第 12.1 章的带测度积分通过截断相连。这一节交代这套记号的定义与常用性质。

- 区间积分的定义，以及 $\int_a^b f$ 与 `∫ x in a..b, f x` 的对应；
- 线性、区间可加性，以及 $a > b$ 时的符号约定；
- 区间积分与第 12.1 章勒贝格积分之间的转换引理。

## 11.1.6 微积分基本定理的两个方向

第一方向把积分还原成端点之差：$\int_a^b f' = f(b) - f(a)$；第二方向把积分对上限求导，得到被积函数本身。这一节把两句话都写成精确命题，并交代各自需要什么条件。

- 两个方向的精确陈述：第二方向只需要被积函数连续，第一方向还要求导数在区间上可积，或把条件换成绝对连续；
- 这两个命题在 Mathlib 里的位置与名字（`integral_deriv_eq_sub`、`integral_eq_sub_of_hasDerivAt` 一类）；
- 用它把定积分算成原函数之差，并说明这条定理为什么是「面积」与「变化率」之间唯一的桥。

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="用五个矩形的面积和逼近曲线下的面积">
  <figcaption>图 11.1-2　把区间分成五段、每段取左端点的高，矩形面积之和逼近曲线下的面积；分段越细，误差越小</figcaption>
</figure>

微分与积分都建立在极限上，第 10.1 章讨论连续映射时也已经出现过「逐点」与「整体」的差别。级数把无穷多次加法压成一个极限；一旦每一项都换成函数，「同一个起点是否对所有点都够用」就成了必须回答的问题。

## 11.1.7 级数与部分和

级数不是「无限加下去」，而是部分和序列的极限。这一节把 $\sum_k a_k$ 写成 Lean 里的 `HasSum` 与 `Summable`，并交代绝对收敛与条件收敛的区别。

- 部分和序列、`HasSum`、`Summable` 三个概念的定义与相互关系；
- 绝对收敛蕴含收敛，反之不成立，交错调和级数是标准反例；
- 比较判别法与 $p$-级数：$\sum 1/k^p$ 收敛当且仅当 $p > 1$。

## 11.1.8 函数项级数与逐点收敛

把每一项换成函数，就得到函数项级数；固定 $x$ 之后，它只是一个数项级数。这一节说明逐点收敛的定义，以及它为什么保不住连续性。

- 逐点收敛的量词顺序是 $\forall x, \forall \varepsilon > 0, \exists N$：起点 $N$ 可以依赖 $x$；
- 连续函数列逐点收敛到不连续函数的例子；
- 只有逐点收敛时，极限与积分、导数都不能随便交换。

## 11.1.9 一致收敛与交换极限

一致收敛要求同一个 $N$ 对所有 $x$ 都够用，代价是更强的条件，收益是极限可以与连续、积分、导数交换。这一节把两种收敛并列比较，并说明 Lean 里的写法差别。

- 一致收敛的定义，以及它严格强于逐点收敛；
- Weierstrass 判别法（M-判别法）：由 $\sum_k \lVert f_k \rVert_\infty$ 收敛推出函数项级数一致收敛；
- 一致收敛保持连续性，也是「极限与导数交换」所需的额外条件。

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="部分和逐项逼近极限 π²/6">
  <figcaption>图 11.1-3　部分和 sₙ 随 n 增大逐步逼近 π²/6：点列越来越挤向虚线，收敛的正是这串部分和</figcaption>
</figure>

## 11.1.10 中值定理

11.1.2 节的求导法则只告诉怎么算出导数，不说明导数值能推出什么。中值定理是第一个反过来的结论：导数的符号决定函数的增减。Rolle 定理是它的原型——两端取值相同则中间某点导数为零——拉格朗日形式则由它经一次平移得到。

- 极值点导数为零：内部极值点处 $f'(c) = 0$，这是 Rolle 定理的全部原料；
- 中值定理的几何表述：存在 $c \in (a,b)$ 使 $f'(c) = \dfrac{f(b) - f(a)}{b - a}$，即某点的切线与端点的割线平行，Lean 里对应 `exists_hasDerivAt_eq_slope`；
- 由它推出的两条常用结论：导数恒正（或恒负）时函数严格单调，导数恒为零时函数在区间上是常数；用的时候还要把 11.1.2 节的法则拿来算导数。

## 11.1.11 赋范空间与 Fréchet 导数

11.1.3 节把微分说成「减去一个线性映射后余项是 $o(h)$」，这句话本身就是 Fréchet 导数的定义：不除以 $h$，只用范数衡量余项。这一节讲清 `HasFDerivAt` 与 `fderiv`，并说明它退化到一维时正是 `HasDerivAt`。

- 与一维导数的关系：在 $\mathbb{R}$ 上 `HasDerivAt f f' x` 与 `HasFDerivAt f`（线性映射 $h \mapsto f' \cdot h$）等价（`hasDerivAt_iff_hasFDerivAt` 一类），所以 `deriv` 与 `fderiv` 是同一种导数的两个接口；
- 链式法则与 11.1.2 节的一维版本同形：把两个连续线性映射复合起来，其余步骤照抄；
- 中值不等式 $\lVert f x - f y \rVert \le C \lVert x - y \rVert$：无穷维时中值定理本身不成立（闭球不再紧、极值也取不到），只能退一步用不等式代替等式；
- 高阶导数 `iteratedFDeriv`：把 $n$ 阶导数看成 $n$ 重连续多线性映射，11.1.12 节的泰勒公式正是用它写出来的。

## 11.1.12 泰勒公式与展开

一阶展开在 11.1.3 节已经够用，但当一阶导数为零、或者需要估计误差的阶时，就得逐阶往上加。泰勒公式把 $f$ 写成多项式加余项，Lean 里对应的入口是 `taylor_within_apply` 一类的带余项形式。

- 为什么分析里要逐阶逼近：余项是 $o(h^n)$ 还是 $O(h^{n+1})$，决定了数值计算的精度与迭代的收敛速度，11.1.9 节的一致收敛估计也依赖这类界；
- 两种余项：Peano 形式只要求 $n$ 阶可导，余项写成 $o(h^n)$；Lagrange 形式要求 $n+1$ 阶可导，余项是 $\dfrac{f^{(n+1)}(c)}{(n+1)!} h^{n+1}$，其中 $c$ 落在 $a$ 与 $a+h$ 之间；
- 常见展开：$\exp x = \sum_{k \ge 0} \dfrac{x^k}{k!}$，以及 $\sin$、$\cos$ 的交替级数，在 Lean 里用 `HasSum` 把展开式与函数值接起来；
- 一维与高维的统一：11.1.11 节的 `iteratedFDeriv` 让泰勒公式在赋范空间上保持同一个形状。

## 11.1.13 延伸阅读

- *Mathematics in Lean* 第 12 章（微分学）：[C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- Mathlib 的导数主文件是 [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean)；
- 割线斜率的辅助定义在 [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean)；
- 中值定理与导数的应用在 [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean)；
- 高维的 Fréchet 导数在 [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean)；
- *Mathematics in Lean* 第 13 章（积分与测度论）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- Mathlib 的区间积分主文件是 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)；
- 微积分基本定理本身在 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean)；
- 勒贝格积分的构造在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)；
- *Mathematics in Lean* 第 11 章（拓扑）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) 里的一致连续与一致空间，正是一致收敛所用的拓扑语言；
- 数项级数与 $p$-级数在 [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean)；
- 一致收敛下极限与导数交换在 [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean)；
- 无穷和的一般框架在 [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean)。
