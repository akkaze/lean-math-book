# 11.2 积分与级数

导数只是极限的一个特例；把极限用在分割求和上就得到积分，而求导与积分在微积分基本定理里互为逆运算。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 11.2.1 分割与黎曼和

把区间 $[a,b]$ 切成若干段，每段取一点算函数值再乘以段长，然后求和。这一节说明这个和怎样在分割不断加细时稳定下来，以及它与第 12.1 章勒贝格积分的关系。

- 分割、取样点与黎曼和的定义，以及「加细分割时和趋于同一个值」的准确表述；
- 闭区间上的连续函数黎曼可积，并且黎曼积分与勒贝格积分相等；
- 为什么先有测度再谈积分：勒贝格积分把「段长」换成测度，把「分段常值」换成简单函数。

## 11.2.2 定积分与区间积分

Mathlib 把「在 $[a,b]$ 上积分」单独做成一套区间积分，记作 `∫ x in a..b, f x`，它与第 12.1 章的带测度积分通过截断相连。这一节交代这套记号的定义与常用性质。

- 区间积分的定义，以及 $\int_a^b f$ 与 `∫ x in a..b, f x` 的对应；
- 线性、区间可加性，以及 $a > b$ 时的符号约定；
- 区间积分与第 12.1 章勒贝格积分之间的转换引理。

## 11.2.3 微积分基本定理的两个方向

第一方向把积分还原成端点之差：$\int_a^b f' = f(b) - f(a)$；第二方向把积分对上限求导，得到被积函数本身。这一节把两句话都写成精确命题，并交代各自需要什么条件。

- 两个方向的精确陈述：第二方向只需要被积函数连续，第一方向还要求导数在区间上可积，或把条件换成绝对连续；
- 这两个命题在 Mathlib 里的位置与名字（`integral_deriv_eq_sub`、`integral_eq_sub_of_hasDerivAt` 一类）；
- 用它把定积分算成原函数之差，并说明这条定理为什么是「面积」与「变化率」之间唯一的桥。

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="用五个矩形的面积和逼近曲线下的面积">
  <figcaption>图 11.2-1　把区间分成五段、每段取左端点的高，矩形面积之和逼近曲线下的面积；分段越细，误差越小</figcaption>
</figure>

图里就是黎曼和的全部构造：

- 把区间分成若干段，每段取一点算函数值，乘以段长，得到一个小矩形；
- 五段矩形面积相加就是这个黎曼和，分段越细误差越小，取极限就得到 $\int_a^b f$。

微分与积分都建立在极限上，第 10.1 章讨论连续映射时也已经出现过「逐点」与「整体」的差别。级数把无穷多次加法压成一个极限；一旦每一项都换成函数，「同一个起点是否对所有点都够用」就成了必须回答的问题。

## 11.2.4 级数与部分和

级数不是「无限加下去」，而是部分和序列的极限。这一节把 $\sum_k a_k$ 写成 Lean 里的 `HasSum` 与 `Summable`，并交代绝对收敛与条件收敛的区别。

- 部分和序列、`HasSum`、`Summable` 三个概念的定义与相互关系；
- 绝对收敛蕴含收敛，反之不成立，交错调和级数是标准反例；
- 比较判别法与 $p$-级数：$\sum 1/k^p$ 收敛当且仅当 $p > 1$。

## 11.2.5 函数项级数与逐点收敛

把每一项换成函数，就得到函数项级数；固定 $x$ 之后，它只是一个数项级数。这一节说明逐点收敛的定义，以及它为什么保不住连续性。

- 逐点收敛的量词顺序是 $\forall x, \forall \varepsilon > 0, \exists N$：起点 $N$ 可以依赖 $x$；
- 连续函数列逐点收敛到不连续函数的例子；
- 只有逐点收敛时，极限与积分、导数都不能随便交换。

## 11.2.6 一致收敛与交换极限

一致收敛要求同一个 $N$ 对所有 $x$ 都够用，代价是更强的条件，收益是极限可以与连续、积分、导数交换。这一节把两种收敛并列比较，并说明 Lean 里的写法差别。

- 一致收敛的定义，以及它严格强于逐点收敛；
- Weierstrass 判别法（M-判别法）：由 $\sum_k \lVert f_k \rVert_\infty$ 收敛推出函数项级数一致收敛；
- 一致收敛保持连续性，也是「极限与导数交换」所需的额外条件。

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="部分和逐项逼近极限 π²/6">
  <figcaption>图 11.2-2　部分和 sₙ 随 n 增大逐步逼近 π²/6：点列越来越挤向虚线，收敛的正是这串部分和</figcaption>
</figure>

图读的是「收敛」本身：

- 每加一项就得到一个新的部分和 $s_n$，点列一个比一个更靠近虚线；
- 逼近的目标是 $\pi^2/6$，也就是级数的和；
- 「越来越挤向同一点」正是 `HasSum` 的内容，11.2.4 节把它写成部分和序列的极限。

## 11.2.7 延伸阅读

- *Mathematics in Lean* 第 13 章（积分与测度论）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- Mathlib 的区间积分主文件是 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)；
- 微积分基本定理本身在 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean)；
- 勒贝格积分的构造在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)；
- *Mathematics in Lean* 第 11 章（拓扑）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) 里的一致连续与一致空间，正是一致收敛所用的拓扑语言；
- 数项级数与 $p$-级数在 [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean)；
- 一致收敛下极限与导数交换在 [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean)；
- 无穷和的一般框架在 [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean)。
