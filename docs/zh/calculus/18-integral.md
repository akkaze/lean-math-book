# 8.2 积分与微积分基本定理

<p class="lede">第 8.1 章把导数写成差商的极限，第 7.1 与 7.2 章把积分搭在测度上。这一章把两条线接起来：曲线下的面积可以用分割求和逼近，而求导与积分在基本定理里互为逆运算。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 8.2.1 分割与黎曼和

把区间 $[a,b]$ 切成若干段，每段取一点算函数值再乘以段长，然后求和。这一节说明这个和怎样在分割不断加细时稳定下来，以及它与第 7.2 章勒贝格积分的关系。

- 分割、取样点与黎曼和的定义，以及「加细分割时和趋于同一个值」的准确表述；
- 闭区间上的连续函数黎曼可积，并且黎曼积分与勒贝格积分相等；
- 为什么先有测度再谈积分：勒贝格积分把「段长」换成测度，把「分段常值」换成简单函数。

## 8.2.2 定积分与区间积分

Mathlib 把「在 $[a,b]$ 上积分」单独做成一套区间积分，记作 `∫ x in a..b, f x`，它与第 7.2 章的带测度积分通过截断相连。这一节交代这套记号的定义与常用性质。

- 区间积分的定义，以及 $\int_a^b f$ 与 `∫ x in a..b, f x` 的对应；
- 线性、区间可加性，以及 $a > b$ 时的符号约定；
- 区间积分与第 7.2 章勒贝格积分之间的转换引理。

## 8.2.3 微积分基本定理的两个方向

第一方向把积分还原成端点之差：$\int_a^b f' = f(b) - f(a)$；第二方向把积分对上限求导，得到被积函数本身。这一节把两句话都写成精确命题，并交代各自需要什么条件。

- 两个方向的精确陈述：第二方向只需要被积函数连续，第一方向还要求导数在区间上可积，或把条件换成绝对连续；
- 这两个命题在 Mathlib 里的位置与名字（`integral_deriv_eq_sub`、`integral_eq_sub_of_hasDerivAt` 一类）；
- 用它把定积分算成原函数之差，并说明这条定理为什么是「面积」与「变化率」之间唯一的桥。

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="用五个矩形的面积和逼近曲线下的面积">
  <figcaption>图 8.2-1　把区间分成五段、每段取左端点的高，矩形面积之和逼近曲线下的面积；分段越细，误差越小</figcaption>
</figure>

## 8.2.4 延伸阅读

- *Mathematics in Lean* 第 13 章（积分与测度论）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- Mathlib 的区间积分主文件是 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean)；
- 微积分基本定理本身在 [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean)；
- 勒贝格积分的构造在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)。
