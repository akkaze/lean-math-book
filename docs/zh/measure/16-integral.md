# 7.2 可测函数与积分

<p class="lede">有了测度，积分就不必再靠分割与上下确界：先积简单函数，再用逼近推广到一切可测函数，极限与积分能否交换也就有了明确答案。依赖第 7.1 章。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 7.2.1 可测函数

可测函数是「把可测集拉回可测集」的函数，等价说法是每个区间的前像可测。它是勒贝格积分真正作用的对象，比连续函数宽得多，也更适合作极限。

- 定义与几个等价刻画（开集前像可测、区间前像可测）；
- 可测函数的和、积、逐点极限仍可测；
- 连续函数一定 Borel 可测，与第 5.2 章的连续性对照一下。

## 7.2.2 从简单函数到积分

积分分三步走：非负简单函数的加权和、非负可测函数取上确界、一般函数拆成正负部。每一步只用到上一章的测度公理，不再需要任何分割技巧。

- 简单函数 $\sum_i c_i \mathbf{1}_{A_i}$ 的积分定义；
- 单调逼近：非负可测函数是一列简单函数的上升极限；
- 可积性的定义，以及「积分有限」与「绝对可积」的关系。

## 7.2.3 三条收敛定理

黎曼积分最麻烦的地方是极限与积分不能随便交换；勒贝格积分用三条定理把这件事讲清楚：单调收敛、Fatou 引理、控制收敛。这一节只陈述条件与结论，并说明控制收敛里那个「可积的控制函数」为什么省不掉。

- 单调收敛定理：单调上升的非负可测函数可以逐项取极限再积分；
- Fatou 引理：它是从单调收敛通往控制收敛的中间台阶；
- 控制收敛定理，以及去掉控制函数后结论失效的反例。

## 7.2.4 延伸阅读

- *Mathematics in Lean* 第 13 章（Integration and Measure Theory）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- 简单函数在 [`Mathlib/MeasureTheory/Function/SimpleFunc.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Function/SimpleFunc.lean)；
- 积分的主文件是 [`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)；
- 勒贝格积分的专门内容在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)。
