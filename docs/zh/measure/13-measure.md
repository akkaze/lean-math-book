# 12.1 测度与积分

前两部分一直在 ℝ 上做分析，但「长度」「体积」「概率」需要一个统一说法，那就是测度。这一章从 σ-代数讲起，把「哪些集合允许被测量」先定下来。

依赖第 10.1 章的开集，因为 Borel σ-代数正是由开集生成的。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 12.1.1 σ-代数与可测空间

可测空间是「一个集合，加上一族允许被测量的子集」，这族子集要求对补集与可数并封闭。条件看起来技术性很强，实际是为了让「可数可加」这条公理不自相矛盾。

- σ-代数的三条封闭性（含全集、对补、对可数并），以及由开集生成 Borel σ-代数的做法；
- 为什么不能对 $\mathbb{R}$ 的所有子集都定义长度：不可测集存在，这里只陈述结论；
- Mathlib 中 `MeasurableSpace` 与 `MeasurableSet` 的用法。

## 12.1.2 测度的定义与基本性质

测度是从可测集到 $[0, \infty]$ 的函数，要求空集取零、对可数不交并可加。这一节把可数可加当成唯一的公理，其余性质（单调、次可加、从下方连续）都从它推出来。

- 测度三公理，以及 `MeasureTheory.Measure` 中对应的字段；
- 单调性与可数次可加性的证明思路；
- 三个例子：计数测度、概率测度、$\mathbb{R}$ 上的长度。

## 12.1.3 勒贝格测度

勒贝格测度是「长度」在 $\mathbb{R}$ 上的标准实现：先用区间长度之和的下确界定义外测度，再用 Carathéodory 条件筛出真正可测的集合。

这一节只讲构造的四个步骤，完整验证留给正文。

- 外测度的定义与它为什么只是次可加而不是可加；
- Carathéodory 可测条件，以及它筛出的集合族为什么构成 σ-代数；
- 区间、开集、闭集的勒贝格测度，以及平移不变性。

有了测度，积分就不必再靠分割与上下确界：先积简单函数，再用逼近推广到一切可测函数，极限与积分能否交换也就有了明确答案。

## 12.1.4 可测函数

可测函数是「把可测集拉回可测集」的函数，等价说法是每个区间的前像可测。它是勒贝格积分真正作用的对象，比连续函数宽得多，也更适合作极限。

- 定义与几个等价刻画（开集前像可测、区间前像可测）；
- 可测函数的和、积、逐点极限仍可测；
- 连续函数一定 Borel 可测，与第 10.1.4 节的连续性对照一下。

## 12.1.5 从简单函数到积分

积分分三步走：

1. 非负简单函数的加权和；
2. 非负可测函数取上确界；
3. 一般函数拆成正负部。

每一步只用到 12.1.2 节的测度公理，不再需要任何分割技巧。

- 简单函数 $\sum_i c_i \mathbf{1}_{A_i}$ 的积分定义；
- 单调逼近：非负可测函数是一列简单函数的上升极限；
- 可积性的定义，以及「积分有限」与「绝对可积」的关系。

## 12.1.6 三条收敛定理

黎曼积分最麻烦的地方是极限与积分不能随便交换；勒贝格积分用三条定理把这件事讲清楚：单调收敛、Fatou 引理、控制收敛。这一节只陈述条件与结论，并说明控制收敛里那个「可积的控制函数」为什么省不掉。

- 单调收敛定理：单调上升的非负可测函数可以逐项取极限再积分；
- Fatou 引理：它是从单调收敛通往控制收敛的中间台阶；
- 控制收敛定理，以及去掉控制函数后结论失效的反例。

## 12.1.7 延伸阅读

- *Mathematics in Lean* 第 13 章（Integration and Measure Theory）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- 可测空间在 [`Mathlib/MeasureTheory/MeasurableSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/MeasurableSpace/Basic.lean)；
- 测度空间在 [`Mathlib/MeasureTheory/Measure/MeasureSpace.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/MeasureSpace.lean)；
- 勒贝格测度在 [`Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean)；
- 简单函数在 [`Mathlib/MeasureTheory/Function/SimpleFunc.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Function/SimpleFunc.lean)；
- 积分的主文件是 [`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)；
- 勒贝格积分的专门内容在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)。
