# 7.1 测度空间

<p class="lede">前两部分一直在 ℝ 上做分析，但「长度」「体积」「概率」需要一个统一说法，那就是测度。这一章从 σ-代数讲起，把「哪些集合允许被测量」先定下来。依赖第 5.1 章的开集，因为 Borel σ-代数正是由开集生成的。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 7.1.1 σ-代数与可测空间

可测空间是「一个集合，加上一族允许被测量的子集」，这族子集要求对补集与可数并封闭。条件看起来技术性很强，实际是为了让「可数可加」这条公理不自相矛盾。

- σ-代数的三条封闭性（含全集、对补、对可数并），以及由开集生成 Borel σ-代数的做法；
- 为什么不能对 $\mathbb{R}$ 的所有子集都定义长度：不可测集存在，这里只陈述结论；
- Mathlib 中 `MeasurableSpace` 与 `MeasurableSet` 的用法。

## 7.1.2 测度的定义与基本性质

测度是从可测集到 $[0, \infty]$ 的函数，要求空集取零、对可数不交并可加。这一节把可数可加当成唯一的公理，其余性质（单调、次可加、从下方连续）都从它推出来。

- 测度三公理，以及 `MeasureTheory.Measure` 中对应的字段；
- 单调性与可数次可加性的证明思路；
- 三个例子：计数测度、概率测度、$\mathbb{R}$ 上的长度。

## 7.1.3 勒贝格测度

勒贝格测度是「长度」在 $\mathbb{R}$ 上的标准实现：先用区间长度之和的下确界定义外测度，再用 Carathéodory 条件筛出真正可测的集合。这一节只讲构造的四个步骤，完整验证留给正文。

- 外测度的定义与它为什么只是次可加而不是可加；
- Carathéodory 可测条件，以及它筛出的集合族为什么构成 σ-代数；
- 区间、开集、闭集的勒贝格测度，以及平移不变性。

## 7.1.4 延伸阅读

- *Mathematics in Lean* 第 13 章（Integration and Measure Theory）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- 可测空间在 [`Mathlib/MeasureTheory/MeasurableSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/MeasurableSpace/Basic.lean)；
- 测度空间在 [`Mathlib/MeasureTheory/Measure/MeasureSpace.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/MeasureSpace.lean)；
- 勒贝格测度在 [`Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean)。
