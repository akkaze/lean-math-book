# 5.2 连续映射与紧性

<p class="lede">上一章把「靠近」翻译成了开集，这一章用开集定义连续，再用紧性把「逐点成立」升级成「一致成立」。依赖第 5.1 章，回头会用到第 4.4 章的序列语言。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 5.2.1 连续性：从 ε-δ 到开集原像

在度量空间里，$\varepsilon$-$\delta$ 定义可以照抄；真正的升级是「每个开集的原像仍是开集」，这条定义里没有 $\varepsilon$，所以在没有距离的空间里也能用。这一节要说明两种定义等价，以及为什么后者更适合拿来做定理。

- $\varepsilon$-$\delta$ 定义，以及 Mathlib 中 `Continuous` 的写法；
- 开集原像刻画，及其与 $\varepsilon$-$\delta$ 的等价证明思路（取球、再取回半径）；
- 一组最小例子：恒等映射、常函数、连续函数的复合都连续。

## 5.2.2 紧性：开覆盖定义

紧集的定义是「任意开覆盖都有有限子覆盖」。它看起来抽象，作用却非常具体：把局部信息压成整体信息，于是极值定理、一致连续性都从它出来。

- 开覆盖与有限子覆盖的定义，以及「紧集不一定是闭集」在非 Hausdorff 空间里的情形；
- Heine–Borel 定理：$\mathbb{R}^n$ 中紧当且仅当有界闭；
- 紧集的连续像仍是紧集，由此得到「闭区间上连续函数取到最大值」。

## 5.2.3 紧性与序列

在度量空间里，紧性等价于「每个序列都有收敛子列」，这对分析最顺手，因为第 4.4 章的 $\varepsilon$-$N$ 语言可以直接接手。这一节把两种紧性接起来，只讲路线，不写完整证明。

- 序列紧推出紧的证明路线：反证，用有限覆盖挑出矛盾；
- 紧集上的连续函数一致连续，这是极值定理的孪生结论；
- 为什么一般拓扑空间里要改用网或滤子来替代序列。

## 5.2.4 延伸阅读

- *Mathematics in Lean* 第 11 章（Topology）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- 连续性在 [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean)；
- 紧性在 [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean)；
- 度量空间与序列的语言在 [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean)。
