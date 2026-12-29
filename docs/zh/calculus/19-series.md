# 8.3 级数与一致收敛

<p class="lede">第 8.1 与 8.2 章把微分和积分都建立在极限上，第 5.2 章讨论连续映射时也已经出现过「逐点」与「整体」的差别。级数把无穷多次加法压成一个极限；一旦每一项都换成函数，「同一个起点是否对所有点都够用」就成了必须回答的问题。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 8.3.1 级数与部分和

级数不是「无限加下去」，而是部分和序列的极限。这一节把 $\sum_k a_k$ 写成 Lean 里的 `HasSum` 与 `Summable`，并交代绝对收敛与条件收敛的区别。

- 部分和序列、`HasSum`、`Summable` 三个概念的定义与相互关系；
- 绝对收敛蕴含收敛，反之不成立，交错调和级数是标准反例；
- 比较判别法与 $p$-级数：$\sum 1/k^p$ 收敛当且仅当 $p > 1$。

## 8.3.2 函数项级数与逐点收敛

把每一项换成函数，就得到函数项级数；固定 $x$ 之后，它只是一个数项级数。这一节说明逐点收敛的定义，以及它为什么保不住连续性。

- 逐点收敛的量词顺序是 $\forall x, \forall \varepsilon > 0, \exists N$：起点 $N$ 可以依赖 $x$；
- 连续函数列逐点收敛到不连续函数的例子；
- 只有逐点收敛时，极限与积分、导数都不能随便交换。

## 8.3.3 一致收敛与交换极限

一致收敛要求同一个 $N$ 对所有 $x$ 都够用，代价是更强的条件，收益是极限可以与连续、积分、导数交换。这一节把两种收敛并列比较，并说明 Lean 里的写法差别。

- 一致收敛的定义，以及它严格强于逐点收敛；
- Weierstrass 判别法（M-判别法）：由 $\sum_k \lVert f_k \rVert_\infty$ 收敛推出函数项级数一致收敛；
- 一致收敛保持连续性，也是「极限与导数交换」所需的额外条件。

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="部分和逐项逼近极限 π²/6">
  <figcaption>图 8.3-1　部分和 $s_n$ 随 $n$ 增大逐步逼近 $\pi^2/6$：点列越来越挤向虚线，收敛的正是这串部分和</figcaption>
</figure>

## 8.3.4 延伸阅读

- *Mathematics in Lean* 第 11 章（拓扑）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) 里的一致连续与一致空间，正是一致收敛所用的拓扑语言；
- 数项级数与 $p$-级数在 [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean)；
- 一致收敛下极限与导数交换在 [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean)；
- 无穷和的一般框架在 [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean)。
