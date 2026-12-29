# 10.1 拓扑

4.1.21 节起用 ε 与 N 把「靠近」写成了一串不等式。这一章把那些不等式拆开来看：真正被用到的只有距离的三条性质，因此同一个说法可以搬到函数空间、矩阵空间，甚至离散的点集上。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 10.1.1 距离与度量空间

度量空间把「距离」单独拎出来当数学对象：只保留三条公理——自身距离为零、距离对称、三角不等式——其余一概不管。这样做的收益是，$\mathbb{R}$ 上的绝对值、$\mathbb{R}^n$ 上的欧氏距离、函数空间上的上确界距离都能套进同一个定义，后面关于开集与连续的定理只需证明一次。

- 三条公理逐条写成 Lean 命题，并对照 `MetricSpace` 的 `dist_self`、`dist_comm`、`dist_triangle` 三个字段；
- $\mathbb{R}$、$\mathbb{R}^n$、离散度量三个例子，说明同一个集合上可以装不同的距离；
- 三角不等式在证明中的用法：为什么几乎所有估计都要先把它凑出来。

## 10.1.2 开球、开集与邻域

开球是「到球心距离小于半径」的点集，开集则是每个点都自带一个足够小的开球。这一节要把「开」这个形容词变成一个可以用量词逐个检查的性质，并交代它对任意并、有限交封闭，对无限交不封闭。

- 开球与开集的定义，以及「开集等于每点含一个开球」这条等价说法；
- 任意并、有限交仍开；反例是 $\bigcap_{n \ge 1} \left(-\tfrac{1}{n}, \tfrac{1}{n}\right)$，它的交只有单点 $\{0\}$；
- 闭集作为开集的补，以及闭包与内部的最简定义。

## 10.1.3 从 ε-N 到邻域语言

4.1.21 节的 `TendsTo` 只用到了「$|a_n - L| < \varepsilon$」，也就是「$a_n$ 落在 $L$ 的 $\varepsilon$ 球里」。把这句话换成「落在某个邻域里」，收敛的定义就从 $\mathbb{R}$ 搬到了任何度量空间，而证明骨架一字不改。

- 用开球重述 `TendsTo`，并与 4.1.21 节的定义逐行对照，确认量词顺序没有变；
- 点在闭包中当且仅当存在序列收敛到它，这条在度量空间里成立，在一般拓扑空间里不成立；
- 为什么值得做这种改写：后面的定理只写一次，就能同时覆盖数与函数。

把「靠近」翻译成开集之后，就可以用开集定义连续，再用紧性把「逐点成立」升级成「一致成立」。

## 10.1.4 连续性：从 ε-δ 到开集原像

在度量空间里，$\varepsilon$-$\delta$ 定义可以照抄；真正的升级是「每个开集的原像仍是开集」，这条定义里没有 $\varepsilon$，所以在没有距离的空间里也能用。这一节要说明两种定义等价，以及为什么后者更适合拿来做定理。

- $\varepsilon$-$\delta$ 定义，以及 Mathlib 中 `Continuous` 的写法；
- 开集原像刻画，及其与 $\varepsilon$-$\delta$ 的等价证明思路（取球、再取回半径）；
- 一组最小例子：恒等映射、常函数、连续函数的复合都连续。

## 10.1.5 紧性：开覆盖定义

紧集的定义是「任意开覆盖都有有限子覆盖」。它看起来抽象，作用却非常具体：把局部信息压成整体信息，于是极值定理、一致连续性都从它出来。

- 开覆盖与有限子覆盖的定义，以及「紧集不一定是闭集」在非 Hausdorff 空间里的情形；
- Heine–Borel 定理：$\mathbb{R}^n$ 中紧当且仅当有界闭；
- 紧集的连续像仍是紧集，由此得到「闭区间上连续函数取到最大值」。

## 10.1.6 紧性与序列

在度量空间里，紧性等价于「每个序列都有收敛子列」，这对分析最顺手，因为 4.1.21 节起的 $\varepsilon$-$N$ 语言可以直接接手。这一节把两种紧性接起来，只讲路线，不写完整证明。

- 序列紧推出紧的证明路线：反证，用有限覆盖挑出矛盾；
- 紧集上的连续函数一致连续，这是极值定理的孪生结论；
- 为什么一般拓扑空间里要改用网或滤子来替代序列。

## 10.1.7 延伸阅读

- *Mathematics in Lean* 第 11 章（Topology）：[C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- Mathlib 的 [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Basic.lean) 是拓扑空间的主文件；
- 度量空间本身在 [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean)；
- 积、商、子空间等构造在 [`Mathlib/Topology/Constructions.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Constructions.lean)；
- 连续性在 [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean)；
- 紧性在 [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean)。
