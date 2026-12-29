# 8.1 导数与微分

<p class="lede">第 4.4 章用 ε 与 N 把「靠近」写成一串不等式，第 5.1 章又把那串不等式抽象成了邻域。这一章回到最初的那个商：$\tfrac{f(a+h)-f(a)}{h}$。导数就是它在 $h \to 0$ 时的极限，微分则是这个极限给出的线性近似。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 8.1.1 差商与导数

导数把「一点处的变化率」写成极限：固定 $a$，让增量 $h$ 趋于零，差商的极限就是 $f'(a)$。这一节要把这个定义写成 Lean 里可以展开的形式，并交代它与第 4.4 章收敛定义的接口。

- 差商与导数在 Mathlib 中的定义（`HasDerivAt`、`deriv`），以及把「割线斜率」接到 `deriv` 上的 `slope`、`dslope` 两个辅助概念；
- 导数与第 4.4 章 `TendsTo` 的关系：$h \to 0$ 是滤子意义下的极限，序列只是其中一条路径；
- 可导必连续、连续不一定可导，反例是 $x \mapsto |x|$ 在 $0$ 处。

## 8.1.2 求导法则

求导法则的作用是把复杂表达式的导数化归成简单表达式的导数。这一节按「线性、乘积、商、复合」的顺序给出四条法则，并说明它们在 Lean 里以什么形式被套用。

- 四条法则，以及每条法则的证明都要先把增量 $h$ 写成「两块之差」的技巧（乘积法则的中间项是 $f(x+h)g(x)$）；
- 初等函数的导数表：多项式、$\exp$、$\log$、$\sin$、$\cos$，以及 `simp` 能自动处理到什么程度；
- 链式法则在坐标变换里的用法，以及它与 8.1.3 节线性近似的联系。

## 8.1.3 微分与线性近似

导数给出的是线性近似：$f(a+h) \approx f(a) + f'(a)h$，误差比 $h$ 更快趋于零。这一节把「近似」写成一阶展开，并说明微分为何在高维时要换成线性映射。

- 一阶展开 $f(a+h) = f(a) + f'(a)h + o(h)$，以及它在 Lean 里写成小 o 记号的形式；
- 微分记号 $\mathrm{d}f = f'(a)\,\mathrm{d}x$ 的来源：它就是那条切线给出的线性函数；
- 从一维导数到 $\mathbb{R}^n$ 的 Fréchet 导数：高维时「除以 $h$」不再有意义，只能改成「减去一个线性映射后余项是 $o(h)$」。

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="割线趋于切线：导数是差商的极限">
  <figcaption>图 8.1-1　割线 PQ 的斜率是差商；让 Q 沿曲线滑向 P，割线就落到 P 处的切线上</figcaption>
</figure>

## 8.1.4 延伸阅读

- *Mathematics in Lean* 第 12 章（微分学）：[C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- Mathlib 的导数主文件是 [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean)；
- 割线斜率的辅助定义在 [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean)；
- 中值定理与导数的应用在 [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean)；
- 高维的 Fréchet 导数在 [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean)。
