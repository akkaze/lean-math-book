# 6.2 环与域

<p class="lede">有了群，环只是在加法群上再叠一个乘法；域则要求除法几乎处处可用。这一章把这三层关系摆清楚，并说明商环为什么必须模掉理想而不是随便一个子环。依赖第 6.1 章。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 6.2.1 环与交换环

环在加法上是交换群，在乘法上是幺半群，两个运算由分配律粘在一起。Lean 把这一串性质拆成 `AddCommGroup`、`Monoid`、`Distrib`、`Ring` 几层，写证明时要清楚某条引理属于哪一层。

- `Semiring`、`Ring`、`CommRing` 的层级关系，以及 `CommRing` 比 `Ring` 多出的那条公理；
- 例子：$\mathbb{Z}$、多项式环 $\mathbb{Z}[x]$、$\mathbb{R}$ 上的 $n$ 阶矩阵环（非交换）；
- 由公理推出的常用恒等式，例如 $0 \cdot a = 0$ 与 $(-a) \cdot b = -(a \cdot b)$。

## 6.2.2 理想与商环

商环不能随便除以一个子环：必须模掉对乘法封闭的加法子群，也就是理想。这一节说明理想的定义、商环的乘法为什么良定义，以及核与理想之间的一一对应。

- `Ideal` 的定义与 `Ideal.Quotient` 的构造；
- 商环乘法良定义性的证明要点：差的归属；
- 环同态的核是理想，反过来每个理想都是某个商映射的核。

## 6.2.3 域与域扩张

域是每个非零元都可逆的交换环。有了它，$\mathbb{Q}$、$\mathbb{R}$、$\mathbb{C}$ 与有限域才被放进同一套语言，后面的线性代数与伽罗瓦理论都从这里起步。

- `Field` 的定义，以及 `div`、`inv` 在 Lean 中的来源；
- 素域、特征，以及有限域 $\mathbb{F}_p$ 的例子；
- 域扩张的最简定义，并用 $\mathbb{Q}(\sqrt{2})$ 说明「添加一个元素」到底添加了什么。

## 6.2.4 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 环的定义在 [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean)；
- 域的定义在 [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean)；
- 理想与商环在 [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) 与 [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean)。
