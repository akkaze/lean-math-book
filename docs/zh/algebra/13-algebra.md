# 9.1 群与环

第 3.3 章已经拿群做过类型类的演示，当时的重点是「结构怎么写」。

这一章把演示换成正式内容：群的公理、子群、同态，以及把三者串起来的第一同构定理。它建立在第 3.3 章的类型类之上。

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 9.1.1 群的定义与例子

群是集合加上乘法、单位元、逆元，再配上结合律等几条公理。第 3.3 章已经让你证过其中一两条，这一节补全定义、给出一组标准例子，并说明为什么乘法在 Lean 里是 `Mul` 类型类，而不是一个额外的函数参数。

- `Group` 与 `AddGroup` 两套名字的对应关系，以及 `Monoid` 在这个层级里的位置；
- 四个例子：$\mathbb{Z}$ 上的加法、$\mathbb{Z}/n\mathbb{Z}$、置换群、可逆矩阵群；
- 哪些性质是结构字段，哪些必须自己证（例如逆元的唯一性）。

## 9.1.2 子群与陪集

子群是对乘法与逆元封闭的非空子集，等价而更省事的判据是「对任意 $a, b \in H$ 有 $a b^{-1} \in H$」。

陪集把群切成大小相同的块，由此得到拉格朗日定理：子群的阶整除群的阶。

- `Subgroup` 的定义，以及用 `Subgroup.mem` 展开成员关系的习惯写法；
- 左陪集、商集 $G/H$ 与指数 $[G : H]$ 的定义；
- 拉格朗日定理的证明骨架，以及它的推论：元素的阶整除群的阶。

## 9.1.3 同态、核与像

同态是保持乘法的映射。它的核是正规子群，像是子群，而「核只含单位元」恰好刻画单射——这条链条最后汇成第一同构定理。

- `MonoidHom` 与 `AddMonoidHom`，以及 `map_mul` 这类引理的用法；
- 核、像、正规子群的定义与相互包含关系；
- 第一同构定理 $G/\ker\varphi \cong \operatorname{im}\varphi$ 的陈述与证明路线：先造映射，再证良定义、单射、满射。

有了群，环只是在加法群上再叠一个乘法；域则要求除法几乎处处可用。

下面三节把这三层关系摆清楚，并说明商环为什么必须模掉理想而不是随便一个子环。

## 9.1.4 环与交换环

环在加法上是交换群，在乘法上是幺半群，两个运算由分配律粘在一起。Lean 把这一串性质拆成 `AddCommGroup`、`Monoid`、`Distrib`、`Ring` 几层，写证明时要清楚某条引理属于哪一层。

- `Semiring`、`Ring`、`CommRing` 的层级关系，以及 `CommRing` 比 `Ring` 多出的那条公理；
- 例子：$\mathbb{Z}$、多项式环 $\mathbb{Z}[x]$、$\mathbb{R}$ 上的 $n$ 阶矩阵环（非交换）；
- 由公理推出的常用恒等式，例如 $0 \cdot a = 0$ 与 $(-a) \cdot b = -(a \cdot b)$。

## 9.1.5 理想与商环

商环不能随便除以一个子环：必须模掉对乘法封闭的加法子群，也就是理想。这一节说明理想的定义、商环的乘法为什么良定义，以及核与理想之间的一一对应。

- `Ideal` 的定义与 `Ideal.Quotient` 的构造；
- 商环乘法良定义性的证明要点：差的归属；
- 环同态的核是理想，反过来每个理想都是某个商映射的核。

## 9.1.6 域与域扩张

域是每个非零元都可逆的交换环。

有了它，$\mathbb{Q}$、$\mathbb{R}$、$\mathbb{C}$ 与有限域才被放进同一套语言，后面的线性代数与伽罗瓦理论都从这里起步。

- `Field` 的定义，以及 `div`、`inv` 在 Lean 中的来源；
- 素域、特征，以及有限域 $\mathbb{F}_p$ 的例子；
- 域扩张的最简定义，并用 $\mathbb{Q}(\sqrt{2})$ 说明「添加一个元素」到底添加了什么。

## 9.1.7 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 群的定义在 [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean)；
- 同态在 [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean)；
- 拓扑群在 [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean)，是与第 11.1 章的接口；
- 环的定义在 [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean)；
- 域的定义在 [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean)；
- 理想与商环在 [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) 与 [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean)。
