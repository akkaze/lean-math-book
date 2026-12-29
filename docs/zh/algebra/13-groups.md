# 6.1 群与同态

<p class="lede">第 3.3 章已经拿群做过类型类的演示，当时的重点是「结构怎么写」。这一章把演示换成正式内容：群的公理、子群、同态，以及把三者串起来的第一同构定理。依赖第 3.3 章。</p>

!!! note "写作中"

    本章目前只有结构骨架，正文与插图仍在撰写。

## 6.1.1 群的定义与例子

群是集合加上乘法、单位元、逆元，再配上结合律等几条公理。第 3.3 章已经让你证过其中一两条，这一节补全定义、给出一组标准例子，并说明为什么乘法在 Lean 里是 `Mul` 类型类，而不是一个额外的函数参数。

- `Group` 与 `AddGroup` 两套名字的对应关系，以及 `Monoid` 在这个层级里的位置；
- 四个例子：$\mathbb{Z}$ 上的加法、$\mathbb{Z}/n\mathbb{Z}$、置换群、可逆矩阵群；
- 哪些性质是结构字段，哪些必须自己证（例如逆元的唯一性）。

## 6.1.2 子群与陪集

子群是对乘法与逆元封闭的非空子集，等价而更省事的判据是「对任意 $a, b \in H$ 有 $a b^{-1} \in H$」。陪集把群切成大小相同的块，由此得到拉格朗日定理：子群的阶整除群的阶。

- `Subgroup` 的定义，以及用 `Subgroup.mem` 展开成员关系的习惯写法；
- 左陪集、商集 $G/H$ 与指数 $[G : H]$ 的定义；
- 拉格朗日定理的证明骨架，以及它的推论：元素的阶整除群的阶。

## 6.1.3 同态、核与像

同态是保持乘法的映射。它的核是正规子群，像是子群，而「核只含单位元」恰好刻画单射——这条链条最后汇成第一同构定理。

- `MonoidHom` 与 `AddMonoidHom`，以及 `map_mul` 这类引理的用法；
- 核、像、正规子群的定义与相互包含关系；
- 第一同构定理 $G/\ker\varphi \cong \operatorname{im}\varphi$ 的陈述与证明路线：先造映射，再证良定义、单射、满射。

## 6.1.4 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 群的定义在 [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean)；
- 同态在 [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean)；
- 拓扑群在 [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean)，是与第 5.1 章的接口。
