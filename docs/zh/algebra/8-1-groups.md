# 8.1 群

第 2.3 章拿群做过类型类的演示，重点是「结构怎么写」；这一章换成正式内容：群的公理、子群、同态，以及把三者串起来的第一同构定理。

工具也换了：第 2.3 章的 `Group`、`Subgroup` 与整个 Mathlib 都不在本地工具链里（实测 `unknown identifier`），所以本章的结构与谓词全部手写，只靠核心库编译：

- 群 = 一个类型 + 乘法、单位、逆，加三条公理；
- 子群与核都是谓词，商结构留给纸面；
- 同态的核只含单位，当且仅当它是单射。

## 8.1.1 群的定义与例子

先看一个能算的：钟面上的加法，$3$ 点过 $5$ 小时是 $2$ 点，也就是 $3 + 5 = 2$（模 $6$）。这一族数只取 $0$ 到 $5$，相加越过上界便绕回下端，单位元是 $0$，每个数都有逆元把它加回 $0$。

**群就是把这种「可反复施加、也可撤销」的运算抽出来，只留三条规则。**三条规则是结合律、有单位元、有逆元；「两个元素合起来还在集合里」这条封闭性已经写进运算本身的类型，不用另立公理。名字抽象，落到例子上只问两件事——两个元素如何合成一个，以及合成之后如何还原。

纸面上的群是一个集合配三个运算 $(G, \cdot, 1, {}^{-1})$ 与三条公理：结合律 $(ab)c = a(bc)$、单位律 $1a = a1 = a$、逆元律 $a^{-1}a = aa^{-1} = 1$。

Lean 把运算与公理一起装进字段，公理因此能被 `rw` 直接引用。写成 `structure` 而不是 `class`，因为本章只谈具体例子：`class` 的用处是被自动搜索，而这里每个定理都显式收一个 `Group G`，用不着搜索。

```lean
namespace AlgebraToy

-- 群：一个乘法、一个单位、一个逆，外加结合、单位、逆三条公理
structure Group (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
```

- 前三个字段 `mul`、`one`、`inv` 是数据，后五个是义务：造一个 `Group` 就得全部交出来；
- `one_mul` 与 `inv_mul` 只写了左边那一半，右边那一半要靠本节末尾的消去律补；
- 字段名只活在 `Group` 内部，不会与核心库的 `*`、`1` 记法冲突；第 2.3 章的 `[Group G]` 是类型类，这里的 `Group G` 只是普通参数。

纸面上的四个标准例子是 $\mathbb{Z}$ 的加法、$\mathbb{Z}/n\mathbb{Z}$、置换群、可逆矩阵群，只有第一个落在核心库，而它的加法叫 `+`，不叫我们写的 `mul`。

- 置换群：一个有限集合上所有重新排列方式构成的群，运算是「先排列一次，再排列一次」；
- 可逆矩阵群：所有 $n \times n$ 可逆矩阵构成的群，运算是矩阵乘法，逆元即逆矩阵；尚未接触矩阵的读者可先略过，第 9 章会补齐。

可以直接验证的是 `Bool` 上的异或：两个元素，单位元 `false`，每个元素是自己的逆。

```lean
-- Bool 上的异或：单位元 false，每个元素是自己的逆
def bxor (a b : Bool) : Bool := a ^^ b

def bxorGroup : Group Bool where
  mul := bxor
  one := false
  inv := fun a => a
  assoc := by simp [bxor]
  one_mul := by simp [bxor]
  mul_one := by simp [bxor]
  inv_mul := by simp [bxor]
  mul_inv := by simp [bxor]

#check @Group.mul
#eval bxorGroup.mul true true     -- false
#eval bxorGroup.mul true false    -- true
```

- `bxor` 只是给 `^^` 起个名字，`simp [bxor]` 才有东西可展开；
- 五个证明字段全由 `simp` 收掉：结合律用 `Bool.xor_assoc`，单位用 `false_xor` 与 `xor_false`，逆用 `xor_self`；
- `#check @Group.mul` 打印 `{G : Type} → Group G → G → G → G`：第一个参数是群本身，运算不是从类型里搜出来的；两行 `#eval` 把「逆就是取反」算了一遍。

公理摆好，第一件要证的事是「逆只有一条」：先证左消去律，再拿它用一次。

$$
b = 1b = (a^{-1}a)b = a^{-1}(ab) = a^{-1}(ac) = (a^{-1}a)c = 1c = c
$$

```lean
namespace Group

-- 左消去律：两边同乘 a 的逆
theorem mul_left_cancel {G : Type} (g : Group G) {a b c : G}
    (h : g.mul a b = g.mul a c) : b = c := by
  calc
    b = g.mul g.one b := by rw [g.one_mul]
    _ = g.mul (g.mul (g.inv a) a) b := by rw [g.inv_mul]
    _ = g.mul (g.inv a) (g.mul a b) := by rw [g.assoc]
    _ = g.mul (g.inv a) (g.mul a c) := by rw [h]
    _ = g.mul (g.mul (g.inv a) a) c := by rw [← g.assoc]
    _ = g.mul g.one c := by rw [g.inv_mul]
    _ = c := by rw [g.one_mul]

-- 逆元唯一：a * b = 1 时 b 只能是 a 的逆
theorem inv_eq_of_mul_eq_one {G : Type} (g : Group G) {a b : G}
    (h : g.mul a b = g.one) : b = g.inv a := by
  have h2 : g.mul a b = g.mul a (g.inv a) := by rw [h, g.mul_inv]
  exact g.mul_left_cancel h2

-- 逆的逆
theorem inv_inv {G : Type} (g : Group G) (a : G) : g.inv (g.inv a) = a :=
  (g.inv_eq_of_mul_eq_one (g.inv_mul a)).symm

end Group
```

- `calc` 的七行与上面那条链一一对应，一步一条公理，全程没有用交换律；
- 第一步把右边的 $1b$ 换成 $b$，目标立刻退化成 $b = b$；
- 第五步必须写 `← g.assoc`，因为结合律的默认方向是从左往右分组；
- `inv_eq_of_mul_eq_one` 只借力一次：把 $ab = 1$ 与 $aa^{-1} = 1$ 的左边对齐，再交给消去律。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 群 = 类型 + 三个运算 + 三条公理 | `structure Group`，八个字段 |
| $1b = b$ | `rw [g.one_mul]` |
| $a^{-1}a = 1$ | `rw [g.inv_mul]` |
| $(a^{-1}a)b = a^{-1}(ab)$ | `rw [g.assoc]` |
| 反向分组 | `rw [← g.assoc]` |
| $ab = ac$ 推出 $b = c$ | `g.mul_left_cancel` |
| 逆元唯一 | `inv_eq_of_mul_eq_one` |

## 8.1.2 子群与陪集

「子群」是在群里再划出一块，划法要保证它在自身内部仍构成一个群。具体两条：块里两个元素相乘，结果还在块里；块里元素的逆也还在块里。

子群是含单位、对乘法与逆封闭的子集：$1 \in H$，且 $a, b \in H$ 时 $ab \in H$、$a^{-1} \in H$。核心库没有 `Subgroup`，所以写成一个谓词。

等价的更简便判据是「任意 $a, b \in H$ 有 $ab^{-1} \in H$」，这里不用它：三条件与字段名一一对得上。

**陪集就是把子群整块平移。**$aH$ 读作「$a$ 乘上 $H$ 里每个元素」，得到的还是同样大的一块，只是位置挪了；下面要证的「两块要么重合要么不交」，说的就是这些平移块互不重叠。

```lean
-- 子群：含单位、对乘封闭、对逆封闭
def Subgroup {G : Type} (g : Group G) (H : G → Prop) : Prop :=
  H g.one ∧ (∀ a b, H a → H b → H (g.mul a b)) ∧
    ∀ a, H a → H (g.inv a)

-- 左陪集 aH = { a * h | h ∈ H }
def coset {G : Type} (g : Group G) (a : G) (H : G → Prop) : G → Prop :=
  fun x => ∃ h, H h ∧ x = g.mul a h

-- a 属于自己的陪集，只要 H 含单位
theorem mem_coset_self {G : Type} (g : Group G) {H : G → Prop} {a : G}
    (h1 : H g.one) : coset g a H a :=
  ⟨g.one, h1, by rw [g.mul_one]⟩

-- Bool 异或群里的最小子群 {false}
def trivSub : Bool → Prop := fun b => b = false

theorem trivSub_isSubgroup : Subgroup bxorGroup trivSub := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a b ha hb
    show bxor a b = false
    rw [show a = false from ha, show b = false from hb]
    decide
  · intro a ha
    exact ha
```

- 三个分量用 `∧` 串起来，`refine ⟨rfl, ?_, ?_⟩` 按顺序留下三个目标；
- `coset g a H` 是 `G → Prop` 而不是子集类型：`∃ h, H h ∧ x = a * h` 就是 $x \in aH$ 的完整写法；
- `mem_coset_self` 的证据是单位元：$a = a \cdot 1$，所以 $a$ 必属于自身的陪集；
- `trivSub_isSubgroup` 的第三个目标由 `ha` 直接给出：异或群上的逆就是元素自己。

陪集把群切成等大的块，两块的关系只有两种：$aH = bH$ 或 $aH \cap bH = \varnothing$。

证明分四步：

1. 设 $c \in aH \cap bH$。由 $c = a h_1$ 得 $a^{-1}c = h_1 \in H$；由 $c = b h_2$ 解出 $b = c h_2^{-1}$，故 $c^{-1}b = h_2^{-1} \in H$；
2. 子群对乘法封闭，所以 $a^{-1}b = (a^{-1}c)(c^{-1}b) \in H$；
3. 于是 $b = a(a^{-1}b) \in aH$，即 $bH \subseteq aH$；交换 $a$ 与 $b$ 得反向包含，两块重合。若交集为空，则两块不交；
4. 每块大小均为 $|H|$，$G$ 被分成 $[G : H]$ 块，于是 $|G| = [G : H] \cdot |H|$。

但「数块」要有限集与基数，核心库里 `Set`、`Finset` 都不在，所以这条只到纸面。

具体到一个能数清的群：$\mathbb{Z}/6\mathbb{Z}$ 的加法群里取 $H = \{0, 3\}$。它含 $0$，且 $3 + 3 = 0$，每个元素的逆就是自己，于是 $H$ 是子群。

三个左陪集正好把六个元素分完，每块两块：

- $0 + H = \{0, 3\}$；
- $1 + H = \{1, 4\}$；
- $2 + H = \{2, 5\}$，因为 $2 + 3 = 5$。

$6 = 3 \times 2$，正是 $\lvert G \rvert = [G:H] \cdot \lvert H \rvert$：块数乘每块大小。

拉格朗日定理的两条结论，条件与结论摆成一张表：

| 条件 | 结论 |
| --- | --- |
| $H \le G$ | $G$ 是互不相交的左陪集之并 |
| 再加「$G$ 有限」 | $\lvert G \rvert = [G:H] \cdot \lvert H \rvert$，故 $\lvert H \rvert$ 整除 $\lvert G \rvert$ |

第二行在核心库里写不出来：`Set` 与 `Finset` 都是 `unknown identifier`，「有限」与「基数」没有可以落脚的词。

上面那句「两块重合或不交」，Lean 证到的只是包含的那一半：$b \in aH$ 时 $bH \subseteq aH$，靠的是子群对乘封闭。

```lean
-- b ∈ aH ⟹ bH ⊆ aH：陪集要么重合，要么不交
theorem coset_subset_of_mem {G : Type} (g : Group G) {H : G → Prop}
    (hs : Subgroup g H) {a b : G} (hb : coset g a H b) :
    ∀ x, coset g b H x → coset g a H x := by
  intro x hx
  obtain ⟨h1, hh1, rfl⟩ := hb
  obtain ⟨h2, hh2, rfl⟩ := hx
  refine ⟨g.mul h1 h2, hs.2.1 h1 h2 hh1 hh2, ?_⟩
  rw [g.assoc]
```

- 两次 `obtain` 后面都跟 `rfl`：它把等式左边的 $b$ 与 $x$ 直接换掉，目标里不再留「$b$ 等于某个 $a h_1$」这层包装；
- 见证取 $h_1 h_2$，封闭性从 `hs.2.1` 取：`Subgroup` 的第二个分量正是「对乘封闭」，`.2.1` 是在 `∧` 树上取到它的路径；
- 收尾只是结合律 $(a h_1)h_2 = a(h_1 h_2)$，用的还是 8.1.1 那个 `assoc` 字段；
- 反方向 $aH \subseteq bH$ 要对称地再证一次，两条合起来才是 $aH = bH$；纸面上的「否则不交」正藏在这一步后面。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 子群含单位、对乘与逆封闭 | `def Subgroup`，三个分量 |
| 三条义务逐个交 | `refine ⟨rfl, ?_, ?_⟩` |
| $x \in aH$ 即 $x = ah$ | `∃ h, H h ∧ x = g.mul a h` |
| $a \in aH$ | 取 $h = 1$，`rw [g.mul_one]` |
| 两块相交则重合 | `coset_subset_of_mem`，只走包含那半边 |
| 两块要么重合要么不交 | 还要补否定那半边，只做纸面 |
| $\lvert G \rvert = [G:H]\lvert H \rvert$ | 需要有限集，核心库没有 |

## 8.1.3 同态、核与像

「同态」直观地说，是两个群之间保持运算的映射：先在 $G$ 里乘再映过去，和先映过去再在 $H$ 里乘，结果一样。所以同态把一个群的结构搬过去，搬的时候只允许合并信息，不许打乱顺序。

同态是保持乘法的映射，只有一条义务 $\varphi(ab) = \varphi(a)\varphi(b)$。字段少不等于要证的少：保单位、保逆都得自己补，它们不是字段。

```lean
-- 同态：只有一条字段，保乘法
structure Hom {G H : Type} (g : Group G) (h : Group H) where
  toFun : G → H
  map_mul : ∀ a b, toFun (g.mul a b) = h.mul (toFun a) (toFun b)

namespace Hom

-- 同态把单位送到单位
theorem map_one {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    φ.toFun g.one = h.one := by
  have h1 : h.mul (φ.toFun g.one) (φ.toFun g.one)
      = h.mul (φ.toFun g.one) h.one := by
    rw [← φ.map_mul, g.one_mul, h.mul_one]
  exact h.mul_left_cancel h1

-- 同态把逆送到逆
theorem map_inv {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h)
    (a : G) : φ.toFun (g.inv a) = h.inv (φ.toFun a) := by
  have h1 : h.mul (φ.toFun a) (φ.toFun (g.inv a)) = h.one := by
    rw [← φ.map_mul, g.mul_inv, φ.map_one]
  exact h.inv_eq_of_mul_eq_one h1
```

- `map_one` 的纸面写法是 $\varphi(1) = \varphi(1\cdot1) = \varphi(1)\varphi(1)$，再与 $\varphi(1) = \varphi(1)\cdot1$ 并排消去左边的因子；
- 消去那一步就是 8.1.1 的 `mul_left_cancel`，同一节得到的结论在后面反复用到；
- `map_inv` 换个方向用逆元唯一：$\varphi(a)\varphi(a^{-1}) = \varphi(aa^{-1}) = 1$，所以 $\varphi(a^{-1}) = \varphi(a)^{-1}$。

跟着同态走，有两个集合最值得看。**核**是所有被送到单位元的元素，也就是同态丢失的那部分信息，核越大，丢失的信息越多；**像**是映射实际取到的那些元素，即 $H$ 中被取到的那一部分。

有了这两条，核与像各是一行定义：

$$
\ker\varphi = \{\, x \mid \varphi(x) = 1 \,\}, \qquad
\operatorname{im}\varphi = \{\, y \mid \exists x,\ \varphi(x) = y \,\}
$$

```lean
-- 核与像，两个都写成谓词
def ker {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) : G → Prop :=
  fun x => φ.toFun x = h.one

def image {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    H → Prop :=
  fun y => ∃ x, φ.toFun x = y

-- 核对乘法封闭
theorem ker_mul_closed {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) {x y : G} (hx : ker φ x) (hy : ker φ y) :
    ker φ (g.mul x y) := by
  show φ.toFun (g.mul x y) = h.one
  rw [φ.map_mul, hx, hy, h.one_mul]
```

- `ker` 与 `image` 都是 `def ... : G → Prop`，照公式抄，没有新技巧；
- `ker_mul_closed` 是「核是子群」的一半：$\varphi(xy) = \varphi x\,\varphi y = 1\cdot1 = 1$，四次重写对应这四项；
- 最后一步写 `h.one_mul` 而不是 `rfl`：左边是泛群 `H` 里的单位乘，核心库不知道它等于自己；
- 核可以很大：常值映射 $\varphi(x) = 1$ 的核是整个群，它的 `map_mul` 也只有 `rfl`。

**商群 $G/\ker\varphi$ 是把整个核商成一个元素之后得到的群。**同一陪集里的元素从此算同一个点，核自己于是成了商群的单位元。

「商掉核」到底做了什么，用图 8.1-1 一次说清。

<figure markdown="span">
  <img src="../assets/figures/f30-quotient-hom.svg" alt="四个对象的交换图：G 经 φ 到 H，G 商掉核之后与像同构，像再包含进 H">
  <figcaption>图 8.1-1　第一同构定理的四个对象：G 经 φ 落到 H 里，商掉核之后与像同构，像再包含回 H</figcaption>
</figure>

- 四个对象是 $G$、$H$、商群 $G/\ker\varphi$ 与像 $\operatorname{im}\varphi$，中间两个由 $\varphi$ 造出来；
- 四条箭头：$\varphi$ 是原来的同态，$\pi$ 是送到自己陪集的商映射，$\cong$ 是待证的同构，$\iota$ 是把像放回 $H$ 的包含映射；
- 为什么「商掉核」正好让 $\varphi$ 变单射：两个元素映到同一点，当且仅当它们的商落在核里；商掉之后这两种情形成了同一个陪集，不同的陪集自然给不同的像；
- 走 $G \to H$ 与走 $G \to G/\ker\varphi \to \operatorname{im}\varphi \to H$ 结果相同，这就是「交换」的意思。

这条等价里的「单射」就是「不同的元素给不同的像」，映射不把两个输入合成一个输出。核只有单位元说的正是这件事：除单位元外，没有别的元素被压成 $1$。

那条 $\cong$ 要落地，先得有下面这条等价：

$$
\ker\varphi = \{1\}
\quad\Longleftrightarrow\quad
\bigl(\forall a\,b,\ \varphi(a) = \varphi(b) \Rightarrow a = b\bigr)
$$

```lean
-- 单射：不同的元素给不同的像
def Injective {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    Prop := ∀ a b, φ.toFun a = φ.toFun b → a = b

-- 核只有单位 ⟹ 单射：把 a⁻¹ * b 送进核
theorem injective_of_ker {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) (hker : ∀ x, ker φ x → x = g.one) : Injective φ := by
  intro a b hab
  have hz : ker φ (g.mul (g.inv a) b) := by
    show φ.toFun (g.mul (g.inv a) b) = h.one
    rw [φ.map_mul, φ.map_inv, hab, h.inv_mul]
  have hb : b = g.inv (g.inv a) := g.inv_eq_of_mul_eq_one (hker _ hz)
  rw [hb, g.inv_inv]

-- 单射 ⟹ 核只有单位
theorem ker_of_injective {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) (hinj : Injective φ) : ∀ x, ker φ x → x = g.one := by
  intro x hx
  exact hinj x g.one (by rw [φ.map_one, hx])

end Hom
```

- `injective_of_ker` 的关键一步是把「差别」送进核：$\varphi(a) = \varphi(b)$ 时 $a^{-1}b$ 落进核；
- 这一步要三样东西：`map_mul` 拆开、`map_inv` 把逆搬到括号外、`h.inv_mul` 收尾；
- 拿到 $a^{-1}b = 1$ 之后，`inv_eq_of_mul_eq_one` 给出 $b = (a^{-1})^{-1}$，再用 `inv_inv` 换成 $a$；
- 反方向只有一句：$\varphi(x) = 1 = \varphi(1)$，单射直接给出 $x = 1$。

两半合起来就是第一同构定理的纸面版本：

$$
G/\ker\varphi \;\cong\; \operatorname{im}\varphi
$$

证明分四步：造映射 $\bar\varphi(a\ker\varphi) = \varphi(a)$，证良定义，证单射，证满射。后两步用上面那条等价与像的定义；前两步要商类型，超出本章范围。

四步逐条交代，第二座桥叫「良定义」：

1. 构造：在陪集上定义 $\bar\varphi(a\ker\varphi) = \varphi(a)$，值域直接取 $\operatorname{im}\varphi$。
2. 良定义：若 $a\ker\varphi = a'\ker\varphi$，则 $a'^{-1}a \in \ker\varphi$，故 $\varphi(a) = \varphi(a')$，取值不随代表元变。
3. 单射：$\bar\varphi(a\ker\varphi) = 1$ 说明 $a \in \ker\varphi$，这个陪集就是核本身；核平凡当且仅当单射，正是上面那条等价。
4. 满射：像里的 $y$ 有原像 $x$，$\bar\varphi(x\ker\varphi) = \varphi(x) = y$，值域取像就已满。

第 2 步是唯一需要实际构造的一步：它不是等式变形，而是断言「定义不依赖代表元」。条件只有「$\varphi$ 是同态」，结论是「$\bar\varphi$ 是同构」，四条桥全在中间补。

Lean 里第 2 步的机制是 `Quotient.lift`：先证「同陪集」是 `Setoid`，再让 `lift` 承担良定义的证明。核心库有 `Quotient`，但没有 `Set`，搭这套脚手架超出本章篇幅。

同态之间还能再组合，最朴素的两个构造是复合与常值映射。

```lean
namespace Hom

-- 同态复合仍是同态
def comp {G H K : Type} {g : Group G} {h : Group H} {k : Group K}
    (ψ : Hom h k) (φ : Hom g h) : Hom g k where
  toFun := fun x => ψ.toFun (φ.toFun x)
  map_mul := by
    intro a b
    rw [φ.map_mul, ψ.map_mul]

-- 常值同态：整个群压到单位元
def constHom {G H : Type} (g : Group G) (h : Group H) : Hom g h where
  toFun := fun _ => h.one
  map_mul := by
    intro a b
    rw [h.one_mul]

-- 常值同态的核是整个群
theorem ker_constHom {G H : Type} (g : Group G) (h : Group H) (x : G) :
    ker (constHom g h) x := rfl

end Hom
```

- 这个块另开一次 `namespace Hom`：上一个块已经 `end Hom` 收过口，重开合法，名字仍落在 `Hom` 下；
- `comp` 的参数顺序是 `ψ` 在左、`φ` 在右，`toFun` 于是写成 `ψ.toFun (φ.toFun x)`；两条 `rw` 由内向外剥，先是 `φ` 再是 `ψ`；
- `constHom` 的 `map_mul` 只剩 $1 = 1 \cdot 1$，注意方向：要证的是 `h.one = h.mul h.one h.one`，所以直接 `rw [h.one_mul]`；
- `ker_constHom` 用 `rfl` 收尾，因为 `toFun` 的取值就是 `h.one`，两边在定义上相等。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 同态保乘法 | 字段 `map_mul` |
| 同态保单位 | `map_one`，造 $\varphi(1)\varphi(1)$ 再消去 |
| 同态保逆 | `map_inv`，用 `inv_eq_of_mul_eq_one` |
| 核 = 被送到 $1$ 的元素 | `def ker φ := fun x => φ.toFun x = h.one` |
| 核对乘封闭 | `ker_mul_closed`，四次 `rw` |
| 核平凡当且仅当单射 | `injective_of_ker` 与 `ker_of_injective` |

## 8.1.4 小结与练习

前三节收成一句话：群是「一个类型配三个运算与三条公理」，子群是撑起商结构的那层封闭性，同态是连接两个群的映射，核与像的差别由第一同构定理抹平。

三道练习都能在 Lean 里做完：

1. 证右消去律：$ab = cb \Rightarrow a = c$。提示：把 8.1.1 的 `calc` 链左右对调，改用 `mul_inv` 与 `mul_one`。
2. 证 $(ab)^{-1} = b^{-1}a^{-1}$。提示：`inv_eq_of_mul_eq_one` 只要求一条 $ab \cdot b^{-1}a^{-1} = 1$，中间用两次 `assoc`。
3. 证核对逆封闭：`ker φ (g.inv x)`。提示：先 `rw [φ.map_inv]` 把目标变成 $(\varphi x)^{-1} = 1$，再用 `inv_eq_of_mul_eq_one` 与 `h.one_mul` 说明 $\varphi(1)^{-1} = \varphi(1)$。

第 3 题补的是 8.1.2 那条三条件的最后一块：核含单位、对乘封闭在正文里已经证过，凑齐三条才敢说核是子群。

下一章 8.2 把加法与乘法一起装上：环是加法交换群上再叠一个乘法，域是每个非零元都可逆的交换环。

## 8.1.5 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 群的定义在 [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean)；
- 子群与陪集在 [`Mathlib/Algebra/Group/Subgroup/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Subgroup/Defs.lean)；
- 同态在 [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean)；
- 拓扑群在 [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean)，是与第 10.1 章的接口。