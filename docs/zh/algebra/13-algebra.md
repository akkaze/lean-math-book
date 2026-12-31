# 9.1 群与环

第 3.3 章拿群做过类型类的演示，重点是「结构怎么写」；这一章换成正式内容：群的公理、子群、同态，以及把三者串起来的第一同构定理。

工具也换了：第 3.3 章的 `Group`、`Subgroup` 与整个 Mathlib 都不在本地工具链里（实测 `unknown identifier`），所以本章的结构与谓词全部手写，只靠核心库编译：

- 群 = 一个类型 + 乘法、单位、逆，加三条公理；
- 子群、理想、核都是谓词，商结构留给纸面；
- 同态的核只含单位，当且仅当它是单射。

## 9.1.1 群的定义与例子

纸面上的群是一个集合配三个运算 $(G, \cdot, 1, {}^{-1})$ 与三条公理：结合律 $(ab)c = a(bc)$、单位律 $1a = a1 = a$、逆元律 $a^{-1}a = aa^{-1} = 1$。

Lean 把运算与公理一起装进字段，公理因此能被 `rw` 直接引用。写成 `structure` 而不是 `class`，因为本章只谈具体例子，不需要类型类合成去搜实例。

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
- 字段名只活在 `Group` 内部，不会与核心库的 `*`、`1` 记法冲突；第 3.3 章的 `[Group G]` 是类型类，这里的 `Group G` 只是普通参数。

纸面上的四个标准例子是 $\mathbb{Z}$ 的加法、$\mathbb{Z}/n\mathbb{Z}$、置换群、可逆矩阵群，只有第一个落在核心库，而它的加法叫 `+`，不叫我们写的 `mul`。

能当场验完的是 `Bool` 上的异或：两个元素，单位元 `false`，每个元素是自己的逆。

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

## 9.1.2 子群与陪集

子群是含单位、对乘法与逆封闭的子集：$1 \in H$，且 $a, b \in H$ 时 $ab \in H$、$a^{-1} \in H$。核心库没有 `Subgroup`，所以写成一个谓词。

等价的省事判据是「任意 $a, b \in H$ 有 $ab^{-1} \in H$」，这里不用它：三条件与字段名一一对得上。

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
- `mem_coset_self` 的证据是单位元：$a = a \cdot 1$，所以 $a$ 一定待在自己的陪集里；
- `trivSub_isSubgroup` 的第三个目标由 `ha` 直接给出：异或群上的逆就是元素自己。

陪集把群切成等大的块，两块的关系只有两种：$aH = bH$ 或 $aH \cap bH = \varnothing$。

证明两步：若 $c \in aH \cap bH$，则 $a^{-1}b = (a^{-1}c)(c^{-1}b) \in H$，于是 $b = a(a^{-1}b) \in aH$，两块重合；否则不交。于是每块大小都是 $|H|$，拉格朗日定理随之而来：$|G| = [G : H] \cdot |H|$。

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

上面那句「两块重合或不交」，Lean 能走半步：$b \in aH$ 时 $bH \subseteq aH$，靠的是子群对乘封闭。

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
- 收尾只是结合律 $(a h_1)h_2 = a(h_1 h_2)$，用的还是 9.1.1 那个 `assoc` 字段；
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

## 9.1.3 同态、核与像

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
- 消去那一步就是 9.1.1 的 `mul_left_cancel`，一节写好的东西在后面反复回本；
- `map_inv` 换个方向用逆元唯一：$\varphi(a)\varphi(a^{-1}) = \varphi(aa^{-1}) = 1$，所以 $\varphi(a^{-1}) = \varphi(a)^{-1}$。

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

「商掉核」到底做了什么，用图 9.1-1 一次说清。

<figure markdown="span">
  <img src="../assets/figures/f30-quotient-hom.svg" alt="四个对象的交换图：G 经 φ 到 H，G 商掉核之后与像同构，像再包含进 H">
  <figcaption>图 9.1-1　第一同构定理的四个对象：G 经 φ 落到 H 里，商掉核之后与像同构，像再包含回 H</figcaption>
</figure>

- 四个对象是 $G$、$H$、商群 $G/\ker\varphi$ 与像 $\operatorname{im}\varphi$，中间两个由 $\varphi$ 造出来；
- 四条箭头：$\varphi$ 是原来的同态，$\pi$ 是送到自己陪集的商映射，$\cong$ 是待证的同构，$\iota$ 是把像放回 $H$ 的包含映射；
- 为什么「商掉核」正好让 $\varphi$ 变单射：两个元素映到同一点，当且仅当它们的商落在核里；商掉之后这两种情形成了同一个陪集，不同的陪集自然给不同的像；
- 走 $G \to H$ 与走 $G \to G/\ker\varphi \to \operatorname{im}\varphi \to H$ 结果相同，这就是「交换」的意思。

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

第 2 步是唯一需要真做事的一步：它不是等式变形，而是断言「定义不依赖代表元」。条件只有「$\varphi$ 是同态」，结论是「$\bar\varphi$ 是同构」，四条桥全在中间补。

Lean 里第 2 步的机制是 `Quotient.lift`：先证「同陪集」是 `Setoid`，再让 `lift` 吃掉良定义。核心库有 `Quotient`，但没有 `Set`，搭这套脚手架超出本章篇幅。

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

## 9.1.4 环与交换环

有了群，环只是在加法群上再叠一个乘法，两者由分配律 $a(b+c) = ab + ac$ 与 $(a+b)c = ac + bc$ 粘住。

Lean 把这一串拆成 `AddCommGroup`、`Monoid`、`Distrib`、`Ring` 几层，写证明时要清楚某条引理属于哪一层。本章不拆，一个结构里放五个数据字段与十条公理。

```lean
-- 环：加法交换群、乘法幺半群，再用分配律粘起来
structure Ring (R : Type) where
  add : R → R → R
  zero : R
  neg : R → R
  mul : R → R → R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

-- 整数环：加法取 +，乘法取 *
def intRing : Ring Int where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
```

- 加法五条、乘法三条、分配律两条，一共十条公理，`intRing` 一条条交出来；
- `neg_add` 用的是 `Int.add_left_neg`：$(-a) + a = 0$，名字与方向都对得上；
- 交换环比环多一条 $ab = ba$，`Int` 也满足；本章把这条留到 9.1.6 的 `Field` 去加，好看出层级差别；
- 矩阵环不满足交换律，所以它只是环——这就是「交换环」这个名字的用处。

第一条从公理推出来的恒等式是零乘得零，纸面只有三行：

$$
0a + 0a = (0+0)a = 0a = 0a + 0 \ \Longrightarrow\ 0a = 0
$$

中间几步分别是 `add_mul`、`zero_add` 与 `add_zero`，最后一步要在两边同时去掉 $0a$，也就是 9.1.1 消去律的加法版本。Lean 里这条证明的骨架与 9.1.1 的 `mul_left_cancel` 一模一样，只把 `inv_mul` 换成 `neg_add`。

先把加法消去律单独留下，$0a = 0$ 就只剩三步。

```lean
namespace Ring

-- 加法消去律：两边同加 -a
theorem add_left_cancel {R : Type} (r : Ring R) {a b c : R}
    (h : r.add a b = r.add a c) : b = c := by
  calc
    b = r.add r.zero b := by rw [r.zero_add]
    _ = r.add (r.add (r.neg a) a) b := by rw [r.neg_add]
    _ = r.add (r.neg a) (r.add a b) := by rw [r.add_assoc]
    _ = r.add (r.neg a) (r.add a c) := by rw [h]
    _ = r.add (r.add (r.neg a) a) c := by rw [← r.add_assoc]
    _ = r.add r.zero c := by rw [r.neg_add]
    _ = c := by rw [r.zero_add]

-- 零乘得零：0a + 0a 与 0a + 0 相等，再消去左边的 0a
theorem zero_mul {R : Type} (r : Ring R) (a : R) :
    r.mul r.zero a = r.zero := by
  have h : r.add (r.mul r.zero a) (r.mul r.zero a)
      = r.add (r.mul r.zero a) r.zero := by
    rw [← r.add_mul, r.zero_add, r.add_zero]
  exact r.add_left_cancel h

end Ring
```

- `namespace Ring` 与 9.1.1 的 `namespace Group` 同理：定理落在 `AlgebraToy.Ring` 下，不会和 `Int.*` 的加法引理撞名；
- `calc` 的七行与 9.1.1 那条链逐行对应，把 $a^{-1}$ 换成 $-a$、`inv_mul` 换成 `neg_add`，加法交换律一次也没用；
- `zero_mul` 里的 `← r.add_mul` 是把 `add (mul 0 a) (mul 0 a)` 反收成 `mul (add 0 0) a`，随后 `zero_add` 与 `add_zero` 各收一边；
- `h` 的两边都有 `mul 0 a`，把它消去才落到结论：`add_left_cancel` 的假设形状正是「同一个 $a$ 加在两边」。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 环 = 加法交换群 + 乘法幺半群 + 分配律 | `structure Ring`，十五条字段 |
| $\mathbb{Z}$ 的加乘构成环 | `intRing`，公理取自 `Int.*` |
| 交换环比环多一条 $ab = ba$ | 写成 `mul_comm`，9.1.6 才加 |
| $0a + 0a = (0+0)a$ | `add_mul` |
| $0a = 0a + 0$ | `add_zero` |
| $0a = 0$ | `zero_mul`，`add_left_cancel` 收尾 |

## 9.1.5 理想与商环

商环不能随便除以一个子环，必须模掉对乘法吸收的加法子群，也就是理想：$I$ 是加法子群，且 $a \in I$ 时 $ax \in I$、$xa \in I$。前者保证 $R/I$ 有加法，后者保证乘法在商上仍然良定义。

```lean
-- 理想：加法子群，再对乘法两边吸收
def Ideal {R : Type} (r : Ring R) (I : R → Prop) : Prop :=
  I r.zero ∧
    (∀ a b, I a → I b → I (r.add a b)) ∧
    (∀ a, I a → I (r.neg a)) ∧
    (∀ a x, I a → I (r.mul a x)) ∧
    ∀ a x, I a → I (r.mul x a)

-- 整数里的偶数集是一个理想
def evenIdeal : Int → Prop := fun n => ∃ k, n = 2 * k

theorem evenIdeal_isIdeal : Ideal intRing evenIdeal := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [hi, hj]
    show 2 * i + 2 * j = 2 * (i + j)
    rw [← Int.mul_add]
  · intro a ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    rw [hi]
    show -(2 * i) = 2 * -i
    rw [Int.mul_neg]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show 2 * i * x = 2 * (i * x)
    rw [Int.mul_assoc]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show x * (2 * i) = 2 * (i * x)
    rw [Int.mul_comm x (2 * i), Int.mul_assoc]
```

- 五个分量各管一件事：含零、对加封闭、对负封闭、左吸收、右吸收，后两条在交换环里重复，非交换环里缺一不可；
- `show` 那一行是为了把 `intRing.add` 摊成 `+`：结构字段在目标里不会自动变成熟悉的记法，`rw` 只认字面形状；
- 四条封闭性各要一个见证：相加取 $i+j$，取负取 $-i$，乘 $x$ 取 $ix$，右吸收还多一次 `Int.mul_comm`。

商环乘法为什么良定义，才是这一节真正的要点。换一个代表元，乘积最多差三项：

$$
(a + i)(b + j) = ab + (aj + ib + ij)
$$

$aj$ 与 $ib$ 靠吸收落进 $I$，$ij$ 靠 $I$ 自身对乘封闭落进 $I$，三项全在 $I$ 里，陪集没变。若只模掉一个不含吸收条件的子环，三项会漏到 $I$ 外面，乘积的陪集随代表元变，商环乘法就没有定义。

三项各自靠哪一条，逐条对齐：

| 项 | 落进 $I$ 的依据 |
| --- | --- |
| $aj$ | 右吸收：$j \in I$，$a$ 任意 |
| $ib$ | 左吸收：$i \in I$，$b$ 任意 |
| $ij$ | 左吸收再用一次，取 $x = j$ |

第三行不是新公理：$I$ 对乘封闭由左吸收取 $x = j$ 就得到，所以 `Ideal` 不必另加「对乘封闭」字段。

必须双边的原因也就清楚了：只留左吸收，$aj$ 漏在外面；只留右吸收，$ib$ 漏在外面。两处都堵上，乘积的陪集才钉得住，这正是「环里乘法不交换、理想要两边吸收」的分水岭。

一个反例说明子环为什么不够用：$\mathbb{Q}[x]$ 里的常数域 $\mathbb{Q}$ 是子环，却吸收不了乘法，$x \cdot 1 = x \notin \mathbb{Q}$；于是 $\mathbb{Q}[x]/\mathbb{Q}$ 连乘法都没法定义。

核与理想一一对应：环同态的核 $\{x \mid \varphi(x) = 0\}$ 是理想，反过来每个理想 $I$ 都是商映射 $R \to R/I$ 的核。这是 9.1.3 那张图的环版本，只把「正规子群」换成了「理想」。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 理想 = 加法子群 + 双边吸收 | `def Ideal`，五个分量 |
| 偶数集是理想 | `evenIdeal := fun n => ∃ k, n = 2 * k` |
| 相加封闭 | 见证 $i+j$，`← Int.mul_add` |
| 对乘法吸收 | 见证 $ix$，右吸收多一次 `Int.mul_comm` |
| $aj$、$ib$、$ij$ 三项都在 $I$ 里 | 吸收律取三次，只做纸面 |
| 商环乘法良定义 | 只做纸面：要商类型与良定义证明 |

## 9.1.6 域与域扩张

域是每个非零元都可逆的交换环，比环多两条：乘法交换，非零元有逆 $a \ne 0 \Rightarrow a^{-1}a = 1$。交换那条单独写成字段，因为它正是「交换环」与「环」的唯一区别。

```lean
-- 域：交换环，且每个非零元都可逆
structure Field (F : Type) extends Ring F where
  mul_comm : ∀ a b, mul a b = mul b a
  inv : F → F
  inv_mul_cancel : ∀ a, ¬ a = zero → mul (inv a) a = one

-- 有理数域
def ratField : Field Rat where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  neg_add := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_add := Rat.mul_add
  add_mul := Rat.add_mul
  mul_comm := Rat.mul_comm
  inv := fun a => a⁻¹
  inv_mul_cancel := Rat.inv_mul_cancel

namespace Field

-- 域里乘法也满足消去，只差一次交换
theorem mul_inv_cancel {F : Type} (f : Field F) {a : F}
    (h : ¬ a = f.zero) : f.mul a (f.inv a) = f.one := by
  rw [f.mul_comm, f.inv_mul_cancel a h]

end Field

end AlgebraToy
```

- `extends Ring F` 让 `Field` 直接继承十条环公理，自己只添 `mul_comm`、`inv`、`inv_mul_cancel` 三条；
- `ratField` 仍要写满十八个字段，继承来的也要写：这是语法要求，不是重复劳动；
- `inv_mul_cancel` 的假设写成 `¬ a = zero` 而不是 `a ≠ zero`，后者在字段里还要再解一层；
- `Field.mul_inv_cancel` 只用一次 `mul_comm` 就把 $aa^{-1} = 1$ 翻出来，交换律的作用正好在这里。

域一到位，$\mathbb{Q}$、$\mathbb{R}$、$\mathbb{C}$ 与有限域就进入同一套语言，后面的线性代数与伽罗瓦理论都从这里起步。

域扩张是最简的那层关系：若 $K \subseteq L$ 都是域，称 $L/K$ 是扩张，最小的例子是 $\mathbb{Q}(\sqrt2) = \{\, a + b\sqrt2 \mid a, b \in \mathbb{Q} \,\}$。

「添加 $\sqrt2$」添加的不是一个数，而是这一整片：域对加法与乘法封闭，$\sqrt2$ 一进来，$2$、$1/\sqrt2$、$a + b\sqrt2$ 就都跟着进来。换个说法，$\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2 - 2)$：把 $x$ 换成 $\sqrt2$，再模掉「$x^2 - 2 = 0$」这个理想。

「这一片是域」要验三件事。设 $a, b, c, d \in \mathbb{Q}$：加法按分量加，乘法靠 $\sqrt2 \cdot \sqrt2 = 2$ 收回同一形状。

$$
(a + b\sqrt2) + (c + d\sqrt2) = (a+c) + (b+d)\sqrt2
$$

$$
(a + b\sqrt2)(c + d\sqrt2) = (ac + 2bd) + (ad + bc)\sqrt2
$$

两式右边仍是 $a' + b'\sqrt2$ 的形状，所以加与乘都不出这一片。乘法那式里 $bd\sqrt2 \cdot \sqrt2 = 2bd$，是 $\sqrt2^2 = 2$ 的全部用处。

逆要乘以共轭：

$$
\frac{1}{a + b\sqrt2} = \frac{a - b\sqrt2}{a^2 - 2b^2}
$$

分母 $a^2 - 2b^2$ 在 $a, b$ 不全为零时不为零——否则 $\sqrt2 = a/b$ 是有理数，与 $\sqrt2$ 无理矛盾。每个非零元于是都有逆，$\mathbb{Q}(\sqrt2)$ 是域。

顺带得到一个结构事实：每个元素由一对有理数 $(a, b)$ 唯一决定，所以 $\mathbb{Q}(\sqrt2)$ 是 $\mathbb{Q}$ 上的二维空间，$\{1, \sqrt2\}$ 是一组基。这正是第 10.1 章要用的语言。

那条同构只作陈述：右边要多项式环与商环，`Polynomial` 与商环都不在核心库里。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 加法按分量相加 | 若照 10.1.1 把元素写成两个 `Rat`，一条 `simp [add]` |
| 乘法系数是 $ac + 2bd$ 与 $ad + bc$ | 同一套 `Vec2` 写法，靠 `Rat.mul_add` 展开 |
| 共轭乘出 $a^2 - 2b^2$ | 纸面：核心库没有 `Real`，$\sqrt2$ 不存在 |
| $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2-2)$ | 只作陈述：要多项式环与商环 |

这些计算只到纸面，因为核心库没有 `Real`，$\sqrt2$ 本身就不存在。能编译的域只有 `Rat`，`ratField` 就是证据。

## 9.1.7 小结与练习

前面六节的内容收成一句话：群是「一个类型配三个运算与三条公理」，子群与理想是撑起商结构的那层封闭性，同态是连接两个结构的映射，核与像的差别由第一同构定理抹平。

六道练习，前三道能在 Lean 里做完，后三道在纸上算：

1. 证右消去律：$ab = cb \Rightarrow a = c$。提示：把 9.1.1 的 `calc` 链左右对调，改用 `mul_inv` 与 `mul_one`。
2. 证 $(ab)^{-1} = b^{-1}a^{-1}$。提示：`inv_eq_of_mul_eq_one` 只要求一条 $ab \cdot b^{-1}a^{-1} = 1$，中间用两次 `assoc`。
3. 证核对逆封闭：`ker φ (g.inv x)`。提示：先 `rw [φ.map_inv]` 把目标变成 $(\varphi x)^{-1} = 1$，再用 `inv_eq_of_mul_eq_one` 与 `h.one_mul` 说明 $\varphi(1)^{-1} = \varphi(1)$。
4. 在 $\mathbb{Z}/6\mathbb{Z}$ 里找出全部子群，核对每个的阶都整除 $6$。
5. 证 $\mathbb{Q}[x]$ 里的常数域不是理想，并说明 $\mathbb{Q}[x]/\mathbb{Q}$ 为什么没有乘法。
6. 用共轭算出 $1 + \sqrt2$ 的逆，再把两个数乘一遍验证等于 $1$。

第 3 题补的是 9.1.2 那条三条件的最后一块：核含单位、对乘封闭在正文里已经证过，凑齐三条才敢说核是子群。

这一章与 10.1 的接口在「标量从哪来」：线性代数里数乘用的数，就是这一章的域。

- 10.1 的 `Vec2` 用 `Rat` 当标量，靠的正是 `ratField` 那十八条字段：加法交换、乘法结合、分配律，一条不少；
- 向量加法本身是一个交换群，10.1 只是没把 `Group` 摆出来，直接写 `add` 的公理；
- 线性映射保加法又保数乘，其中保加法那一条就是 9.1.3 的 `map_mul`，核与像的定义逐字相同；
- 10.1 留白的基与维数，缺的仍是 `Finset` 与基数，和拉格朗日定理卡在同一处。

所以读 10.1 时可以把「向量空间」看成两层：一层是 9.1.1 的群，另一层是 9.1.6 的域作用在它上面。

## 9.1.8 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 群的定义在 [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean)；
- 子群与陪集在 [`Mathlib/Algebra/Group/Subgroup/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Subgroup/Defs.lean)；
- 同态在 [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean)；
- 拓扑群在 [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean)，是与第 11.1 章的接口；
- 环的定义在 [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean)；
- 域的定义在 [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean)；
- 理想在 [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean)，商环在 [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean)。

本章代码在 Lean 4.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
