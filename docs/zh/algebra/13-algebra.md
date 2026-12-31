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

| 纸面推理 | Lean 策略 |
| --- | --- |
| 子群含单位、对乘与逆封闭 | `def Subgroup`，三个分量 |
| 三条义务逐个交 | `refine ⟨rfl, ?_, ?_⟩` |
| $x \in aH$ 即 $x = ah$ | `∃ h, H h ∧ x = g.mul a h` |
| $a \in aH$ | 取 $h = 1$，`rw [g.mul_one]` |
| 两个陪集相等或不交 | 只做纸面陈述 |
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

中间几步分别是 `add_mul`、`zero_add` 与 `add_zero`，最后一步要在两边同时去掉 $0a$，也就是 9.1.1 消去律的加法版本。Lean 里这条证明的骨架与 9.1.1 的 `mul_left_cancel` 一模一样，只把 `inv_mul` 换成 `neg_add`，所以这里不重复贴代码。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 环 = 加法交换群 + 乘法幺半群 + 分配律 | `structure Ring`，十五条字段 |
| $\mathbb{Z}$ 的加乘构成环 | `intRing`，公理取自 `Int.*` |
| 交换环比环多一条 $ab = ba$ | 写成 `mul_comm`，9.1.6 才加 |
| $0a + 0a = (0+0)a$ | `add_mul` |
| $0a = 0a + 0$ | `add_zero` |
| $0a = 0$ | 加法消去律，写法同 `mul_left_cancel` |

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

核与理想一一对应：环同态的核 $\{x \mid \varphi(x) = 0\}$ 是理想，反过来每个理想 $I$ 都是商映射 $R \to R/I$ 的核。这是 9.1.3 那张图的环版本，只把「正规子群」换成了「理想」。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 理想 = 加法子群 + 双边吸收 | `def Ideal`，五个分量 |
| 偶数集是理想 | `evenIdeal := fun n => ∃ k, n = 2 * k` |
| 相加封闭 | 见证 $i+j$，`← Int.mul_add` |
| 对乘法吸收 | 见证 $ix$，右吸收多一次 `Int.mul_comm` |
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

这两步只到纸面，因为核心库没有 `Real`，$\sqrt2$ 本身就不存在。能编译的域只有 `Rat`，`ratField` 就是证据。

## 9.1.7 延伸阅读

- *Mathematics in Lean* 第 9 章（Groups and Rings）：[C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- 群的定义在 [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean)；
- 子群与陪集在 [`Mathlib/Algebra/Group/Subgroup/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Subgroup/Defs.lean)；
- 同态在 [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean)；
- 拓扑群在 [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean)，是与第 11.1 章的接口；
- 环的定义在 [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean)；
- 域的定义在 [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean)；
- 理想在 [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean)，商环在 [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean)。

本章代码在 Lean 4.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
