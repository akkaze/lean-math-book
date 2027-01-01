# 8.2 环与域

8.1 只看一个运算：乘法、单位、逆。环把第二个运算加法也装上，再用分配律把两者粘住；域在交换环上再加一条「非零元可逆」。群、环、域三层，加法群始终垫在最底下。

承接 8.1 的 `AlgebraToy` 命名空间：这一章的 `Ring`、`Ideal`、`Field` 都写在同一层 `namespace AlgebraToy` 里，`structure Ring` 的加法那半就是 8.1.1 的群公理换成加法写法、再补一条交换律，最后仍由 `end AlgebraToy` 收口。所以代码要按 8.1 → 8.2 的顺序拼接才能编译。

工具链的情况不变：`Ring`、`Ideal`、`Field` 在核心库里都没有（实测 `unknown identifier`），结构与谓词照样手写，商环与域扩张只到纸面。

三点先记住：

- 环 = 加法交换群 + 乘法幺半群 + 分配律；
- 理想 = 加法子群 + 对乘法两边吸收，商环乘法靠它才良定义；
- 域 = 交换环 + 每个非零元可逆，$\mathbb{Q}(\sqrt2)$ 是最小的域扩张。

## 8.2.1 环与交换环

最熟的例子是整数：加、减、乘都做得出，除法不一定（$1 \div 2$ 不在整数里）。环就是把「加、减、乘都封闭」这一性质抽出来，写成规则。

有了群，环只是在加法群上再叠一个乘法，两者由分配律 $a(b+c) = ab + ac$ 与 $(a+b)c = ac + bc$ 粘住。

**交换环就是乘法也能交换的环。**整数满足 $3 \times 4 = 4 \times 3$，而 $2\times2$ 矩阵一般 $AB \ne BA$，所以矩阵环只到「环」这一层，够不上交换环。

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
- 交换环比环多一条 $ab = ba$，`Int` 也满足；本章把这条留到 8.2.3 的 `Field` 去加，好看出层级差别；
- 矩阵环不满足交换律，所以它只是环——这就是「交换环」这个名字的用处。

第一条从公理推出来的恒等式是零乘得零，纸面只有三行：

$$
0a + 0a = (0+0)a = 0a = 0a + 0 \ \Longrightarrow\ 0a = 0
$$

中间几步分别是 `add_mul`、`zero_add` 与 `add_zero`，最后一步要在两边同时去掉 $0a$，也就是 8.1.1 消去律的加法版本。Lean 里这条证明与 8.1.1 的 `mul_left_cancel` 一行行对得上，只把 `inv_mul` 换成 `neg_add`。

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

- `namespace Ring` 与 8.1.1 的 `namespace Group` 同理：定理落在 `AlgebraToy.Ring` 下，不会和 `Int.*` 的加法引理撞名；
- `calc` 的七行与 8.1.1 那条链逐行对应，把 $a^{-1}$ 换成 $-a$、`inv_mul` 换成 `neg_add`，加法交换律一次也没用；
- `zero_mul` 里的 `← r.add_mul` 是把 `add (mul 0 a) (mul 0 a)` 反收成 `mul (add 0 0) a`，随后 `zero_add` 与 `add_zero` 各收一边；
- `h` 的两边都有 `mul 0 a`，把它消去才落到结论：`add_left_cancel` 的假设形状正是「同一个 $a$ 加在两边」。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 环 = 加法交换群 + 乘法幺半群 + 分配律 | `structure Ring`，十五条字段 |
| $\mathbb{Z}$ 的加乘构成环 | `intRing`，公理取自 `Int.*` |
| 交换环比环多一条 $ab = ba$ | 写成 `mul_comm`，8.2.3 才加 |
| $0a + 0a = (0+0)a$ | `add_mul` |
| $0a = 0a + 0$ | `add_zero` |
| $0a = 0$ | `zero_mul`，`add_left_cancel` 收尾 |

## 8.2.2 理想与商环

能算的例子是偶数：偶数加偶数还是偶数，偶数取相反数还是偶数，偶数乘任何整数仍然是偶数——最后这条「吸收」正是理想的关键。

**理想就是对乘法吸收的加法子群。**有了吸收，才能把整个子群商成一个零元，商环的乘法才不会随代表元变。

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

$aj$ 与 $ib$ 靠吸收落进 $I$，$ij$ 靠 $I$ 自身对乘封闭落进 $I$，三项全在 $I$ 里，陪集没变。若只模掉一个不含吸收条件的子环，三项会落在 $I$ 之外，乘积的陪集随代表元变，商环乘法就没有定义。

三项各自靠哪一条，逐条对齐：

| 项 | 落进 $I$ 的依据 |
| --- | --- |
| $aj$ | 右吸收：$j \in I$，$a$ 任意 |
| $ib$ | 左吸收：$i \in I$，$b$ 任意 |
| $ij$ | 左吸收再用一次，取 $x = j$ |

第三行不是新公理：$I$ 对乘封闭由左吸收取 $x = j$ 就得到，所以 `Ideal` 不必另加「对乘封闭」字段。

必须双边的原因也就清楚了：只留左吸收，$aj$ 便落在 $I$ 之外；只留右吸收，$ib$ 便落在 $I$ 之外。两处都补上，乘积的陪集才确定下来，这正是「环里乘法不交换、理想要两边吸收」的分水岭。

先说明 $\mathbb{Q}[x]$ 是什么：系数取有理数的多项式全体，$1$、$x$、$x^2/2 + 3$ 都在其中，加法与乘法按多项式运算进行；$x$ 只是一个形式符号，不代入具体数值。只取零次项，就得到与 $\mathbb{Q}$ 同构的常数多项式部分，它看起来像一个子环。

一个反例说明子环为什么不够用：$\mathbb{Q}[x]$ 里的常数域 $\mathbb{Q}$ 是子环，却吸收不了乘法，$x \cdot 1 = x \notin \mathbb{Q}$；于是 $\mathbb{Q}[x]/\mathbb{Q}$ 连乘法都没法定义。

**商环就是把理想商成一个新的零元。**两个元素只要差一个理想里的元素，在商环里就算同一个点，这正是「取陪集」。

核与理想一一对应：环同态的核 $\{x \mid \varphi(x) = 0\}$ 是理想，反过来每个理想 $I$ 都是商映射 $R \to R/I$ 的核。这是 8.1.3 那张图的环版本，只把「正规子群」换成了「理想」。

<figure markdown="span">
  <img src="../assets/figures/f31-quotient-ring.svg" alt="左边盒子是环 R，其中阴影块是理想 I；箭头表示商掉 I；右边盒子是商环 R/I，I 被压成一个点，成为零元">
  <figcaption>图 8.2-1　商环把理想压成一个点：R 里的 I 在 R/I 中变成零元</figcaption>
</figure>

- 左边盒子是整个环 $R$，中间阴影块是理想 $I$，其余部分是 $I$ 的各个陪集。
- 右边盒子是商环 $R/I$，箭头就是取陪集：$I$ 自己那个陪集落成零元 $0$。
- 这正是 8.1.3 第一同构定理那张图的环版本，只把正规子群换成理想。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 理想 = 加法子群 + 双边吸收 | `def Ideal`，五个分量 |
| 偶数集是理想 | `evenIdeal := fun n => ∃ k, n = 2 * k` |
| 相加封闭 | 见证 $i+j$，`← Int.mul_add` |
| 对乘法吸收 | 见证 $ix$，右吸收多一次 `Int.mul_comm` |
| $aj$、$ib$、$ij$ 三项都在 $I$ 里 | 吸收律取三次，只做纸面 |
| 商环乘法良定义 | 只做纸面：要商类型与良定义证明 |

## 8.2.3 域与域扩张

能自由做四则运算的集合叫域：有理数里加、减、乘、除（除数不为零）都还在集合里。整数不行，$1 \div 2$ 落在集合之外，所以 $\mathbb{Z}$ 只是环。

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

**域扩张就是往小域里添一个数，再把加、乘能造出的数全部补齐。**$\mathbb{Q}$ 里添进 $\sqrt2$，为了做加法和乘法，$a + b\sqrt2$ 这一整片都得跟着进来。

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

顺带得到一个结构事实：每个元素由一对有理数 $(a, b)$ 唯一决定，所以 $\mathbb{Q}(\sqrt2)$ 是 $\mathbb{Q}$ 上的二维空间，$\{1, \sqrt2\}$ 是一组基。这正是第 9.1 章要用的语言。

那条同构只作陈述：右边要多项式环与商环，`Polynomial` 与商环都不在核心库里。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 加法按分量相加 | 若照 9.1.1 把元素写成两个 `Rat`，一条 `simp [add]` |
| 乘法系数是 $ac + 2bd$ 与 $ad + bc$ | 同一套 `Vec2` 写法，靠 `Rat.mul_add` 展开 |
| 共轭乘出 $a^2 - 2b^2$ | 纸面：核心库没有 `Real`，$\sqrt2$ 不存在 |
| $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2-2)$ | 只作陈述：要多项式环与商环 |

这些计算只到纸面，因为核心库没有 `Real`，$\sqrt2$ 本身就不存在。能编译的域只有 `Rat`，`ratField` 就是证据。

## 8.2.4 小结与练习

这一章收成一句话：环是加法交换群上再叠一个乘法、由分配律粘住；理想是撑起商环的那层封闭性，关键在于对乘法两边吸收；域是每个非零元都可逆的交换环。

三道练习都在纸上算：

1. 在 $\mathbb{Z}/6\mathbb{Z}$ 里找出全部子群，核对每个的阶都整除 $6$。
2. 证 $\mathbb{Q}[x]$ 里的常数域不是理想，并说明 $\mathbb{Q}[x]/\mathbb{Q}$ 为什么没有乘法。
3. 用共轭算出 $1 + \sqrt2$ 的逆，再把两个数乘一遍验证等于 $1$。

第 1 题把 8.1.2 的拉格朗日定理放到一个能数清的群里核对一遍；第 2 题是 8.2.2 那个反例的展开；第 3 题用 8.2.3 的共轭公式。

这里与 9.1 的接口在「标量从哪来」：线性代数里数乘用的数，就是这一章的域。

- 9.1 的 `Vec2` 用 `Rat` 当标量，靠的正是 `ratField` 那十八条字段：加法交换、乘法结合、分配律，一条不少；
- 向量加法本身是一个交换群，9.1 只是没把 `Group` 摆出来，直接写 `add` 的公理；
- 线性映射保加法又保数乘，其中保加法那一条就是 8.1.3 的 `map_mul`，核与像的定义逐字相同；
- 9.1 留白的基与维数，缺的仍是 `Finset` 与基数，和拉格朗日定理卡在同一处。

所以读 9.1 时可以把「向量空间」看成两层：一层是 8.1.1 的群，另一层是 8.2.3 的域作用在它上面。

## 8.2.5 延伸阅读

- 环的定义在 [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean)；
- 域的定义在 [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean)；
- 理想在 [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean)，商环在 [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean)。

8.1 与 8.2 的代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。