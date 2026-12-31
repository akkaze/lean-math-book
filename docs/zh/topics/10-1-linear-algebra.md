# 10.1 线性代数

线性代数是最容易被写成类型类的科目。向量空间要一组加法的公理，还要一组数乘的公理；矩阵乘法要有结合律。

「基只有有限多个」这件事本身就是一条可以用字段写下来的要求。每一条都能打包进 `class`，于是这门课天生适合做类型类的试验场。

Mathlib 就是这么做的：`Module` 把「加群 + 数乘」打包成一个类，`Basis` 记录一组基，`finrank` 给出维数，`Matrix` 与 `LinearMap` 互为坐标表示。

代价是规模。`Module` 的定义牵出十几层父类，读它的继承链比读一节教科书还费劲。

本章不搬这套机器。本地只有核心库，`Module`、`Basis`、`Matrix`、`LinearMap`、`finrank` 一个都不在（实测 `unknown identifier`）。

所以换一条路：先用两个有理数分量搭出二维空间，把加法、数乘、线性映射、矩阵、核与像都落在它上面。只有基与维数留给纸面，并指明 Mathlib 里对应哪个名字。

三句话先记住：

- 向量空间 = 一个类型 + 加法与数乘的公理；
- 线性映射 = 保加法、保数乘的函数，只有两条字段；
- 矩阵是线性映射在坐标下的记录，复合就是矩阵乘法。

## 10.1.1 向量空间作为结构

纸面上写「设 $V$ 是 $\mathbb{Q}$ 上的向量空间」，这句话包含三层：一个集合、两个运算、八条公理。Lean 里前两层是 `structure` 的字段，第三层是后面逐条要证的命题。

$$
\texttt{Vec2} := \{\, x : \mathbb{Q},\ y : \mathbb{Q} \,\}
$$

标量选 $\mathbb{Q}$ 而不是 $\mathbb{R}$：核心库有 `Rat`，没有 `Real`（`#check Real` 报 unknown identifier，它属 Mathlib）。

二维的好处是每个命题都能用「两个分量」讲清楚，不必先建一套有限维理论。

```lean
-- 二维玩具空间：两个有理数分量
structure Vec2 where
  x : Rat
  y : Rat
deriving Repr, BEq

namespace Vec2

def zero : Vec2 := ⟨0, 0⟩

def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩

def smul (c : Rat) (u : Vec2) : Vec2 := ⟨c * u.x, c * u.y⟩

#check @add                  -- add : Vec2 → Vec2 → Vec2
#check @smul                 -- smul : Rat → Vec2 → Vec2
#eval add ⟨1, 2⟩ ⟨3, 4⟩      -- { x := 4, y := 6 }
#eval smul 2 ⟨1, 2⟩          -- { x := 2, y := 4 }
```

- `structure` 只打包数据，公理不在框里，`zero`、`add`、`smul` 三个运算写在框外；
- `deriving Repr, BEq` 只给打印与 `==`；这里没有 `deriving DecidableEq`，因为即使导出来，`decide` 也会卡在 `Rat` 上（10.1.4 会说明原因）；
- `#check @add` 摊开签名，能看到两个显式参数都是 `Vec2`，没有实例参数：运算不是从类型里「搜」出来的，而是本章自己写死的；
- `#eval` 的两行输出是 `{ x := 4, y := 6 }` 与 `{ x := 2, y := 4 }`，两个分量各自相加、各自相乘。

公理可以逐条验。三条够用：交换、结合、数乘对向量加法分配。

$$
(u+v)+w = u+(v+w), \qquad u+v = v+u, \qquad c\,(u+v) = c\,u + c\,v
$$

```lean
-- 公理一：加法交换
theorem add_comm (u v : Vec2) : add u v = add v u := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      simp [add, Rat.add_comm]

-- 公理二：加法结合
theorem add_assoc (u v w : Vec2) :
    add (add u v) w = add u (add v w) := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      cases w with
      | mk wx wy =>
        simp [add, Rat.add_assoc]

-- 公理三：数乘对向量加法分配
theorem smul_add (c : Rat) (u v : Vec2) :
    smul c (add u v) = add (smul c u) (smul c v) := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      simp [add, smul, Rat.mul_add]
```

- 每条证明的第一步都是 `cases`，把结构拆成两个 `Rat`；`| mk ux uy =>` 里的两个名字就是分量；
- 拆开之后目标变成两个 `Rat` 等式，`simp` 用 `add`、`smul` 的定义把它们摊平；
- 剩下的正好是 `Rat` 的现成引理，只要把名字交给 `simp`：`Rat.add_comm`、`Rat.add_assoc`、`Rat.mul_add`；
- 核心库没有 `Rat.left_distrib` 与 `Rat.right_distrib`（实测 unknown identifier），分配律的名字是 `Rat.mul_add` 与 `Rat.add_mul`。

零向量与负向量单独写一段，因为后面两节都要用。

$$
c \cdot 0 = 0, \qquad 0 \cdot u = 0, \qquad u + (-u) = 0
$$

```lean
-- 零向量与负向量
theorem smul_zero (c : Rat) : smul c zero = zero := by
  simp [smul, zero, Rat.mul_zero]

theorem zero_smul (u : Vec2) : smul 0 u = zero := by
  simp [smul, zero, Rat.zero_mul]

-- 负向量就是数乘 -1
def neg (u : Vec2) : Vec2 := smul (-1) u

theorem add_neg_cancel (u : Vec2) : add u (neg u) = zero := by
  cases u with
  | mk ux uy =>
    simp [add, neg, smul, zero, Rat.neg_mul, Rat.one_mul,
      Rat.add_neg_cancel]

end Vec2
```

- `smul_zero` 与 `zero_smul` 是两条不同的命题：前者是 $c \cdot 0 = 0$，后者是 $0 \cdot u = 0$，写成一条会证不出来；
- `neg` 不另写减法，直接取 `smul (-1) u`：负号与数乘从此是同一件事，10.1.4 会白拿一个结论；
- `add_neg_cancel` 展开后是 $u_x + (-1)u_x = 0$：`simp` 先用 `Rat.neg_mul` 与 `Rat.one_mul` 把 $(-1)x$ 化成 $-x$，再用 `Rat.add_neg_cancel`；
- 核心库里没有 `Rat.add_left_neg` 与 `Rat.neg_one_mul`（实测 unknown identifier），这一步不能想当然。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 向量空间 = 集合 + 两个运算 + 公理 | `structure Vec2`，字段 `x`、`y` |
| $u+v$ 是逐分量相加 | `def add u v := ⟨u.x + v.x, u.y + v.y⟩` |
| 数乘是逐分量相乘 | `def smul c u := ⟨c * u.x, c * u.y⟩` |
| 公理是待证命题，不是字段 | `theorem add_comm`，`cases` 拆分量后交给 `simp` |
| 零向量与负向量 | `zero` 与 `neg := smul (-1)` |
| 标量取一个域 | `Rat`（核心库有，`Real` 没有） |

## 10.1.2 线性映射

两个向量空间之间的映射要把结构带过去，也就是保持加法与数乘：

$$
T(u+v) = T(u) + T(v), \qquad T(c\,u) = c\,T(u)
$$

这两条写成结构的两条字段，就得到线性映射。

```lean
-- 线性映射：保加法、保数乘
structure LinMap where
  toFun : Vec2 → Vec2
  map_add : ∀ u v, toFun (Vec2.add u v) = Vec2.add (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (Vec2.smul c u) = Vec2.smul c (toFun u)

namespace LinMap

def id : LinMap where
  toFun := fun u => u
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp (g f : LinMap) : LinMap where
  toFun := fun u => g.toFun (f.toFun u)
  map_add := fun u v => by rw [f.map_add, g.map_add]
  map_smul := fun c u => by rw [f.map_smul, g.map_smul]

-- 线性映射把零向量送到零向量
theorem map_zero (f : LinMap) : f.toFun Vec2.zero = Vec2.zero := by
  have h := f.map_smul 0 Vec2.zero
  rw [Vec2.zero_smul] at h
  rw [Vec2.zero_smul] at h
  exact h

end LinMap
```

- `map_add` 与 `map_smul` 是两条义务，写 `LinMap` 时就得交出来；`toFun` 才是那个函数；
- `id` 的两条字段都是 `rfl`：恒等函数把 `add u v` 原样交出去，两边定义上相等；
- `comp g f` 的两条字段各是一次 `rw`：先用 `f` 的字段把内层吃掉，再用 `g` 的；
- `map_zero` 只用了 `map_smul 0` 一次，加两次 `Vec2.zero_smul`：两处 $0 \cdot \square$ 都被换掉，剩下的就是结论。

纸面上这条通常写成三句，Lean 里就是上面三步：

$$
T(0) = T(0 \cdot 0) = 0 \cdot T(0) = 0
$$

中间那次 $T(0 \cdot 0) = 0 \cdot T(0)$ 是 `map_smul 0`，两头的 $0 \cdot \square = 0$ 是 `zero_smul`。整条证明没有 `cases`，也没有算术——只用公理。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $T$ 保加法 | 字段 `map_add` |
| $T$ 保数乘 | 字段 `map_smul` |
| 恒等映射是线性映射 | `LinMap.id`，两条字段都是 `rfl` |
| 复合仍是线性映射 | `LinMap.comp`，两条字段各 `rw` 一次 |
| $T(0) = 0 \cdot T(0) = 0$ | `f.map_smul 0` 加两次 `Vec2.zero_smul` |

## 10.1.3 矩阵与复合

一旦选定基，线性映射就由「基向量被送到哪里」决定。二维里就是两列：

$$
A = \begin{pmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{pmatrix},\qquad
A e_1 = \begin{pmatrix} a_{11} \\ a_{21} \end{pmatrix},\qquad
A e_2 = \begin{pmatrix} a_{12} \\ a_{22} \end{pmatrix}
$$

因为 $u = u_1 e_1 + u_2 e_2$，$T$ 又保加法与数乘，所以 $T(u) = u_1 T(e_1) + u_2 T(e_2)$，逐分量就是：

$$
(Au)_1 = a_{11}u_1 + a_{12}u_2, \qquad (Au)_2 = a_{21}u_1 + a_{22}u_2
$$

两个映射接起来，接出来的矩阵就是乘法，第 $i$ 行配第 $j$ 列：

$$
(MN)_{ij} = \sum_{k=1}^{2} m_{ik}\,n_{kj}
$$

```lean
-- 2×2 矩阵：表里的四个数
structure Mat2 where
  a11 : Rat
  a12 : Rat
  a21 : Rat
  a22 : Rat
deriving Repr

namespace Mat2

def mulVec (m : Mat2) (u : Vec2) : Vec2 :=
  ⟨m.a11 * u.x + m.a12 * u.y, m.a21 * u.x + m.a22 * u.y⟩

def mul (m n : Mat2) : Mat2 where
  a11 := m.a11 * n.a11 + m.a12 * n.a21
  a12 := m.a11 * n.a12 + m.a12 * n.a22
  a21 := m.a21 * n.a11 + m.a22 * n.a21
  a22 := m.a21 * n.a12 + m.a22 * n.a22

-- 图 10.1-1 里的剪切，以及一个对角矩阵
def shear : Mat2 := ⟨1, 1, 0, 1⟩

def diag : Mat2 := ⟨2, 0, 0, 3⟩

#eval mulVec shear ⟨3, 4⟩                -- { x := 7, y := 4 }
#eval mulVec (mul shear diag) ⟨1, 1⟩     -- { x := 5, y := 3 }
#eval mulVec shear (mulVec diag ⟨1, 1⟩)  -- { x := 5, y := 3 }
#eval mulVec shear (mulVec diag ⟨1, 1⟩) ==
  mulVec (mul shear diag) ⟨1, 1⟩         -- true

end Mat2
```

- `mulVec` 就是上面两行公式的直译，字段名与下标一一对应，没有转置之类的约定；
- `mul` 的四个字段各是一次「行乘列」：第 $i$ 行与第 $j$ 列做内积；
- `shear` 是图 10.1-1 用的剪切矩阵，$e_1$ 不动、$e_2$ 斜到 $(1,1)$；
- 第三、四行 `#eval` 走两条不同的路径——先对角后剪切、先乘矩阵再作用——都落到 `{ x := 5, y := 3 }`，最后一行 `==` 给出 `true`。

图 10.1-1 把这个 `shear` 画在坐标里。

<figure markdown="span">
  <img src="../assets/figures/f27-linear-map.svg" alt="单位方格在剪切矩阵下被推斜成平行四边形，e₁ 留在原处，e₂ 落到 (1,1)">
  <figcaption>图 10.1-1　剪切矩阵把单位方格推成平行四边形：灰虚线是原像，蓝框是它的像，e₁ 留在原处，e₂ 斜到 (1,1)，面积不变而形状变斜</figcaption>
</figure>

- 灰虚线是单位方格，蓝框是它的像；方格被整体推斜，四条边只有上下两条保持水平；
- $e_1$ 落回自己，$e_2$ 落到 $(1,1)$：**基向量的去向决定了整个变换**，其余点按线性组合跟过去；
- 辨析一句：`#eval mulVec shear ⟨3, 4⟩` 得 `{ x := 7, y := 4 }`，正是 $3e_1 + 4e_2$ 里的 $4$ 被加到第一个分量上；
- 剪切把方格推斜，形状变了而面积没变：底与高都没动，这类「不缩放面积」的矩阵行列式为 $1$。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 矩阵就是两列的记录 | `structure Mat2`，四个字段 |
| $T(u)$ 是两列的线性组合 | `mulVec`，逐分量写开 |
| 复合对应矩阵乘法 | `mul`，四个字段各一次行乘列 |
| 剪切让 $e_2$ 斜过去 | `shear := ⟨1, 1, 0, 1⟩` |
| 两条路径给出同一个向量 | 两次 `#eval` 加一次 `==`，得 `true` |

## 10.1.4 核与像

核是「被送到零的向量」，像是「所有像点」：

$$
\ker T = \{\, u \mid T(u) = 0 \,\}, \qquad
\operatorname{im} T = \{\, v \mid \exists u,\ T(u) = v \,\}
$$

两块区域的位置决定了它们各自能回答什么问题：

<figure markdown="span">
  <img src="../assets/figures/f34-rank-nullity.svg" alt="左边盒子是 V，里面标出核；右边盒子是 W，里面标出像；中间箭头标着 T">
  <figcaption>图 10.1-2　线性映射的两块例外区域：V 中被压成零的是核，W 中真正被取到的是像</figcaption>
</figure>

- 核在出发空间 $V$ 里，量的是 $T$ 的「损失」；像在目标空间 $W$ 里，量的是 $T$ 的「产出」。
- 单射等价于核只有零向量：损失为零时，不同的输入不会撞到同一个输出。
- 有限维时 $\dim V = \dim \ker T + \dim \operatorname{im} T$，秩—零化度定理；核心库没有维数，这里只作陈述。

两者都写成谓词。核心库里没有子模这种东西（`Submodule` 属 Mathlib），所以「核是一个集合」这句话在这里就是 `Vec2 → Prop`。

要证的命题是线性第一条大定理的小型版：单射与「核只有零向量」等价。

$$
\forall u\,v,\ T(u) = T(v) \Rightarrow u = v
\quad\Longleftrightarrow\quad
\ker T = \{0\}
$$

```lean
-- 加法消去律：两个分量各自消去
namespace Vec2

theorem add_right_cancel {u v w : Vec2} (h : Vec2.add u w = Vec2.add v w) :
    u = v := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      cases w with
      | mk wx wy =>
        simp [Vec2.add] at h
        obtain ⟨h1, h2⟩ := h
        rw [Rat.add_right_cancel wx h1, Rat.add_right_cancel wy h2]

end Vec2

namespace LinMap

-- 核与像都写成谓词
def ker (f : LinMap) : Vec2 → Prop := fun u => f.toFun u = Vec2.zero

def range (f : LinMap) : Vec2 → Prop := fun v => ∃ u, f.toFun u = v

def Injective (f : LinMap) : Prop :=
  ∀ u v, f.toFun u = f.toFun v → u = v

theorem mem_range_apply (f : LinMap) (u : Vec2) : f.range (f.toFun u) :=
  ⟨u, rfl⟩

theorem mem_range_zero (f : LinMap) : f.range Vec2.zero :=
  ⟨Vec2.zero, f.map_zero⟩

-- 单射 ⟹ 核只有零
theorem ker_of_injective (f : LinMap) (hinj : f.Injective) :
    ∀ u, f.ker u → u = Vec2.zero := by
  intro u hu
  exact hinj u Vec2.zero (by rw [f.map_zero, hu])

-- 核只有零 ⟹ 单射
theorem injective_of_ker (f : LinMap)
    (h : ∀ u, f.ker u → u = Vec2.zero) : f.Injective := by
  intro u v huv
  have hk : f.ker (Vec2.add u (Vec2.neg v)) := by
    show f.toFun (Vec2.add u (Vec2.neg v)) = Vec2.zero
    rw [f.map_add, huv]
    rw [show f.toFun (Vec2.neg v) = Vec2.neg (f.toFun v) from
      f.map_smul (-1) v]
    exact Vec2.add_neg_cancel (f.toFun v)
  exact Vec2.add_right_cancel (by rw [h _ hk, Vec2.add_neg_cancel])

theorem injective_iff_ker (f : LinMap) :
    f.Injective ↔ ∀ u, f.ker u → u = Vec2.zero :=
  ⟨ker_of_injective f, injective_of_ker f⟩

end LinMap
```

- `ker`、`range`、`Injective` 三个都是 `def`，照公式抄下来就行，没有新技巧；
- `mem_range_zero` 是「零向量总在像里」，证据就是 10.1.2 的 `map_zero`；
- `ker_of_injective` 只有一句话：已知 $T(u) = 0$ 且 $T(0) = 0$，两条交给单射性，`rw [f.map_zero, hu]` 把目标化到 $T(u) = T(0)$；
- `injective_of_ker` 的关键一步是「把差别送进核」：$u + (-v)$ 的像是 $T(u) - T(v) = 0$，于是它自己等于 $0$，再由消去律得 $u = v$；
- 这一步要三样东西：负向量（`Vec2.neg`，就是数乘 $-1$）、$T$ 保负（`map_smul (-1)` 直接给）、加法消去律（`Vec2.add_right_cancel`，逐分量用 `Rat.add_right_cancel`）。

能证的就到这里，再往前有两处硬障碍：

- 秩零定理 $\dim V = \dim \ker T + \dim \operatorname{im} T$ 需要基与维数，也就是下一节的纸面内容，核心库里没有；
- `decide` 判不了 `Rat` 的等式：实测 `by decide` 在具体算式上会 `reduction stuck`，卡在 `Rat` 的 `.num` 匹配处——所以 10.1.3 的算例改用 `#eval`。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 核 = 被送到零的向量 | `def ker f := fun u => f.toFun u = Vec2.zero` |
| 像 = 有原像的点 | `def range f := fun v => ∃ u, f.toFun u = v` |
| 单射：$T(u) = T(v)$ 则 $u = v$ | `def Injective f := ∀ u v, … → u = v` |
| 零向量在像里 | `mem_range_zero`，证据是 `map_zero` |
| 单射 ⟹ 核只有零 | `ker_of_injective`，`rw [f.map_zero, hu]` |
| 核只有零 ⟹ 单射 | `injective_of_ker`：把 $u+(-v)$ 送进核，再消去 |
| 消去律要逐分量用 | `Vec2.add_right_cancel` 与 `Rat.add_right_cancel` |

## 10.1.5 基与维数

一组向量 $e_1,\dots,e_n$ 是基，当且仅当每个 $u$ 都能写成下面这个样子，并且系数 $c_1,\dots,c_n$ 唯一：

$$
u = c_1 e_1 + \cdots + c_n e_n
$$

两个条件分开说，就是「张成」与「线性无关」。张成说的是上面这条，线性无关说的是系数只能全取 $0$：

$$
c_1 e_1 + \cdots + c_n e_n = 0 \ \Longrightarrow\ c_1 = \cdots = c_n = 0
$$

维数是基里向量的个数。它之所以叫不变量，是因为任意两组基的个数相同——这条要用交换引理一步步换掉向量来证，核心库里一个字都没有。

玩具空间里，「基」就是两个分量各自取 1 的那两个向量。

```lean
-- 标准基：两个分量各自取 1
namespace Vec2

def e1 : Vec2 := ⟨1, 0⟩

def e2 : Vec2 := ⟨0, 1⟩

#eval add (smul 3 e1) (smul 4 e2)     -- { x := 3, y := 4 }

-- 每个向量都是标准基的线性组合，系数就是分量
theorem eq_comb (u : Vec2) : add (smul u.x e1) (smul u.y e2) = u := by
  cases u with
  | mk ux uy =>
    simp [add, smul, e1, e2, Rat.mul_one, Rat.mul_zero,
      Rat.add_zero, Rat.zero_add]

end Vec2
```

- `e1`、`e2` 就是标准基；`#eval` 那行把 $3e_1 + 4e_2$ 算成 `{ x := 3, y := 4 }`，系数直接变成分量；
- `eq_comb` 是反方向：每个向量都等于 $u_x e_1 + u_y e_2$，组合系数就是两个分量；
- 这一步 `simp` 要用四个 `Rat` 引理：乘 $1$ 与乘 $0$ 把交叉项消掉，加 $0$ 归位；
- 「表示唯一」的另一半——若 $a e_1 + b e_2 = u$ 则 $a = u_x$、$b = u_y$——在玩具空间里只是把等式两边拆成两个分量，写出来比定义本身还长，所以留在这里不证。

于是 $\dim \texttt{Vec2} = 2$ 在玩具空间里是显然的。真正的不变量陈述要换到抽象空间上，而那套东西全在 Mathlib：

| 纸面对象 | Mathlib 对应 |
| --- | --- |
| 向量空间 | `Module R M`：`class`，父类 `AddCommMonoid M` |
| 一组基 | `Basis ι R M`，索引类型 `ι` 决定基有多少个向量 |
| 「这个模有基」 | `Module.Free R M`，`Prop` 型类 |
| 维数 | `finrank K V : ℕ` |
| 核（子模而非谓词） | `LinearMap.ker f : Submodule K V` |
| 矩阵与线性映射互转 | `Matrix`、`LinearMap.toMatrix`、`Matrix.toLin` |
| 维数不变量 | 同一空间两组基的基数相同，即交换引理 |

两处差别最值得记：

- 本章的核是谓词 `Vec2 → Prop`，Mathlib 的核是子模，因为「子空间」本身要能当类型用（`↥(ker f)`）；
- 本章的维数靠手数是 $2$，Mathlib 的 `finrank` 要先证 `Module.Free`，再用基的基数去算。

## 10.1.6 小结与练习

这一章的三句话：

1. 向量空间 = 类型 + 加法与数乘；公理的证明一律是 `cases` 拆分量、`simp` 交给 `Rat` 的引理；
2. 线性映射 = 两条字段；$T(0) = 0$ 只是 `map_smul 0` 加两次 `zero_smul`，单射与「核只有零」等价；
3. 矩阵是坐标记录，复合是乘法；基与维数要等 Mathlib 的 `Basis` 与 `finrank`。

练习（都只需要核心库，只给提示）：

1. 证明数乘对系数加法分配：`smul (a + b) u = add (smul a u) (smul b u)`（提示：`cases u` 之后 `simp [smul, add, Rat.add_mul]`，分配律的方向是「和乘一个数」）。
2. 证明数乘可以叠：`smul a (smul b u) = smul (a * b) u`（提示：`Rat.mul_assoc` 的形状正好是 $a(bc) = (ab)c$，与目标一致，直接交给 `simp`）。
3. 定义投影 `proj : LinMap`，取 `toFun := fun u => ⟨u.x, 0⟩`，验完两条字段（提示：`map_add` 会多出一个 $0 = 0+0$，补 `Rat.zero_add`）；再说明它的核不是零——`⟨0, 1⟩` 落进核（提示：`simp [proj, Vec2.zero]`）。
4. 对角矩阵 `diag` 把 `⟨1, 2⟩` 送到 `⟨2, 6⟩`：先用 `#eval` 看结果，再试着用 `by decide` 证同一个等式（提示：`decide` 会卡在 `Rat` 的 `.num` 上；改成证一个分量等式，`simp [mulVec, diag, Rat.mul_one, Rat.add_zero]` 可以过）。

本章代码在 Lean 4.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
