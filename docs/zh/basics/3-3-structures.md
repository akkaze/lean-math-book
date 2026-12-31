# 3.3 结构与泛化

第 3.2 章练的是「对具体类型怎么证」，这一章把具体类型换成类型变量：把数据打包成结构，把公理打包成类型类，让一条定理对所有实例同时生效。

## 3.3.1 结构：把数据打包

第 1.2 章已经见过 `structure`。它回答「这个类型由什么组成」：

```lean
import Mathlib

structure Point where
  x : Int
  y : Int
```

- `structure Point where` 之后每行一个字段，冒号后面是字段的类型；
- 两个 `Int` 字段意味着：每个 `Point` 都是两个整数拼起来的一个项。

有了字段，就可以在结构上定义运算：

```lean
def Point.add (p q : Point) : Point :=
  ⟨p.x + q.x, p.y + q.y⟩

def origin : Point := ⟨0, 0⟩

#eval Point.add ⟨1, 2⟩ ⟨3, 4⟩    -- { x := 4, y := 6 }
```

- `Point.add` 用匿名构造子 `⟨…, …⟩` 把两个新坐标打包回 `Point`；
- 两个分量各自相加，字段顺序与 `structure` 的声明一致，所以 `#eval` 得到 `{ x := 4, y := 6 }`。

如果想直接写 `p + q`，需要给 `Point` 注册一个 `Add` 实例：

```lean
instance : Add Point where
  add := Point.add

#eval (⟨1, 2⟩ : Point) + ⟨3, 4⟩  -- { x := 4, y := 6 }
```

- `instance` 的作用是告诉 Lean：「以后看到 `Point` 上的 `+`，就用这个实现」；
- 这就是类型类机制的入口：注册一次，`+` 的记法对这个类型就成立。

## 3.3.2 `variable`：把参数提到前面

每次都写 `(α : Type) [AddMonoid α]` 很啰嗦。`variable` 声明一次，后面自动带上：

```lean
variable {α : Type} [AddMonoid α]

example (a : α) : a + 0 = a := add_zero a
```

两种括号的区别是关键：

| 写法 | 含义 | 调用时 |
| --- | --- | --- |
| `(a : α)` | 显式参数 | 必须传 |
| `{α : Type}` | 隐式参数 | 由 Lean 从上下文推断 |
| `[AddMonoid α]` | 实例参数 | 由类型类合成自动填入 |

所以 `add_zero a` 看起来只传了一个参数，实际上 `α` 与 `AddMonoid α` 都被自动补上了。

## 3.3.3 类型类：把公理打包

结构和类型类的分工可以用图 3.3-1 说清：

<figure markdown="span">
  <img src="../assets/figures/f15-struct.svg" alt="结构与类型类的对照">
  <figcaption>图 3.3-1　结构回答「由什么组成」，类型类回答「满足哪些公理」</figcaption>
</figure>

`AddMonoid α` 打包了这些内容：一个加法 $+$、一个零元 $0$，以及结合律 $(a + b) + c = a + (b + c)$ 与单位律 $a + 0 = 0 + a = a$。于是：

```lean
example (a b : α) : a + 0 + b = a + b := by
  rw [add_zero]
```

- 这条证明对 `ℕ`、`ℤ`、`ℝ`、`Point` 同时成立，只要它们注册了 `AddMonoid` 实例；
- **这就是「泛化」的全部含义**：把具体类型换成类型变量，把具体性质换成类型类约束。

## 3.3.4 更强的结构：交换幺半群

如果再加一条交换律 $a + b = b + a$，就得到 `AddCommMonoid`：

```lean
variable {β : Type} [AddCommMonoid β]

example (a b : β) : a + b = b + a := add_comm a b
```

- `ℕ`、`ℤ`、`ℝ` 都是交换幺半群，所以 `add_comm` 对它们可用；
- 注意 `add_comm` 在 `AddMonoid` 下**不可用**——因为一般幺半群的加法不交换；
- **约束越强，能用的定理越多**，这是读 Mathlib 时判断「该写哪个类型类」的依据。

## 3.3.5 群：多一条逆元公理

群在幺半群的基础上再加一条：每个元素都有逆元。三条公理是结合律 $(ab)c = a(bc)$、单位元 $1a = a1 = a$、逆元 $aa^{-1} = a^{-1}a = 1$（图 3.3-2）：

<figure markdown="span">
  <img src="../assets/figures/f17-group.svg" alt="群的三条公理与 Lean 中的写法">
  <figcaption>图 3.3-2　群的三条公理，以及它们在 Lean 里如何被一个类型类概括</figcaption>
</figure>

```lean
variable {G : Type} [Group G]

example (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

example (a : G) : a⁻¹⁻¹ = a := inv_inv a
```

- 上面两条证明都直接引用库里的定理（`mul_inv_rev`、`inv_inv`），不必自己造项；
- 这里没有 `[CommGroup G]`，所以结论对非交换群也成立，$(ab)^{-1} = b^{-1}a^{-1}$ 里两个因子的顺序必须倒过来；换成交换群才能写成 $(ab)^{-1} = a^{-1}b^{-1}$。

群论里第一道像样的练习是「由 $ab = 1$ 推出 $a = b^{-1}$」。它的证明只用重写，正好检验第 3.2.1 节起的重写：

```lean
example (a b : G) (h : a * b = 1) : a = b⁻¹ := by
  calc
    a = a * 1 := by rw [mul_one]
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel]
    _ = (a * b) * b⁻¹ := by rw [mul_assoc]
    _ = 1 * b⁻¹ := by rw [h]
    _ = b⁻¹ := by rw [one_mul]
```

- 每一步都只用了一条引理，顺序不能乱：先把 `1` 换成 `b * b⁻¹`，再结合，再用假设把 `a * b` 换成 `1`；
- **这种「按目标形状挑引理」的能力，就是从第 3.2 章的重写开始真正建立起来的。**

这五步在纸面上要写的话，与 `calc` 的每一行一一对应：

| 纸面推理 | Lean 策略 |
| --- | --- |
| $a = a \cdot 1$：乘单位元不改变元素 | `calc` 首行末尾的 `rw [mul_one]` |
| $1 = b \cdot b^{-1}$，把这个 $1$ 换掉 | `rw [mul_inv_cancel]` |
| $a \cdot (b \cdot b^{-1}) = (a \cdot b) \cdot b^{-1}$，用结合律重新分组 | `rw [mul_assoc]` |
| 由假设 $a \cdot b = 1$，把括号里的乘积换成 $1$ | `rw [h]` |
| $1 \cdot b^{-1} = b^{-1}$：左乘单位元不改变元素 | `rw [one_mul]` |

## 3.3.6 为什么值得这样组织

如果你写过没有类型类的证明助手，会知道「对每个具体类型重证一遍」有多痛苦。类型类的价值在于：

1. **定理只证一次**。`mul_inv_rev` 证一次，所有群共享。
2. **接口稳定**。你写的引理只要假设 `[Group G]`，别人换成矩阵群、置换群都能直接用。
3. **可发现**。写 `exact?` 时，Lean 会按当前的类型类实例搜索可用引理。

代价是每次 `#check` 都会看到一堆方括号参数。习惯之后，方括号读作「这里需要一个代数结构」，而不是噪音。

!!! tip "不要在本书里陷进群论"

    群论本身是一门大课（正规子群、商群、群作用）。本书只用它当**类型类的示例**：会写 `[Group G]` 下的证明、看得懂 `mul_inv_rev` 就够了。想深入的话，Mathlib 里有完整的 `GroupTheory` 目录。

## 3.3.7 练习

1. 给 `Point` 注册 `Zero` 与 `Neg` 实例，使它成为 `AddCommGroup` 的一部分（只要求注册成功，公理证明可以用 `sorry` 占位并说明原因）。
2. 在 `[Group G]` 下证明 `example (a b : G) (h : a * b = 1) : b = a⁻¹`。
3. 在 `[AddCommMonoid β]` 下证明 `example (a b c : β) : a + b + c = c + b + a`。
4. 解释为什么 `add_comm` 不能用在只有 `[AddMonoid α]` 的上下文里，并举一个反例（提示：矩阵乘法）。
