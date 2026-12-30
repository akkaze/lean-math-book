# 1.2 类型、定义与证明

Lean 里只有一种东西：项。每个项都有一个类型。定义是给项起名，定理是类型为命题的项，证明就是把这个项造出来。

这一章把这句话拆开讲清楚，后面所有章节都是它的应用。

## 1.2.1 每个项都有类型

在 Lean 里写下任何东西，都可以问它「是什么类型」。这个判断写成

$$
x : T
$$

读作「$x$ 是类型 $T$ 的一个值」。几个基本类型长这样：

| 类型 | 这个类型的值 |
| --- | --- |
| `Nat` | $0, 1, 2, 3, \dots$ |
| `Int` | $\dots, -2, -1, 0, 1, 2, \dots$ |
| `String` | `"lean"`、`"证明"`、`""` |
| `Prop` | $2 + 2 = 4$、$\forall n,\ n + 0 = n$ |

```lean
#check 0            -- 0 : Nat
#check -3           -- -3 : Int
#check "证明"        -- "证明" : String
#check (2 + 2 = 4)  -- 2 + 2 = 4 : Prop
```

最后一行最值得看：

- `2 + 2 = 4` 的类型是 `Prop`，也就是说**命题本身也是一个类型**；
- 这不是类比，而是 Lean 的字面定义：`#check` 给出的冒号右边就是它的类型。

## 1.2.2 Prop 与 Type

Lean 的类型分成两层：

| 层 | 例子 | 里面的值是什么 |
| --- | --- | --- |
| `Prop` | `2 + 2 = 4`、`∀ n, n + 0 = n` | 证明 |
| `Type` | `Nat`、`String`、`Point` | 数据 |

为什么要把命题单独放一层？因为它允许「证明无关性」：

- 同一个命题 $P$ 的任意两个证明 $p, q$ 在 Lean 看来可以互相替换（$p = q$）；
- 于是证明不需要在运行时保留，也不会参与计算；
- 这条设计决定让 Lean 既能做数学，又能编译出真正跑得动的程序。

实践中你只需要记住一条：**写 `def` 是在造数据，写 `theorem` 是在造证明**，两者在语法上是同一件事。

## 1.2.3 定义：给项起名

最简单的情况，给一个值起名字：

```lean
def answer : Nat := 42
def greeting : String := "你好，Lean"
```

- 冒号后面写类型，`:=` 右边写值，两行都只是给值起名；
- 所以 `#check answer` 报 `Nat`，`#check greeting` 报 `String`，类型一眼可见。

也可以定义函数。下面两种写法完全等价，第一种更常用：

```lean
def double (n : Nat) : Nat := 2 * n
def double' : Nat → Nat := fun n => 2 * n

#eval double 21     -- 42
#check double       -- double : Nat → Nat
```

有两点值得留意：

- 参数类型可以写在括号里 `(n : Nat)`，也可以直接把整个类型写成箭头 `Nat → Nat`。前者更好读，后者更接近类型论的原貌。
- `def` 定义的东西是**可展开**的。Lean 在检查证明时可以把它替换成右边的表达式，这正是 `rfl` 能工作的原因。

## 1.2.4 归纳类型：自然数是怎么来的

`Nat` 不是内建的神奇类型，它可以由两条规则生成：`0` 是自然数，自然数的后继还是自然数。

<figure markdown="span">
  <img src="../assets/figures/f04-nat.svg" alt="自然数由 zero 与 succ 生成">
  <figcaption>图 1.2-1　自然数由 zero 与 succ 有限次拼接而成</figcaption>
</figure>

图 1.2-1 画的就是这两条规则：

- 从 $0$ 出发，反复取后继，就得到 $1, 2, 3, \dots$；
- 每个自然数都是有限次拼接出来的项，没有「无限长的数」。

自己定义一个归纳类型，就能看清这套机制：

```lean
inductive Color where
  | red
  | green
  | blue
```

`Color` 有三个值：`Color.red`、`Color.green`、`Color.blue`。有了类型，就可以对它做**模式匹配**：

```lean
def Color.name : Color → String
  | .red => "红"
  | .green => "绿"
  | .blue => "蓝"

#eval Color.name .green   -- "绿"
```

- `.red` 这类写法是模式，`=>` 右边是这一支要返回的值，三个分支正好覆盖三个构造子；
- `#eval Color.name .green` 得到 `"绿"`，说明匹配是按构造子选的，不会落到别的分支。

模式匹配也可以按数值递归。下面这个函数用 `n + 1` 作为模式，Lean 会自动看出递归是结构性的，从而接受这个定义：

```lean
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval sumTo 10    -- 55
```

!!! note "为什么不是 n - 1"

    写 `| n => sumTo (n - 1)` 会被拒绝，因为 Lean 看不出 `n - 1` 比 `n` 小（自然数减法会截断）。`n + 1` 这种「把构造子写在模式里」的写法，才能让终止性检查自动通过。这是 Lean 与普通编程语言在手感上最不同的一点。

## 1.2.5 结构：把数据打包

数学对象常常是「几个分量放在一起」。用 `structure` 声明：

```lean
structure Point where
  x : Int
  y : Int

def origin : Point := ⟨0, 0⟩
def p : Point := { x := 3, y := -1 }

#eval p.x        -- 3
#check origin    -- origin : Point
```

- `⟨0, 0⟩` 是匿名构造子，按字段顺序填值；
- `{ x := 3, y := -1 }` 是具名写法，字段多的时候更清楚；
- 取字段用 `p.x`，它在 Lean 里就是一个函数 `Point.x : Point → Int`。

结构在第 3.3 章会重新出现——那时我们关心的不是「数据怎么放」，而是「公理怎么打包」。先把语法记住就够了。

## 1.2.6 证明：目标状态与三种收尾方式

现在进入正题。证明一个命题，就是构造一个类型为该命题的项。在实际操作中，你面对的是**目标状态**：

<figure markdown="span">
  <img src="../assets/figures/f05-goal.svg" alt="目标状态：假设在上下文，结论在目标">
  <figcaption>图 1.2-2　目标状态：上面是假设，下面是待证目标</figcaption>
</figure>

- 把光标放在 `by` 之后，编辑器就会展开图 1.2-2 这样的面板；
- 面板上面是假设（上下文），下面是待证目标；
- 所有 tactic 的作用都是**改变这个面板**：要么消耗假设，要么替换目标。

### 用 `exact` 直接给出项

如果手上已经有一个类型恰好是目标的项，`exact` 就结束了：

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  exact h hp
```

- `h hp` 是把 `h` 作用到 `hp` 上，得到一个类型为 `Q` 的项；
- 不用 `by` 而直接写 `:= h hp` 完全一样，tactic 模式只是让你能分步走。

### 用 `apply` 把目标往回推

如果目标是 `Q`，而你有一条 `h : P → Q`，那么「证明 `Q`」就等价于「证明 `P`」：

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

- `apply h` 之后，目标从 `Q` 变成了 `P`；
- 这是数学里最常用的推理方式：把结论归约到已知。

### 用 `intro` 拆开蕴含

目标是 `P → Q` 时，先假设 `P`：

```lean
example (P Q : Prop) : P → Q → P := by
  intro hp hq
  exact hp
```

`intro hp hq` 一次引入两个假设，目标从 `P → Q → P` 变成 `P`，而 `hp : P` 正好在上下文里。

### 用 `rfl` 处理定义相等

当目标两边化简后字面相同，`rfl` 就能收尾：

```lean
example : double 21 = 42 := rfl
example (n : Nat) : n + 0 = n := rfl
```

第二条之所以成立，是因为 Lean 对 `Nat` 的加法就是按第二个参数递归定义的：`n + 0` 化简后正是 `n`。

!!! warning "常见误解"

    `rfl` 不是「自动证明一切显然的等式」。它只处理**定义相等**。`n + 0 = n` 能过，因为自然数加法按第二个参数递归，`n + 0` 一步就化简成 `n`；但 `0 + n = n` 就不行——它需要归纳，那超出了本章的范围。

这一节的四个例子，纸面与 Lean 各走哪一步，可以并排看：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 手上已有「若 $P$ 则 $Q$」，又有 $P$，接起来就得到 $Q$ | `exact h hp` |
| 要证 $Q$，而已知「若 $P$ 则 $Q$」，于是只需证 $P$ | `apply h`，目标变成 `P`，再 `exact hp` |
| 要证「若 $P$ 则若 $Q$ 则 $P$」，先设 $P$ 与 $Q$，$P$ 已在手上 | `intro hp hq`，再 `exact hp` |
| 等式两边化简后是同一个项，不必再推 | `rfl` |

## 1.2.7 小结与练习

这一章的三句话值得背下来：

1. 每个项都有类型，`x : T` 是唯一的判断形式；
2. 命题是 `Prop` 里的类型，证明是它的项；
3. 证明的过程就是不断改变目标状态，直到目标被关闭。

练习（仍然不需要 Mathlib）：

1. 定义 `inductive Bool' where | tt | ff`，再写一个 `Bool'.neg` 做取反，用 `#eval` 验证。
2. 定义 `structure Segment`，含两个端点 `Point`，再写一个函数取其中点（提示：`Int` 的中点可以用 `(a + b) / 2`，先不管奇偶性）。
3. 证明 `example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R`。
4. 证明 `example (n : Nat) : double (double n) = 4 * n`。如果 `rfl` 不行，想想缺了什么。
