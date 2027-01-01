# 2.1 计算与化简

数学里有两种「显然」：一种是算出来的，一种是化简掉的。Lean 对这两种分别有专门的工具。分不清该用哪一个，是最常见的障碍。

## 2.1.1 算与证是两条路

同一个命题，可以「算」出来，也可以「证」出来（图 2.1-1）：

<figure markdown="span">
  <img src="../assets/figures/f07-calc.svg" alt="计算得到一个值与证明一个命题的对照">
  <figcaption>图 2.1-1　左边是求值，右边是证明；两条路都回到「这个命题成立」</figcaption>
</figure>

区别在于：

- **计算**（`#eval`、`#reduce`）发生在 Lean 的求值器里，你得到的是一个值；
- **证明**（tactic）发生在证明库里，你得到的是一个类型为命题的项。

`decide` 是两者的桥梁：它把一个可判定的命题求值成 `true`，再把这个布尔结果翻译回证明。

## 2.1.2 能算的东西：`#eval` 与 `#reduce`

```lean
#eval (2 + 3) * 4          -- 20
#eval List.range 5         -- [0, 1, 2, 3, 4]
#eval (Finset.range 5).sum id   -- 10
#reduce 2 + 2              -- 4
```

- `#eval` 走编译后的高效求值，`#reduce` 走内核的项化简，前者快得多；
- 对简单表达式两者输出一样，但把 `Finset.sum` 加到一千，差距立刻显出来；
- **`#reduce` 的意义在于它展示的是「定义相等」**，这正是 `rfl` 能用的范围。

有些定义是不可计算的，比如实数上的 `Real.sqrt`、以及任何用到选择公理的量。对它们 `#eval` 会报错，只能走证明。

## 2.1.3 `decide`：可判定的命题

当命题的成立与否可以由有限计算决定时，`decide` 直接给出结论：

```lean
example : 2 < 3 := by decide
example : Nat.Prime 97 := by decide
example : ¬ Nat.Prime 91 := by decide
```

它的前提是命题带有 `Decidable` 实例：

- 对 `2 < 3`、`Nat.Prime 97` 这类有限可查的命题，实例自动生成；
- 对 `∀ n, n + 0 = n` 这种涉及无穷多 `n` 的命题，`decide` 要么很慢，要么根本不可用；
- 原因是要枚举无穷多个自然数，而枚举不可能走完。

判断标准很简单：**能用 `decide` 的命题，纸面上也是「代进去算一下就知道」。**

## 2.1.4 `norm_num`：数字算术

`norm_num` 专门处理具体的数值等式与不等式，会把目标规范化成数字比较：

```lean
example : (12345 : ℕ) * 6789 = 83810205 := by norm_num
example : (3 : ℝ) / 4 + 1 / 4 = 1 := by norm_num
example : (2 : ℤ) ^ 10 = 1024 := by norm_num
```

- `norm_num` 还能处理 `Nat.Prime`、阶乘、二项式系数等常见组合量；
- 和 `decide` 的分工：`decide` 靠枚举布尔值，`norm_num` 靠代数规范化；
- 大数上 `norm_num` 通常更快，`decide` 在涉及取模、整除时更稳妥。

## 2.1.5 `omega`：线性算术

`omega` 只认线性算术：加减、常数倍、比较。它把假设与目标里的线性约束一起收集，解完再产出一个内核能复核的证明项。

```lean
example (a b : ℕ) : a + b - b = a := by omega
example (n : ℕ) (h : n ≥ 3) : n ≥ 2 := by omega
example (a b : ℕ) (h₁ : a ≤ b) (h₂ : b < a) : False := by omega
```

- 三行分别是等式、不等式、假设已矛盾，三种形状它都收；
- 它不认识「偶」「奇」这类名字，只看到 `n = 2 * a` 这样的线性约束；
- 变量乘变量、平方、开方属于非线性，它一律不碰，得先用 `rw` 整理。

`ℕ` 的减法会截断，这是最容易出错的一处：

```lean
example (a b : ℕ) (h : b ≤ a) : a - b + b = a := by omega
```

- 这一行能过，因为 `b ≤ a` 保证 `a - b` 不截断；
- 删掉这条假设，目标在 `ℕ` 上就是假的（`a < b` 时左边只剩 `b`），`omega` 直接拒绝；
- 纸面在 `ℤ` 上任意移项，搬到 `ℕ` 上必须先补「够减」的前提。

## 2.1.6 `simp`：三种写法

`simp` 用一个引理集合（simp set）反复改写，直到不能再改写：

```lean
example (a : ℕ) : a + 0 = a := by simp
example (xs : List ℕ) : xs ++ [] = xs := by simp
```

- `simp` 连列表的 `++` 都能化简，因为 `List.append_nil` 这类引理被标了 `@[simp]`；
- **它并不「理解」数学，能力完全取决于 simp set 里有什么**；
- 所以化简不动时，先问「这条引理有没有被标 `@[simp]`」，而不是反复重写。

三种写法决定「用哪些引理、改哪里」：

| 写法 | 作用 | 什么时候用 |
| --- | --- | --- |
| `simp` | 默认集合，目标与假设都化简 | 收尾清理 |
| `simp [l₁, l₂]` | 默认集合再加这些引理 | 差一条引理就通 |
| `simp only [l₁]` | 只用列出的引理 | 默认集合化简过头 |
| `simp at h` | 只化简假设 `h` | 先整理条件再推进 |

```lean
example (a b : ℕ) (h : a + 0 + 0 = b) : a = b := by
  simp at h
  exact h

example (a b : ℕ) (h : a = b) : a + 0 = b + 0 := by
  simp [h]

example (a b : ℕ) : a + 0 + b = b + a := by
  simp only [Nat.add_zero, Nat.add_comm]
```

- `simp at h` 只化简假设，目标原样留着，随后 `exact h` 收尾；
- `simp [h]` 把假设当成额外的改写规则，`a` 一换成 `b` 两边就一样；
- `simp only [...]` 只认列出的引理，默认集合想额外多化简一步也无法做到。

!!! tip "把 simp 当成搜索引擎"

    不知道该用哪条引理时，写 `simp?`，Lean 会告诉你它实际用了哪些，并给出可复制的 `simp only [...]` 版本。这是学习库命名最快的途径。

## 2.1.7 `calc`：把推导写成链

当证明是一串等式（或不等式）传递时，`calc` 比一连串 `rw` 清楚得多：

```lean
example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  calc
    a = b := h₁
    _ = c := h₂
```

- `_` 表示「上一行的右边」，Lean 会自动对齐；
- 实数上的代数变形也能放进链里：

```lean
example (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring

example (x : ℝ) : (x + 1) ^ 2 - 1 = x * (x + 2) := by
  calc
    (x + 1) ^ 2 - 1 = x ^ 2 + 2 * x + 1 - 1 := by ring
    _ = x * (x + 2) := by ring
```

- `ring` 负责多项式恒等式，不管具体数值；
- `norm_num` 负责具体数值，`omega` 负责线性整数算术；
- 三者的适用面不同，混用会失败。

两条链式证明的纸面步骤与 `calc` 行对照如下：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 由 $a = b$ 与 $b = c$ 得 $a = c$（等号传递） | `calc` 写两行：第一行用 `h₁`，第二行的 `_` 接着上一行右端，用 `h₂` |
| 把 $(x + 1)^2$ 展开，$x^2 + 2x + 1$ 里的 $+1$ 与 $-1$ 相消 | `calc` 第一行末尾的 `by ring` |
| 再从 $x^2 + 2x$ 提出公因式 $x$，得 $x(x+2)$ | `calc` 第二行末尾的 `by ring` |

## 2.1.8 三个常见坑

1. **`simp` 把目标化简成 `True`，却不会自动关闭。** 旧版本需要再写 `trivial`；新版一般会直接关闭，但如果没关闭，加一句 `trivial` 或 `done` 即可。
2. **`simp` 化简过头。** 如果 `simp` 把你要用的假设也改写了，用 `simp only [...]` 精确控制。
3. **`decide` 卡住。** 涉及大数或嵌套量词时它会枚举爆炸；换 `norm_num` 或直接手工证明。

## 2.1.9 练习

1. 用 `decide` 证明 `Nat.Prime 101`，再用 `norm_num` 证一遍，比较可读性。
2. 用 `calc` 证明：对任意 $x : \mathbb{R}$，$(x - 1)(x + 1) = x^2 - 1$。
3. 用 `simp only` 重写 `example (a b : ℕ) : a + 0 + b = b + a`，要求只使用 `Nat.add_comm` 与 `Nat.add_zero`。
4. 找出一个 `simp` 无法化简的等式，并说明缺哪条引理（提示：试试 `Nat.mul_comm`）。

数学证明的大部分动作其实只有两个：把已知等式代进去，把已知定理套上去。Lean 把前者叫 `rw`，后者叫 `apply`——第 2.2 章把这两个动作练到不用想。
