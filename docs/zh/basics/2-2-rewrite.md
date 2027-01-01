# 2.2 重写与套用

第 2.1 章解决的是「算」，这一章解决另一半：把已知等式代进去、把已知定理套上去。

## 2.2.1 重写：把等式当成改写规则

一条等式 $x + 0 = x$ 在纸面上是「事实」，在 Lean 里是「改写规则」（图 2.2-1）：

<figure markdown="span">
  <img src="../assets/figures/f08-rw.svg" alt="rw 把目标里的 x + 0 换成 x">
  <figcaption>图 2.2-1　rw 的实质：按等式替换子表达式</figcaption>
</figure>

```lean
import Mathlib

example (x : ℕ) : x + 0 = x := by
  rw [Nat.add_zero]
```

- `rw [Nat.add_zero]` 在目标里找到匹配 `?n + 0` 的部分，替换成 `?n`；
- 目标随即变成 `x = x`，两边字面相同，于是自动关闭。

重写可以作用在假设上：

```lean
example (a b : ℕ) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h
```

- `at h` 表示只改假设 `h`，目标不动；
- 这个用法在「先把条件整理干净，再决定怎么走」时特别常见。

## 2.2.2 方向与多次重写

等式是有方向的。`rw [h]` 把左边换成右边，`rw [← h]` 反过来：

```lean
example (a b : ℕ) (h : a = b) : b = a := by
  rw [← h]
```

也可以一次写多条，Lean 按顺序执行：

```lean
example (a b : ℕ) : a + 0 + b = a + b := by
  rw [Nat.add_zero]
```

- 注意 `rw` 默认只重写**第一处匹配**；
- 如果目标里有多个 `x + 0`，要写 `rw [Nat.add_zero, Nat.add_zero]`，或者干脆用 `simp` 让它反复改写。

!!! note "rw 与 simp 的分工"

    `rw` 精确、可控、只走一步；`simp` 粗暴、自动、跑到不动为止。写可维护的证明时，优先考虑 `rw`，只在「收尾清理」时用 `simp`。

## 2.2.3 套用定理：`exact` 与 `apply`

如果手上正好有一条类型完全匹配的项，`exact` 一步结束：

```lean
example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

- `Nat.add_comm a b` 的类型正是 `a + b = b + a`，与目标一模一样；
- 于是 `exact` 一步结束，不需要 `apply`，也不需要拆子目标。

如果定理的结论比目标更「宽」，就用 `apply` 把目标换掉（图 2.2-2）：

<figure markdown="span">
  <img src="../assets/figures/f09-apply.svg" alt="apply 把目标 Q 换成 P">
  <figcaption>图 2.2-2　apply 把目标从 Q 退回 P，然后逐个击破</figcaption>
</figure>

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

- `apply` 的规则是：**用定理的结论去匹配当前目标，把定理的前提变成新的目标**；
- 定理有多个前提时，会一次生成多个子目标，此时用 `·` 分节处理：

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply le_trans
  · exact h₁
  · exact h₂
```

- `apply le_trans` 把目标 `a ≤ c` 换成两个前提 `a ≤ b` 与 `b ≤ c`；
- 每个 `·` 开一节，只处理当前那个子目标，第一个用 `h₁`，第二个用 `h₂`。

## 2.2.4 `have` 与 `show`：把证明写成段落

长证明需要中间结论。`have` 声明一条局部事实，声明完就要证：

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  have h : a ≤ b := h₁
  exact le_trans h h₂
```

- `have h : a ≤ b := h₁` 声明一条局部事实，`:=` 右边必须给出它的证明；
- 声明之后 `h` 就进了上下文，`exact le_trans h h₂` 可以像普通假设一样用它。

更常见的用法是「先算出中间值，再代入」：

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by
  have h' : x = 3 - 1 := by linarith
  linarith
```

`show` 则是反过来：把目标改写成定义相等（但表述更清楚）的形式，方便下一步：

```lean
example (n : ℕ) : n + 0 = n := by
  show n = n
  rfl
```

这两个例子在纸面上的动作，与上面的代码一一对应：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 先由 $x + 1 = 3$ 算出 $x = 3 - 1$ | `have h' : x = 3 - 1 := by linarith`，立一条局部事实 |
| 再代入 $3 - 1 = 2$，得 $x = 2$ | 第二次 `linarith` 收尾 |
| 目标 $n + 0 = n$ 与 $n = n$ 定义相等，换一种写法更清楚 | `show n = n` 换写目标，`rfl` 关闭 |

## 2.2.5 `refine`：先搭骨架，再填洞

`exact` 要求整份证明一次交齐；`refine` 允许先交出骨架，用 `?_` 标出还没证的部分：

```lean
example (m n : ℕ) (hm : ∃ a, m = 2 * a) : ∃ c, m + n = 2 * c + n := by
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, ?_⟩
  rw [ha]
```

- `⟨a, ?_⟩` 先把见证交出去，`?_` 处自动变成一个子目标；
- 剩下要证的正是 `m + n = 2 * a + n`，`rw [ha]` 一改两边就相同；
- 见证得自己猜，机器不会替你找——**结论好说，见证难找**。

几个分量可以只给一部分留洞，`?_` 从左到右依次编号：

```lean
example (a b : ℕ) (h : a = b) : a = b ∧ b = a := by
  refine ⟨h, ?_⟩
  exact h.symm
```

- 两个分量一次摆好，第一支直接交 `h`，第二支留洞、用 `h.symm` 填；
- 洞的位置决定后面每条策略填哪个目标，顺序对不上就会报「类型不匹配」。

选哪个：

- `exact` 只收「完全匹配、不留残差」的项，`refine` 的 `?_` 正是它多出来的那点余地；
- `apply` 只能把目标退成前提，`refine` 能连见证、连构造子的形状一起写进来；
- `constructor` 是「所有分量都留洞」的特例：对 `∧` 与 `↔` 它按分量拆，第 3.3.2 节已系统讲过，这里不重复。

对 `∃`，`constructor` 也能用，但它把见证也变成一个待填的子目标，且排在正文那支之后；所以实际都直接写 `refine ⟨见证, ?_⟩`。

## 2.2.6 `specialize`：把假设特化

一条全称假设要落到具体值上时，`specialize` 把它当场钉住：

```lean
example (f : ℕ → ℕ) (h : ∀ n, f n = n) : f 3 = 3 := by
  specialize h 3
  exact h
```

- `h : ∀ n, f n = n` 说的是「每个 `n` 都成立」，`specialize h 3` 把它特化到 `3`；
- 它只改假设、不动目标，改完 `h` 正好是目标本身，`exact h` 收尾；
- 代价是原来的全称版本没了：后面还要用，就先 `have h3 := h 3` 留一份。

选哪个：

- 只用一次的话，`exact h 3` 更短，也更不容易写错；
- 要在上下文里留下这条具体事实、后面还要 `rw` 它或喂给 `linarith`，才用 `specialize`；
- 它不动目标，所以替不了 `apply`；反过来 `apply` 只动目标，也替不了它。

## 2.2.7 自动化策略：先试再读

有三类目标几乎占了练习题的九成，它们各有专用策略：

| 目标形态 | 策略 | 说明 |
| --- | --- | --- |
| 线性算术（`ℕ`、`ℤ`、`ℚ`、`ℝ` 上的 `+ - *` 常数倍与不等） | `linarith` | 把假设线性组合，推出矛盾或结论 |
| 整数/自然数上的线性算术含 `%`、`/`、`∣` | `omega` | 处理整除与取模更稳 |
| 多项式恒等式 | `ring` | 两边展开成标准形再比较 |
| 正性 | `positivity` | 平方、绝对值、指数等 |

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by linarith

example (x y : ℝ) (h₁ : x ≤ y) (h₂ : y < x) : False := by linarith

example (n : ℕ) (h : n ≥ 3) : n ≥ 2 := by omega

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

example (x : ℝ) : 0 < x ^ 2 + 1 := by positivity
```

- 上面五行按顺序落在表里：前两行是 `linarith`，接着是 `omega`、`ring`、`positivity`；
- 这些策略不是「万能证明器」：`linarith` 不懂乘法，`ring` 不懂不等式，`positivity` 不懂减法；
- 所以**先看目标属于哪一类，再挑策略**，比乱试快得多。

## 2.2.8 一次完整的协作

真实证明里，上面这些手段是混着用的。下面这条把「重写 + 算术」串起来：

```lean
example (a b : ℝ) (h : a + b = 0) : a = -b := by
  have h' : a = -b := by linarith
  exact h'

example (n : ℕ) (h : n + 1 = 5) : n = 4 := by
  omega
```

- 第一条其实 `linarith` 一步就够，`have` 写出来只是展示结构；
- 第二条展示了 `omega` 在自然数上的便利：它知道 `+ 1` 不会溢出，也不会像 `linarith` 那样在 `ℕ` 的减法上犯难。

把这两条证明的纸面推理逐行展开：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 由 $a + b = 0$ 移项，得 $a = -b$ | `have h' : a = -b := by linarith` |
| 这个中间结论正是目标，直接交出去 | `exact h'` |
| 由 $n + 1 = 5$ 两边减 $1$，得 $n = 4$ | `omega` |

## 2.2.9 练习

1. 用 `rw` 证明 `example (a b : ℕ) (h : a = b) : a * 2 = b * 2`。
2. 用 `apply` 证明：若 `a ∣ b` 且 `b ∣ c`，则 `a ∣ c`（提示：`dvd_trans`）。
3. 用 `have` 重写第 2 题，把中间结论显式命名，并比较两种写法的可读性。
4. 判断下面每条该用哪个策略，然后验证：
   `(x : ℝ) (h : x ^ 2 + 1 = 0) : False`、`(n : ℕ) : n % 2 < 2`、`(a b : ℤ) : (a - b) ^ 2 ≥ 0`。

把重写与套用练熟之后，视角可以再抬高一层：不再针对 `Nat`、`ℝ` 这样的具体类型，而是把公理打包成类型类，让一条定理对所有实例同时生效。第 2.3 章就是这一层：结构打包数据，类型类打包公理。
