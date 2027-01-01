# 1.4 归纳与递归

1.2 讲了归纳类型是怎么声明的：列举构造子，内核生成消去规则。这一章接着往下走一步，讲在归纳类型上怎么写函数、怎么证命题。

三件事其实是同一件事：按构造子造值、按构造子递归定义、按构造子分情形证明。学会一条，另外两条自动跟上。

## 1.4.1 结构递归与终止检查

<figure markdown="span">
  <img src="../assets/figures/f35-induction-faces.svg" alt="归纳类型的三副面孔：造值、递归定义、归纳证明，共用分支数等于构造子数的规则">
  <figcaption>图 1.4-1　归纳类型的三副面孔：造值、递归定义、归纳证明，共用「分支数等于构造子数」这一条规则</figcaption>
</figure>

图 1.4-1 值得逐块看：

- 顶部是唯一入口：`inductive Nat` 只有 `zero` 与 `succ` 两个构造子，没有第三条来源；
- 中间三个盒子是它的三种用法——造值、递归定义、归纳证明，只是同一批分支的三种出口；
- 三条箭头都从同一个入口出发，因为三者都只能按构造子走，不能按别的什么走；
- 底部那条共同规则把三者绑在一起：分支数等于构造子数，于是 `False` 零支，自动闭合。

图里最值得记住的是中间三个盒子并列：它们不是三种技术，而是同一条规则的三次使用。

先看造值与递归定义。1.2.4 写过 `sumTo`，这里换一个同样形状的例子，把「递归必须变小」这条规则看清楚。本章代码都放在 `namespace InductToy` 里，避免和核心库里的名字撞上。

```lean
namespace InductToy

def twoPow : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * twoPow n

#eval twoPow 10    -- 1024
```

- 两个分支对应两个构造子：`0` 走基例，`n + 1` 走递归；
- 递归调用 `twoPow n` 的实参 `n` 就是模式的直接前驱，Lean 一看就知道它更小；
- 所以终止性不用你操心，检查在定义这一刻就通过了，`#eval` 也真的算出了 1024。

换个说法：Lean 只认构造子。模式里出现 `0` 或 `n + 1`，它就能把参数拆开，而拆开后的递归实参一定是某个子项，一定更小。

把同一个函数写成 `n - 1`，情况完全变了：

```text
def bad (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n => bad (n - 1)
```

Lean 直接拒绝，报错分成三段，前两段最说明问题：

```text
error: fail to show termination for bad
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive application
    bad (n - 1)
```

- `n - 1` 是函数应用，不是构造子模式，Lean 看不出它比 `n` 小；
- 报错最后一行把待证目标摊开给你：`n - 1 < n`，而它对 `n = 0` 根本不成立；
- 差别不在语义，在**形状**：模式里写构造子，检查自动通过；写普通表达式，就得自己补证明。

!!! note "为什么 n - 1 会截断"

    自然数的减法在 `0` 处停下：`0 - 1 = 0`，`1 - 1 = 0`。所以 `n - 1` 不一定是 `n` 的前驱，Lean 也就没法定下递减关系。`n + 1` 没有这个问题：模式的形状本身就保证了它是 `n` 的后继。

真要写非结构递归，可以加一行 `termination_by` 指明递减的度量，本章不展开。归纳证明那边也有同样的灵活性，那就是 1.4.3 的强归纳。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 这个函数只在更小的数上调用自己，所以会停 | 模式写作 `n + 1`，结构递归检查自动通过 |
| 参数是 `n - 1`，它比 `n` 小 | 不成立：`0 - 1 = 0`，检查拒绝并要求补证明 |

下一节把同一套分支搬到证明层：那里不叫递归，叫归纳。

## 1.4.2 induction：按构造子证明

证明和定义共用一套分支。`induction` 就是把目标按构造子拆成几个子目标：

```lean
theorem zero_or_succ (n : Nat) : n = 0 ∨ ∃ k, n = k + 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih => exact Or.inr ⟨k, rfl⟩
```

- `| zero` 对应构造子 `zero`，`| succ k ih` 对应 `succ`，分支数等于构造子数；
- `ih` 是归纳假设，在 `succ` 分支里它说的是「命题对 `k` 成立」；
- 这一支其实用不上 `ih`——`k + 1` 本身就是后继，归纳假设是**备着**的，不是必须消耗。

`⟨k, rfl⟩` 那个尖括号是 `Exists.intro` 的匿名写法：前一项是见证 $k$，后一项是证据。这里证据是 `rfl`，因为要证的正是 `k + 1 = k + 1`，两边定义相等。

写下一行 `induction n with` 时，目标就从「对 `n` 成立」变成了两个子目标，两个子目标各自带自己的上下文。`succ` 那一支除了 `k : Nat`，还多一条 `ih`，其它什么都没变。

`ih` 真正派上用场的地方，是结论要回到更小的参数上：

```lean
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

#eval tri 10    -- 55

theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [tri]
      omega
```

- `tri n` 就是 $1 + 2 + \dots + n$，纸面闭式是 $\sum_{i=1}^{n} i = \frac{n(n+1)}{2}$；
- 验证这个闭式要把乘法分配开（$2 \cdot \mathrm{tri}(n) = n(n+1)$），属于 2.1 的化简内容，这里只证一个线性不等式，把归纳骨架跑通；
- `simp only [tri]` 只许展开 `tri` 一步，把 `tri (k+1)` 变成 `tri k + (k+1)`，别的一律不动；
- `omega` 拿 `ih : k ≤ tri k` 收尾，这是线性算术，核心库自带，不需要 Mathlib。

`simp only` 与 `simp` 的区别值得记住：前者只允许你列出的规则，目标状态看得清楚；后者会顺手用上下文里的假设，写起来短，但事后不好解释。

还有一条界线：1.2.7 的 `rfl` 只能处理定义相等，`tri` 这种要归纳才成立的命题必须交给 `induction`。

!!! note "induction 与 cases 的分工"

    `cases n` 也能把目标拆成 `zero` 与 `succ` 两支，但它**不给** `ih`，只做分情形讨论。凡是要用到「更小参数上命题已成立」，就得用 `induction`；只是想把假设置换开，`cases` 更轻。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 对 $n$ 归纳：先证 $n = 0$，再设 $n = k$ 成立去证 $n = k + 1$ | `induction n with` 的 `zero` 与 `succ k ih` 两支 |
| 基例：$0 = 0$，取左边这个结论 | `exact Or.inl rfl` |
| 归纳步：$k + 1$ 本身就是某个数的后继 | `exact Or.inr ⟨k, rfl⟩`，`ih` 闲置 |
| 归纳步：把 `tri (k + 1)` 拆成 `tri k + (k + 1)`，再用归纳假设 | `simp only [tri]`，随后 `omega` 用上 `ih` |

## 1.4.3 强归纳

普通归纳给的 `ih` 只关于**直接前驱**：`succ k ih` 里的 `ih` 说的是 `k`。强归纳换一个假设——所有更小的数都成立。

核心库里的这条规则叫 `Nat.strongRecOn`：

```lean
#check @Nat.strongRecOn
-- @Nat.strongRecOn : {motive : Nat → Sort u_1} →
--   (n : Nat) →
--   ((n : Nat) → ((m : Nat) → m < n → motive m) → motive n) →
--   motive n
```

- `motive` 是要证的性质，和 1.2.5 里 `Nat.rec` 的那个参数同角色；
- 归纳步拿到的不是「$P(n - 1)$」，而是「对**任意** $m < n$ 都有 $P(m)$」，即 $\forall m < n,\ P(m) \Rightarrow P(n)$；
- 代价是每用一次假设都要自己交出 `m < n` 的证据，`Nat.strongRecOn` 不接受「显然更小」；
- 它还是 `noncomputable` 的：强归纳用来证，不用来算。

和 `Nat.rec` 并排看更清楚：两者的基例位置一样，差别只在归纳步——`Nat.rec` 给一个前件 `motive n`，强归纳给一个以 `m < n` 为前件的函数。

下面这个例子普通归纳做不顺。要证每个自然数非偶即奇，写成

$$
\forall n,\ (\exists k,\ n = 2k) \lor (\exists k,\ n = 2k + 1)
$$

表面上 `n` 减 1 就够了，但要保住「同一个奇偶」，每次得往下走两步：

```lean
theorem even_or_odd (n : Nat) :
    (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => exact Or.inl ⟨0, rfl⟩
      | 1 => exact Or.inr ⟨0, rfl⟩
      | m + 2 =>
          have h : m < m + 2 := by omega
          rcases ih m h with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact Or.inl ⟨k + 1, by omega⟩
          · exact Or.inr ⟨k + 1, by omega⟩
```

- `induction n using Nat.strongRecOn with | ind n ih` 把目标换成归纳步，`ih` 的类型是 `(m : Nat) → m < n → motive m`；
- `match n with` 把 `0`、`1` 两个基例与 `m + 2` 分开，等于「每次往下走两步」；
- `ih m h` 把假设用到 `m = n - 2` 上，`h` 就是它更小的证据；普通归纳的 `ih` 只给 `n - 1`，这里用不上；
- 最后两行分别对应「偶加 2 还是偶」「奇加 2 还是奇」，`by omega` 负责把 $2k + 2$ 写成 $2(k+1)$。

!!! warning "每次用假设都要交证据"

    `ih m h` 里的 `h` 不是装饰。强归纳的假设是一个以 `<` 为前件的函数，你不给 `m < n`，它就不返回任何东西。好处也在这里：只要证得出 `m < n`，`m` 可以是 `n - 2`、`n / 2`、任意更小的数。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 设所有小于 $n$ 的数都成立，再证 $n$ | `induction n using Nat.strongRecOn` |
| 基例 $n = 0$：取 $k = 0$ | `exact Or.inl ⟨0, rfl⟩` |
| 记 $n = m + 2$，则 $m < n$ | `have h : m < m + 2 := by omega` |
| 假设用到 $m$：$m = 2k$ 或 $m = 2k + 1$ | `rcases ih m h` 分成两支 |
| 两种情形都加 2，奇偶不变 | `⟨k + 1, by omega⟩` |

强归纳在数论里更常见的用法是「素因子存在」：设 $n > 1$，要找一个素数 $p$ 使 $p \mid n$。纸面推理只有两句：

- 若 $n$ 本身是素数，取 $p = n$，结束；
- 否则 $n = ab$ 且 $1 < a < n$，对 $a$ 用强归纳假设得到 $a$ 的素因子，它同时也整除 $n$。

普通归纳在这里不给力，因为 $a$ 可能远小于 $n$，不是 $n - 1$。这段只做纸面推理，Lean 版本要等 5.1 的数论工具。

## 1.4.4 列表与互递归

`Nat` 之外最常用的归纳类型是列表。`List α` 的构造子只有两个：`[]` 与 `x :: xs`。

```lean
#check @List.rec
-- @List.rec : {α : Type u_2} →
--   {motive : List α → Sort u_1} →
--     motive [] →
--     ((head : α) → (tail : List α) → motive tail → motive (head :: tail)) →
--     (t : List α) → motive t
```

- 与 `Nat.rec` 逐项对应：基例给 `motive []`，归纳步给 `head :: tail`；
- 归纳步多一个参数 `motive tail`，这就是列表版的归纳假设；
- 于是 `induction xs` 出来两支 `nil` 与 `cons x xs ih`，分支数仍是构造子数。

列表归纳和自然数归纳没有本质区别：把 `[]` 想成 `0`、把 `::` 想成 `succ`，`ih` 说的仍然是「尾表上命题已成立」。

一处细节：`List.rec` 里的 `α` 出现在 `motive` 之前，是**参数**而不是归纳对象。所以对列表归纳时元素类型固定不动，真正的归纳只发生在列表骨架 `[]` 与 `::` 上。

对列表做归纳，最典型的是「定义与定理互相配合」：

```lean
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

#eval total [1, 2, 3, 4]    -- 10

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih]; omega
```

- `total` 把列表的项加起来，递归发生在 `tail` 上，和 `twoPow` 是同一个形状；
- 定理对 `xs` 归纳，`ys` 全程不动：它是参数，不是归纳对象；
- `nil` 一支要证 `total ys = 0 + total ys`，`simp [total]` 展开定义再化简；
- `cons` 一支把 `(x :: xs) ++ ys` 化成 `x :: (xs ++ ys)`，`ih` 代进去后两边只差加法结合律，`omega` 收尾。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 对列表结构归纳：空表与 `x :: xs` | `induction xs with` 的 `nil` 与 `cons x xs ih` |
| 空表：`[] ++ ys = ys`，左边是 `total ys`，右边是 `0 + total ys` | `simp [total]` |
| 归纳步：`(x :: xs) ++ ys = x :: (xs ++ ys)`，再用假设 | `simp [total, ih]` |
| 剩下 $(a + b) + c = a + (b + c)$，纯算术 | `omega` |

互递归是另一种情形：两个函数互相调用。Lean 允许，只要每次调用都在更小的构造子上：

```lean
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n

  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

#eval isEven 10    -- true

end InductToy
```

- `mutual ... end` 把两个定义放进同一块，让它们互相看得见；
- 每一支的递归调用都作用在 `n` 上，比 `n + 1` 少一个构造子，终止检查照样通过；
- 去掉 `mutual` 只写 `isEven`，`isOdd` 就成了未定义的名字——互相调用必须先声明在一起；
- 同样的写法也能用来声明互相引用的归纳类型，本书用不到，知道它存在即可。

互递归的终止检查比单个函数挑剔一些：Lean 要同时看清两个函数各自的递减关系，所以两支的递归调用都得写在构造子上。用 `n - 1` 或者别的表达式，`mutual` 块一样会被拒绝。

## 1.4.5 小结与练习

三句话收拢这一章：

1. 造值、递归定义、归纳证明都按构造子走，分支数等于构造子数；
2. 递归调用必须作用在更小的构造子上，写 `n + 1` 而不是 `n - 1`，终止检查才会自动通过；
3. `ih` 只保证前一格；强归纳的 `ih` 保证所有更小的格，代价是每次都要交出 `m < n` 的证据。

前两题建议先手写目标状态，再打开编辑器：纸上写不出来的分支，Lean 里也写不出来。

练习（不需要 Mathlib，只给提示）：

1. 证明 `example (n : Nat) : 0 + n = n`。提示：`succ` 分支里 `0 + (k + 1)` 会化成 `(0 + k) + 1`，试试 `rw [ih]`。
2. 给 `twoPow` 补一条 `theorem twoPow_pos (n : Nat) : 0 < twoPow n`。提示：`succ` 分支的目标是 `0 < 2 * twoPow k`。
3. 定义 `def count : List Nat → Nat`，数出列表里正数的个数，再证 `count (xs ++ ys) = count xs + count ys`。提示：照 `total_append` 抄骨架。
4. 用 `Nat.strongRecOn` 证明 `∀ n, n < 2 → n = 0 ∨ n = 1`，体会强归纳假设比普通归纳多给了什么。
5. 对 1.2.4 的 `Color` 做归纳，证明 `∀ c : Color, c = .red ∨ c = .green ∨ c = .blue`。提示：`induction c` 会给三支。

做到这里，`ih` 该出现在哪儿应该已经很清楚了：它永远躺在 `succ` 或 `cons` 那一支的假设里，位置由构造子决定，不由你决定。

## 1.4.6 延伸阅读

- `Nat.rec` 的签名与它为什么是内核原语，见 1.2.5；本章只把它当作已经会用的工具；
- `List.rec` 与 `Nat.rec` 的对照就是把 `zero`/`succ` 换成 `[]`/`::`，没有新机制；
- 1.4.2 只证了 `tri` 的线性不等式；闭式 $2 \cdot \mathrm{tri}(n) = n(n+1)$ 要展开乘法，等 2.1 讲完化简再回来看；
- 核心库文件：`Init/Data/Nat/Basic.lean`（`Nat` 的递归与归纳引理）、`Init/Data/List/Basic.lean`（列表）、`Init/WF.lean`（`WellFounded` 与 `Nat.strongRecOn` 的出处）；
- 第 3.4 章「序列与收敛」会对下标做同样的归纳，那里面对的是 $\varepsilon$-$N$ 估计；
- 装上 Mathlib 之后，`Mathlib/Data/Nat/Basic.lean`、`Mathlib/Data/List/Basic.lean` 是这两套引理的公共位置，求和记号在 `Mathlib/Algebra/BigOperators/` 下。

读完这一章，`induction ... with` 的分支名应该能背下来：`Nat` 是 `zero` 与 `succ`，`List` 是 `nil` 与 `cons`，自己定义的归纳类型就是你写的构造子名。
