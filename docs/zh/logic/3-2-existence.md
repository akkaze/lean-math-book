# 3.2 存在与否定

3.1 章把「若……则……」与「对任意……」归结为函数，这一章处理另外两个高频结构：存在与否定。

存在命题要求给出一个具体对象，否定命题要求从假设推出矛盾。这两件事看起来不同，实际上共享同一套骨架：给出见证，或者消灭假设。

## 3.2.1 证明存在：给出见证

`∃` 读作「存在」，`∃ n, P n` 念成「存在一个 `n` 使 $P(n)$ 成立」。

对照 3.1.4 的那两个句子：「有一个班全员及格」就是「存在一个班，这个班每个人都及格」。要证这种命题，只说「一定存在」并不构成证明，必须指出是哪个班。

要证 `∃ n, P n`，唯一的办法是拿出一个具体的 `n`，再证明 `P n`（图 3.2-1）：

<figure markdown="span">
  <img src="../assets/figures/f12-exists.svg" alt="存在量词的引入与使用">
  <figcaption>图 3.2-1　证明存在要给见证，使用存在要把见证取出来</figcaption>
</figure>

- 左栏「证明」：目标从 `∃ n, P n` 出发，`use 6` 给出见证，目标退成 `6 > 5`；
- 右栏「使用」：假设 `h : ∃ n, P n` 通过 `obtain` 拆成见证与性质两部分。

```lean
example : ∃ n : ℕ, n > 5 := by
  use 6
  norm_num
```

`use` 之后，目标从 `∃ n, n > 5` 变成 `6 > 5`；`norm_num` 把这条纯数字的比较算掉，目标就关闭了。也可以直接构造这个「对」：

```lean
example : ∃ n : ℕ, n ^ 2 = 49 := ⟨7, by norm_num⟩
```

- 两种写法等价：`use` 是逐步来，`⟨7, by norm_num⟩` 是一步到位；
- `⟨7, by norm_num⟩` 揭示了存在类型的本质：它是**依赖对**，第一个分量是见证，第二个分量是「关于这个见证的证明」。

见证不一定是常数，也可以是算出来的：

```lean
example (a : ℕ) : ∃ n : ℕ, n > a := by
  use a + 1
  omega
```

- `use a + 1`：`use` 把见证代入目标，目标变成 `a + 1 > a`；
- `omega`：剩下的目标 `a + 1 > a` 是纯算术，交给它收尾。

## 3.2.2 使用存在：`obtain` 与 `rcases`

假设里有 `h : ∃ n, P n` 时，可以用 `obtain` 把它拆成两部分：

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by omega⟩
```

- `obtain ⟨n, hn⟩ := h` 之后，上下文里多了 `n : ℕ` 与 `hn : n > 100`；
- 原来的 `h` 同时消失，后面只能靠 `n` 与 `hn`；
- `rcases h with ⟨n, hn⟩` 是同一件事的另一种写法。

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, by omega⟩
```

两者可以互换，习惯上的分工是：

- **`obtain` 读起来像「取出」**，一次拆一个假设时最自然；
- **`rcases` 在要连续拆多个假设时更紧凑**（`rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩` 可以合并成一行）。

## 3.2.3 否定就是蕴含

`¬P` 不是新东西，它是 `P → False` 的记号（图 3.2-2）：

<figure markdown="span">
  <img src="../assets/figures/f13-neg.svg" alt="否定的定义与两种用法">
  <figcaption>图 3.2-2　¬P 展开成 P → ⊥：证明它要假设 P，使用它要提供 P</figcaption>
</figure>

- 上边：`¬P` 就是 `P → False`，符号换了，规则不变；
- 左下「证明」：`intro h` 把 `P` 引进上下文，目标变成 `False`；
- 右下「使用」：把 `P` 的证明交给它换来 `False`，再交给 `exfalso` 收尾。

```lean
example : ¬ (0 = 1) := by
  intro h
  norm_num at h
```

`intro h` 得到 `h : 0 = 1`，目标是 `False`；`norm_num at h` 发现 `h` 本身不可能，直接关闭目标。

反过来，如果手上有 `h : ¬P` 与 `hp : P`，把它们放在一起就得到 `False`：

```lean
example (P : Prop) (hp : P) (hnp : ¬P) : False := hnp hp
```

这就是矛盾本身。有了 `False`，任何命题都成立（爆炸原理）；下一节用 `exfalso` 把它接到任意目标上。

## 3.2.4 `exfalso` 与反证法

当目标不是 `False`、但你手上已经有了矛盾时，用 `exfalso` 把目标换成 `False`：

```lean
example (P Q : Prop) (hp : P) (hnp : ¬P) : Q := by
  exfalso
  exact hnp hp
```

如果连矛盾都还没有，就要用反证法。`by_contra h` 假设目标的否定，并把目标变成 `False`：

```lean
example (P : Prop) : ¬¬P → P := by
  intro h
  by_contra hp
  exact h hp
```

三步各自对应一条规则：

- `intro h`：蕴含引入，把 `¬¬P` 放进上下文；
- `by_contra hp`：假设 `¬P`，同时把目标从 $P$ 换成 `False`；
- `exact h hp`：把 `h` 用到 `hp` 上，得到的正是 `False`，目标关闭。

!!! warning "反证法不是免费的"

    `by_contra` 需要经典逻辑（`Classical`），它在 Mathlib 里默认可用。但在 intuitionistic 的语境下 `¬¬P → P` 不成立。写证明时如果发现自己反复用 `by_contra`，先想想是不是把命题写反了——很多「需要反证」的题，其实直接 `intro` 更短。

## 3.2.5 把三者合起来

下面这条命题同时用到存在、否定与算术策略：**自然数没有最大值**。

```lean
example : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  intro h
  obtain ⟨N, hN⟩ := h
  have h' : N + 1 ≤ N := hN (N + 1)
  omega
```

步骤是：

1. `intro h`：假设存在这样的 `N`（因为 `¬` 是蕴含）；
2. `obtain`：把存在拆成具体的 `N` 与它的性质 `hN`；
3. `hN (N + 1)`：把全称命题用到 `N + 1` 上；
4. `omega`：从 `N + 1 ≤ N` 推出矛盾。

这几步几乎覆盖了所有「不存在……」类命题的证明模板。把上面的文字推理与 Lean 动作对上：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 设这样的最大值 $N$ 存在（否定就是蕴含） | `intro h` |
| 把 $N$ 与「所有 $n$ 都满足 $n \le N$」取出来 | `obtain ⟨N, hN⟩ := h` |
| $N + 1$ 也在「所有 $n$」之中，所以 $N + 1 \le N$ | `have h' : N + 1 ≤ N := hN (N + 1)` |
| 而 $N + 1 \le N$ 不可能 | `omega` |

## 3.2.6 练习

1. 证明 `example : ∃ n : ℕ, n ^ 2 + n = 6`（提示：`use 2`）。
2. 证明 `example : ¬ ∃ n : ℕ, n ^ 2 = 2`（提示：先 `obtain`，再对 `n` 分类讨论奇偶；用 `nlinarith` 处理算术）。
3. 证明 `example (P : Prop) : ¬(P ∧ ¬P)`。
4. 证明 `example (P Q : Prop) (h : P → Q) (hnq : ¬Q) : ¬P`，并说明它和第 3.1.3 节的逆否命题是同一条。

前面几节的联结词都是「一层」的：一个蕴含、一个全称。真实命题往往由多个联结词嵌套而成，第 3.3 章用一张表把它们的引入与消去一次列清。
