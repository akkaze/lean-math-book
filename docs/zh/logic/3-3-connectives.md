# 3.3 联结词

第 3.1–3.2 章一次只处理一个量词，这一章把合取、析取、双向蕴含叠起来用。

## 3.3.1 一张表

先认读法：$\land$ 念「且」，$\lor$ 念「或」，$\leftrightarrow$ 念「当且仅当」，$\bot$ 念「假」。各配一句高中句子：

- $2 < x \land x < 5$ 就是「$x$ 比 $2$ 大**且**比 $5$ 小」，两个条件都要成立；
- $x < 2 \lor x > 5$ 是「$x$ 小于 $2$ **或**大于 $5$」，只要一边成立就算成立；
- $x^2 = 4 \leftrightarrow (x = 2 \lor x = -2)$ 说的是两句**同真同假**，两个方向都能用。

几乎所有联结词问题都能靠这张表解决：

| 联结词 | 引入 | 消去 / 使用 |
| --- | --- | --- |
| $P \land Q$ | `constructor` | `h.1`、`h.2`，或 `cases h` |
| $P \lor Q$ | `Or.inl h`、`Or.inr h` | `cases h`（分两支） |
| $P \to Q$ | `intro h` | `apply h`，或 `h h_p` |
| $P \leftrightarrow Q$ | `constructor` | `h.mp`，或 `h.mpr` |
| $\neg P$ | `intro h` | `exact h h_p` |
| $\bot$ | （没有） | `exfalso`，或 `contradiction` |

规律很清楚：**引入用「构造」，消去用「拆解」**。合取与双向蕴含用 `constructor`，析取要指明是哪一边。

## 3.3.2 合取

证明 `P ∧ Q`，就是把两个证明打包：

```lean
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq
```

- `⟨hp, hq⟩` 是构造子的直接写法，一行就完毕；这对尖括号读作「打包」，两个证明按顺序放进去；
- `constructor` 版本把目标拆成两个子目标，再各用 `·` 填一个。

使用它，就是取分量：

```lean
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

example (P Q : Prop) (h : P ∧ Q) : P := h.1
```

- `h.1` 与 `h.2` 是最常用的写法，直接取分量；
- `cases h with | intro hp hq => ...` 也能拆，但在只有两个分量时没必要。

## 3.3.3 析取

证明 `P ∨ Q` 要说明是哪一边：

```lean
example (P Q : Prop) (hp : P) : P ∨ Q := Or.inl hp

example (P Q : Prop) (hq : Q) : P ∨ Q := Or.inr hq
```

`Or.inl` 里的 `inl` 是 “in left”（取左边），`inr` 是 “in right”（取右边）；名字记牢，两支就不容易写反。

使用 `P ∨ Q` 必须**分两种情况讨论**，因为你还不知道是哪边：

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
```

`rcases h with hp | hq` 里的 `|` 就是分支，但两支的方向容易写反：

- 左支拿到的是 `hp : P`（`Or.inl` 那一支），右支拿到的是 `hq : Q`；
- 这里结论是反过来的 `Q ∨ P`，所以左支要用 `Or.inr`、右支要用 `Or.inl`，不能照着假设的左右顺序写。

写成 `cases` 的完整形式是：

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
```

两种写法等价。**只要目标里出现析取，先想「会不会要分类讨论」；只要假设里出现析取，几乎一定要 `rcases`。**

## 3.3.4 双向蕴含

`P ↔ Q` 是一对函数：`P → Q` 与 `Q → P`。所以证明它要证两次：

```lean
theorem and_swap (P Q : Prop) : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩
```

使用它时，`h.mp` 是 `P → Q`，`h.mpr` 是 `Q → P`：

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := h.mp hp

example (P Q : Prop) (h : P ↔ Q) : Q ↔ P := ⟨h.mpr, h.mp⟩
```

`P ↔ P` 不需要证明，库里有 `Iff.rfl`：

```lean
example (P : Prop) : P ↔ P := Iff.rfl
```

!!! note "rw 也能用 ↔"

    `h : P ↔ Q` 同样可以 `rw [h]`：它会把你目标里的 `P` 换成 `Q`。这是把「等价」当成「改写规则」用，第 2.2 章的重写机制在这里直接复用。

## 3.3.5 德摩根律

把表用熟的标志，是能不看提示写出嵌套联结词的证明。以德摩根律为例：

```lean
example (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)
```

- `intro h` 先把 `¬(P ∨ Q)` 变成假设；
- `constructor` 把合取目标拆成 `¬P` 与 `¬Q` 两个目标；
- 每个目标都只是 `intro` 一个假设，再把 `Or.inl`／`Or.inr` 的结果喂给 `h`。

反向也要单独证一次。目标 `¬(P ∨ Q)` 按定义展开成 `P ∨ Q → False`，所以 `rintro` 把两样东西引进上下文之后，剩下的目标就是 `False`：

```lean
example (P Q : Prop) : ¬P ∧ ¬Q → ¬(P ∨ Q) := by
  rintro ⟨hnp, hnq⟩ hpq
  rcases hpq with hp | hq
  · exact hnp hp
  · exact hnq hq
```

`rintro` 是 `intro` 与 `rcases` 的合并：

- 一次拆开合取假设 `⟨hnp, hnq⟩`，拿到两个否定；
- 再把析取 `hpq` 按分支处理，两支分别与对应的否定冲突。

**在复杂的逻辑证明里，`rintro` 能省掉大量样板。**

德摩根律两个方向上的纸面推理，对应到策略是：

| 纸面推理 | Lean 策略 |
| --- | --- |
| 假设「$P$ 或 $Q$ 不成立」，要证「$P$ 不成立且 $Q$ 不成立」 | `intro h`，再 `constructor` 分成两个目标 |
| 若 $P$ 成立，就与「$P$ 或 $Q$」冲突 | `intro hp`，`exact h (Or.inl hp)` |
| 若 $Q$ 成立，同样冲突 | `intro hq`，`exact h (Or.inr hq)` |
| 反方向：设 $P$、$Q$ 都不成立，又设「$P$ 或 $Q$」 | `rintro ⟨hnp, hnq⟩ hpq`，一次拆开合取、引入析取 |
| 分两种情况，各与对应的否定冲突 | `rcases` 把 `hpq` 拆成两支，分别 `exact hnp hp`、`exact hnq hq` |

## 3.3.6 `tauto`

如果一条命题是**纯命题逻辑的重言式**（只涉及 `∧ ∨ → ¬ ↔`，不含具体数学内容），`tauto` 通常一步解决：

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

- 它不管量词，也不管算术，只认 `∧ ∨ → ¬ ↔`；
- **先手写，卡住了再试 `tauto`**——直接依赖它学不到东西；
- 但在大证明里，收拾边角目标很省事。

## 3.3.7 练习

1. 证明 `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`，再试着用 `tauto` 证一遍。
2. 证明 `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`。
3. 证明 `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`，并说明哪一步用到了经典逻辑。
4. 证明 `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`，这条与第 3.3.5 节的德摩根律方向相反，注意区别。

联结词与量词都齐了，接下来就是第一次完整的分析证明：它不需要新工具，只需要把前面各节的东西按正确顺序摆好——定义、intro、见证、算术。第 3.4 章就用这四样东西写完 ε-N 收敛的证明。
