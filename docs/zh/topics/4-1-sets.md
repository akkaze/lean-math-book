# 4.1 集合运算

集合就是把「成员关系」打包起来的对象：给定 $x$ 与 $s$，唯一能问的问题是「$x$ 在不在 $s$ 里」。Lean 把这句话写得很直白——`Set α` 就是 `α → Prop`，成员关系 `x ∈ s` 就是函数应用 `s x`。

本章先做四件事：并、交、差、补，以及它们之间的代数律；随后把集合本身与下标也当成元素，看幂集、笛卡尔积与索引族；函数与像留到 4.2。

## 4.1.1 集合即谓词

把集合写成谓词之后，「$x$ 属于 $s$」与「$s$ 在 $x$ 上成立」是同一件事：

$$
\mathrm{Set}\ \alpha = \alpha \to \mathrm{Prop}, \qquad x \in s \iff s\ x
$$

Mathlib 里的 `Set α` 就是这样定义的，`∈` 只是 `s x` 的另一种写法。

本节代码只依赖 Lean 自带的核心库，所以集合直接写成谓词 `Nat → Prop`——它与 `Set Nat` 是同一个东西，只是少了外面那层包装和 `∈` 记号。

```lean
-- 集合就是它的成员判定：给每个元素回答「在不在」
def S : Nat → Prop := fun n => 2 < n
def T : Nat → Prop := fun n => n < 6

#check S      -- S : Nat → Prop
#check S 5    -- S 5 : Prop
```

`S 5` 的类型是 `Prop`：它是一条命题，不是布尔值。要断言成员关系，就得证这条命题：

```lean
example : S 5 := by simp [S]
example : ¬ S 2 := by simp [S]
```

`simp [S]` 把 `S 5` 展开成 `2 < 5` 再判定。这里不能写 `decide`，原因有两条：

- `S` 是 `def`，实例搜索不会主动展开它；
- 于是 `Decidable (S 5)` 合成不出来，`decide` 无从下手。

两条集合相等，当且仅当它们的成员完全相同。这就是 `Set.ext`：

$$
A = B \iff \forall x,\ (x \in A \iff x \in B)
$$

```lean
theorem set_ext {A B : Nat → Prop} (h : ∀ n, A n ↔ B n) : A = B :=
  funext (fun n => propext (h n))

example : (fun n : Nat => 2 < n) = S := by
  apply set_ext
  intro n
  rfl
```

`funext` 把函数相等化成逐点相等，`propext` 把命题等价化成命题相等，两步之后剩下的正是假设。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 集合就是谓词，$x \in s$ 与 $s\ x$ 是一回事 | 集合直接写成 `S : Nat → Prop`，成员命题写作 `S 5` |
| 判定 $5$ 在不在 $S$ 里，就是判定 $2 < 5$ | `simp [S]` 展开定义后判定 |
| 两个集合相等，只需验证每个 $x$ 上成员关系等价 | `set_ext`：`funext` 逐点，`propext` 逐命题 |

## 4.1.2 并、交、差、补

四个运算都只是对成员关系做逻辑组合（图 4.1-1）：

$$
x \in A \cup B \iff x \in A \lor x \in B,\quad
x \in A \cap B \iff x \in A \land x \in B
$$

$$
x \in A \setminus B \iff x \in A \land x \notin B,\quad
x \in A^{\complement} \iff x \notin A
$$

<figure markdown="span">
  <img src="../assets/figures/f22-set-ops.svg" alt="集合即谓词，并、交、差都是对成员关系的逻辑组合">
  <figcaption>图 4.1-1　集合就是谓词，并、交、差三个运算只是把成员关系换成或、且、且非</figcaption>
</figure>

读这张图只需要盯住两件事：

- 并、交、差各自只换一个连接词：或、且、且非；
- 补集连元素都不动，只把成员判定的真假反过来。

画成韦恩图，三种运算的差别就是涂色区域的差别：

<figure markdown="span">
  <img src="../assets/figures/f32-venn-ops.svg" alt="三个韦恩图：并集涂满两个圆，交集只涂重叠处，补集把全集染色而圆内留白">
  <figcaption>图 4.1-2　并、交、补的韦恩图：并集涂满两块，交集只涂重叠处，补集是全集里挖掉 A 之后剩下的部分</figcaption>
</figure>

- 并集把两个圆都涂上，重叠处也只算一次，对应「或」不排斥两边同时成立。
- 交集只涂中间那块，对应「且」要求两个判定同时为真。
- 补集必须先有一个全集 $U$：圆内留白、圆外染色，脱离全集谈补集没有意义。
- 差集没有单独画：$A \setminus B$ 就是 $A \cap B^{\complement}$，取并集面板里的 $A$、挖掉交集那块即可。

把右端逐条抄成定义即可：

```lean
def union (A B : Nat → Prop) : Nat → Prop := fun n => A n ∨ B n
def inter (A B : Nat → Prop) : Nat → Prop := fun n => A n ∧ B n
def diff  (A B : Nat → Prop) : Nat → Prop := fun n => A n ∧ ¬ B n
def compl (A : Nat → Prop) : Nat → Prop := fun n => ¬ A n
```

每个定义的右边就是成员判定，所以「展开成员关系」在 Lean 里是 `simp` 一步：

```lean
example (A B : Nat → Prop) (n : Nat) : union A B n ↔ A n ∨ B n := by simp [union]
example (A B : Nat → Prop) (n : Nat) : inter A B n ↔ A n ∧ B n := by simp [inter]
example (A B : Nat → Prop) (n : Nat) : diff A B n ↔ A n ∧ ¬ B n := by simp [diff]
example (A : Nat → Prop) (n : Nat) : compl A n ↔ ¬ A n := by simp [compl]
```

落到具体元素上，`simp` 还能顺手把这个判定算完：

```lean
example : (union S T) 4 := by simp [union, S, T]
example : ¬ (diff S T) 1 := by simp [diff, S, T]
```

但集合**等式**不能靠 `simp` 一步完成：

- 两边都是函数，`simp` 不会自己 `funext`，只会报 `simp made no progress`；
- 缺的那一步，正是 4.1.1 节 `set_ext` 与 4.1.3 节 `eq_of_subset` 的用处。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $x \in A \cup B$ 展开成「$x \in A$ 或 $x \in B$」 | `simp [union]` |
| 交与差分别换成「且」「且非」 | `simp [inter]`、`simp [diff]` |
| 补集换成否定 | `simp [compl]` |
| 具体元素上直接定真假，比如 $4 \in S \cup T$ | `simp [union, S, T]` 展开后判定 |
| 集合等式不能只靠 `simp`，缺的是逐点化那一步 | 先 `funext` 再 `propext`，见 4.1.1 与 4.1.3 节 |

## 4.1.3 子集与相等

$A \subseteq B$ 的定义是「$A$ 的每个元素都在 $B$ 里」，写成量词就是一次 `intro`：

$$
A \subseteq B \iff \forall x,\ x \in A \to x \in B
$$

```lean
def subset (A B : Nat → Prop) : Prop := ∀ n, A n → B n

example (A : Nat → Prop) : subset A A := by
  intro n hn
  exact hn

example (A B : Nat → Prop) : subset (inter A B) A := by
  intro n hn
  exact hn.1
```

传递性对应函数复合，顺序不能颠倒：

```lean
theorem subset_trans {A B C : Nat → Prop} (h₁ : subset A B) (h₂ : subset B C) :
    subset A C := by
  intro n hn
  exact h₂ n (h₁ n hn)
```

反方向是「互相包含即相等」，Mathlib 里叫 `Set.Subset.antisymm`：

```lean
theorem eq_of_subset {A B : Nat → Prop} (h₁ : subset A B) (h₂ : subset B A) : A = B :=
  funext (fun n => propext ⟨h₁ n, h₂ n⟩)

example (A : Nat → Prop) : union A A = A := by
  apply eq_of_subset
  · intro n hn
    rcases hn with ha | ha
    · exact ha
    · exact ha
  · intro n hn
    exact Or.inl hn
```

第二条把「互相包含」当模板用：正方向要分两种情况，因为 $A \cup A$ 的成员可能来自左边也可能来自右边；反方向只需把 $x \in A$ 放进左边的析取。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 要证 $A \subseteq A$，取任意 $x \in A$ | `intro n hn`，目标就是 `A n` |
| $x \in A \cap B$ 拆出第一个分量 | `exact hn.1` |
| 由 $A \subseteq B$ 与 $B \subseteq C$ 得 $A \subseteq C$ | `intro n hn`，再 `exact h₂ n (h₁ n hn)` |
| 互相包含推出相等 | `eq_of_subset`：`funext` 逐点，`propext` 收两个方向 |
| 证 $A \cup A = A$：正方向分两支，反方向放进左边 | `rcases` 把 `hn` 拆成两支；反向 `exact Or.inl hn` |

## 4.1.4 代数律

并和交满足交换律、结合律、分配律与吸收律：

$$
A \cup B = B \cup A,\qquad (A \cup B) \cup C = A \cup (B \cup C),\qquad A \cap (B \cup C) = (A \cap B) \cup (A \cap C)
$$

证明套路固定，三步：

1. `funext` 把集合等式降成逐点等式；
2. `propext` 把逐点等式降成命题等价；
3. 剩下的交给命题逻辑的现成引理。

```lean
example (A B : Nat → Prop) : union A B = union B A := by
  funext n
  exact propext or_comm

example (A B C : Nat → Prop) : union (union A B) C = union A (union B C) := by
  funext n
  exact propext or_assoc

example (A B C : Nat → Prop) : inter A (union B C) = union (inter A B) (inter A C) := by
  funext n
  exact propext and_or_left
```

吸收律 $A \cup (A \cap B) = A$ 在核心库里没有现成引理，得自己接一次分情况讨论：

$$
A \cup (A \cap B) = A
$$

```lean
example (A B : Nat → Prop) : union A (inter A B) = A := by
  funext n
  exact propext (by
    constructor
    · rintro (ha | ⟨ha, _⟩)
      · exact ha
      · exact ha
    · intro ha
      exact Or.inl ha)
```

德摩根律把一个否定推进括号，方向是「并变交、交变并」：

$$
(A \cup B)^{\complement} = A^{\complement} \cap B^{\complement}
$$

```lean
example (A B : Nat → Prop) : compl (union A B) = inter (compl A) (compl B) := by
  funext n
  exact propext (by
    constructor
    · intro h
      exact ⟨fun ha => h (Or.inl ha), fun hb => h (Or.inr hb)⟩
    · rintro ⟨ha, hb⟩ (ha' | hb')
      · exact ha ha'
      · exact hb hb')
```

`aesop` 这类搜索策略会把上面这三步（`funext`、`propext`、分情况）一次做完，在 Mathlib 里很省事；核心库里没有它，所以本章一律手写。

分工可以这样记：**`simp` 负责把成员关系摊平，`aesop` 负责把命题结构收掉，而 `funext` 加 `propext` 是这两者之间的桥**——桥不在，`simp` 连 `A ∪ B = B ∪ A` 都动不了。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 集合相等先化成逐点相等 | `funext n` |
| 逐点相等其实是命题等价，换成等式 | `propext` |
| 交换律、结合律、分配律是命题逻辑的现成事实 | `or_comm`、`or_assoc`、`and_or_left` |
| 吸收律：$A \cup (A \cap B)$ 的成员要么在 $A$ 里，要么在 $A \cap B$ 里，后者也给出 $A$ | 用 `rintro` 按析取拆成两支，两支都 `exact ha` |
| 反方向：$x \in A$ 直接放进左边 | `intro ha`，`exact Or.inl ha` |
| 德摩根：否定并集就同时否定两边 | `intro h` 后构造 `⟨_, _⟩`，两侧都用 `h` |
| 反向：两个否定合起来否定析取 | 先 `rintro ⟨ha, hb⟩` 拆开合取，再按两支分别与对应的否定冲突 |

## 4.1.5 幂集与笛卡尔积

到上一节为止，集合的元素都是数。这一节把集合本身和序对也当成元素，于是要问：以集合为成员的集合怎么写？

$$
\mathcal{P}(A) = \{\,B \mid B \subseteq A\,\},\qquad
A \times B = \{\,(a,b) \mid a \in A\ \text{且}\ b \in B\,\}
$$

谓词写法照旧，只换成员判定：幂集的成员是子集，积的成员是序对。

```lean
-- 幂集：成员就是 A 的子集
def ssubset {α : Type} (A B : α → Prop) : Prop := ∀ x, A x → B x

def powerset {α : Type} (A : α → Prop) : (α → Prop) → Prop :=
  fun B => ssubset B A

#check powerset S                 -- (Nat → Prop) → Prop
#check powerset (powerset S)      -- ((Nat → Prop) → Prop) → Prop
```

- `powerset` 的返回值是一个函数，参数类型正是 `Nat → Prop`：拿集合当输入，所以幂集是「谓词的谓词」。
- 这里另写 `ssubset` 而不复用 4.1.3 节的 `subset`，因为后者把元素类型钉死在 `Nat` 上，套不到第二层。
- 两次 `#check` 的输出只多套一层箭头，宇宙没有变大：`Set (Set α)` 展开就是 `(α → Prop) → Prop`。

「幂集也是集合」这句话在类型论里要交代两句：

- `Set α` 的类型是 `Type u`，不是 `α`，所以 `s ∈ s` 直接类型不符，罗素悖论没有入口；
- `univ : Set (Set α)` 只是「这个类型上的所有谓词」，不是「所有集合的集合」，换个 `α` 就换个 `univ`。

第一层的 `powerset A B` 与 `subset B A` 是同一件事，只是名字不同：

```lean
example (A B : Nat → Prop) (h : subset B A) : powerset A B := h
example (A B : Nat → Prop) (h : powerset A B) : subset B A := h
```

- 两个定义展开后都是 `∀ x, B x → A x`，所以两个方向都直接 `exact`，一步 `simp` 都不用。
- `exact` 会先按定义比对类型，这类「换个名字的同一命题」不必再写证明。

积的成员是序对，两个分量分别受约束：

```lean
-- 笛卡尔积：成员是序对，两个分量分别由 A、B 约束
def prod (A B : Nat → Prop) : Nat × Nat → Prop :=
  fun p => A p.1 ∧ B p.2

example (A B : Nat → Prop) (a b : Nat) :
    prod A B (a, b) ↔ A a ∧ B b := by
  simp [prod]
```

- `Nat × Nat` 是序对类型，`p.1` 与 `p.2` 是两个投影；积的成员判定就是把投影分别交给 `A` 和 `B`。
- `simp [prod]` 做了两步：先 β-归约把 `(fun p => ...) (a, b)` 代进去，再把 `(a, b).1` 化成 `a`。
- 这里同样不能写 `decide`：`prod` 是 `def`，`Decidable (prod A B (a, b))` 合成不出来。

两个投影本身也把积送进对应的因子，这就是 Mathlib 里 `Set.MapsTo` 说的事：

```lean
-- 两个投影都把积送进对应的因子
example (A B : Nat → Prop) (p : Nat × Nat) (hp : prod A B p) : A p.1 := hp.1
example (A B : Nat → Prop) (p : Nat × Nat) (hp : prod A B p) : B p.2 := hp.2
```

- 证明只取合取的一半：`hp.1` 给 `A p.1`，`hp.2` 给 `B p.2`。
- 同一件事在 Mathlib 里写作 `Set.MapsTo Prod.fst (A ×ˢ B) A`，其中 `×ˢ` 是 `Set.prod` 的记号，成员判定由 `Set.mem_prod` 给出。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 幂集的成员是子集，所以要收一个谓词作参数 | `powerset A : (α → Prop) → Prop`，条件是 `ssubset B A` |
| 幂集再取幂集，只多套一层箭头 | `powerset (powerset S)`，宇宙不变 |
| $B \in \mathcal{P}(A)$ 与 $B \subseteq A$ 是同一件事 | 展开后同型，`exact h` 即可 |
| $x \in A \times B$ 拆成两个分量 | `hp.1`、`hp.2` |
| 序对代进去后消掉投影 | `simp [prod]` 先 β-归约，再化简 `(a, b).1` |

## 4.1.6 索引族与无穷交并

下标可以不止两个。把一族集合写成函数 $i \mapsto A_i$，有限的并与无限的并就是同一个写法：

$$
\bigcup_{i \in I} A_i = \{\,x \mid \exists i \in I,\ x \in A_i\,\},\qquad
\bigcap_{i \in I} A_i = \{\,x \mid \forall i \in I,\ x \in A_i\,\}
$$

一句话：并把「存在」搬进成员判定，交把「任意」搬进去。

```lean
-- 索引族：A i 是第 i 个集合，并集问「存在」，交集问「任意」
def iUnion {ι : Type} (A : ι → Nat → Prop) : Nat → Prop :=
  fun x => ∃ i, A i x

def iInter {ι : Type} (A : ι → Nat → Prop) : Nat → Prop :=
  fun x => ∀ i, A i x
```

- 索引族就是一个函数 `ι → Nat → Prop`：给每个下标 `i` 交出一个集合。
- 两者差别只有量词：`iUnion` 用 `∃ i`，`iInter` 用 `∀ i`，其余完全一样。
- `ι` 用 `{ι : Type}` 隐式声明，所以同一个 `iUnion` 既能用 `Nat` 索引，也能用 `Bool` 索引。

4.1.2 节的 `union` 是这里 `ι = Bool` 的特例：两个集合不过是「下标只有真、假两种」的族。

```lean
-- 有限并就是 Bool 索引的特例
def fam (A B : Nat → Prop) : Bool → Nat → Prop
  | true  => A
  | false => B

example (A B : Nat → Prop) : iUnion (fam A B) = union A B := by
  funext x
  exact propext (by
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr hi
      · exact Or.inl hi
    · rintro (ha | hb)
      · exact ⟨true, ha⟩
      · exact ⟨false, hb⟩)
```

- `fam` 按 `Bool` 分两支，把「两个集合」编码成「两个下标」，于是有限并与无穷并共用一个定义。
- 正向 `rintro ⟨i, hi⟩` 拿到下标与证据，`cases i` 拆成真、假两支，分别送进析取的右、左。
- 反向必须把析取接到具体下标上：`Or.inl` 配 `true`，`Or.inr` 配 `false`，否则 `exists` 没有见证可填。
- `fam A B` 的返回类型仍是 `Nat → Prop`，两边都是集合，`funext` 才用得上。

换成 `Nat` 索引，取 $A_i = \{\,x \mid x \le i\,\}$，并和交的证法差别立刻显出来：

```lean
-- 具体索引族：g i 是「不超过 i 的数」
def g (i : Nat) : Nat → Prop := fun x => x ≤ i

example : iInter g 0 := by
  intro i
  exact Nat.zero_le i

example : iUnion g 3 := ⟨3, Nat.le_refl 3⟩

example : ¬ iInter g 1 := fun h => absurd (h 0) (Nat.not_succ_le_zero 0)
```

- `iInter g 0` 要「每个 `i` 都满足 `0 ≤ i`」，`intro i` 之后交给 `Nat.zero_le`。
- `iUnion g 3` 只要给一个见证下标 `⟨3, Nat.le_refl 3⟩`，`exact` 会按定义把 `g 3 3` 展开成 `3 ≤ 3`。
- `¬ iInter g 1` 反过来用「任意」：取反例下标 `0`，此时要求 `1 ≤ 0`，由 `Nat.not_succ_le_zero 0` 收掉。
- 一句话记法：并集难在造见证，交集难在造反例，量词方向决定证明方向。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $x \in \bigcup_i A_i$ 是「存在某个 $i$ 使 $x \in A_i$」 | `rintro ⟨i, hi⟩` 交出下标与证据 |
| $x \in \bigcap_i A_i$ 是「对每个 $i$ 都有 $x \in A_i$」 | `intro i`，目标变成 `A i x` |
| 要证并集的成员，只需举一个下标 | `exact ⟨3, ...⟩` |
| 要证不在交集里，只需举一个反例下标 | `fun h => absurd (h 0) ...` |
| 有限并是 `Bool` 索引的并 | `cases i` 把 `Bool` 拆成真、假两支 |

## 4.1.7 小结与练习

这一章只有三句话：

1. 集合就是谓词，成员关系就是函数应用；
2. 并、交、差、补是对成员关系做或、且、且非；
3. 集合等式先 `funext` 再 `propext`，剩下的都是命题逻辑。

练习（都只需要核心库）：

1. 证明 `example (A B : Nat → Prop) : subset (inter A B) B`（提示：`intro n hn` 之后取 `hn.2`）。
2. 不用 `funext`，改用 `eq_of_subset` 证明 `example (A B : Nat → Prop) : union A (inter A B) = A`，比较两种写法的长度。
3. 先证成员判定 `example (A B : Nat → Prop) (n : Nat) : diff A B n ↔ inter A (compl B) n`，再证集合等式 `diff A B = inter A (compl B)`（提示：两边定义展开后是同一条命题）。
4. 证明德摩根的另一半：`example (A B : Nat → Prop) : compl (inter A B) = union (compl A) (compl B)`（提示：这一半需要经典逻辑，用 `by_cases h : A n` 分情况；它的纸面版本是「$x \notin A \cap B$ 时，或者 $x \notin A$，或者 $x \notin B$」）。
