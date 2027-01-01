# 12.1 测度与积分

前两部分一直在 ℝ 上做分析，但「长度」「体积」「概率」需要一个统一说法，那就是测度。这一章从 σ-代数讲起，把「哪些集合允许被测量」先定下来。

依赖第 10.1 章的开集，因为 Borel σ-代数正是由开集生成的。

本地只有核心库：`Set`、`MeasureTheory`、`ENNReal`、`Real`、`Finset` 一个都没有（实测 unknown identifier）。所以本章手搭一套最小定义，能证的都证掉；勒贝格测度与三条收敛定理只做纸面陈述。

三句话先记住：

- 可测空间 = 一个集合加一族可测子集，这族子集对补与可数并封闭；
- 测度是可测集上的可数可加函数，空集取零，取值非负；
- 积分分三步走：简单函数、上确界、正负部，收敛定理说明极限何时能穿过积分号。

## 12.1.1 σ-代数与可测空间

「能被测量」这件事得先定规矩，否则「这个集合有多大」根本没处问。拿 $X=\{1,2,3\}$ 试：如果只承认 $\varnothing$ 与 $X$ 可测，$\{1\}$ 有多大就无从谈起。

- 补一补要留在族里：能量 $A$，就得能量 $A$ 之外的部分，否则「$A$ 里有多少、外面有多少」对不上；
- 并一并要留在族里：能量 $A$ 与 $B$，就得能量 $A\cup B$，两块拼起来才谈得上相加；
- 可数并同样要留在族里，因为测度要能对一列互不相交的集合求和。

把三条凑齐，$\{\varnothing,\{1\},\{2,3\},X\}$ 就是一个合格的族：$\{1\}$ 的补是 $\{2,3\}$，两个并起来是 $X$，都还在族里。

可测空间是「一个集合，加上一族允许被测量的子集」，这族子集要求对补集与可数并封闭：

$$
X \in \mathcal{S},\qquad A \in \mathcal{S} \Rightarrow A^{c} \in \mathcal{S},
\qquad A_1, A_2, \dots \in \mathcal{S} \Rightarrow \bigcup_{n} A_n \in \mathcal{S}
$$

条件看起来技术性很强，实际是为了让「可数可加」这条公理不自相矛盾。并、补、可数并都不把可测集带到族外，测度才有定义可言；少任何一条，「把 $B$ 拆成 $A$ 与 $B\setminus A$」这类操作就会失效。

为什么不能对 $\mathbb{R}$ 的所有子集都定义长度：不可测集存在，构造要用选择公理（Vitali 的例子）。本章只陈述这个结论，不展开。

由开集生成的最小 σ-代数叫 Borel σ-代数，记作 $\mathcal{B}(\mathbb{R})$。它是第 10.1 章的开集与本章测度之间的桥。

核心库没有 `Set`，集合一律写成谓词，`x ∈ s` 读作 `s x`。

```lean
namespace MeasureToy

open Classical

-- 集合就是谓词：Set α 其实就是 α → Prop
abbrev Set (α : Type) : Type := α → Prop

-- 让 x ∈ s 读成 s x
instance {α : Type} : Membership α (Set α) := ⟨fun s x => s x⟩

-- 集合相等由逐点等价给出
theorem set_ext {α : Type} {s t : Set α} (h : ∀ x, s x ↔ t x) : s = t :=
  funext fun x => propext (h x)

def univ (α : Type) : Set α := fun _ => True
def empty (α : Type) : Set α := fun _ => False
def compl {α : Type} (s : Set α) : Set α := fun x => ¬ s x
def union {α : Type} (s t : Set α) : Set α := fun x => s x ∨ t x
def inter {α : Type} (s t : Set α) : Set α := fun x => s x ∧ t x

-- σ-代数：含全集、对补封闭、对可数并封闭
structure IsSigmaAlgebra {α : Type} (S : Set (Set α)) : Prop where
  univ_mem : univ α ∈ S
  compl_mem : ∀ s : Set α, s ∈ S → compl s ∈ S
  iUnion_mem : ∀ {ι : Type} (u : ι → Set α), (∀ i, u i ∈ S) →
    (fun x => ∃ i, u i x) ∈ S
```

- `Set α` 只是 `α → Prop` 的缩写：把集合当谓词，是 6.1 节就定下的做法。
- `Membership` 实例里 `mem` 的参数顺序是集合在先、元素在后，所以写成 `fun s x => s x`，这样 `x ∈ s` 才能化开成 `s x`。
- `set_ext` 用 `funext` 把集合相等化成逐点等价，再用 `propext` 把 `↔` 变成 `=`；后面每次「把并写成谓词」都靠它。
- `iUnion_mem` 对任意类型 `ι` 的并都成立，取 `ι = Nat` 就是可数并；三条字段与 Mathlib 的 `MeasurableSpace` 一一对应。

空集、二元并、二元交都从三条字段推出来，写法各不相同：

```lean
theorem IsSigmaAlgebra.empty_mem {α : Type} {S : Set (Set α)}
    (h : IsSigmaAlgebra S) : empty α ∈ S := by
  have h1 : compl (univ α) ∈ S := h.compl_mem _ h.univ_mem
  have he : compl (univ α) = empty α :=
    set_ext fun _ => ⟨fun hx => hx trivial, fun hx => False.elim hx⟩
  rwa [he] at h1

theorem IsSigmaAlgebra.union_mem {α : Type} {S : Set (Set α)}
    (h : IsSigmaAlgebra S) {A B : Set α} (hA : A ∈ S) (hB : B ∈ S) :
    union A B ∈ S := by
  have hu : ∀ n : Nat, Nat.casesOn n A (fun _ => B) ∈ S := by
    intro n
    cases n with
    | zero => exact hA
    | succ m => exact hB
  have hbig := h.iUnion_mem (fun n : Nat => Nat.casesOn n A (fun _ => B)) hu
  have he : (fun x => ∃ n : Nat, Nat.casesOn n A (fun _ => B) x) = union A B :=
    set_ext fun x => ⟨fun hx => by
      obtain ⟨n, hn⟩ := hx
      cases n with
      | zero => exact Or.inl hn
      | succ m => exact Or.inr hn,
      fun hx => hx.elim (fun ha => ⟨0, ha⟩) (fun hb => ⟨1, hb⟩)⟩
  rwa [he] at hbig

theorem IsSigmaAlgebra.inter_mem {α : Type} {S : Set (Set α)}
    (h : IsSigmaAlgebra S) {A B : Set α} (hA : A ∈ S) (hB : B ∈ S) :
    inter A B ∈ S := by
  have h1 : compl (union (compl A) (compl B)) ∈ S :=
    h.compl_mem _ (h.union_mem (h.compl_mem _ hA) (h.compl_mem _ hB))
  have he : compl (union (compl A) (compl B)) = inter A B :=
    set_ext fun x =>
      ⟨fun hx => ⟨Classical.byContradiction fun hna => hx (Or.inl hna),
                   Classical.byContradiction fun hnb => hx (Or.inr hnb)⟩,
       fun hx h => h.elim (fun hna => hna hx.1) (fun hnb => hnb hx.2)⟩
  rwa [he] at h1
```

- `empty_mem` 只有一步：空集是全集之补，`set_ext` 把 `¬ True` 与 `False` 接上，`rwa` 收尾。
- `union_mem` 把二元并摊成一列集合：第 $0$ 个取 $A$，其余全取 $B$，于是 `iUnion_mem` 直接给出可数并。
- `Nat.casesOn` 就是这一列集合的造法，`cases n` 在证明里一支交 `hA`、一支交 `hB`。
- `inter_mem` 走 De Morgan：交是「两个补集之并的补」。反向那一步要从 $\neg\neg A$ 回到 $A$，所以必须经典逻辑，`Classical.byContradiction` 在这里不能省。

| 纸面推理 | Lean 策略 |
| --- | --- |
| $\mathcal{S}$ 含全集 | `univ_mem` 字段 |
| 补集仍在 $\mathcal{S}$ | `compl_mem` 字段 |
| 可数并仍在 $\mathcal{S}$ | `iUnion_mem` 字段，`ι` 任意 |
| $\varnothing = X^{c}$ | `empty_mem`，`set_ext` 加 `rwa` |
| 二元并：下标取 $0$ 与 $1$ | `Nat.casesOn`，`union_mem` |
| 二元交：De Morgan | `inter_mem`，`Classical.byContradiction` |

## 12.1.2 测度的定义与基本性质

测度是可测集上的函数，要求空集取零、对可数不交并可加：

$$
\mu(\varnothing)=0,\qquad
\mu\Bigl(\bigsqcup_{n} A_n\Bigr)=\sum_{n}\mu(A_n)
$$

先算一遍再抽象：$[0,2]\cup[3,5]$ 的长度是 $2+2=4$，两块不相交，长度正好按块相加，空集的长度是 $0$。计数测度也一样，在 $X=\{1,2,3\}$ 上数元素个数，$\mu(\{1,2\})=2$。

公理只有这两条，其余性质（单调、次可加、从下方连续）都从它推出来。

Mathlib 里测度取值在 $\mathbb{R}_{\ge 0}^{\infty}$，本章取 `Nat`：核心库没有 `ENNReal`，而 `Nat` 上的加法照样能演示可加性。代价是无穷大写不出来，只能证有限情形的结论；好处是每一步都能算。

```lean
-- 测度：取值落在 Nat，空集为零，不交二元并可加
structure Measure (α : Type) (S : Set (Set α)) where
  toFun : Set α → Nat
  empty_null : toFun (empty α) = 0
  union_add : ∀ {A B : Set α}, A ∈ S → B ∈ S → (∀ x, ¬ (A x ∧ B x)) →
    toFun (union A B) = toFun A + toFun B

-- 零测度：每个可测集都取 0
def zeroMeasure {α : Type} (S : Set (Set α)) : Measure α S where
  toFun := fun _ => 0
  empty_null := rfl
  union_add := fun _ _ _ => rfl
```

- 三个字段对应纸面三条要求；作用在集合上的函数单独取名为 `toFun`，后面才好写 `μ.toFun A`。
- `union_add` 把「不交」直接写成 `∀ x, ¬ (A x ∧ B x)`，省掉先造一个交集、再证它为空的步骤。
- `zeroMeasure` 是「交作业」：三个字段全用 `rfl` 交掉，说明这套公理至少有模型。
- 计数测度、概率测度、$\mathbb{R}$ 上的长度都是同一个结构的实例，差别只在 `toFun` 怎么算。

单调性把 $A\subseteq B$ 化成一次拆分 $B=A\sqcup(B\setminus A)$，再用可加性：

$$
\mu(B)=\mu(A)+\mu(B\setminus A)\ \ge\ \mu(A)
$$

次可加性用同一招：把 $A\cup B$ 拆成 $A$ 与 $B\setminus A$，后者的测度不超过 $\mu(B)$，于是

$$
\mu(A\cup B)\le\mu(A)+\mu(B)
$$

两处都只需要「补集可测、交可测」，也就是 12.1.1 节的封闭性；`Measure` 结构本身不管这件事，所以定理要单独收一个 `IsSigmaAlgebra` 假设。

```lean
theorem Measure.mono {α : Type} {S : Set (Set α)} (hS : IsSigmaAlgebra S)
    (μ : Measure α S) {A B : Set α} (hA : A ∈ S) (hB : B ∈ S)
    (hsub : ∀ x, A x → B x) : μ.toFun A ≤ μ.toFun B := by
  have hBA : inter B (compl A) ∈ S := hS.inter_mem hB (hS.compl_mem A hA)
  have hdisj : ∀ x, ¬ (A x ∧ inter B (compl A) x) :=
    fun _ hx => hx.2.2 hx.1
  have hsplit : B = union A (inter B (compl A)) :=
    set_ext fun x =>
      ⟨fun hb => by
        by_cases ha : A x
        · exact Or.inl ha
        · exact Or.inr ⟨hb, ha⟩,
       fun hx => hx.elim (fun ha => hsub x ha) (fun hx => hx.1)⟩
  have hadd : μ.toFun B = μ.toFun A + μ.toFun (inter B (compl A)) :=
    (congrArg μ.toFun hsplit).trans (μ.union_add hA hBA hdisj)
  rw [hadd]
  exact Nat.le_add_right (μ.toFun A) (μ.toFun (inter B (compl A)))

theorem Measure.union_le {α : Type} {S : Set (Set α)} (hS : IsSigmaAlgebra S)
    (μ : Measure α S) {A B : Set α} (hA : A ∈ S) (hB : B ∈ S) :
    μ.toFun (union A B) ≤ μ.toFun A + μ.toFun B := by
  have hBA : inter B (compl A) ∈ S := hS.inter_mem hB (hS.compl_mem A hA)
  have hdisj : ∀ x, ¬ (A x ∧ inter B (compl A) x) :=
    fun _ hx => hx.2.2 hx.1
  have hsplit : union A B = union A (inter B (compl A)) :=
    set_ext fun x =>
      ⟨fun hx => hx.elim (fun ha => Or.inl ha) (fun hb => by
        by_cases ha : A x
        · exact Or.inl ha
        · exact Or.inr ⟨hb, ha⟩),
       fun hx => hx.elim (fun ha => Or.inl ha) (fun hx => Or.inr hx.1)⟩
  have hone : μ.toFun (union A B)
      = μ.toFun A + μ.toFun (inter B (compl A)) :=
    (congrArg μ.toFun hsplit).trans (μ.union_add hA hBA hdisj)
  have hle : μ.toFun (inter B (compl A)) ≤ μ.toFun B :=
    μ.mono hS hBA hB (fun _ hx => hx.1)
  rw [hone]
  exact Nat.add_le_add_left hle (μ.toFun A)
```

- `hBA` 要先造出来：$B\setminus A$ 是 `inter B (compl A)`，可测性由 `inter_mem` 与 `compl_mem` 合起来给。
- `hsplit` 把 $B$ 写成 $A\cup(B\setminus A)$，逐点用 `by_cases` 分「$x\in A$ 与否」；这一步用到了排中律。
- `congrArg μ.toFun hsplit` 把集合等式搬成测度值相等。这里不能直接 `rw [hsplit]`，否则右边 `inter B (compl A)` 里的 `B` 也会被改写。
- 收尾只靠 `Nat.le_add_right` 与 `Nat.add_le_add_left`：核心库没有 `omega`，也没有 `linarith`。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 测度三公理 | `structure Measure`，字段 `toFun`、`empty_null`、`union_add` |
| 空集测度为零 | `empty_null` |
| 不交并可加 | `union_add`，不交写成 `∀ x, ¬ (A x ∧ B x)` |
| $A\subseteq B\Rightarrow \mu A\le\mu B$ | `mono`，`hsplit` 拆分后 `Nat.le_add_right` |
| $\mu(A\cup B)\le\mu A+\mu B$ | `union_le`，`mono` 加 `Nat.add_le_add_left` |

## 12.1.3 勒贝格测度

勒贝格测度是「长度」在 $\mathbb{R}$ 上的标准实现，构造分四步。

白话地说，外测度就是「拿一叠开区间把这个集合盖住，最省的盖法要花多少长度」。Carathéodory 那句条件像一次切割验收：任取一个集合 $E$ 被 $A$ 切成两半，若两半的外测度加起来正好等于 $E$ 的，就说明 $A$ 的边界够干净，可以收进可测集。

1. 区间长度：$|b-a|$，这是唯一可以直接给出的值；
2. 外测度：用可数区间覆盖去逼近，$m^{*}(A)=\inf\bigl\{\sum_n (b_n-a_n)\bigr\}$，下确界取遍所有覆盖 $A$ 的开区间族；
3. 筛集合：Carathéodory 条件 $m^{*}(E)=m^{*}(E\cap A)+m^{*}(E\cap A^{c})$ 对所有 $E$ 成立时，把 $A$ 收进可测集；
4. 验收：这样筛出的集合族是 σ-代数，$m^{*}$ 在它上面可数可加，并且在区间上等于 $b-a$。

外测度只有次可加，一般不能取等：$m^{*}(A\cup B)\le m^{*}(A)+m^{*}(B)$。

Carathéodory 条件正是把「取等」的那部分集合挑出来。第 3 步要证明这个族对补与可数并封闭，于是它自动成为 σ-代数，12.1.2 节的测度公理就可以逐条验收。

第 4 步之后还有两条常用性质：平移不变 $m(A+t)=m(A)$；区间、开集、闭集都可测，可测集的测度允许取 $+\infty$。反过来，$\mathbb{R}$ 上确实存在不可测集，所以「对所有子集定义长度」这条路走不通。

本章的 Lean 只做其中第一步：`Rat` 上区间长度对相邻区间可加。

```lean
-- 区间长度：b - a
def ilen (a b : Rat) : Rat := b - a

theorem ilen_self (a : Rat) : ilen a a = 0 := by
  rw [ilen, Rat.sub_self]

theorem ilen_add (a b c : Rat) : ilen a b + ilen b c = ilen a c := by
  rw [ilen, ilen, ilen, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.sub_eq_add_neg, ← Rat.zero_add (c + -a), ← Rat.add_neg_cancel b]
  ac_rfl

theorem ilen_add_three (a b c d : Rat) :
    ilen a b + ilen b c + ilen c d = ilen a d := by
  rw [ilen_add a b c, ilen_add a c d]
```

- `ilen a b = b - a` 就是区间 $[a,b]$ 的长度，`ilen_self` 说退化区间长度为零。
- `ilen_add` 先把三段减法都摊成加法（`Rat.sub_eq_add_neg`），再用 `← Rat.add_neg_cancel b` 在右边补上 $b+(-b)=0$。
- 补零那一步不能省：`ac_rfl` 只会重排，不会约掉 $b$ 与 $-b$，而核心库也没有 `ring`。
- `ilen_add_three` 只是叠两次 `ilen_add`，说明「相邻区间可加」对任意多段自动成立。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 区间长度 $b-a$ | `def ilen a b := b - a` |
| 退化区间长度为零 | `ilen_self`，`Rat.sub_self` |
| 相邻区间长度可加 | `ilen_add`，摊成加法补零后 `ac_rfl` |
| 多段区间长度可加 | `ilen_add_three`，两次 `rw` |
| 外测度、Carathéodory、σ-代数验收 | 纸面，核心库无 `Real` 与下确界 |

## 12.1.4 可测函数

可测函数是「把可测集拉回可测集」的函数：

$$
f \text{ 可测} \iff \forall s \in \mathcal{S}_{\beta},\ f^{-1}(s) \in \mathcal{S}_{\alpha}
$$

白话先问一句：想知道「函数值超过 $a$ 的那些 $x$ 有多少」，前提是 $\{x: f(x)>a\}$ 这个集合本身能被测量。可测函数就是把这类集合都管住的函数。

定义里没有任何 $\varepsilon$，界面上只有两族可测集；验证时也不必对每个可测集都查一遍，只要对生成元成立即可：$\mathbb{R}$ 上取射线 $(-\infty,a)$ 就够，Borel 情形取开集就够。

连续函数一定 Borel 可测：开集的原像开（10.1.4 节），而开集都在 Borel σ-代数里。

可测函数的和、积与逐点极限仍可测：这些运算本身连续，可测集可以先穿过运算再拉回定义域。本章的值域没有代数结构，这一条只作陈述。

核心库没有 `Continuous`，所以这里只做抽象版本：给定两族可测集，验证哪几个函数可测。

```lean
-- 可测函数：可测集的原像仍可测
def Measurable {α β : Type} (f : α → β) (Sα : Set (Set α))
    (Sβ : Set (Set β)) : Prop :=
  ∀ s : Set β, s ∈ Sβ → (fun x => s (f x)) ∈ Sα

theorem measurable_id {α : Type} (Sα : Set (Set α)) :
    Measurable (fun x : α => x) Sα Sα := fun _ hs => hs

theorem measurable_const {α β : Type} {Sα : Set (Set α)} {Sβ : Set (Set β)}
    (hα : IsSigmaAlgebra Sα) (b : β) :
    Measurable (fun _ : α => b) Sα Sβ := by
  intro s _
  by_cases hb : s b
  · have he : (fun x : α => s b) = univ α :=
      set_ext fun _ => ⟨fun _ => trivial, fun _ => hb⟩
    rw [he]
    exact hα.univ_mem
  · have he : (fun x : α => s b) = empty α :=
      set_ext fun _ => ⟨fun hx => hb hx, fun hx => False.elim hx⟩
    rw [he]
    exact hα.empty_mem

theorem Measurable.comp {α β γ : Type} {Sα : Set (Set α)}
    {Sβ : Set (Set β)} {Sγ : Set (Set γ)} {f : α → β} {g : β → γ}
    (hf : Measurable f Sα Sβ) (hg : Measurable g Sβ Sγ) :
    Measurable (fun x => g (f x)) Sα Sγ := by
  intro s hs
  exact hf (fun y => s (g y)) (hg s hs)
```

- `Measurable f Sα Sβ` 把两族可测集显式写成参数，就不必再把可测结构打包进类型；读法是「`Sβ` 里的每个集合拉回来都落在 `Sα` 里」。
- `measurable_id` 一行：恒等映射的原像就是 $s$ 自己，所以是 `fun _ hs => hs`。
- `measurable_const` 分两种情况：$s$ 含 $b$ 时原像是全集，否则是空集，正好用 12.1.1 的 `univ_mem` 与 `empty_mem`。
- `Measurable.comp` 只是把两个定义套起来：先对 $g$ 用一次，再对 $f$ 用一次，不需要任何交换性。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 可测 = 可测集的原像可测 | `def Measurable f Sα Sβ` |
| 恒等映射可测 | `measurable_id`，`fun _ hs => hs` |
| 常函数可测 | `measurable_const`，`by_cases` 分全集与空集 |
| 复合可测 | `Measurable.comp`，两次应用 |
| 连续函数 Borel 可测 | 纸面，10.1.4 节的开集原像 |

## 12.1.5 从简单函数到积分

积分分三步走，每一步只用到 12.1.2 节的测度公理：

1. 非负简单函数：取有限个值的函数，积分是加权和 $\sum_i c_i\,\mu(A_i)$；
2. 非负可测函数：取所有不超过它的简单函数的积分上确界；
3. 一般函数：拆成正部与负部，两部分都可积时才说可积。

简单函数的图像就是一段一段的水平台阶：它只取有限个值，把定义域分成几块，每块上高度不变。最省事的例子是在 $A$ 上取 $1$、在外面取 $0$，积分就是 $\mu(A)$，也就是「取了 $1$ 那块的集合有多大」；若在 $A$ 上取 $3$，积分就是 $3\,\mu(A)$。

第 1 步的简单函数有两种写法。按集合写是加权和 $\sum_i c_i\,\mu(A_i)$；按值域分层写，则把高度切成几段，第 $i$ 层取集合

$$
A_i=\{c_{i-1}< f\le c_i\},\qquad \text{第 } i \text{ 层的面积}=\Delta c_i\cdot\mu(A_i)
$$

图 12.1-1 画的是后者：切的是值域，不是定义域。这正是勒贝格积分与黎曼积分最大的差别。

<figure markdown="span">
  <img src="../assets/figures/f29-step-area.svg" alt="曲线下方按高度分成四层，每层是从左端起、宽度等于该层集合测度的水平条带，条带上沿随高度变宽">
  <figcaption>图 12.1-1　按函数值分层：第 i 层是集合 Aᵢ = {cᵢ₋₁ < f ≤ cᵢ}，它的宽度是 μ(Aᵢ)，高是 Δcᵢ，各层面积 Δcᵢ·μ(Aᵢ) 相加就是简单函数的积分；层分得越细，条带上沿越贴近曲线</figcaption>
</figure>

- 每层的宽度不是图上量出来的，而是集合 $A_i$ 的测度 $\mu(A_i)$：这一层在定义域上占多少，条带就画多宽。
- 层高 $\Delta c_i=c_i-c_{i-1}$ 来自值域的分割，与定义域怎么切无关；切值域正是勒贝格积分的做法。
- 各层面积 $\Delta c_i\cdot\mu(A_i)$ 相加就是简单函数的积分，层分得越细，条带上沿越贴近曲线。
- 两值函数只有一层：$A=\{0<s\le c\}$ 贡献 $c\cdot\mu(A)$，这正是下面要算的指示函数积分。

本章的 Lean 只走两值这一步，并且只验证两条最常用的性质。两值简单函数 $s=c\,\mathbf{1}_A+d\,\mathbf{1}_{A^{c}}$ 的积分直接定义为

$$
\int s\,\mathrm{d}\mu = c\,\mu(A)+d\,\mu(A^{c})
$$

```lean
-- 简单函数：在 A 上取 c，在补集上取 d
def stepFun {α : Type} (A : Set α) [DecidablePred A] (c d : Nat) : α → Nat :=
  fun x => if A x then c else d

def stepIntegral {α : Type} {S : Set (Set α)} (μ : Measure α S)
    (A : Set α) (c d : Nat) : Nat :=
  c * μ.toFun A + d * μ.toFun (compl A)

theorem stepIntegral_indicator {α : Type} {S : Set (Set α)}
    (μ : Measure α S) (A : Set α) :
    stepIntegral μ A 1 0 = μ.toFun A := by
  unfold stepIntegral
  rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero]

theorem stepIntegral_union {α : Type} {S : Set (Set α)} (μ : Measure α S)
    {A B : Set α} (hA : A ∈ S) (hB : B ∈ S)
    (hdisj : ∀ x, ¬ (A x ∧ B x)) (c : Nat) :
    stepIntegral μ (union A B) c 0 = c * μ.toFun A + c * μ.toFun B := by
  unfold stepIntegral
  rw [Nat.zero_mul, Nat.add_zero, μ.union_add hA hB hdisj, Nat.mul_add]
```

- `stepFun` 上的 `[DecidablePred A]` 是给 `if A x` 用的：核心库的 `if` 必须先能判定，不能凭空分情况。
- `stepIntegral` 不收 $A$ 可测这个条件：它只按公式算数，可测性由调用方的定理负责。
- `stepIntegral_indicator` 就是 $\int \mathbf{1}_A=\mu(A)$：`Nat.one_mul`、`Nat.zero_mul`、`Nat.add_zero` 三条一收就结束。
- `stepIntegral_union` 是不交可加的一小步：先用 `union_add` 把 $\mu(A\cup B)$ 换成 $\mu(A)+\mu(B)$，再用 `Nat.mul_add` 拆开 $c(\mu A+\mu B)$。

往上的两步都是取上确界：

$$
\int f\,\mathrm{d}\mu=\sup\Bigl\{\int s\,\mathrm{d}\mu : 0\le s\le f,\ s \text{ 简单}\Bigr\}
$$

这样定义出来的积分对非负可测函数一定存在，允许取值 $+\infty$，所以「可积」暂时不必提。一般函数拆成 $f=f^{+}-f^{-}$，两部分都非负；当两个积分都有限时称 $f$ 可积，此时 $\int f=\int f^{+}-\int f^{-}$。

勒贝格积分里「绝对值可积」与「可积」是同一件事，这一点与黎曼积分的条件收敛不同。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 两值简单函数 $c\mathbf{1}_A+d\mathbf{1}_{A^{c}}$ | `stepFun A c d`，带 `[DecidablePred A]` |
| 简单函数的积分是加权和 | `stepIntegral μ A c d` |
| $\int\mathbf{1}_A=\mu(A)$ | `stepIntegral_indicator`，三条 `Nat` 引理 |
| 不交并上的可加 | `stepIntegral_union`，`union_add` 加 `Nat.mul_add` |
| 上确界与正负部 | 纸面，核心库没有 `Real` |

## 12.1.6 三条收敛定理

三条定理解决同一件事：极限什么时候能穿过积分号。

单调收敛定理：若 $0\le f_1\le f_2\le\cdots$ 且 $f_n\to f$ 逐点，则

$$
\int f_n\,\mathrm{d}\mu \longrightarrow \int f\,\mathrm{d}\mu
$$

条件里没有「可积」，两边都允许是 $+\infty$。正因为要求最少，它是三条里唯一当发动机用的。

白话是：一排台阶只升不降，最后升到的那个形状，它的面积就是台阶面积的极限，中间不会凭空冒出或漏掉质量。

Fatou 引理只保留非负性，去掉单调性：$f_n\ge 0$ 时 $\int \liminf_n f_n\,\mathrm{d}\mu \le \liminf_n \int f_n\,\mathrm{d}\mu$。不等号的方向值得记住：左边先取极限再积分，右边先积分再取极限，前者不会更大。

控制收敛定理允许函数变号，但要有一只可积的控制函数 $g$：$\lvert f_n\rvert\le g$、$\int g<\infty$ 且 $f_n\to f$ 逐点时，$\int f_n\to\int f$。$g$ 把振幅整体压住，$f_n$ 可以在 $g$ 与 $-g$ 之间任意振荡，积分照样收敛。

| 定理 | 条件 | 结论 |
| --- | --- | --- |
| 单调收敛 | $0\le f_n\uparrow f$，逐点收敛 | $\int f_n\to\int f$ |
| Fatou | $f_n\ge 0$，逐点收敛 | $\int\liminf f_n\le\liminf\int f_n$ |
| 控制收敛 | $f_n\to f$，$\lvert f_n\rvert\le g$，$\int g<\infty$ | $\int f_n\to\int f$ |

控制函数为什么省不掉，一个例子就够：取 $f_n=n\cdot\mathbf{1}_{(0,1/n)}$。每个 $f_n$ 的积分是 $n\cdot\tfrac1n=1$，而对每个固定的 $x>0$，只要 $n$ 足够大就有 $x\notin(0,1/n)$，所以 $f_n(x)\to 0$。

逐点极限是零函数，积分却恒等于 $1$：

$$
\lim_{n} \int f_n = 1 \ne 0 = \int \lim_{n} f_n
$$

质量被推到越来越窄的尖峰上，$\sup_n f_n$ 在每点都是无穷，任何可积的 $g$ 都压不住它。单调收敛躲开这个反例的代价是要求单调；控制收敛不要单调，代价是要有一只可积的 $g$。

Fatou 是两者之间的台阶：先用它把 $\liminf$ 搬进积分号，再用 $g$ 把 $|f_n-f|$ 压成一致可积。

Mathlib 里三条定理都在积分的主文件中：单调收敛与控制收敛在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)，Bochner 积分版本在 [`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)。本章不引用具体引理名，因为这些名字在本地无法验证。

## 12.1.7 延伸阅读

- *Mathematics in Lean* 第 13 章（Integration and Measure Theory）：[C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- 可测空间在 [`Mathlib/MeasureTheory/MeasurableSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/MeasurableSpace/Basic.lean)；
- 测度空间在 [`Mathlib/MeasureTheory/Measure/MeasureSpace.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/MeasureSpace.lean)；
- 勒贝格测度在 [`Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean)；
- 简单函数在 [`Mathlib/MeasureTheory/Function/SimpleFunc.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Function/SimpleFunc.lean)；
- 积分的主文件是 [`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean)；
- 勒贝格积分的专门内容在 [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean)。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
