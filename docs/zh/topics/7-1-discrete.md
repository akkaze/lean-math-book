# 7.1 离散数学

离散数学研究的是一批「数得清」的对象：有限集、关系、图。它们的结构简单到可以直接写进类型，命题也大多落在两种套路里——对列表归纳，或者把有限种情况逐一拆开。

这一章用 Lean 的核心库把四件事走一遍：有限集与列表、计数、鸽巢原理、关系与图。`Finset` 与 `SimpleGraph` 的完整实现都在 Mathlib 里，本章只用列表与结构自己搭最小版本；`Equivalence` 这类打包核心库已经提供。

## 7.1.1 有限集与列表

有限集 $S = \{a_1, \dots, a_n\}$ 只关心两件事：谁在里面，以及有没有重复。Lean 这边有两个事实要先认清：

- 核心库里没有 `Finset`——`#check Finset` 报 unknown identifier，它属于 Mathlib；
- 所以本章用列表 `List α` 模拟有限集，再单独要求「无重复」。

$$
S = \{\, a_1, \dots, a_n \,\},\qquad x \in S \iff x \in [a_1, \dots, a_n]
$$

列表比集合多一层顺序，但成员关系与「无重复」这两件事核心库都已经备好：

```lean
-- 列表：有限序列，元素有先后
def xs : List Nat := [3, 1, 3, 2]

#check List.Mem
#check xs
#check xs.length
#eval xs.length          -- 4
```

`xs.length` 是 $4$。成员关系 `x ∈ xs` 是一条命题，具体列表可以直接判定：

```lean
-- 成员关系是命题，具体列表可以判定
example : 1 ∈ xs := by decide
example : 5 ∉ xs := by decide
```

集合不许重复、列表允许，「不许重复」在 Lean 里叫 `List.Nodup`：

```lean
#check List.Nodup
example : ([1, 2, 3] : List Nat).Nodup := by decide
example : ¬ ([3, 1, 3, 2] : List Nat).Nodup := by decide
```

去重可以随时补上：`eraseDups` 只保留每个元素第一次出现的位置，成员关系不变。

```lean
#check List.eraseDups
#check @List.mem_eraseDups
#eval ([3, 1, 3, 2] : List Nat).eraseDups    -- [3, 1, 2]

-- 去重不改变「谁在表里」
example (a : Nat) (l : List Nat) : a ∈ l.eraseDups ↔ a ∈ l :=
  List.mem_eraseDups
```

把「无重复」写进类型，就得到本章用的有限集：一个列表加一份无重复的证据。

```lean
-- 有限集的朴素表示：无重复的列表
structure FSet (α : Type) where
  elems : List α
  nodup : elems.Nodup

def FSet.mem {α : Type} (s : FSet α) (a : α) : Prop := a ∈ s.elems

def s3 : FSet Nat := ⟨[1, 2, 3], by decide⟩
example : s3.mem 2 := by simp [FSet.mem, s3]
example : ¬ s3.mem 7 := by simp [FSet.mem, s3]
```

最后两行不能用 `decide`：

- `FSet.mem` 是 `def`，实例搜索不会主动展开它，`Decidable (s3.mem 2)` 合成不出来；
- 得先用 `simp` 把定义摊开——这与 5.1 节把集合写成 `Nat → Prop` 时遇到的是同一个问题。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 有限集的元素按顺序列出来 | `def xs : List Nat := [3, 1, 3, 2]` |
| $x \in S$ 是一条命题 | `1 ∈ xs`，`by decide` 直接判定 |
| 集合不许重复，列表允许，用谓词补上 | `List.Nodup`，`by decide` 判定 |
| 去重保留第一次出现，成员关系不变 | `List.eraseDups`、`List.mem_eraseDups` |
| 有限集 = 无重复的列表 | 自定义 `structure FSet`，第二个字段存 `Nodup` |
| 定义是 `def` 时 `decide` 展不开 | `simp [FSet.mem, s3]` 先摊开再判定 |

## 7.1.2 计数与长度

有限集的「大小」是元素个数 $|S|$，在列表上它就是 `length`。

三条基本事实与集合的直觉一一对应：拼接是（不相交的）并，`map` 是改名，`filter` 是取子集。

$$
|\ell_1 \mathbin{+\!+} \ell_2| = |\ell_1| + |\ell_2|,\qquad
|\mathrm{map}\ f\ \ell| = |\ell|,\qquad
|\mathrm{filter}\ p\ \ell| \le |\ell|
$$

前两条是等式，第三条是不等式：取子集只会变少，这正是鸽巢原理要用的那一条。

```lean
#check @List.length_append
#check @List.length_map
#check @List.length_filter_le
#check @List.countP_eq_length_filter

example (ys zs : List Nat) :
    (ys ++ zs).length = ys.length + zs.length :=
  List.length_append

example (ys : List Nat) :
    (ys.map (fun n => n * n)).length = ys.length :=
  List.length_map _
```

- 三条引理的假设都只有列表本身，所以用的时候连 `intro` 都不需要，把参数交出去就行；
- `length_filter_le` 的形状稍有不同——它比较的是两个长度，用的时候要说明「筛掉之后不长于原表」。

```lean
example (ys : List Nat) :
    (ys.filter (fun n => n % 2 == 0)).length ≤ ys.length :=
  List.length_filter_le _ _
```

`countP` 与 `filter` 的长度是同一个数，两种写法各有各的用处：

```lean
#eval ([1, 2, 3] ++ [4]).length                             -- 4
#eval ((List.range 6).map (fun n => n * n)).length          -- 6
#eval ((List.range 6).filter (fun n => n % 2 == 0)).length  -- 3
```

两条引理叠起来，就得到「先筛后改名」的长度估计：

```lean
-- 先 filter 再 map：整体不长于原表
theorem length_filter_map_le (ys : List Nat) (f : Nat → Nat) :
    ((ys.filter (fun n => n % 2 == 0)).map f).length ≤ ys.length := by
  rw [List.length_map]
  exact List.length_filter_le _ _
```

证明只有两步：

1. `rw [List.length_map]` 把 `map` 吃掉；
2. 剩下的正好是 `length_filter_le`。

顺序不能反：`length_filter_le` 只认 `filter` 在最外层，先 `exact` 就卡住了。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 拼起来的长度是两段之和 | `List.length_append`，直接交出去 |
| `map` 改名不改数量 | `List.length_map _` |
| `filter` 取子集，数量只减不增 | `List.length_filter_le _ _` |
| 出现次数与筛后长度是同一个数 | `List.countP_eq_length_filter` |
| 先筛后改名，整体仍然不长 | 先 `rw [List.length_map]`，再 `exact List.length_filter_le` |

## 7.1.3 鸽巢原理

$n+1$ 只鸽子飞进 $n$ 个巢，必有一个巢落进两只（图 7.1-1）。写成映射就是鸽巢原理：

$$
f : P \to H,\quad |P| = n+1,\quad |H| = n
\ \Longrightarrow\
\exists\, x\, y \in P,\ x \ne y \ \wedge\ f(x) = f(y)
$$

<figure markdown="span">
  <img src="../assets/figures/f25-pigeonhole.svg" alt="4 只鸽子飞进 3 个巢，至少一个巢落进两只">
  <figcaption>图 7.1-1　鸽巢原理：4 只鸽子、3 个巢，A 与 B 各接一只，p₃ 与 p₄ 只能同巢——巢比鸽子少一个，撞车就躲不掉</figcaption>
</figure>

图里可以这样读：

- 4 只鸽子、3 个巢，前两个巢各接一只，剩下两只只能落进同一个；
- 巢比鸽子少一个，「每巢最多一只」这条假设撑不住。

纸面证明走反证，三步：

1. 假设 $f$ 在 $P$ 上单射，那么 $f(P)$ 与 $P$ 一样多，都是 $n+1$；
2. 可 $f(P)$ 落在 $H$ 里，落在 $H$ 里的集合不会比 $H$ 大，于是 $|f(P)| \le n$；
3. 两式相接得 $n+1 \le n$，矛盾。

整段只有一句实质内容：**单射把无重复的表映成无重复的表**。Lean 里先把它单独证出来，对列表归纳：

- `nil` 一支直接是 `List.nodup_nil`；
- `cons` 一支要说明 $f(a)$ 不在 `map f t` 里，这正是单射加上 $a \notin t$。

```lean
-- 列表上单射时，map 之后仍然无重复
theorem nodup_map_of_injOn {α β : Type} (f : α → β) {l : List α}
    (hnd : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hat, hndt⟩ := hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndt ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have hba : b = a :=
        hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
      subst hba
      exact hat hb
    · intro x hx y hy
      exact hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
```

- 抽象版本只需一句话：如果 $f$ 把鸽子表映进巢表、且在鸽子表上单射，那么鸽子不会比巢多；
- 核心库的 `List.Nodup.length_le_of_subset` 正好是「无重复的子表不长于原表」，只是它不需要巢表本身无重复。

```lean
-- 单射意味着鸽子不比巢多
theorem length_le_of_injOn {α β : Type} (f : α → β)
    {pigeons : List α} {holes : List β}
    (hp : pigeons.Nodup)
    (hmaps : ∀ a ∈ pigeons, f a ∈ holes)
    (hinj : ∀ a ∈ pigeons, ∀ b ∈ pigeons, f a = f b → a = b) :
    pigeons.length ≤ holes.length := by
  have h1 : (pigeons.map f).Nodup := nodup_map_of_injOn f hp hinj
  have h2 : List.Subset (pigeons.map f) holes := by
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hmaps a ha
  have h3 := List.Nodup.length_le_of_subset h1 h2
  simpa [List.length_map] using h3
```

最后取鸽子表 $P = \{0, 1, \dots, n\}$、巢表 $H = \{0, 1, \dots, n-1\}$，两者都是 `List.finRange`。代码要交的三份证据正好对上：

- 鸽子表无重复：`List.nodup_finRange`；
- 每个 $f(a)$ 都落在巢表里：`List.mem_finRange`；
- 数出 $n+1 \le n$，交给 `omega` 收尾。

```lean
-- 鸽巢原理：n+1 只鸽子飞进 n 个巢
theorem pigeonhole (n : Nat) (f : Fin (n + 1) → Fin n) :
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hinj : Function.Injective f := by
    intro a b hfg
    apply Classical.byContradiction
    intro hne
    exact h ⟨a, b, hne, hfg⟩
  have hle := length_le_of_injOn f (pigeons := List.finRange (n + 1))
    (holes := List.finRange n) (List.nodup_finRange _)
    (fun a _ => List.mem_finRange (f a))
    (fun a _ b _ hfg => hinj hfg)
  rw [List.length_finRange, List.length_finRange] at hle
  omega
```

- 反设那一步不能用 `by_contra`：它与 `push_neg` 都不在核心库里（实测报 unknown tactic）；
- 只能退回 `Classical.byContradiction`，再手工把「没人撞车」翻译成单射——也就是 `intro a b hfg` 之后再来一次反证。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 反设没人撞车，即 $f$ 在鸽子表上单射 | `Classical.byContradiction` 两次：外层否认撞车，内层把 $f(a) = f(b)$ 退成 $a = b$ |
| 单射把无重复表映成无重复表 | `nodup_map_of_injOn`，对列表归纳 |
| $f(P) \subseteq H$：每个像都落在巢表里 | `List.Subset`，从 `mem_map` 拆出原像再用 `hmaps` |
| 无重复的子表不长于原表 | `List.Nodup.length_le_of_subset`（核心库已有，且不要求被包含的那张表无重复） |
| 鸽子表、巢表就是 $0..n$ 与 $0..n-1$ | `List.finRange`、`List.nodup_finRange`、`List.mem_finRange` |
| $n+1 \le n$ 与算术矛盾 | `rw [List.length_finRange]` 之后交给 `omega` |

## 7.1.4 关系与等价关系

二元关系就是二元谓词 $R : A \to A \to \mathrm{Prop}$。等价关系是最有用的一类：自反、对称、传递。

$$
\forall a,\ R(a, a);\qquad
R(a, b) \to R(b, a);\qquad
R(a, b) \to R(b, c) \to R(a, c)
$$

`Equivalence` 在核心库里就有（`#check` 有输出），它是个结构，三个字段正是上面三条。

```lean
#check Equivalence
#check @Equivalence.refl
#check @Equivalence.symm
#check @Equivalence.trans
```

造一个等价关系，就是按字段顺序交出三份证据。用模 $3$ 同余当例子：

```lean
-- 模 3 同余是一个等价关系
def SameMod3 (a b : Nat) : Prop := a % 3 = b % 3

theorem sameMod3_equiv : Equivalence SameMod3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rfl
  · intro a b h
    exact h.symm
  · intro a b c hab hbc
    exact hab.trans hbc
```

三支分别是 `rfl`、`h.symm`、`hab.trans`：等价关系的三条性质在谓词版本里往往就是等号的性质，展开之后自动对上。

具体判定要先把定义摊开：`SameMod3` 是 `def`，`decide` 不会自己展开。

```lean
example : SameMod3 7 4 := by unfold SameMod3; decide
example : ¬ SameMod3 7 5 := by unfold SameMod3; decide
```

等价类 $[a] = \{\, b \mid R(a, b) \,\}$ 的朴素表示就是一个谓词。两条基本性质：$a$ 在自己的类里；两个类相等当且仅当代表元相关。

```lean
-- 等价类：与 a 相关的元素，写成谓词
def eclass (r : Nat → Nat → Prop) (a : Nat) : Nat → Prop :=
  fun b => r a b

theorem mem_eclass_self {r : Nat → Nat → Prop} (h : Equivalence r)
    (a : Nat) : eclass r a a := h.refl a
```

第二条要用 `funext` 逐点、`propext` 逐命题，两个方向各用一次 `trans`，中间夹一次 `symm`：

```lean
-- 两个等价类相等，当且仅当代表元相关
theorem eclass_eq_iff {r : Nat → Nat → Prop} (h : Equivalence r)
    (a b : Nat) : eclass r a = eclass r b ↔ r a b := by
  constructor
  · intro hEq
    have hbb : eclass r b b := h.refl b
    rw [← hEq] at hbb
    exact hbb
  · intro hab
    funext x
    exact propext ⟨fun hax => h.trans (h.symm hab) hax,
      fun hbx => h.trans hab hbx⟩
```

正方向只用到 $b \in [b]$：把等式 $[a] = [b]$ 反向代进 `hbb`，$b$ 就落进了 $[a]$，也就是 $R(a,b)$。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 关系就是二元谓词 $R : A \to A \to \mathrm{Prop}$ | `def SameMod3 (a b : Nat) : Prop := a % 3 = b % 3` |
| 等价关系 = 自反 + 对称 + 传递 | `Equivalence` 的三个字段，`refine ⟨?_, ?_, ?_⟩` 依次给 |
| 自反在同余里就是 $a\%3 = a\%3$ | `intro a` 之后 `rfl` |
| 对称与传递是等号的性质 | `h.symm`、`hab.trans hbc` |
| 等价类是谓词 $\{\, b \mid R(a,b) \,\}$ | `def eclass (r) (a) : Nat → Prop := fun b => r a b` |
| 类相等要逐点、逐命题地看 | `funext x` 加 `propext`，两侧用 `trans`、`symm` 接起来 |
| $a$ 在自己的类里 | `mem_eclass_self`，就是 `h.refl a` |

## 7.1.5 图与度数

简单图 $G = (V, E)$ 由顶点类型 $V$ 与边关系 $E \subseteq V \times V$ 组成，$E$ 对称且没有自环。

度数 $\deg(v)$ 是与 $v$ 相邻的顶点个数，握手引理说所有度数之和等于边数的两倍。

$$
\deg(v) = |\{\, w \in V \mid v \sim w \,\}|,\qquad
\sum_{v \in V} \deg(v) = 2\,|E|
$$

<figure markdown="span">
  <img src="../assets/figures/f33-graph-degree.svg" alt="五个顶点的图，每个顶点旁标着度数：3、2、3、2、2，度数和为 12，边数为 6">
  <figcaption>图 7.1-2　五个顶点、六条边：度数和 3+2+3+2+2 = 12 是边数的两倍，奇度点正好两个</figcaption>
</figure>

- 每条边在两端各贡献一次度，所以度数和必然是边数的两倍。
- 图中奇度点只有 $v_1$ 与 $v_3$，正好两个；奇度点总是成对出现，这是同一条式子的推论。
- 这个「一条边数两遍」的论证不依赖图的大小，也是后面用 `List` 数度数的依据。

`SimpleGraph` 在 Mathlib 里，核心库没有，所以这里写一个只有三个字段的最小版本：边关系、对称性、无自环。

```lean
structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ a b, Adj a b → Adj b a
  loopless : ∀ a, ¬ Adj a a
```

度数要把「顶点表」当参数：数一遍表里有多少个邻居。这样就不需要 Mathlib 的 `Finset`。

```lean
-- 度数：顶点表 vs 里与 v 相邻的个数
def degreeIn {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] (v : V) : Nat :=
  (vs.filter fun w => decide (g.Adj v w)).length
```

一条 $0 - 1 - 2$ 的路径图当例子。这里用 `abbrev` 而不是 `def`，原因值得记住：

- `degreeIn` 需要 `DecidableRel g.Adj` 这个实例；
- `abbrev` 是 reducible 的，实例搜索才肯把 `path3.Adj` 展开成可判定的等式析取。

```lean
-- 一条 0—1—2 的路径图
abbrev path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := by
    intro a b h
    exact h.symm
  loopless := by
    intro a h
    rcases h with h | h <;> omega
```

两个 `intro` 分别对应「对称」与「无自环」；`h.symm` 把析取的两支交换，`omega` 判掉 $a+1=a$。度数可以直接算出来：

```lean
#eval degreeIn (List.finRange 3) path3 0   -- 1
#eval degreeIn (List.finRange 3) path3 1   -- 2
#eval degreeIn (List.finRange 3) path3 2   -- 1
```

度数不超过顶点数，这是 7.1.2 节 `filter` 不等式的一个直接用法：

```lean
-- 度数不会超过顶点数
theorem degree_le {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] (v : V) : degreeIn vs g v ≤ vs.length :=
  List.length_filter_le _ _
```

握手引理的两点版本可以真正证出来：两个顶点的度数之和，等于边数的两倍（有边算 $2$，无边算 $0$）。

```lean
-- 两个顶点的度数之和等于边数的两倍
theorem degree_pair {V : Type} (g : SimpleGraph V) [DecidableRel g.Adj]
    (a b : V) :
    degreeIn [a, b] g a + degreeIn [a, b] g b =
      2 * (if g.Adj a b then 1 else 0) := by
  unfold degreeIn
  by_cases h : g.Adj a b
  · have hba : g.Adj b a := g.symm a b h
    simp [h, hba, g.loopless a, g.loopless b]
  · have hba : ¬ g.Adj b a := fun h' => h (g.symm b a h')
    simp [h, hba, g.loopless a, g.loopless b]
```

两支完全对称：

- 有边时两个度数都是 $1$、和是 $2$；无边时都是 $0$、和是 $0$；
- `simp` 带着四条假设把两处 `filter` 直接算掉，`g.loopless` 负责删掉「自己与自己」，`h` 与 `hba` 负责另一项。

顶点多于两个时，握手引理要在「顶点表 × 顶点表」上做二重计数：把所有有序对筛完之后展平成一次求和。核心库没有这一步的现成引理（`Finset.sum` 属 Mathlib），所以本章只证两点情形，一般情形留在纸面。

具体的三点路径图可以直接算出总数：

```lean
def totalDegree {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] : Nat :=
  (vs.map (degreeIn vs g)).sum

#eval totalDegree (List.finRange 3) path3    -- 4

-- 两条边，度数和是 2 × 2
example : totalDegree (List.finRange 3) path3 = 2 * 2 := by decide
```

| 纸面推理 | Lean 策略 |
| --- | --- |
| 简单图 = 顶点类型 + 对称、无自环的边关系 | `structure SimpleGraph`，`symm` 与 `loopless` 各一个字段 |
| 度数 = 邻居的个数 | `degreeIn vs g v`，用 `filter` 数邻居 |
| 对称与无自环是两条证明义务 | `intro a b h` 后用 `h.symm`；`intro a h` 后 `omega` |
| 度数不超过顶点数 | `degree_le`，就是 `List.length_filter_le` |
| 两点图的度数之和 | `degree_pair`：按「有没有边」分两支，各用一次 `simp` |
| 每条边被两个端点各数一次 | 右边是 $2 \times$（边是否存在），所以是两倍 |
| 具体图的总度数直接算 | `by decide` 得 `4 = 2 * 2` |

## 7.1.6 树与连通

上一节的图只记了顶点与边，还谈不上「走得到」。要走得到，先给路径一个名字：一串落脚点，起点 $a$、终点 $b$，相邻两点之间有一条边。

$$
a = x_0 \sim x_1 \sim \cdots \sim x_k = b
$$

写成 Lean，路径就是一个顶点表加一条递归谓词，按表长分三支：

```lean
-- 路径：a 到 b 的一串顶点，相邻两点之间有边
def Path {V : Type} (g : SimpleGraph V) (a b : V) : List V → Prop
  | [] => False
  | [x] => a = x ∧ x = b
  | x :: y :: rest => a = x ∧ g.Adj x y ∧ Path g y b (y :: rest)
```

- 空表不是路径，第一支直接写 `False`；单点表只要求起点、终点都等于这个点；
- 递推一支拆成三件事：起点对上、第一条边存在、剩下的 `y :: rest` 仍是路径；
- 递归调用的表比原表短一格，终止性检查由结构递归自动通过。

连通是「有路径」：给路径表加一个存在量词，得到的关系记作 $a \sim^{*} b$。

```lean
-- 连通：两点之间存在一条路径
def Connected {V : Type} (g : SimpleGraph V) (a b : V) : Prop :=
  ∃ vs : List V, Path g a b vs

-- 自反：单点表就是 a 到 a 的路径
theorem connected_refl {V : Type} (g : SimpleGraph V) (a : V) :
    Connected g a a :=
  ⟨[a], rfl, rfl⟩
```

- `Connected` 只是 `∃` 的缩写，用的时候 `obtain ⟨vs, hvs⟩` 取出见证的顶点表；
- `connected_refl` 的见证是 `[a]`，剩下两项目标都是 `a = a`，一支 `rfl` 就够；
- 这里对图没有任何假设：连通的自反性只用单点表，一条边都没用到。

两个具体判断可以直接写出见证，第三个给出真正的连通路径：

```lean
-- 空表不是路径；单点路径只在两端相同时存在
example {V : Type} (g : SimpleGraph V) (a b : V) : ¬ Path g a b [] :=
  fun h => h

example {V : Type} (g : SimpleGraph V) (a b : V) (h : Path g a b [a]) :
    a = b :=
  h.2

-- 0 经 1 到 2：三点路径图的两个端点连通
example : Connected path3 0 2 :=
  ⟨[0, 1, 2], by simp [Path]⟩
```

- 前两条不用任何策略：`Path` 在具体表上归约成 `False` 或一对等式，假设本身就是结论；
- 最后一条给出见证 `[0, 1, 2]`，`simp [Path]` 判掉两条边——`def` 不会被 `decide` 展开，所以要显式 `simp`。

树是连通且无环的图；无环指没有回路，也就是首尾同一点、长度至少 $3$ 的路径。这条定义能换成三种等价说法：

- 连通，且没有回路；
- 连通，且边数等于顶点数减一；
- 任意两点之间恰好有一条路径。

纸面上三条为什么等价，三句话：

1. 连通给出「有路径」，无环给出「只有一条」，合起来就是第 3 条；
2. 由第 3 条数边：每添一个只连一条边的新顶点，顶点与边同时加一，差值始终是 $1$；
3. 由第 2 条回第 1 条：边少一条必然断开，边多一条必然绕出回路。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 路径是相邻顶点组成的表 | `def Path`，对表长作结构递归 |
| 连通就是路径表存在 | `def Connected`，`∃ vs, Path g a b vs` |
| 自己连自己 | `connected_refl`，见证取 `[a]` |

「边数等于顶点数减一」只能留在纸面，卡在计数：

- 本章的边是谓词 `V → V → Prop`，没有一个「边集」可以取长度；
- 顶点表能数长度，但要先去重，再把每条边只算一次，不能数两遍；
- 这两步要 `Finset.card` 与 `Finset.sum`，它们属于 Mathlib，核心库给不出。

## 7.1.7 递推关系

递推关系是「后一项由前几项定下来」。本节看两条最常出现的：斐波那契与爬楼梯。

$$
F_0 = 0,\quad F_1 = 1,\quad F_{n+2} = F_{n+1} + F_n
$$

把这三个等式直接写成三支模式匹配，就得到 `fib`：

```lean
-- 斐波那契：结构递归，直接可算
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

#eval fib 10    -- 55

-- 递推式就是定义本身，rfl 可过
example (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl
```

- 三个模式 `0`、`1`、`n + 2` 覆盖全部自然数，最后一支递归调用自己两次；
- 两次调用的参数都比 `n + 2` 小，终止性检查自动通过；
- 递推式本身是定义方程，所以「证」它只需 `rfl`：左边展开就是右边。

要证关于 `fib` 的一般命题，一步归纳不够——`fib (n + 2)` 需要前两项。先把两步归纳证出来：

```lean
-- 两步归纳：0、1 起步，每次往前推两步
theorem nat_two_step {p : Nat → Prop} (h0 : p 0) (h1 : p 1)
    (h : ∀ n, p n → p (n + 1) → p (n + 2)) : ∀ n, p n := by
  have key : ∀ n, p n ∧ p (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      obtain ⟨hk, hk1⟩ := ih
      exact ⟨hk1, h k hk hk1⟩
  intro n
  exact (key n).1
```

- 直接归纳 `p` 会卡住：一步假设只给 `p n`，凑不出 `fib (n + 2)` 要的两项；
- 把命题加强成 `p n ∧ p (n + 1)` 之后普通归纳就够，`succ` 一支把 `hk1` 往前挪一格。

第二个例子是爬楼梯：每次迈 $1$ 阶或 $2$ 阶，走完 $n$ 阶有多少种走法。

$$
C_0 = 1,\quad C_1 = 1,\quad C_{n+2} = C_{n+1} + C_n
$$

```lean
-- 爬楼梯：每次迈 1 阶或 2 阶，走完 n 阶的走法数
def climb : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => climb (n + 1) + climb n

#eval climb 5       -- 8

-- 两种递推是同一条：爬楼梯数就是 fib (n + 1)
theorem climb_eq_fib : ∀ n : Nat, climb n = fib (n + 1) := by
  apply nat_two_step
  · rfl
  · rfl
  · intro n hn hn1
    have h2 : climb (n + 2) = climb (n + 1) + climb n := rfl
    rw [h2, hn, hn1]
    rfl
```

- 起步值 $1, 1$ 与 $0, 1$ 差一位，所以两族数错开：`climb n = fib (n + 1)`；
- `rw [h2, hn, hn1]` 之后两边都是 `fib (n + 2) + fib (n + 1)`，`rfl` 直接收尾。

特征方程只作纸面：把 $F_{n+2} = F_{n+1} + F_n$ 猜成 $r^n$，得 $r^2 = r + 1$ 与两根 $r = (1 \pm \sqrt5)/2$，再用初值定系数，就是 Binet 公式。

与 10.1 节的关系在矩阵：递推是一次乘法，$n$ 步迭代就是 $2 \times 2$ 矩阵的 $n$ 次幂，而特征值正是上面那两个 $r$。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 一步归纳不够时先加强命题 | `nat_two_step`，加强成 `p n ∧ p (n + 1)` |
| 起步值差一位，两族数错开 | `climb_eq_fib`，同样交给两步归纳 |
| 特征方程与 Binet 公式 | 只做纸面，核心库没有实根式 |
| 递推 = 矩阵乘法的迭代 | 只做纸面，接 10.1.3 |

## 7.1.8 小结与练习

这一章的三句话：

1. 有限集 = 无重复的列表：成员关系、`Nodup`、去重核心库都有，`Finset` 要等 Mathlib；
2. 计数只有三条——拼接相加、`map` 不变、`filter` 变短，鸽巢原理用的正是第三条；
3. 关系是二元谓词，等价关系是三条字段，图是「顶点类型 + 边关系」，度数是数邻居。

练习（都只需要核心库）：

1. `List.Nodup.filter` **不**在核心库里（实测 unknown constant）。自己证：`example (l : List Nat) (p : Nat → Bool) : l.Nodup → (l.filter p).Nodup`（提示：`List.Nodup.sublist List.filter_sublist h`）。
2. 证明 `([3, 1, 3] : List Nat).count 3 = 2`，再用 `List.nodup_iff_count` 说明这张表有重复（提示：`count` 直接 `decide`；把 `nodup_iff_count` 用在 $a = 3$ 上会要求 $2 \le 1$）。
3. 证明等价类的对称性：`eclass r a b ↔ eclass r b a`（提示：两边展开都是 `r` 的应用，两个方向都用 `h.symm`）。
4. 定义无边图 `Adj := fun _ _ => False`，证明任意顶点表上每个顶点的度数都是 $0$（提示：写成 `abbrev` 而不是 `def`，否则 `DecidableRel` 合成不出来，理由同 `path3`；`symm` 与 `loopless` 都写成 `intro _ h; exact h`，度数用 `simp [degreeIn]` 归零）。

本章代码在 Lean 4.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
