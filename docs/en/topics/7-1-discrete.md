# 7.1 Discrete Mathematics

Discrete mathematics studies objects that can be counted one by one: finite sets, relations, graphs. Their structure is simple enough to live directly in types, and most proofs follow one of two patterns—induction on a list, or splitting finitely many cases.

This chapter walks through four topics with Lean's core library: finite sets and lists, counting, the pigeonhole principle, relations and graphs. The full implementations of `Finset` and `SimpleGraph` live in Mathlib, so we build minimal versions out of lists and structures, while `Equivalence` and its packaging are already in core.

## 7.1.1 Finite Sets and Lists

A finite set $S = \{a_1, \dots, a_n\}$ only cares about two things: who is in it, and whether anything repeats. Two facts about Lean have to be settled first:

- the core library has no `Finset`—`#check Finset` reports unknown identifier, since it belongs to Mathlib;
- so we model finite sets with lists `List α` and demand "no duplicates" separately.

$$
S = \{\, a_1, \dots, a_n \,\},\qquad x \in S \iff x \in [a_1, \dots, a_n]
$$

A list carries one extra layer of order compared with a set, but membership and "no duplicates" are both ready in the core library:

```lean
-- A list: a finite sequence with an order
def xs : List Nat := [3, 1, 3, 2]

#check List.Mem
#check xs
#check xs.length
#eval xs.length          -- 4
```

`xs.length` is $4$. Membership `x ∈ xs` is a proposition, and a concrete list can be decided outright:

```lean
-- Membership is a proposition; a concrete list can be decided
example : 1 ∈ xs := by decide
example : 5 ∉ xs := by decide
```

A set forbids duplicates while a list allows them; "no duplicates" is called `List.Nodup`:

```lean
#check List.Nodup
example : ([1, 2, 3] : List Nat).Nodup := by decide
example : ¬ ([3, 1, 3, 2] : List Nat).Nodup := by decide
```

Deduplication can be added at any time: `eraseDups` keeps only the first occurrence of every element and leaves membership unchanged.

```lean
#check List.eraseDups
#check @List.mem_eraseDups
#eval ([3, 1, 3, 2] : List Nat).eraseDups    -- [3, 1, 2]

-- Deduplication does not change which elements are present
example (a : Nat) (l : List Nat) : a ∈ l.eraseDups ↔ a ∈ l :=
  List.mem_eraseDups
```

Putting "no duplicates" into the type gives the finite sets used in this chapter: a list plus a proof that it has no duplicates.

```lean
-- A naive representation of finite sets: lists without duplicates
structure FSet (α : Type) where
  elems : List α
  nodup : elems.Nodup

def FSet.mem {α : Type} (s : FSet α) (a : α) : Prop := a ∈ s.elems

def s3 : FSet Nat := ⟨[1, 2, 3], by decide⟩
example : s3.mem 2 := by simp [FSet.mem, s3]
example : ¬ s3.mem 7 := by simp [FSet.mem, s3]
```

The last two lines cannot use `decide`:

- `FSet.mem` is a `def`, instance search will not unfold it, and `Decidable (s3.mem 2)` cannot be synthesized;
- unfolding with `simp` first is required—the same issue that section 5.1 hit when sets were written as `Nat → Prop`.

| On paper | Lean tactic |
| --- | --- |
| List the elements of a finite set in order | `def xs : List Nat := [3, 1, 3, 2]` |
| $x \in S$ is a proposition | `1 ∈ xs`, decided by `by decide` |
| Sets forbid duplicates, lists allow them | `List.Nodup`, decided by `by decide` |
| Deduplication keeps first occurrences, membership unchanged | `List.eraseDups`, `List.mem_eraseDups` |
| A finite set is a duplicate-free list | a custom `structure FSet` whose second field is a `Nodup` proof |
| `decide` cannot unfold a `def` | `simp [FSet.mem, s3]` unfolds first, then decides |

## 7.1.2 Counting and Length

The "size" of a finite set is its element count $|S|$, which is `length` on a list.

Three basic facts mirror set intuition: concatenation is a (disjoint) union, `map` is a renaming, and `filter` takes a subset.

$$
|\ell_1 \mathbin{+\!+} \ell_2| = |\ell_1| + |\ell_2|,\qquad
|\mathrm{map}\ f\ \ell| = |\ell|,\qquad
|\mathrm{filter}\ p\ \ell| \le |\ell|
$$

The first two are equalities, the third an inequality: taking a subset only shrinks, and that is exactly the fact the pigeonhole principle needs.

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

- none of these lemmas assume anything beyond the lists themselves, so using one needs no `intro` at all—just hand over the arguments;
- `length_filter_le` has a slightly different shape: it compares two lengths, so the proof must say "filtering leaves a shorter list".

```lean
example (ys : List Nat) :
    (ys.filter (fun n => n % 2 == 0)).length ≤ ys.length :=
  List.length_filter_le _ _
```

`countP` and the length of `filter` are the same number; each notation has its uses.

```lean
#eval ([1, 2, 3] ++ [4]).length                             -- 4
#eval ((List.range 6).map (fun n => n * n)).length          -- 6
#eval ((List.range 6).filter (fun n => n % 2 == 0)).length  -- 3
```

Stacking two lemmas gives a length estimate for "filter first, rename later":

```lean
-- Filter first, map later: the result is no longer than the input
theorem length_filter_map_le (ys : List Nat) (f : Nat → Nat) :
    ((ys.filter (fun n => n % 2 == 0)).map f).length ≤ ys.length := by
  rw [List.length_map]
  exact List.length_filter_le _ _
```

The proof has two steps:

1. `rw [List.length_map]` cancels the `map`;
2. what remains is exactly `length_filter_le`.

The order matters: `length_filter_le` only applies with `filter` on the outside, so an `exact` first would get stuck.

| On paper | Lean tactic |
| --- | --- |
| Concatenation adds the lengths | `List.length_append`, handed over directly |
| `map` renames without changing the count | `List.length_map _` |
| `filter` takes a subset, so the count only shrinks | `List.length_filter_le _ _` |
| Occurrence count equals the filtered length | `List.countP_eq_length_filter` |
| Filter first, rename later, still no longer | `rw [List.length_map]`, then `exact List.length_filter_le` |

## 7.1.3 The Pigeonhole Principle

$n+1$ pigeons fly into $n$ holes, so some hole holds two (Figure 7.1-1). As a statement about maps:

$$
f : P \to H,\quad |P| = n+1,\quad |H| = n
\ \Longrightarrow\
\exists\, x\, y \in P,\ x \ne y \ \wedge\ f(x) = f(y)
$$

<figure markdown="span">
  <img src="../assets/figures/f25-pigeonhole.svg" alt="Four pigeons flying into three holes force one hole to hold two">
  <figcaption>Figure 7.1-1　The pigeonhole principle: with four pigeons and three holes, A and B take one each, so p₃ and p₄ share a hole—one hole fewer than pigeons makes a collision unavoidable</figcaption>
</figure>

The figure can be read in two lines:

- four pigeons and three holes: the first two holes take one each, so the remaining two must share one;
- with one hole fewer than pigeons, the assumption "at most one pigeon per hole" cannot hold.

The paper proof is by contradiction, in three steps:

1. suppose $f$ is injective on $P$; then $f(P)$ has as many elements as $P$, namely $n+1$;
2. but $f(P)$ lies inside $H$, and a set inside $H$ is never larger than $H$, so $|f(P)| \le n$;
3. combining the two gives $n+1 \le n$, a contradiction.

The whole argument rests on one substantive sentence: **an injective map sends a duplicate-free list to a duplicate-free list**. In Lean we prove that separately first, by induction on the list:

- the `nil` branch is just `List.nodup_nil`;
- the `cons` step must show $f(a)$ is absent from `map f t`, which is injectivity plus $a \notin t$.

```lean
-- Injectivity on a list keeps map duplicate-free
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

- the abstract statement is a single sentence: if $f$ maps the pigeon list into the hole list and is injective on the pigeon list, there are no more pigeons than holes;
- the core lemma `List.Nodup.length_le_of_subset` says exactly that a duplicate-free sublist is no longer than its container—and it does not even need the container to be duplicate-free.

```lean
-- Injectivity means no more pigeons than holes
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

Finally take the pigeon list $P = \{0, 1, \dots, n\}$ and the hole list $H = \{0, 1, \dots, n-1\}$, both as `List.finRange`. The three pieces of evidence the code must supply line up:

- the pigeon list is duplicate-free: `List.nodup_finRange`;
- every $f(a)$ lands in the holes: `List.mem_finRange`;
- counting gives $n+1 \le n$, and `omega` finishes.

```lean
-- Pigeonhole: n+1 pigeons into n holes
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

- the assumption step cannot use `by_contra`: like `push_neg`, it is absent from the core library (measured: unknown tactic);
- so we fall back to `Classical.byContradiction` and translate "nobody collides" into injectivity by hand—an `intro a b hfg` followed by a second contradiction.

| On paper | Lean tactic |
| --- | --- |
| Assume nobody collides, i.e. $f$ is injective on the pigeons | `Classical.byContradiction` twice: the outer one denies a collision, the inner one turns $f(a) = f(b)$ into $a = b$ |
| Injectivity sends duplicate-free lists to duplicate-free lists | `nodup_map_of_injOn`, by induction on the list |
| $f(P) \subseteq H$: every image lies in the holes | `List.Subset`, unpack `mem_map` and apply `hmaps` |
| A duplicate-free sublist is no longer than its container | `List.Nodup.length_le_of_subset` (in core, and the containing list need not be duplicate-free) |
| The lists really are $0..n$ and $0..n-1$ | `List.finRange`, `List.nodup_finRange`, `List.mem_finRange` |
| $n+1 \le n$ contradicts arithmetic | `rw [List.length_finRange]`, then `omega` |

## 7.1.4 Relations and Equivalence Relations

A binary relation is just a binary predicate $R : A \to A \to \mathrm{Prop}$. Equivalence relations are the most useful ones: reflexive, symmetric, transitive.

$$
\forall a,\ R(a, a);\qquad
R(a, b) \to R(b, a);\qquad
R(a, b) \to R(b, c) \to R(a, c)
$$

`Equivalence` is already in the core library (the `#check` prints something); it is a structure whose three fields are exactly the three laws above.

```lean
#check Equivalence
#check @Equivalence.refl
#check @Equivalence.symm
#check @Equivalence.trans
```

Building an equivalence relation means handing over three proofs in field order. Congruence mod $3$ is the example:

```lean
-- Congruence mod 3 is an equivalence relation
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

The three branches are `rfl`, `h.symm` and `hab.trans`: in the predicate version the three laws are usually just the laws of equality, so they line up after unfolding.

A concrete check has to unfold the definition first, because `SameMod3` is a `def` and `decide` will not unfold it.

```lean
example : SameMod3 7 4 := by unfold SameMod3; decide
example : ¬ SameMod3 7 5 := by unfold SameMod3; decide
```

The equivalence class $[a] = \{\, b \mid R(a, b) \,\}$ is naively a predicate. Two basic properties: $a$ lies in its own class, and two classes are equal exactly when their representatives are related.

```lean
-- Equivalence classes: the elements related to a, as a predicate
def eclass (r : Nat → Nat → Prop) (a : Nat) : Nat → Prop :=
  fun b => r a b

theorem mem_eclass_self {r : Nat → Nat → Prop} (h : Equivalence r)
    (a : Nat) : eclass r a a := h.refl a
```

The second property needs `funext` pointwise and `propext` proposition-wise, with one `trans` per direction and a `symm` in between:

```lean
-- Two classes are equal exactly when their representatives are related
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

The forward direction only uses $b \in [b]$: rewriting the equality $[a] = [b]$ backwards into `hbb` places $b$ in $[a]$, which is $R(a,b)$.

| On paper | Lean tactic |
| --- | --- |
| A relation is a binary predicate $R : A \to A \to \mathrm{Prop}$ | `def SameMod3 (a b : Nat) : Prop := a % 3 = b % 3` |
| Equivalence = reflexive + symmetric + transitive | the three fields of `Equivalence`, given by `refine ⟨?_, ?_, ?_⟩` |
| Reflexivity for congruence is $a\%3 = a\%3$ | `intro a`, then `rfl` |
| Symmetry and transitivity are laws of equality | `h.symm`, `hab.trans hbc` |
| A class is the predicate $\{\, b \mid R(a,b) \,\}$ | `def eclass (r) (a) : Nat → Prop := fun b => r a b` |
| Class equality is pointwise and proposition-wise | `funext x` with `propext`, glued by `trans` and `symm` |
| $a$ lies in its own class | `mem_eclass_self`, which is `h.refl a` |

## 7.1.5 Graphs and Degrees

A simple graph $G = (V, E)$ consists of a vertex type $V$ and an edge relation $E \subseteq V \times V$ that is symmetric and loop-free.

The degree $\deg(v)$ counts the neighbours of $v$, and the handshake lemma says all degrees sum to twice the number of edges.

$$
\deg(v) = |\{\, w \in V \mid v \sim w \,\}|,\qquad
\sum_{v \in V} \deg(v) = 2\,|E|
$$

<figure markdown="span">
  <img src="../assets/figures/f33-graph-degree.svg" alt="A five-vertex graph with degrees 3, 2, 3, 2, 2 written beside the vertices, summing to 12 for 6 edges">
  <figcaption>Figure 7.1-2　Five vertices and six edges: the degrees 3+2+3+2+2 = 12 sum to twice the edge count, and exactly two vertices have odd degree</figcaption>
</figure>

- Every edge contributes once to each endpoint, so the degree sum is always twice the edge count.
- Only $v_1$ and $v_3$ have odd degree here, exactly two of them; odd-degree vertices always come in pairs, a corollary of the same identity.
- The "count every edge twice" argument does not depend on the size of the graph, and it is why counting degrees with a `List` works.

`SimpleGraph` lives in Mathlib, not in core, so here is a minimal version with three fields: the edge relation, symmetry, and loop-freeness.

```lean
structure SimpleGraph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ a b, Adj a b → Adj b a
  loopless : ∀ a, ¬ Adj a a
```

Degrees take a vertex list as a parameter: count how many neighbours appear in the list. That avoids Mathlib's `Finset` entirely.

```lean
-- Degree: how many neighbours of v appear in the vertex list vs
def degreeIn {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] (v : V) : Nat :=
  (vs.filter fun w => decide (g.Adj v w)).length
```

A path graph on $0 - 1 - 2$ serves as the example. It uses `abbrev` rather than `def`, and the reason is worth remembering:

- `degreeIn` needs the instance `DecidableRel g.Adj`;
- since `abbrev` is reducible, only then will instance search unfold `path3.Adj` into a decidable disjunction of equalities.

```lean
-- A path graph 0—1—2
abbrev path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := by
    intro a b h
    exact h.symm
  loopless := by
    intro a h
    rcases h with h | h <;> omega
```

The two `intro`s correspond to symmetry and loop-freeness; `h.symm` swaps the two branches, and `omega` refutes $a+1=a$. Degrees can be computed directly:

```lean
#eval degreeIn (List.finRange 3) path3 0   -- 1
#eval degreeIn (List.finRange 3) path3 1   -- 2
#eval degreeIn (List.finRange 3) path3 2   -- 1
```

A degree never exceeds the number of vertices, which is a direct use of the `filter` inequality from section 7.1.2:

```lean
-- A degree never exceeds the number of vertices
theorem degree_le {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] (v : V) : degreeIn vs g v ≤ vs.length :=
  List.length_filter_le _ _
```

The two-vertex case of the handshake lemma can genuinely be proved: the sum of the two degrees equals twice the number of edges ($2$ when the edge exists, $0$ otherwise).

```lean
-- The two degrees sum to twice the number of edges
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

The two branches mirror each other:

- with an edge both degrees are $1$ and the sum is $2$; without one both are $0$ and the sum is $0$;
- `simp` uses the four hypotheses to evaluate both `filter`s—`g.loopless` removes the self term, while `h` and `hba` handle the other one.

With more than two vertices the handshake lemma needs double counting over "vertex list × vertex list": filter all ordered pairs and then flatten them into a single sum. The core library has no ready-made lemma for that step (`Finset.sum` is Mathlib), so this chapter proves only the two-vertex case and leaves the general statement on paper.

A concrete three-vertex path graph can be evaluated directly:

```lean
def totalDegree {V : Type} (vs : List V) (g : SimpleGraph V)
    [DecidableRel g.Adj] : Nat :=
  (vs.map (degreeIn vs g)).sum

#eval totalDegree (List.finRange 3) path3    -- 4

-- Two edges, so the degree sum is 2 × 2
example : totalDegree (List.finRange 3) path3 = 2 * 2 := by decide
```

| On paper | Lean tactic |
| --- | --- |
| A simple graph is a vertex type plus a symmetric, loop-free edge relation | `structure SimpleGraph` with fields `symm` and `loopless` |
| Degree = number of neighbours | `degreeIn vs g v`, counting neighbours with `filter` |
| Symmetry and loop-freeness are proof obligations | `intro a b h` then `h.symm`; `intro a h` then `omega` |
| A degree never exceeds the vertex count | `degree_le`, which is `List.length_filter_le` |
| Degrees of a two-vertex graph | `degree_pair`: split on whether the edge exists, one `simp` per branch |
| Each edge is counted once at each endpoint | the right side is $2 \times$ (whether the edge exists), hence twice |
| Total degree of a concrete graph | `by decide` gives `4 = 2 * 2` |

## 7.1.6 Trees and Connectivity

The previous section's graph recorded only vertices and edges, which is not yet enough to say "reachable". Getting there starts with a name for a path: a chain of footholds, starting at $a$, ending at $b$, with an edge between every neighbouring pair.

$$
a = x_0 \sim x_1 \sim \cdots \sim x_k = b
$$

In Lean a path is a vertex list plus a recursive predicate, split into three branches by list length:

```lean
-- A path: a list of vertices from a to b, with edges between neighbours
def Path {V : Type} (g : SimpleGraph V) (a b : V) : List V → Prop
  | [] => False
  | [x] => a = x ∧ x = b
  | x :: y :: rest => a = x ∧ g.Adj x y ∧ Path g y b (y :: rest)
```

- an empty list is not a path, so the first branch is `False`; a singleton list only asks the start and the end to equal that point;
- the recursive branch unpacks into three things: the start matches, the first edge exists, and the remaining `y :: rest` is still a path;
- the recursive call runs on a list one entry shorter, so the termination check passes by structural recursion.

Connectivity is "there is a path": adding an existential over path lists gives a relation written $a \sim^{*} b$.

```lean
-- Connected: there is a path between two vertices
def Connected {V : Type} (g : SimpleGraph V) (a b : V) : Prop :=
  ∃ vs : List V, Path g a b vs

-- Reflexive: the singleton list is a path from a to a
theorem connected_refl {V : Type} (g : SimpleGraph V) (a : V) :
    Connected g a a :=
  ⟨[a], rfl, rfl⟩
```

- `Connected` is just `∃` in disguise; use `obtain ⟨vs, hvs⟩` to pull out the witnessing vertex list;
- the witness in `connected_refl` is `[a]`, and both remaining goals are `a = a`, so one `rfl` finishes;
- nothing is assumed about the graph: reflexivity of connectivity only uses the singleton list, never an edge.

Two concrete judgements can be settled by handing over a witness, and the third gives a real connecting path:

```lean
-- An empty list is not a path; a singleton path needs both ends equal
example {V : Type} (g : SimpleGraph V) (a b : V) : ¬ Path g a b [] :=
  fun h => h

example {V : Type} (g : SimpleGraph V) (a b : V) (h : Path g a b [a]) :
    a = b :=
  h.2

-- 0 via 1 to 2: the two ends of the path graph are connected
example : Connected path3 0 2 :=
  ⟨[0, 1, 2], by simp [Path]⟩
```

- the first two need no tactic at all: `Path` reduces to `False` or to a pair of equations on a concrete list, so the hypothesis is the conclusion;
- the last one supplies the witness `[0, 1, 2]`, and `simp [Path]` discharges the two edges—`def` is not unfolded by `decide`, hence the explicit `simp`.

A tree is a connected graph with no cycle; a cycle is a run that starts and ends at the same vertex, with length at least $3$. The definition has three equivalent readings:

- connected, with no cycle;
- connected, with edge count equal to vertex count minus one;
- exactly one path between any two vertices.

On paper the three are equivalent in three sentences:

1. connectivity supplies existence and acyclicity supplies uniqueness, which together give item 3;
2. counting from item 3: each new vertex attached by a single edge adds one vertex and one edge, so the difference stays $1$;
3. from item 2 back to item 1: one edge short forces a disconnection, one edge extra forces a cycle.

| On paper | Lean tactic |
| --- | --- |
| A path is a list of adjacent vertices | `def Path`, structural recursion on the list |
| Connectivity is a path list existing | `def Connected`, `∃ vs, Path g a b vs` |
| A vertex is connected to itself | `connected_refl`, with witness `[a]` |

"Edge count equals vertex count minus one" has to stay on paper, and counting is where it sticks:

- in this chapter an edge is a predicate `V → V → Prop`; there is no "edge set" whose length we could take;
- the vertex list can be counted, but only after deduplication, and every edge must be counted once rather than twice;
- both steps need `Finset.card` and `Finset.sum`, which live in Mathlib; the core library does not provide them.

## 7.1.7 Recurrence Relations

A recurrence relation says the next term is fixed by earlier ones. This section looks at the two most common examples: Fibonacci and stair climbing.

$$
F_0 = 0,\quad F_1 = 1,\quad F_{n+2} = F_{n+1} + F_n
$$

Writing the three equations as three pattern-matching branches gives `fib`:

```lean
-- Fibonacci: structural recursion, directly computable
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

#eval fib 10    -- 55

-- The recurrence is the definition itself, so rfl suffices
example (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl
```

- the three patterns `0`, `1`, `n + 2` cover all naturals, and the last branch calls itself twice;
- both arguments are smaller than `n + 2`, so the termination check passes on its own;
- the recurrence is a defining equation, so "proving" it is just `rfl`: the left side unfolds to the right.

Proving a general statement about `fib` needs more than one-step induction—`fib (n + 2)` needs the previous two values. So we prove two-step induction first:

```lean
-- Two-step induction: start at 0 and 1, advance two at a time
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

- inducting directly on `p` gets stuck: the one-step hypothesis gives only `p n`, not the two values `fib (n + 2)` needs;
- strengthen the statement to `p n ∧ p (n + 1)` and ordinary induction suffices, with the `succ` branch shifting `hk1` forward one slot.

The second example is stair climbing: taking steps of $1$ or $2$, how many ways are there to climb $n$ steps?

$$
C_0 = 1,\quad C_1 = 1,\quad C_{n+2} = C_{n+1} + C_n
$$

```lean
-- Stair climbing: steps of 1 or 2, the number of ways to climb n steps
def climb : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => climb (n + 1) + climb n

#eval climb 5       -- 8

-- The two recurrences agree: the climb count is fib (n + 1)
theorem climb_eq_fib : ∀ n : Nat, climb n = fib (n + 1) := by
  apply nat_two_step
  · rfl
  · rfl
  · intro n hn hn1
    have h2 : climb (n + 2) = climb (n + 1) + climb n := rfl
    rw [h2, hn, hn1]
    rfl
```

- the starting values $1, 1$ sit one slot away from $0, 1$, so the two families are shifted: `climb n = fib (n + 1)`;
- after `rw [h2, hn, hn1]` both sides are `fib (n + 2) + fib (n + 1)`, and `rfl` finishes.

The characteristic equation stays on paper: guess $r^n$ for $F_{n+2} = F_{n+1} + F_n$, get $r^2 = r + 1$ with roots $r = (1 \pm \sqrt5)/2$, fix the coefficients from the initial values, and Binet's formula follows.

The link to section 10.1 is through matrices: one recurrence is one multiplication, so $n$ steps of iteration is the $n$-th power of a $2 \times 2$ matrix, and the eigenvalues are exactly those two $r$.

| On paper | Lean tactic |
| --- | --- |
| One-step induction is not enough; strengthen first | `nat_two_step`, strengthening to `p n ∧ p (n + 1)` |
| Start values shifted by one, families interleaved | `climb_eq_fib`, also handed to two-step induction |
| Characteristic equation and Binet's formula | paper only; core has no real radicals |
| Recurrence = iterated matrix product | paper only, continuing 10.1.3 |

## 7.1.8 Summary and Exercises

Three sentences for this chapter:

1. A finite set is a duplicate-free list: membership, `Nodup` and deduplication are all in core, while `Finset` waits for Mathlib;
2. Counting has only three facts—concatenation adds, `map` preserves, `filter` shrinks—and the pigeonhole principle uses the third;
3. A relation is a binary predicate, an equivalence relation is three fields, a graph is a vertex type plus an edge relation, and a degree counts neighbours.

Exercises (core library only):

1. `List.Nodup.filter` is **not** in the core library (measured: unknown constant). Prove it yourself: `example (l : List Nat) (p : Nat → Bool) : l.Nodup → (l.filter p).Nodup` (hint: `List.Nodup.sublist List.filter_sublist h`).
2. Prove `([3, 1, 3] : List Nat).count 3 = 2`, then use `List.nodup_iff_count` to show this list has duplicates (hint: `count` is decided by `decide`; applying `nodup_iff_count` at $a = 3$ would demand $2 \le 1$).
3. Prove symmetry of equivalence classes: `eclass r a b ↔ eclass r b a` (hint: both sides unfold to an application of `r`, and `h.symm` serves both directions).
4. Define the edgeless graph `Adj := fun _ _ => False` and prove that every vertex has degree $0$ in any vertex list (hint: write it as `abbrev` rather than `def`, otherwise `DecidableRel` cannot be synthesized, for the same reason as `path3`; write both `symm` and `loopless` as `intro _ h; exact h`, and let `simp [degreeIn]` reduce the degree).

The code in this chapter was compiled with `lean` from Lean 4.36.0 (`leanprover--lean4---v4.36.0`), without loading Mathlib.
