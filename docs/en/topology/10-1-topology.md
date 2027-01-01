# 10.1 Topology

Section 3.4.1 onwards turned "being close" into a chain of inequalities involving ε and N.

This chapter takes that chain apart: all it really used were three properties of distance, so the same statements carry over to function spaces, matrix spaces, and even discrete point sets.

Only the core library is available here; `MetricSpace`, `TopologicalSpace`, `Filter`, and `Real` are all missing (verified: unknown identifier). So this chapter builds a minimal set of definitions on `Rat` and proves the theorems anyway; whatever needs Mathlib is compared on paper only, with the Mathlib names spelled out.

Three sentences to remember:

- distance needs three properties: zero at itself, symmetry, and the triangle inequality;
- an open set is one that carries a ball at every point, and it survives arbitrary unions and finite intersections;
- continuity is "preimages of open sets are open", compactness is "every open cover has a finite subcover".

## 10.1.1 Distance and Metric Spaces

A metric space makes distance the only tool. On the number line the distance from $5$ to $2$ is $|5-2|=3$; in the plane the distance from $(1,2)$ to $(4,6)$ is $\sqrt{3^2+4^2}=5$; $d(x,y)$ is read "the distance from $x$ to $y$".

A metric space isolates distance as a mathematical object: keep only three axioms and ignore everything else.

$$
d(x,x)=0, \qquad d(x,y)=d(y,x), \qquad d(x,z) \le d(x,y)+d(y,z)
$$

The payoff is that the absolute value on $\mathbb{R}$, the Euclidean distance on $\mathbb{R}^n$, and the supremum distance on a function space all fit the same definition, so the theorems about open sets and continuity need to be proved only once.

The core library has no `Real` (as Section 9.1 measured) and no `MetricSpace`. Here distance lives on `Rat` and is just $|x-y|$; note that the core library has no global `abs`, so it is written `x.abs`.

```lean
namespace Topo

-- A transitivity patch on the rationals (the core library has no global one)
theorem lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun h => h1.2 (Rat.le_trans h2 h)⟩

-- The absolute value dominates the number and its negation
theorem le_abs (x : Rat) : x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_refl
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_trans h (by simpa using Rat.neg_le_neg h)

theorem neg_le_abs (x : Rat) : -x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (by simpa using Rat.neg_le_neg h) h
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_refl

-- The triangle inequality: the core library has no Rat.abs_add
theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hx := le_abs x
  have hy := le_abs y
  have hnx := neg_le_abs x
  have hny := neg_le_abs y
  rcases Rat.le_total (a := 0) (b := x + y) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hy)
      (Rat.add_le_add_right.mpr hx)
  · rw [Rat.abs_of_nonpos h, Rat.neg_add]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hny)
      (Rat.add_le_add_right.mpr hnx)
```

- `lt_of_lt_of_le` is a patch: the core library has `Rat.le_trans` but no "less-than meets less-or-equal", so `Rat.lt_iff_le_and_not_ge` splits it into two inequalities that can be glued.
- `le_abs` and `neg_le_abs` say $x \le |x|$ and $-x \le |x|$; both split on the sign of $x$ and finish with `Rat.abs_of_nonneg` or `Rat.abs_of_nonpos`.
- `abs_add_le` is the triangle inequality: for $x+y \ge 0$ it reduces to $x+y \le |x|+|y|$, and for $x+y < 0$ it first rewrites $-(x+y)$ as $-x + -y$ with `Rat.neg_add`.
- Adding the two estimates takes one `Rat.add_le_add_left` and one `Rat.add_le_add_right`: there is no `add_le_add` and no `nlinarith` in the core library.

The distance itself and its three properties:

```lean
-- Distance: the absolute value on the rationals
def dist (x y : Rat) : Rat := (x - y).abs

theorem dist_self (x : Rat) : dist x x = 0 := by
  rw [dist, Rat.sub_self, Rat.abs_zero]

theorem dist_comm (x y : Rat) : dist x y = dist y x := by
  rw [dist, dist, Rat.abs_sub_comm]

theorem dist_triangle (x y z : Rat) : dist x z ≤ dist x y + dist y z := by
  have e : (x - y) + (y - z) = x - z := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_assoc, ← Rat.add_assoc (-y) y (-z), Rat.neg_add_cancel,
      Rat.zero_add]
  rw [dist, dist, dist, ← e]
  exact abs_add_le (x - y) (y - z)

theorem dist_pos {x y : Rat} (h : x ≠ y) : 0 < dist x y := by
  rw [dist, Rat.abs_pos_iff]
  intro hz
  exact h (by rw [← Rat.sub_add_cancel (a := x) (b := y), hz, Rat.zero_add])
```

- `dist_self` and `dist_comm` are one `rw` each: `Rat.sub_self`, `Rat.abs_zero`, and `Rat.abs_sub_comm` are all provided.
- `dist_triangle` rewrites $x-z$ as $(x-y)+(y-z)$ and then applies `abs_add_le`; that rewrite can only be done step by step with `Rat.sub_eq_add_neg` and `Rat.add_assoc`, since the core library has no `ring` (verified: unknown tactic).
- `dist_pos` uses `Rat.abs_pos_iff` to trade "positive distance" for "nonzero difference"; the reverse step needs `Rat.sub_add_cancel`, because there is no `sub_eq_zero`.

Packaging the three properties into a structure gives a metric space:

```lean
-- A metric space: the three properties packaged as a structure
structure Metric (α : Type) where
  dist : α → α → Rat
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

def ratMetric : Metric Rat where
  dist := dist
  dist_self := dist_self
  dist_comm := dist_comm
  dist_triangle := dist_triangle
```

- The three field names match Mathlib's `MetricSpace` one for one: `dist_self`, `dist_comm`, `dist_triangle`.
- `ratMetric` hands in the homework: the three theorems just proved are copied into the fields, with no new proof.
- Changing the distance does not touch any later theorem: hand in another `Metric` and balls and open sets follow, which is exactly what Section 10.1.2 uses.

| Paper reasoning | Lean tactic |
| --- | --- |
| $d(x,x)=0$ | `dist_self`, via `Rat.sub_self` and `Rat.abs_zero` |
| $d(x,y)=d(y,x)$ | `dist_comm`, via `Rat.abs_sub_comm` |
| $d(x,z)\le d(x,y)+d(y,z)$ | prove `abs_add_le`, rewrite to $(x-y)+(y-z)$ |
| a metric space is a distance plus three axioms | `structure Metric`, three fields |
| the absolute value on $\mathbb{R}$ | `Rat` and `Rat.abs` (no `Real` in the core library) |

## 10.1.2 Balls, Open Sets, and Neighborhoods

An open ball is the set of points whose distance to the centre is less than the radius:

$$
B(c,\varepsilon) = \{\, x \mid d(c,x) < \varepsilon \,\}
$$

The number line gives the picture: $(-1,1)$ is an open interval, and a point such as $0.5$ still has a small circle around it wholly inside; the end point $-1$ does not, since a circle of any size pokes outside.

Open means exactly "every point keeps a small circle around itself". $B(c,\varepsilon)$ is read "the open ball centred at $c$ with radius $\varepsilon$", and $\varepsilon$ is read "epsilon".

An open set is one where every point carries a small enough ball:

$$
S \text{ is open} \iff \forall x \in S,\ \exists \varepsilon > 0,\ B(x,\varepsilon) \subseteq S
$$

So "open" stops being an adjective and becomes a string of quantifiers to check: first a ball, then the requirement that the ball stays inside the set.

```lean
-- An open ball: distance to the centre smaller than the radius
def ball (c r : Rat) : Rat → Prop := fun x => dist c x < r

-- An open set: every point carries a ball that fits inside
def IsOpen (s : Rat → Prop) : Prop :=
  ∀ x, s x → ∃ r, 0 < r ∧ ∀ y, ball x r y → s y

def IsClosed (s : Rat → Prop) : Prop := IsOpen (fun x => ¬ s x)

theorem ball_self {c r : Rat} (h : 0 < r) : ball c r c := by
  show dist c c < r
  rw [dist_self]
  exact h

theorem ball_mono {c r R : Rat} (h : r ≤ R) {y : Rat} (hy : ball c r y) :
    ball c R y := lt_of_lt_of_le hy h
```

- Balls and open sets are both predicates `Rat → Prop`: the core library has no `Set`, and treating a set as a predicate is the convention fixed back in Section 6.1.
- In `IsOpen` the $\exists r$ comes before the $\forall y$ and the order cannot be swapped: the ball is chosen first, then every point of it has to stay.
- `ball_self` and `ball_mono` are used again and again later: every "pick a small ball, then read back a radius" argument rests on them.
- `IsClosed` is a single line: closed means the complement is open, and closure and interior start from here.

Figure 10.1-1 draws a ball together with the two kinds of points.

<figure markdown="span">
  <img src="../assets/figures/f28-open-ball.svg" alt="The blue disc is the ε ball around c, a ball around an interior point fits entirely inside, and any ball around a boundary point pokes out">
  <figcaption>Figure 10.1-1　Balls and open sets: the blue disc is the ε ball around c, a ball around an interior point stays inside, and at a boundary point every ball, however small, pokes out</figcaption>
</figure>

- The blue disc is $B(c,\varepsilon)$; the dashed segment is a radius, so its length is $\varepsilon$.
- The green centre lies inside the disc with room to spare, so its whole ball stays inside—exactly what an open set demands of every point.
- The red centre sits on the boundary, at distance exactly $\varepsilon$ from the centre, so every ball of positive radius has a piece outside; a boundary point does not get a ball of its own.
- Testing "open" is therefore one sentence: draw a ball at the point and see whether it stays inside.

Arbitrary unions and finite intersections are still open, but the witnesses are chosen differently:

```lean
-- The smaller of two radii (the core library has no min lemmas for Rat)
def minR (a b : Rat) : Rat := if a ≤ b then a else b

theorem minR_le_left (a b : Rat) : minR a b ≤ a := by
  unfold minR
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem minR_le_right (a b : Rat) : minR a b ≤ b := by
  unfold minR
  split
  · rename_i h
    exact h
  · exact Rat.le_refl

theorem minR_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < minR a b := by
  unfold minR
  split
  · exact ha
  · exact hb
```

- A finite intersection needs the smaller of two radii, so a "smaller one" has to exist first; `min` itself works, but the matching lemmas (things like `min_le_left`) are not in the core library, so we write our own.
- `split` breaks `if a ≤ b` into its two branches and `rename_i` names the hypothesis; each branch then takes one `Rat` lemma.
- The three lemmas match three uses: the smaller radius is positive, and it is at most each of the two radii.

```lean
theorem isOpen_univ : IsOpen (fun _ : Rat => True) := by
  intro x _
  exact ⟨1, by decide, fun y _ => trivial⟩

theorem isOpen_inter {s t : Rat → Prop} (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (fun x => s x ∧ t x) := by
  intro x hx
  obtain ⟨r, hr, hr'⟩ := hs x hx.1
  obtain ⟨q, hq, hq'⟩ := ht x hx.2
  refine ⟨minR r q, minR_pos hr hq, fun y hy => ⟨?_, ?_⟩⟩
  · exact hr' y (ball_mono (minR_le_left r q) hy)
  · exact hq' y (ball_mono (minR_le_right r q) hy)

theorem isOpen_iUnion {ι : Type} {s : ι → Rat → Prop}
    (h : ∀ i, IsOpen (s i)) : IsOpen (fun x => ∃ i, s i x) := by
  intro x hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨r, hr, hr'⟩ := h i x hi
  exact ⟨r, hr, fun y hy => ⟨i, hr' y hy⟩⟩
```

- `isOpen_univ` takes $r=1$ as its witness: `by decide` settles $0<1$ because both sides are integer literals, so the comparison on `Rat` reduces.
- `isOpen_inter` takes `minR r q` as its witness and pulls each ball back with `ball_mono`; the three `minR` lemmas are used up here.
- `isOpen_iUnion` only uses one `obtain` to name the index $i$ and carries the ball across unchanged: an arbitrary union needs no new radius.
- The difference between the two is the quantifier: a union is "some index", an intersection is "both at once", so one moves a witness and the other shrinks a radius.

Infinite intersections are not open. Each $\left(-\tfrac{1}{n}, \tfrac{1}{n}\right)$ is open, yet their intersection is a single point:

$$
\bigcap_{n \ge 1} \left(-\tfrac{1}{n}, \tfrac{1}{n}\right) = \{0\}
$$

Why only $\{0\}$ survives: for any nonzero $x$, a large enough $n$ gives $\tfrac{1}{n} < |x|$, so $x$ is excluded.

A single point is not open, because every ball contains other points. Finishing that computation in Lean needs the Archimedean property (given $r>0$, find $n$ with $\tfrac{1}{n}<r$); the core library stops at `Rat.floor`, so this chapter leaves it on paper.

Closure and interior are also written with balls alone:

$$
\overline{S} = \{\, x \mid \forall \varepsilon>0,\ B(x,\varepsilon)\cap S \ne \varnothing \,\},
\qquad
S^\circ = \{\, x \mid \exists \varepsilon>0,\ B(x,\varepsilon)\subseteq S \,\}
$$

| Paper reasoning | Lean tactic |
| --- | --- |
| $B(c,\varepsilon)$ is a family of points | `def ball c r : Rat → Prop` |
| open = a ball at every point | `IsOpen s`, with `∃ r` before `∀ y` |
| a finite intersection shrinks the radius | `minR`, `minR_pos`, and the two `minR_le` |
| an arbitrary union moves the index | `isOpen_iUnion`, one `obtain` |
| closed = complement open | `IsClosed s := IsOpen (fun x => ¬ s x)` |

## 10.1.3 From ε-N to Neighborhood Language

The `TendsTo` of Section 3.4.1 used nothing but $|a_n - L| < \varepsilon$, that is, "$a_n$ lies in the ε ball around $L$".

$$
a_n \to L \iff \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ a_n \in B(L,\varepsilon)
$$

Replace the last phrase by "lies in some neighborhood" and the definition of convergence moves from $\mathbb{R}$ to any metric space, while the skeleton of every proof stays word for word the same: the order of the quantifiers and the dependence of $N$ on $\varepsilon$ are untouched.

A neighborhood adds nothing new: a neighborhood of a point $L$ is a set that swallows a whole small circle around $L$, that is, a set containing some $B(L,\varepsilon)$.

```lean
-- Convergence of a sequence: the ε-N version
def Tendsto (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → dist (a n) L < ε

-- Restated with open balls: read dist ... < ε as "lands in the ball"
theorem tendsto_iff_ball (a : Nat → Rat) (L : Rat) :
    Tendsto a L ↔
      ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ball L ε (a n) := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by
      change dist L (a n) < ε
      rw [dist_comm]
      exact hN n hn⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hb : ball L ε (a n) := hN n hn
    change dist L (a n) < ε at hb
    rw [dist_comm]
    exact hb
```

- `∃ N : Nat, ∀ n : Nat` must be annotated: the core library has no `ℕ` notation, and a bare `ℕ` becomes an automatically bound type variable (verified: `unknown identifier`).
- Each direction is one `dist_comm`: the ball and the inequality differ only in the order of the arguments, so the equivalence is almost a tautology.
- `change` is used instead of `rw [ball]`: after unfolding, `ball` is `fun x => dist c x < r`, and `change` aligns the goal with that definition more robustly.

With that rewriting in hand, convergence can be connected to open sets:

```lean
theorem Tendsto.eventually_mem {a : Nat → Rat} {L : Rat} (h : Tendsto a L)
    {s : Rat → Prop} (hs : IsOpen s) (hL : s L) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → s (a n) := by
  obtain ⟨r, hr, hr'⟩ := hs L hL
  obtain ⟨N, hN⟩ := h r hr
  refine ⟨N, fun n hn => hr' (a n) ?_⟩
  change dist L (a n) < r
  rw [dist_comm]
  exact hN n hn
```

- The proof has two steps: openness of $s$ gives a ball around $L$, and convergence gives the $N$ that belongs to that ball.
- The closing `change` and `dist_comm` come from the same place as in the previous block: "in the ball" and "distance below the radius" are the same statement up to order.
- This theorem is the shared interface of continuity in 10.1.4 and compactness in 10.1.6: every "eventually inside" argument goes through it.

| Paper reasoning | Lean tactic |
| --- | --- |
| $a_n \to L$ is an ε-N statement | `def Tendsto a L`, quantifiers copied verbatim |
| "distance below ε" = "in the ball" | `tendsto_iff_ball`, one `dist_comm` |
| an open set around the limit eventually holds the sequence | `Tendsto.eventually_mem` |
| neither sequences nor balls mention $\mathbb{R}$ | the type is `Nat → Rat`, the lemmas are `Rat` lemmas |

## 10.1.4 Continuity: From ε-δ to Preimages of Open Sets

Continuity in high school means the graph can be drawn without lifting the pen. As an inequality it says: for any tolerance on the output ($\varepsilon$) there is a tolerance on the input ($\delta$) that guarantees it.

Example: $f(x)=2x$ is continuous at $a$—given $\varepsilon$, take $\delta=\varepsilon/2$; then $|x-a|<\delta$ gives $|2x-2a|<2\delta=\varepsilon$, which is exactly what the formula below computes.

In a metric space the $\varepsilon$-$\delta$ definition can be copied verbatim:

$$
f \text{ is continuous at } a \iff \forall \varepsilon>0,\ \exists \delta>0,\ d(x,a)<\delta \Rightarrow d(f(x),f(a))<\varepsilon
$$

The real upgrade is a change of phrasing: the preimage of every open set is open.

$$
f \text{ is continuous} \iff \forall V,\ V \text{ open} \Rightarrow f^{-1}(V) \text{ open}
$$

There is no $\varepsilon$ in this definition, so it also works where there is no distance at all; Section 10.1.8 turns it into an axiom.

```lean
-- Continuity at a point: the ε-δ definition
def ContinuousAt (f : Rat → Rat) (a : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, dist x a < δ → dist (f x) (f a) < ε

def Continuous (f : Rat → Rat) : Prop := ∀ a, ContinuousAt f a

theorem continuousAt_id (a : Rat) : ContinuousAt (fun x => x) a := by
  intro ε hε
  exact ⟨ε, hε, fun x hx => hx⟩

theorem continuousAt_const (c a : Rat) : ContinuousAt (fun _ => c) a := by
  intro ε hε
  exact ⟨1, by decide, fun _ _ => by rw [dist_self]; exact hε⟩

theorem continuousAt_comp {f g : Rat → Rat} {a : Rat}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (fun x => g (f x)) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hg ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf δ₁ hδ₁
  exact ⟨δ₂, hδ₂, fun x hx => h₁ (f x) (h₂ x hx)⟩
```

- Keep the brackets in `∃ δ, 0 < δ ∧ ∀ x, ...`: δ and its positivity are handed over together, and both are needed when the radius is read back.
- `continuousAt_id` takes δ to be ε; in `continuousAt_const` the values $f(x)$ and $f(a)$ are the same point, so one `dist_self` rewrite finishes.
- `continuousAt_comp` only nests two layers: the outer map turns ε into δ₁, the inner one turns δ₁ into δ₂.

The preimage direction uses those two layers backwards:

```lean
-- The preimage of an open set is open
theorem continuous_preimage_open {f : Rat → Rat} (hf : Continuous f)
    {s : Rat → Prop} (hs : IsOpen s) : IsOpen (fun x => s (f x)) := by
  intro x hx
  obtain ⟨r, hr, hr'⟩ := hs (f x) hx
  obtain ⟨δ, hδ, hδ'⟩ := hf x r hr
  refine ⟨δ, hδ, fun y hy => hr' (f y) ?_⟩
  change dist x y < δ at hy
  change dist (f x) (f y) < r
  rw [dist_comm] at hy
  rw [dist_comm]
  exact hδ' y hy
```

- The key step is "take the ball, then hand back a radius": the ball of radius $r$ around $f(x)$ in $V$ becomes a ball of radius $\delta$ around $x$ that lies wholly in $f^{-1}(V)$.
- The two `change` steps rewrite between balls and inequalities, and `dist_comm` puts $d(x,y)$ and $d(y,x)$ in the right order, otherwise the arguments of `hδ'` do not match.
- The converse only needs $V=B(f(a),\varepsilon)$: $f^{-1}(V)$ is open, so some δ ball lies inside it, which is the ε-δ definition.

| Paper reasoning | Lean tactic |
| --- | --- |
| continuity at a point: ε buys δ | `ContinuousAt f a`, `∃ δ, 0 < δ ∧ …` |
| the identity is continuous | δ is ε, `exact ⟨ε, hε, fun x hx => hx⟩` |
| a constant map is continuous | $f(x)=f(a)$, `rw [dist_self]` |
| a composite is continuous | two `obtain`s, δ₁ becomes δ₂ |
| preimages of open sets are open | `continuous_preimage_open`, take a ball, hand back a radius |

## 10.1.5 Compactness: The Open Cover Definition

Keep one plain sentence first: compact means closed and bounded—the set does not run off to infinity and does not lose its own boundary.

Example: $[0,1]$ is compact while $(0,1)$ is not (it has lost both end points). The open-cover phrasing says the same thing differently: take a family of open sets covering the set and ask whether finitely many of them already cover it.

A compact set is one where every open cover has a finite subcover:

$$
S \text{ compact} \iff \forall \{U_i\}_{i \in I}\ \text{open},\ S \subseteq \bigcup_{i} U_i \Rightarrow \exists\, i_1,\dots,i_n,\ S \subseteq U_{i_1}\cup\cdots\cup U_{i_n}
$$

It looks abstract, but its use is very concrete: it compresses local information into global information. The extreme value theorem and uniform continuity both come out of it.

In $\mathbb{R}^n$, compact means bounded and closed—the Heine–Borel theorem; and the continuous image of a compact set is compact, which yields "a continuous function on a closed interval attains its maximum".

"Compact implies closed" needs one more separation axiom: in a non-Hausdorff space a compact set need not be closed, and Section 10.1.8 supplies the missing hypothesis.

```lean
-- Open covers and compactness
def Covers {ι : Type} (U : ι → Rat → Prop) (s : Rat → Prop) : Prop :=
  ∀ x, s x → ∃ i, U i x

def IsCompact (s : Rat → Prop) : Prop :=
  ∀ {ι : Type} (U : ι → Rat → Prop), (∀ i, IsOpen (U i)) → Covers U s →
    ∃ t : List ι, ∀ x, s x → ∃ i, i ∈ t ∧ U i x

-- The continuous image of a compact set is compact
theorem IsCompact.image {s : Rat → Prop} (hsc : IsCompact s) {f : Rat → Rat}
    (hf : Continuous f) : IsCompact (fun y => ∃ x, s x ∧ f x = y) := by
  intro ι U hU hcov
  have hU' : ∀ i, IsOpen (fun x => U i (f x)) := fun i =>
    continuous_preimage_open hf (hU i)
  have hcov' : Covers (fun i x => U i (f x)) s := fun x hx =>
    hcov (f x) ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := hsc (fun i x => U i (f x)) hU' hcov'
  exact ⟨t, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ht x hx⟩
```

- "Finite" is recorded by a `List ι`: the core library has no `Finset` (verified: unknown identifier), and a list of indices expresses "finitely many" well enough, with `i ∈ t` still available.
- An open cover is written in two layers: `Covers U s` only says "every point lies in some $U_i$", and `IsCompact` adds that those indices fit into a finite list.
- The route of `IsCompact.image` is "pull the cover back": each $V_i$ is open, so $f^{-1}(V_i)$ is open (10.1.4), the preimages cover $S$, a finite list of indices is obtained, and the same list covers the image.
- On paper the extreme value theorem is a corollary: the image is compact, a compact set in $\mathbb{R}$ has a greatest element, so a maximum point exists.

| Paper reasoning | Lean tactic |
| --- | --- |
| a cover: every point lies in some $U_i$ | `Covers U s := ∀ x, s x → ∃ i, U i x` |
| a finite subcover | `∃ t : List ι, ∀ x, s x → ∃ i, i ∈ t ∧ U i x` |
| pull the cover back along $f$ | `continuous_preimage_open hf (hU i)` |
| the same index list covers the image | reuse the `obtain ⟨t, ht⟩` witness |
| compact implies closed needs Hausdorff | a paper hypothesis, supplied in 10.1.8 |

## 10.1.6 Compactness and Sequences

In a metric space, compactness has a form that is friendlier for analysis:

$$
S \text{ sequentially compact} \iff \forall (a_n) \subseteq S,\ \exists\, n_1<n_2<\cdots,\ \exists L \in S,\ a_{n_k} \to L
$$

Example: pick points in $[0,1]$ however you like—some subsequence always converges, as $1,\ \tfrac{1}{2},\ \tfrac{1}{3},\dots$ converges to $0$.

Its advantage is that the $\varepsilon$-$N$ language of Section 3.4.1 onwards applies directly, without talking about open covers at all.

Of the two directions, "sequentially compact implies compact" argues by contradiction: if some open cover has no finite subcover, one can pick a sequence that dodges the first finitely many sets at every stage, and its limit has nowhere to go.

"Compact implies sequentially compact" needs Bolzano–Weierstrass first, and the core library does not even have `Real`, let alone its completeness, so this section writes both notions down as definitions and proves the one half that is available.

```lean
-- Sequential compactness: every sequence has a convergent subsequence in s
def SeqCompact (s : Rat → Prop) : Prop :=
  ∀ a : Nat → Rat, (∀ n : Nat, s (a n)) →
    ∃ (b : Nat → Nat) (L : Rat),
      (∀ n : Nat, n ≤ b n) ∧ (∀ n m : Nat, n < m → b n < b m) ∧ s L ∧
        Tendsto (fun n => a (b n)) L

theorem Tendsto.comp_subseq {a : Nat → Rat} {L : Rat} (h : Tendsto a L)
    {b : Nat → Nat} (hb : ∀ n : Nat, n ≤ b n) :
    Tendsto (fun n => a (b n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN (b n) (Nat.le_trans hn (hb n))⟩
```

- The definition writes $n \le b(n)$ as a hypothesis directly, which saves the induction that turns strict increase into $n \le b_n$, at the price of one obvious conjunct.
- `comp_subseq` says convergence survives along a subsequence: $N$ needs no change, because $b(n) \ge n$ keeps every later term far enough out.
- That step only needs `Nat.le_trans` to glue $N \le n \le b(n)$; it says nothing about distance, so it holds in any metric space.

Compact sets also carry the twin statement: a continuous function on a compact set is uniformly continuous. Take balls of radius $\delta_x/2$ at each point and cover the compact set with them; the smallest radius in a finite subcover is a global δ.

The same "pick the minimum out of a finite subcover" argument also gives the extreme value theorem.

General topological spaces have no countable sequences to lean on, and sequences cannot pin down uncountable covers, so nets or filters take over. The next section looks at filters.

| Paper reasoning | Lean tactic |
| --- | --- |
| sequentially compact: every sequence has a convergent subsequence | `SeqCompact s`, the subsequence is $b$ |
| the index map increases and never falls behind | the conjuncts `∀ n, n ≤ b n` and `n < m → b n < b m` |
| convergence survives along a subsequence | `Tendsto.comp_subseq`, via `Nat.le_trans` |
| compact implies sequentially compact needs completeness | a paper result; no Bolzano–Weierstrass in core |
| continuous on compact implies uniformly continuous | a finite subcover, then the smallest radius |

## 10.1.7 Filters: One Language for Convergence

The previous section ended with a question: what replaces sequences when they are no longer enough. Filters answer it in two parts.

"Eventually all" is abstracted into a family of sets closed under supersets and finite intersections:

$$
X \in \mathcal{F},\qquad A \in \mathcal{F} \wedge A \subseteq B \Rightarrow B \in \mathcal{F},\qquad A,B \in \mathcal{F} \Rightarrow A\cap B \in \mathcal{F}
$$

"Arbitrarily close" is abstracted into the filter of neighborhoods. Put the two together and convergence is one sentence:

$$
\texttt{Tendsto}\ f\ l_1\ l_2 \iff \forall A \in l_2,\ f^{-1}(A) \in l_1
$$

So $\lim_{n\to\infty} a_n = L$ from Section 3.4.1, the limit of a function as $x \to a$, and even $h \to 0$ all become the same `Filter.Tendsto`.

```lean
-- A filter: a family of sets closed under supersets and finite intersections
structure Filter (α : Type) where
  sets : (α → Prop) → Prop
  univ_sets : sets (fun _ => True)
  sets_of_superset : ∀ {s t : α → Prop}, sets s → (∀ x, s x → t x) → sets t
  inter_sets : ∀ {s t : α → Prop}, sets s → sets t → sets (fun x => s x ∧ t x)

-- The neighborhood filter: every set that contains some ball
def nhds (x : Rat) : Filter Rat where
  sets := fun s => ∃ r, 0 < r ∧ ∀ y, ball x r y → s y
  univ_sets := ⟨1, by decide, fun _ _ => trivial⟩
  sets_of_superset := by
    intro s t hs hst
    obtain ⟨r, hr, hr'⟩ := hs
    exact ⟨r, hr, fun y hy => hst y (hr' y hy)⟩
  inter_sets := by
    intro s t hs ht
    obtain ⟨r, hr, hr'⟩ := hs
    obtain ⟨q, hq, hq'⟩ := ht
    refine ⟨minR r q, minR_pos hr hq, fun y hy => ⟨?_, ?_⟩⟩
    · exact hr' y (ball_mono (minR_le_left r q) hy)
    · exact hq' y (ball_mono (minR_le_right r q) hy)

def TendstoF (a : Nat → Rat) (L : Rat) : Prop :=
  ∀ s, (nhds L).sets s → ∃ N : Nat, ∀ n : Nat, N ≤ n → s (a n)

theorem tendsto_iff_tendstoF (a : Nat → Rat) (L : Rat) :
    Tendsto a L ↔ TendstoF a L := by
  constructor
  · intro h s hs
    obtain ⟨r, hr, hr'⟩ := hs
    obtain ⟨N, hN⟩ := h r hr
    refine ⟨N, fun n hn => hr' (a n) ?_⟩
    change dist L (a n) < r
    rw [dist_comm]
    exact hN n hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ball L ε) ⟨ε, hε, fun y hy => hy⟩
    refine ⟨N, fun n hn => ?_⟩
    have hb : ball L ε (a n) := hN n hn
    change dist L (a n) < ε at hb
    rw [dist_comm]
    exact hb
```

- The three fields are the three closure properties: `univ_sets`, `sets_of_superset`, `inter_sets`, with the same names as Mathlib's `Filter`.
- The `sets` of `nhds x` are exactly the sets that contain some ball from 10.1.2; `inter_sets` lands on `minR` again, which is where open sets and filters meet.
- `tendsto_iff_tendstoF` shows that ε-N is a special case of the neighborhood filter: take $s$ to be $B(L,\varepsilon)$ and 10.1.3 comes back.
- The core library has no `Filter`, so the `Filter` above is a hand-written comparison piece; in Mathlib the same statement is `Filter.Tendsto u atTop (nhds L)`.

| Paper object | Mathlib counterpart |
| --- | --- |
| a filter | `Filter α`, fields `sets`, `univ_sets`, `inter_sets` |
| the neighborhood filter | `nhds a`, written `𝓝 a` |
| "eventually" for a sequence | `atTop : Filter ℕ` |
| convergence of a sequence | `Filter.Tendsto u atTop (nhds L)` |
| $h \to 0$ | `nhds 0` |

## 10.1.8 General Topological Spaces

Remove distance altogether and all that is left is "which subsets count as open". A topological space is a set together with such a family:

$$
\varnothing, X \in \tau,\qquad \bigcup_{i} U_i \in \tau,\qquad U, V \in \tau \Rightarrow U\cap V \in \tau
$$

Section 10.1.4 already showed that continuity can be phrased with open preimages alone; this section turns that phrasing into `TopologicalSpace`.

A metric yields a family of open sets, so every metric space is automatically a topological space; the converse fails.

The topology of pointwise convergence and the topology of uniform convergence on a function space are both given by open sets, yet often no single distance expresses them—this is where topological spaces earn their keep.

```lean
-- A topological space: only "which sets are open" survives
structure Topology (α : Type) where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ s t : α → Prop, IsOpen s → IsOpen t →
    IsOpen (fun x => s x ∧ t x)
  isOpen_sUnion : ∀ {ι : Type} (u : ι → α → Prop), (∀ i, IsOpen (u i)) →
    IsOpen (fun x => ∃ i, u i x)

-- The topology induced by the metric
def ratTopology : Topology Rat where
  IsOpen := IsOpen
  isOpen_univ := isOpen_univ
  isOpen_inter := fun s t hs ht => isOpen_inter (s := s) (t := t) hs ht
  isOpen_sUnion := fun u hu => isOpen_iUnion (s := u) hu

end Topo
```

- The three field names follow Mathlib's `TopologicalSpace`: `isOpen_univ`, `isOpen_inter`, `isOpen_sUnion`, the three axioms of a topology.
- `ratTopology` copies the three theorems of 10.1.2 into the fields: going from a metric to a topology turns theorems into hypotheses, and no proof changes.
- The same name is a theorem in 10.1.2 and a field here, which is what "metric spaces are a special case of topological spaces" looks like in Lean.

In a general space, continuity and compactness are restated with open sets alone:

$$
f \text{ continuous} \iff \forall V,\ V \text{ open} \Rightarrow f^{-1}(V) \text{ open},
\qquad
S \text{ compact} \iff \text{every open cover has a finite subcover}
$$

The sequential characterization of Section 10.1.6 is in general no longer equivalent: sequences cannot pin down uncountable covers, and filters are needed.

In words: any two distinct points get a small circle each, and the two circles do not meet—on the number line half the gap is enough for both.

One separation axiom remains. Hausdorff ($T_2$) says any two points have disjoint neighborhoods:

$$
\forall x \ne y,\ \exists U \ni x,\ \exists V \ni y,\ U \cap V = \varnothing
$$

It guarantees uniqueness of limits, and it is the hypothesis behind "a compact set is closed" that Section 10.1.5 was missing.

| Paper object | Mathlib counterpart |
| --- | --- |
| a topological space | `TopologicalSpace X` |
| an open set | `IsOpen U` |
| continuity | `Continuous f`, open preimages are open |
| compactness | `IsCompact s` |
| Hausdorff | `T2Space X` |
| a metric space | `MetricSpace X`, which also yields `TopologicalSpace X` |

## 10.1.9 Further Reading

- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Basic.lean) is the main file for topological spaces;
- metric spaces themselves live in [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean);
- products, quotients, and subspaces are in [`Mathlib/Topology/Constructions.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Constructions.lean);
- continuity is in [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean);
- compactness is in [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean).

The code in this chapter compiles with Lean 3.36.0 (`leanprover--lean4---v4.36.0`) by running `lean` directly, without loading Mathlib.
