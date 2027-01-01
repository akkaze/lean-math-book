# 5.1 Set Operations

A set is the object you get by packaging membership: given $x$ and $s$, the only question you can ask is whether $x$ lies in $s$. Lean says this very literally — `Set α` is `α → Prop`, and the membership relation `x ∈ s` is the function application `s x`.

This chapter first does four things: union, intersection, difference and complement, plus the algebraic laws among them; it then treats sets themselves and indices as elements too, looking at power sets, Cartesian products and indexed families; functions and images are left for 5.2.

## 5.1.1 A set is a predicate

Once a set is written as a predicate, "$x$ belongs to $s$" and "$s$ holds at $x$" are the same statement:

$$
\mathrm{Set}\ \alpha = \alpha \to \mathrm{Prop}, \qquad x \in s \iff s\ x
$$

That is exactly how `Set α` is defined in Mathlib; `∈` is just another notation for `s x`.

The code in this chapter uses only Lean's core library, so sets are written directly as predicates `Nat → Prop` — the same object as `Set Nat`, minus the wrapper and the `∈` notation.

```lean
-- A set is its membership test: for each element it answers "in or out"
def S : Nat → Prop := fun n => 2 < n
def T : Nat → Prop := fun n => n < 6

#check S      -- S : Nat → Prop
#check S 5    -- S 5 : Prop
```

`S 5` has type `Prop`: it is a proposition, not a boolean. To assert membership you have to prove that proposition:

```lean
example : S 5 := by simp [S]
example : ¬ S 2 := by simp [S]
```

`simp [S]` unfolds `S 5` to `2 < 5` and decides it. `decide` does not work here, for two reasons:

- `S` is a `def`, so instance search will not unfold it;
- `Decidable (S 5)` therefore cannot be synthesised, and `decide` has nothing to work on.

Two sets are equal exactly when they have the same members. That is `Set.ext`:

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

`funext` turns equality of functions into pointwise equality, `propext` turns equivalence of propositions into equality of propositions, and after these two steps what is left is precisely the hypothesis.

| Paper reasoning | Lean tactic |
| --- | --- |
| A set is a predicate; $x \in s$ and $s\ x$ are the same | Write the set as `S : Nat → Prop` and the membership claim as `S 5` |
| Deciding whether $5 \in S$ means deciding $2 < 5$ | `simp [S]` unfolds the definition, then decides |
| Two sets are equal once membership agrees at every $x$ | `set_ext`: `funext` pointwise, `propext` propositionwise |

## 5.1.2 Union, intersection, difference, complement

All four operations are just logical combinations of membership (Figure 5.1-1):

$$
x \in A \cup B \iff x \in A \lor x \in B,\quad
x \in A \cap B \iff x \in A \land x \in B
$$

$$
x \in A \setminus B \iff x \in A \land x \notin B,\quad
x \in A^{\complement} \iff x \notin A
$$

<figure markdown="span">
  <img src="../assets/figures/f22-set-ops.svg" alt="A set is a predicate; union, intersection and difference are logical combinations of membership">
  <figcaption>Figure 5.1-1　A set is a predicate; union, intersection and difference just replace membership by or, and, and and-not</figcaption>
</figure>

Reading the figure takes two observations:

- union, intersection and difference each swap one connective: or, and, and-not;
- complement does not touch the element at all, it only flips the truth of the membership test.

Drawn as Venn diagrams, the difference between the three operations is exactly which region gets shaded:

<figure markdown="span">
  <img src="../assets/figures/f32-venn-ops.svg" alt="Three Venn diagrams: union shades both circles, intersection shades only the overlap, complement shades the universe and leaves the circle white">
  <figcaption>Figure 5.1-2　Venn diagrams for union, intersection and complement: union fills both, intersection fills only the overlap, complement is the universe with A removed</figcaption>
</figure>

- Union shades both circles, and the overlap still counts once, matching "or" that does not exclude both sides holding.
- Intersection shades only the middle region, matching "and" that requires both tests to be true.
- Complement needs a universe $U$ first: the circle stays white and everything outside it is shaded, so complement without a universe is meaningless.
- Difference is not drawn separately: $A \setminus B$ is $A \cap B^{\complement}$, the $A$ part of the union panel with the overlap cut out.

Copying the right-hand sides into definitions gives the four operations:

```lean
def union (A B : Nat → Prop) : Nat → Prop := fun n => A n ∨ B n
def inter (A B : Nat → Prop) : Nat → Prop := fun n => A n ∧ B n
def diff  (A B : Nat → Prop) : Nat → Prop := fun n => A n ∧ ¬ B n
def compl (A : Nat → Prop) : Nat → Prop := fun n => ¬ A n
```

The right-hand side of each definition is the membership test, so "unfold membership" is one `simp` step:

```lean
example (A B : Nat → Prop) (n : Nat) : union A B n ↔ A n ∨ B n := by simp [union]
example (A B : Nat → Prop) (n : Nat) : inter A B n ↔ A n ∧ B n := by simp [inter]
example (A B : Nat → Prop) (n : Nat) : diff A B n ↔ A n ∧ ¬ B n := by simp [diff]
example (A : Nat → Prop) (n : Nat) : compl A n ↔ ¬ A n := by simp [compl]
```

On a concrete element, `simp` also finishes the decision for you:

```lean
example : (union S T) 4 := by simp [union, S, T]
example : ¬ (diff S T) 1 := by simp [diff, S, T]
```

But an **equation** between sets does not fall to `simp` in one step:

- both sides are functions, and `simp` will not call `funext` on its own — it only reports `simp made no progress`;
- that missing step is exactly what `set_ext` in 5.1.1 and `eq_of_subset` in 5.1.3 are for.

| Paper reasoning | Lean tactic |
| --- | --- |
| $x \in A \cup B$ unfolds to "$x \in A$ or $x \in B$" | `simp [union]` |
| Intersection and difference become "and" and "and not" | `simp [inter]`, `simp [diff]` |
| Complement becomes negation | `simp [compl]` |
| Decide on a concrete element, e.g. $4 \in S \cup T$ | `simp [union, S, T]` unfolds, then decides |
| A set equation cannot be done by `simp` alone; the pointwise step is missing | `funext` first, then `propext`, see 5.1.1 and 5.1.3 |

## 5.1.3 Subsets and equality

$A \subseteq B$ means "every element of $A$ lies in $B$", which as a quantifier is one `intro`:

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

Transitivity is function composition, and the order cannot be swapped:

```lean
theorem subset_trans {A B C : Nat → Prop} (h₁ : subset A B) (h₂ : subset B C) :
    subset A C := by
  intro n hn
  exact h₂ n (h₁ n hn)
```

In the other direction, mutual inclusion gives equality; in Mathlib this is `Set.Subset.antisymm`:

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

The second example uses mutual inclusion as a template: the forward direction splits into two cases, because a member of $A \cup A$ may come from the left or from the right; the backward direction just puts $x \in A$ into the left disjunct.

| Paper reasoning | Lean tactic |
| --- | --- |
| To show $A \subseteq A$, take any $x \in A$ | `intro n hn`; the goal is already `A n` |
| Extract the first component of $x \in A \cap B$ | `exact hn.1` |
| From $A \subseteq B$ and $B \subseteq C$ get $A \subseteq C$ | `intro n hn`, then `exact h₂ n (h₁ n hn)` |
| Mutual inclusion yields equality | `eq_of_subset`: `funext` pointwise, `propext` closes both directions |
| Show $A \cup A = A$: split the forward direction, inject into the left one backwards | `rcases` splits `hn` into two branches; backwards `exact Or.inl hn` |

## 5.1.4 Algebraic laws

Union and intersection obey commutativity, associativity, distributivity and absorption:

$$
A \cup B = B \cup A,\qquad (A \cup B) \cup C = A \cup (B \cup C),\qquad A \cap (B \cup C) = (A \cap B) \cup (A \cap C)
$$

The pattern has three steps:

1. `funext` lowers a set equation to a pointwise equation;
2. `propext` lowers that to an equivalence of propositions;
3. the rest is off-the-shelf propositional logic.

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

Absorption $A \cup (A \cap B) = A$ has no ready-made lemma in the core library, so you write out one case split yourself:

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

De Morgan pushes one negation inside, turning unions into intersections:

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

A search tactic such as `aesop` would do all three of these steps (`funext`, `propext`, case split) in one go, which is convenient inside Mathlib; the core library does not have it, so this chapter always writes them out.

The division of labour is worth remembering: **`simp` flattens membership, `aesop` collapses propositional structure, and `funext` plus `propext` is the bridge between them** — without the bridge, `simp` cannot even move `A ∪ B = B ∪ A`.

| Paper reasoning | Lean tactic |
| --- | --- |
| Turn a set equation into a pointwise one first | `funext n` |
| The pointwise equation is really an equivalence; convert it to an equation | `propext` |
| Commutativity, associativity, distributivity are ready-made facts of propositional logic | `or_comm`, `or_assoc`, `and_or_left` |
| Absorption: a member of $A \cup (A \cap B)$ is either in $A$ or in $A \cap B$, and the latter gives $A$ too | `rintro` splits the disjunction into two branches, both closed by `exact ha` |
| Backwards: $x \in A$ goes straight into the left disjunct | `intro ha`, `exact Or.inl ha` |
| De Morgan: negating a union negates both sides | `intro h`, then build `⟨_, _⟩`, using `h` on each side |
| Backwards: two negations together refute the disjunction | `rintro ⟨ha, hb⟩` splits the conjunction, then each branch clashes with the matching negation |

## 5.1.5 Power sets and Cartesian products

Up to the previous section every element of a set was a number. This section lets sets themselves and pairs be elements, which raises the question: how do you write a set whose members are sets?

$$
\mathcal{P}(A) = \{\,B \mid B \subseteq A\,\},\qquad
A \times B = \{\,(a,b) \mid a \in A\ \text{and}\ b \in B\,\}
$$

The predicate recipe is unchanged; only the membership test changes: a member of a power set is a subset, and a member of a product is a pair.

```lean
-- Power set: a member is a subset of A
def ssubset {α : Type} (A B : α → Prop) : Prop := ∀ x, A x → B x

def powerset {α : Type} (A : α → Prop) : (α → Prop) → Prop :=
  fun B => ssubset B A

#check powerset S                 -- (Nat → Prop) → Prop
#check powerset (powerset S)      -- ((Nat → Prop) → Prop) → Prop
```

- `powerset` returns a function whose argument type is exactly `Nat → Prop`: it takes a set as input, so a power set is a predicate of predicates.
- `ssubset` is written fresh instead of reusing `subset` from 5.1.3, because the latter pins the element type to `Nat` and cannot be lifted to the second level.
- The two `#check` outputs differ only by one more arrow; the universe does not grow: `Set (Set α)` unfolds to `(α → Prop) → Prop`.

"The power set is again a set" needs two remarks in type theory:

- `Set α` has type `Type u`, not `α`, so `s ∈ s` is a type error outright and Russell's paradox has no way in;
- `univ : Set (Set α)` is only "all predicates on this type", not "the set of all sets"; changing `α` changes `univ`.

On the first level `powerset A B` and `subset B A` are the same statement under two names:

```lean
example (A B : Nat → Prop) (h : subset B A) : powerset A B := h
example (A B : Nat → Prop) (h : powerset A B) : subset B A := h
```

- Both definitions unfold to `∀ x, B x → A x`, so each direction is a plain `exact` with no `simp` at all.
- `exact` compares types up to definitional unfolding, so this "same proposition, different name" needs no proof.

A product adds one layer: members are pairs, and the two components are constrained separately.

```lean
-- Cartesian product: members are pairs, components constrained by A or B
def prod (A B : Nat → Prop) : Nat × Nat → Prop :=
  fun p => A p.1 ∧ B p.2

example (A B : Nat → Prop) (a b : Nat) :
    prod A B (a, b) ↔ A a ∧ B b := by
  simp [prod]
```

- `Nat × Nat` is the pair type and `p.1`, `p.2` are its two projections; the membership test just hands them to `A` and `B`.
- `simp [prod]` does two things: β-reduction substitutes the pair into `(fun p => ...) (a, b)`, then `(a, b).1` reduces to `a`.
- `decide` is out of reach here too: `prod` is a `def`, so `Decidable (prod A B (a, b))` is never synthesised.

The two projections also send the product into the matching factor, which is exactly what `Set.MapsTo` says in Mathlib:

```lean
-- Both projections send the product into the matching factor
example (A B : Nat → Prop) (p : Nat × Nat) (hp : prod A B p) : A p.1 := hp.1
example (A B : Nat → Prop) (p : Nat × Nat) (hp : prod A B p) : B p.2 := hp.2
```

- Each proof takes one half of the conjunction: `hp.1` gives `A p.1`, `hp.2` gives `B p.2`.
- In Mathlib the same statement reads `Set.MapsTo Prod.fst (A ×ˢ B) A`, where `×ˢ` is the notation for `Set.prod` and the membership test is `Set.mem_prod`.

| Paper reasoning | Lean tactic |
| --- | --- |
| A member of a power set is a subset, so it takes a predicate as argument | `powerset A : (α → Prop) → Prop`, with condition `ssubset B A` |
| Taking the power set twice just adds one arrow | `powerset (powerset S)`; the universe stays put |
| $B \in \mathcal{P}(A)$ and $B \subseteq A$ are the same statement | They unfold to the same type, so `exact h` closes it |
| $x \in A \times B$ splits into two components | `hp.1`, `hp.2` |
| Substituting a pair cancels the projections | `simp [prod]`: β-reduce first, then simplify `(a, b).1` |

## 5.1.6 Indexed families, small and large unions

There may be more than two indices. Writing a family as a function $i \mapsto A_i$, the finite and the infinite cases share one notation:

$$
\bigcup_{i \in I} A_i = \{\,x \mid \exists i \in I,\ x \in A_i\,\},\qquad
\bigcap_{i \in I} A_i = \{\,x \mid \forall i \in I,\ x \in A_i\,\}
$$

In one sentence: union moves "exists" into the membership test, intersection moves "for all" into it.

```lean
-- Indexed family: A i is the i-th set; union asks exists, intersection asks for all
def iUnion {ι : Type} (A : ι → Nat → Prop) : Nat → Prop :=
  fun x => ∃ i, A i x

def iInter {ι : Type} (A : ι → Nat → Prop) : Nat → Prop :=
  fun x => ∀ i, A i x
```

- An indexed family is just a function `ι → Nat → Prop`: each index `i` returns a set.
- The only difference is the quantifier: `iUnion` uses `∃ i`, `iInter` uses `∀ i`, everything else is identical.
- `ι` is declared implicitly as `{ι : Type}`, so the same `iUnion` works for `Nat` indices and for `Bool` indices.

The `union` of 5.1.2 is the special case `ι = Bool`: two sets are just a family whose indices are true and false.

```lean
-- A finite union is just the Bool-indexed case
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

- `fam` splits on `Bool`, encoding "two sets" as "two indices", so finite and infinite unions share one definition.
- Forwards, `rintro ⟨i, hi⟩` yields an index and a membership proof, and `cases i` splits it into the true and false branches, sent into the right and left disjuncts.
- Backwards, each disjunct must be attached to a concrete index: `Or.inl` with `true`, `Or.inr` with `false`; otherwise `exists` has no witness to fill.
- `fam A B` still returns `Nat → Prop`, so both sides are sets and `funext` applies.

Switch to `Nat` indices and take $A_i = \{\,x \mid x \le i\,\}$; the difference between proving a union and an intersection shows up at once:

```lean
-- A concrete family: g i is the set of numbers at most i
def g (i : Nat) : Nat → Prop := fun x => x ≤ i

example : iInter g 0 := by
  intro i
  exact Nat.zero_le i

example : iUnion g 3 := ⟨3, Nat.le_refl 3⟩

example : ¬ iInter g 1 := fun h => absurd (h 0) (Nat.not_succ_le_zero 0)
```

- `iInter g 0` asks for `0 ≤ i` at every `i`, so `intro i` leaves it to `Nat.zero_le`.
- `iUnion g 3` only needs one witness index, `⟨3, Nat.le_refl 3⟩`; `exact` unfolds `g 3 3` to `3 ≤ 3` by definition.
- `¬ iInter g 1` uses "for all" backwards: pick the counterexample index `0`, which asks for `1 ≤ 0`, and `Nat.not_succ_le_zero 0` finishes it.
- One-line mnemonic: unions are hard to build a witness for, intersections are hard to refute, and the quantifier direction decides the proof direction.

| Paper reasoning | Lean tactic |
| --- | --- |
| $x \in \bigcup_i A_i$ means "some $i$ has $x \in A_i$" | `rintro ⟨i, hi⟩` yields the index and the proof |
| $x \in \bigcap_i A_i$ means "every $i$ has $x \in A_i$" | `intro i`, and the goal becomes `A i x` |
| To prove membership in a union, exhibit one index | `exact ⟨3, ...⟩` |
| To prove non-membership in an intersection, exhibit a counterexample index | `fun h => absurd (h 0) ...` |
| A finite union is a `Bool`-indexed union | `cases i` splits `Bool` into the true and false branches |

## 5.1.7 Summary and exercises

This chapter is three sentences long:

1. a set is a predicate, and membership is function application;
2. union, intersection, difference and complement are or, and, and-not on membership;
3. a set equation needs `funext` and then `propext`; everything after that is propositional logic.

Exercises (core library only):

1. Prove `example (A B : Nat → Prop) : subset (inter A B) B` (hint: `intro n hn`, then take `hn.2`).
2. Without `funext`, prove `example (A B : Nat → Prop) : union A (inter A B) = A` using `eq_of_subset`, and compare the length of the two proofs.
3. First prove the membership test `example (A B : Nat → Prop) (n : Nat) : diff A B n ↔ inter A (compl B) n`, then the set equation `diff A B = inter A (compl B)` (hint: after unfolding both sides it is the same proposition).
4. Prove the other half of De Morgan: `example (A B : Nat → Prop) : compl (inter A B) = union (compl A) (compl B)` (hint: this half needs classical logic, split with `by_cases h : A n`; on paper it reads "if $x \notin A \cap B$, then either $x \notin A$ or $x \notin B$").
