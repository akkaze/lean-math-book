# 5.1 Set Operations

A set is the object you get by packaging membership: given $x$ and $s$, the only question you can ask is whether $x$ lies in $s$. Lean says this very literally — `Set α` is `α → Prop`, and the membership relation `x ∈ s` is the function application `s x`.

This chapter does four things only: union, intersection, difference and complement, plus the algebraic laws among them; functions and images are left for 5.2.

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

## 5.1.5 Summary and exercises

This chapter is three sentences long:

1. a set is a predicate, and membership is function application;
2. union, intersection, difference and complement are or, and, and-not on membership;
3. a set equation needs `funext` and then `propext`; everything after that is propositional logic.

Exercises (core library only):

1. Prove `example (A B : Nat → Prop) : subset (inter A B) B` (hint: `intro n hn`, then take `hn.2`).
2. Without `funext`, prove `example (A B : Nat → Prop) : union A (inter A B) = A` using `eq_of_subset`, and compare the length of the two proofs.
3. First prove the membership test `example (A B : Nat → Prop) (n : Nat) : diff A B n ↔ inter A (compl B) n`, then the set equation `diff A B = inter A (compl B)` (hint: after unfolding both sides it is the same proposition).
4. Prove the other half of De Morgan: `example (A B : Nat → Prop) : compl (inter A B) = union (compl A) (compl B)` (hint: this half needs classical logic, split with `by_cases h : A n`; on paper it reads "if $x \notin A \cap B$, then either $x \notin A$ or $x \notin B$").
