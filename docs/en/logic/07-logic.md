# 4.1 Logic and Quantifiers

The two structures that appear most often in mathematical proofs are “if … then …” and “for every …”. In Lean they are the same thing: a function. This chapter takes both apart until they become reflexes.

## 4.1.1 Implication Is a Function

A proof of `P → Q` is a function that takes a proof of `P` as input and returns a proof of `Q`. That explains three rules which otherwise look strange:

- To prove `P → Q`, assume `P` and prove `Q` (`intro`);
- To use `h : P → Q`, apply it to a proof of `P` (`h hp`);
- If the goal happens to be `Q` and you have `h : P → Q`, you can step back and prove `P` instead (`apply h`).

<figure markdown="span">
  <img src="../assets/figures/f10-impl.svg" alt="Introduction and elimination for implication">
  <figcaption>Figure 4.1-1. The two rules of implication: introduction (intro) and elimination (application)</figcaption>
</figure>

The two panels of Figure 4.1-1 are exactly these two directions: on the left, `intro h` turns $P$ into a hypothesis and backs the goal up to $Q$; on the right, either `exact h h_p` gives $Q$ outright, or `apply h` turns the goal $Q$ back into $P$.

## 4.1.2 The Trio: `intro`, `apply`, `exact`

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  exact h hp
```

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

```lean
example (P Q : Prop) : P → Q → P := by
  intro hp _
  exact hp
```

Here is how to remember the division of labor: `intro` adds something to the context, `apply` pushes the goal back one step, and `exact` closes it out. **Every proof of an implication is a sequence of these three moves.**

Notice `intro hp _` in the third example: `_` says “I will not use this hypothesis, and do not name it.” If you name both and use only one, Lean emits an unused variable warning. Correctness is unaffected, but a good proof leaves no such warnings.

## 4.1.3 Chaining Implications

What mathematicians call transitivity is just function composition in Lean:

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R := by
  intro hp
  exact h₂ (h₁ hp)
```

Written with `apply`, the same proof follows the backward direction more closely:

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (hp : P) : R := by
  apply h₂
  apply h₁
  exact hp
```

The two versions are equivalent. Which one to pick depends on whether you are thinking forward or backward. **Backward is usually faster**, because it starts at the goal, so you always know exactly what you need.

One more example, this time with a negation (`¬P` is `P → False`, so it is an implication as well):

```lean
example (P Q : Prop) (h : P → Q) : ¬Q → ¬P := by
  intro hnq hp
  exact hnq (h hp)
```

This is the contrapositive. Note carefully what has been proved: “if `¬Q` then `¬P`”. The arrow points the other way, so no classical logic is needed.

The three proofs of this section read on paper and in Lean as:

| Paper reasoning | Lean step |
| --- | --- |
| to prove "if $P$ then $R$", assume $P$ | `intro hp` |
| $P$ together with "if $P$ then $Q$" gives $Q$ | `h₁ hp` |
| $Q$ together with "if $Q$ then $R$" gives $R$ | `exact h₂ (h₁ hp)` |
| run it backward: to get $R$ it suffices to get $Q$, and for $Q$ it suffices to get $P$ | `apply h₂`, then `apply h₁`, then `exact hp` |
| contrapositive: assume "not $Q$" and $P$; the latter gives $Q$, which clashes with the former | `intro hnq hp`, then `exact hnq (h hp)` |

## 4.1.4 Universal Quantification Is a Dependent Function

A proof of `∀ n : ℕ, P n` is a function that, for each `n`, produces a proof of `P n`. The two rules run exactly parallel to implication (Figure 4.1-2):

<figure markdown="span">
  <img src="../assets/figures/f11-forall.svg" alt="Introduction and use of the universal quantifier">
  <figcaption>Figure 4.1-2. The universal quantifier: intro picks an arbitrary element, and application plugs in a concrete value</figcaption>
</figure>

```lean
example : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
```

The `n` you introduce is **arbitrary**: you may assume nothing about its value. That is precisely the mathematician’s “let $n$ be an arbitrary natural number”.

To use a universal statement, apply it to a concrete value:

```lean
example (f : ℕ → ℕ) (h : ∀ n, f n = n + 1) : f 3 = 4 := by
  rw [h]
```

`rw [h]` applies `h` to `3` automatically (Lean infers that the instance you need is `h 3`) and rewrites `f 3` to `3 + 1`; the remaining `3 + 1 = 4` is a definitional equality, so the rewrite closes it with `rfl`.

If you want to specialize `h` permanently, use `specialize`:

```lean
example (h : ∀ n : ℕ, n + 0 = n) : 3 + 0 = 3 := by
  specialize h 3
  exact h
```

`specialize h 3` replaces `h` in the context with `h : 3 + 0 = 3`. In a long proof this keeps the goal state clean, but you lose the generality of `h`. Think before you do it.

## 4.1.5 Three Common Mistakes

1. **Getting the order of `intro` wrong.** With goal `P → Q → R`, `intro hq hp` gives you `hq : P` and `hp : Q`. Now the names fight your intuition, and everything downstream feels awkward.
2. **Calling `intro` on a goal that is not an implication.** If the goal is `P ∧ Q`, `intro` fails; for a conjunction you want `constructor` (Section 4.2.2).
3. **Confusing `∀ n, P n` with `P n`.** The former is a function; the latter requires a concrete `n` in hand. When you see `unknown identifier`, first check whether you forgot an `intro`.

## 4.1.6 A Complete Example

Putting implication and universal quantification together, here is a small statement about monotonicity: if $\forall n,\ f(n) \le g(n)$, then $f(n) \le g(n) + 1$.

```lean
example (f g : ℕ → ℕ) (h : ∀ n, f n ≤ g n) (n : ℕ) : f n ≤ g n + 1 := by
  have h' : f n ≤ g n := h n
  omega
```

The `∀ n` sits in a hypothesis; specialize it with `h n` and hand the rest to `omega`. The shape of this proof is worth memorizing: **first use `have` to pull the one instance you need out of the universal statement, then hand it to the arithmetic tactic.**

| Paper reasoning | Lean step |
| --- | --- |
| the hypothesis is "for every $n$, $f(n) \le g(n)$", a universal statement | it is written `h : ∀ n, f n ≤ g n` |
| take the single instance $n$, giving $f(n) \le g(n)$ | `have h' : f n ≤ g n := h n` |
| from $f(n) \le g(n)$ and $g(n) \le g(n) + 1$, conclude $f(n) \le g(n) + 1$ | `omega` |

## 4.1.7 Exercises

1. Prove `example (P Q : Prop) : (P → Q) → (¬Q → ¬P)`.
2. Prove `example (P : Prop) : P → ¬¬P`, and explain why the converse `¬¬P → P` needs classical logic.
3. Prove `example (f : ℕ → ℕ) (h : ∀ n, f n = n) : f 7 = 7` twice, once with `rw` and once with `specialize`.
4. Use `have` to split the following proof into two steps: `example (f : ℕ → ℕ) (h : ∀ n, f (f n) = n) : ∀ n, f (f (f n)) = f n`.

An existential statement asks you to produce something; a negated statement asks you to derive a contradiction from a hypothesis. They look different, but they share one skeleton: supply a witness, or destroy a hypothesis.

## 4.1.8 Proving an Existential: Supply a Witness

To prove `∃ n, P n` there is only one way: produce a concrete `n` and then prove `P n` (Figure 4.1-3):

<figure markdown="span">
  <img src="../assets/figures/f12-exists.svg" alt="Introduction and use of the existential quantifier">
  <figcaption>Figure 4.1-3. To prove an existential, supply a witness; to use one, extract the witness</figcaption>
</figure>

```lean
example : ∃ n : ℕ, n > 5 := by
  use 6
  norm_num
```

After `use`, the goal changes from `∃ n, n > 5` to `6 > 5`. You can also build the pair directly:

```lean
example : ∃ n : ℕ, n ^ 2 = 49 := ⟨7, by norm_num⟩
```

The two are equivalent. `⟨7, by norm_num⟩` reveals the nature of the existential type: it is a **dependent pair**, whose first component is the witness and whose second component is a proof about that witness.

A witness need not be a literal; it can be computed:

```lean
example (a : ℕ) : ∃ n : ℕ, n > a := by
  use a + 1
  omega
```

## 4.1.9 Using an Existential: `obtain` and `rcases`

When a hypothesis reads `h : ∃ n, P n`, you can split it into two parts with `obtain`:

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by omega⟩
```

After `obtain ⟨n, hn⟩ := h`, the context gains `n : ℕ` and `hn : n > 100`, and `h` is gone. `rcases` does the same thing with different syntax:

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, by omega⟩
```

The two are interchangeable. By convention: **`obtain` reads like “take out”, while `rcases` is more compact when you have several hypotheses to unpack** (`rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩` can be merged onto one line).

## 4.1.10 Negation Is an Implication

`¬P` is nothing new. It is notation for `P → False` (Figure 4.1-4):

<figure markdown="span">
  <img src="../assets/figures/f13-neg.svg" alt="The definition of negation and its two uses">
  <figcaption>Figure 4.1-4. ¬P unfolds to P → ⊥: proving it means assuming P, using it means supplying P</figcaption>
</figure>

```lean
example : ¬ (0 = 1) := by
  intro h
  norm_num at h
```

`intro h` gives `h : 0 = 1` with goal `False`. Then `norm_num at h` notices that `h` is impossible on its own and closes the goal.

Conversely, given `h : ¬P` and `hp : P`, applying one to the other yields `False`:

```lean
example (P : Prop) (hp : P) (hnp : ¬P) : False := hnp hp
```

That is the contradiction itself. Once you have `False`, every proposition holds (the principle of explosion); the next section uses `exfalso` to attach it to an arbitrary goal.

## 4.1.11 `exfalso` and Proof by Contradiction

When the goal is not `False` but you already hold a contradiction, use `exfalso` to replace the goal with `False`:

```lean
example (P Q : Prop) (hp : P) (hnp : ¬P) : Q := by
  exfalso
  exact hnp hp
```

If you do not yet have a contradiction, you need proof by contradiction. `by_contra h` assumes the negation of the goal and turns the goal into `False`:

```lean
example (P : Prop) : ¬¬P → P := by
  intro h
  by_contra hp
  exact h hp
```

!!! warning "Proof by Contradiction Is Not Free"

    `by_contra` requires classical logic (`Classical`), which is available by default in Mathlib. In an intuitionistic setting, however, `¬¬P → P` does not hold. If you catch yourself reaching for `by_contra` over and over, stop and ask whether you have the proposition backwards. Many problems that seem to “need” contradiction are shorter with a plain `intro`.

## 4.1.12 Putting the Three Together

The next statement uses existentials, negation, and an arithmetic tactic at once: **the natural numbers have no maximum**.

```lean
example : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  intro h
  obtain ⟨N, hN⟩ := h
  have h' : N + 1 ≤ N := hN (N + 1)
  omega
```

The steps are:

1. `intro h`: assume such an `N` exists (because `¬` is an implication);
2. `obtain`: split the existential into a concrete `N` and its property `hN`;
3. `hN (N + 1)`: apply the universal statement to `N + 1`;
4. `omega`: derive a contradiction from `N + 1 ≤ N`.

These steps cover, almost without exception, the template for proving statements of the form “there does not exist …”. The prose reasoning above and the Lean moves pair up as follows:

| Paper reasoning | Lean step |
| --- | --- |
| suppose such a maximum $N$ exists (a negation is an implication) | `intro h` |
| extract $N$ together with "for all $n$, $n \le N$" | `obtain ⟨N, hN⟩ := h` |
| $N + 1$ is one of the "all $n$", so $N + 1 \le N$ | `have h' : N + 1 ≤ N := hN (N + 1)` |
| but $N + 1 \le N$ is impossible | `omega` |

## 4.1.13 Exercises

1. Prove `example : ∃ n : ℕ, n ^ 2 + n = 6` (hint: `use 2`).
2. Prove `example : ¬ ∃ n : ℕ, n ^ 2 = 2` (hint: `obtain` first, then split into the even and odd cases for `n`; use `nlinarith` for the arithmetic).
3. Prove `example (P : Prop) : ¬(P ∧ ¬P)`.
4. Prove `example (P Q : Prop) (h : P → Q) (hnq : ¬Q) : ¬P`, and show that it is the same statement as the contrapositive in Section 4.1.3.

The connectives of the preceding sections came one layer deep: a single implication, a single universal. Real statements usually nest several connectives, and Chapter 4.2 lists how to introduce and eliminate each of them at once.
