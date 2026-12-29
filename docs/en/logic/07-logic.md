# 4.1 Logic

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
2. **Calling `intro` on a goal that is not an implication.** If the goal is `P ∧ Q`, `intro` fails; for a conjunction you want `constructor` (Section 4.1.15).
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

The connectives of the preceding sections came one layer deep: a single implication, a single universal. Real statements usually nest several connectives, and the table below lists how to introduce and eliminate each of them at once.

## 4.1.14 The Table

Almost every question about connectives can be settled with this table:

| Connective | Introduce | Eliminate / use |
| --- | --- | --- |
| $P \land Q$ | `constructor` | `h.1`, `h.2`, or `cases h` |
| $P \lor Q$ | `Or.inl h`, `Or.inr h` | `cases h` (splits in two) |
| $P \to Q$ | `intro h` | `apply h`, or `h h_p` |
| $P \leftrightarrow Q$ | `constructor` | `h.mp`, or `h.mpr` |
| $\neg P$ | `intro h` | `exact h h_p` |
| $\bot$ | (none) | `exfalso`, or `contradiction` |

The pattern is clear: **introduction constructs, elimination deconstructs**. Conjunction and biconditional both use `constructor`; for a disjunction you must say which side.

## 4.1.15 Conjunction

Proving `P ∧ Q` means packaging two proofs:

```lean
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq
```

Using one means taking a component:

```lean
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

example (P Q : Prop) (h : P ∧ Q) : P := h.1
```

`h.1` and `h.2` are the idiomatic forms. `cases h with | intro hp hq => ...` also works, but with only two components there is no reason to bother.

## 4.1.16 Disjunction

To prove `P ∨ Q` you must say which side holds:

```lean
example (P Q : Prop) (hp : P) : P ∨ Q := Or.inl hp

example (P Q : Prop) (hq : Q) : P ∨ Q := Or.inr hq
```

To use `P ∨ Q` you must **split into two cases**, because you do not yet know which side holds:

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
```

The `|` in `rcases h with hp | hq` marks the branches. The full form with `cases` is:

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
```

The two are equivalent. **Whenever a disjunction appears in the goal, ask whether case analysis is coming; whenever one appears in a hypothesis, you almost certainly want `rcases`.**

## 4.1.17 Biconditional

`P ↔ Q` is a pair of functions: `P → Q` and `Q → P`. So proving it takes two proofs:

```lean
theorem and_swap (P Q : Prop) : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩
```

To use it, `h.mp` is `P → Q` and `h.mpr` is `Q → P`:

```lean
example (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := h.mp hp

example (P Q : Prop) (h : P ↔ Q) : Q ↔ P := ⟨h.mpr, h.mp⟩
```

`P ↔ P` needs no proof; the library provides `Iff.rfl`:

```lean
example (P : Prop) : P ↔ P := Iff.rfl
```

!!! note "`rw` Also Works with ↔"

    You can `rw [h]` for `h : P ↔ Q` as well: it replaces `P` with `Q` in your goal. That treats an equivalence as a rewrite rule, reusing the rewriting machinery of Chapter 3.1 directly.

## 4.1.18 De Morgan’s Laws

The sign that the table has become second nature is that you can write proofs about nested connectives without a hint. Take De Morgan’s laws:

```lean
example (P Q : Prop) : ¬(P ∨ Q) → ¬P ∧ ¬Q := by
  intro h
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)
```

The converse is needed too, and it relies on deriving anything from `False`:

```lean
example (P Q : Prop) : ¬P ∧ ¬Q → ¬(P ∨ Q) := by
  rintro ⟨hnp, hnq⟩ hpq
  rcases hpq with hp | hq
  · exact hnp hp
  · exact hnq hq
```

`rintro` merges `intro` and `rcases`: it unpacks a conjunctive hypothesis and splits a disjunction into branches in one move. **In intricate logic proofs, `rintro` removes a great deal of boilerplate.**

The paper reasoning of the two directions of De Morgan's law maps onto these moves:

| Paper reasoning | Lean step |
| --- | --- |
| suppose "neither $P$ nor $Q$ holds"; show "not $P$ and not $Q$" | `intro h`, then `constructor` to split into two goals |
| if $P$ held, it would clash with "$P$ or $Q$" | `intro hp`, then `exact h (Or.inl hp)` |
| if $Q$ held, the same clash | `intro hq`, then `exact h (Or.inr hq)` |
| the other direction: assume neither holds, and also assume "$P$ or $Q$" | `rintro ⟨hnp, hnq⟩ hpq`, unpacking the conjunction and introducing the disjunction at once |
| split into two cases, each clashing with its own negation | `rcases` splits `hpq` into two branches, then `exact hnp hp` and `exact hnq hq` |

## 4.1.19 `tauto`

If a statement is a **tautology of pure propositional logic** (it involves only `∧ ∨ → ¬ ↔` and no actual mathematical content), `tauto` usually finishes it in one step:

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

It knows nothing about quantifiers or arithmetic. **Write the proof by hand first, and try `tauto` only when you get stuck**—leaning on it teaches you nothing, though it is convenient for sweeping up side goals in a large proof.

## 4.1.20 Exercises

1. Prove `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`, then try proving it again with `tauto`.
2. Prove `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`.
3. Prove `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`, and identify which step uses classical logic.
4. Prove `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`. This points in the opposite direction from the De Morgan law in Section 4.1.18; note the difference.

With connectives and quantifiers in place, the first complete analysis proof is within reach: it needs no new tools, only the earlier sections arranged in the right order — definition, intro, witness, arithmetic.

## 4.1.21 The Definition

A sequence of real numbers $(a_n)$ converges to $L$ when, for every tolerance $\varepsilon > 0$, you can find a starting point $N$ such that every term from $N$ onward lies within the $\varepsilon$-neighborhood of $L$. Figure 4.1-5 draws these three steps.

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="The three steps of the ε-N definition of convergence">
  <figcaption>Figure 4.1-5. The three steps of the ε-N definition: fix a tolerance, find a starting point, stay close thereafter</figcaption>
</figure>

In symbols:

$$
\forall \varepsilon > 0,\ \exists N,\ \forall n \ge N,\ |a_n - L| < \varepsilon
$$

Translating to Lean is a matter of turning each symbol into the corresponding structure:

```lean
import Mathlib

def TendsTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε
```

Consult the dictionary from Chapter 2.1: `∀` is `intro`, `∃` is `use`, and `∀ n ≥ N` is another `intro n hn`. **Get the definition right and half the proof skeleton is already fixed.**

## 4.1.22 The Simplest Example: A Constant Sequence

```lean
example (c : ℝ) : TendsTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simpa using hε
```

The three moves match the three layers of the definition:

1. `intro ε hε`: fix an arbitrary tolerance;
2. `⟨0, ...⟩`: `0` suffices as the starting point, because a constant term is always at distance `0` from `c`;
3. `simpa`: simplifies `|c - c| < ε` to `0 < ε`, which is exactly the hypothesis.

The value of this example is not mathematical. It confirms that **every quantifier in the definition has a fixed corresponding move in the proof.** In two columns:

| Paper reasoning | Lean step |
| --- | --- |
| fix an arbitrary tolerance $\varepsilon > 0$ | `intro ε hε` |
| a starting point exists: here $N = 0$ suffices | `refine ⟨0, fun n _ => ?_⟩` supplies the witness and leaves the rest to prove |
| every term from there on satisfies $\lvert c - c \rvert = 0 < \varepsilon$ | `simpa using hε` |

## 4.1.23 An Example That Really Computes

Prove that $a_n = \dfrac{1}{n+1}$ converges to $0$:

```lean
example : TendsTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN' : 1 / ε < (n : ℝ) + 1 := by linarith
  have hmul : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN'
  push_cast
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  nlinarith [hmul]
```

All the difficulty is in finding $N$, and Lean will not guess it for you. The strategy is to **solve for $N$ on paper first, then let Lean check the result**:

1. We need $\dfrac{1}{n+1} < \varepsilon$, which is equivalent to $n + 1 > \dfrac{1}{\varepsilon}$;
2. So take $N$ to be some natural number larger than $\dfrac{1}{\varepsilon}$; `exists_nat_gt` supplies it;
3. Everything else is inequality manipulation, handed to `linarith` and `nlinarith`.

`exists_nat_gt` is the Archimedean property in Lean: **every real number is exceeded by some natural number**. Nearly every “take $N$ large enough” in analysis uses it.

The paper reasoning of the proof above, against the Lean moves:

| Paper reasoning | Lean step |
| --- | --- |
| fix an arbitrary tolerance $\varepsilon > 0$ | `intro ε hε` |
| take a natural number larger than $\dfrac{1}{\varepsilon}$ as the starting point | `obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)` |
| fix $n \ge N$; what remains is $\dfrac{1}{n+1} < \varepsilon$ | `refine ⟨N, fun n hn => ?_⟩` |
| from $n \ge N$ get $n + 1 > \dfrac{1}{\varepsilon}$ | `exact_mod_cast hn` gives `hn'`, then `linarith` gives `hN'` |
| multiply both sides by $\varepsilon (n+1) > 0$, giving $1 < (n+1)\varepsilon$ | `(div_lt_iff₀ hε).mp hN'` |
| hence $\dfrac{1}{n+1} < \varepsilon$, which is the goal | `push_cast`, `rw [sub_zero, abs_of_pos …]`, `rw [div_lt_iff₀ hpos]`, then `nlinarith [hmul]` |

## 4.1.24 Limits Add

With the definition right, theorems become routine. Here is the sum of two convergent sequences:

```lean
theorem TendsTo.add {a b : ℕ → ℝ} {L M : ℝ}
    (ha : TendsTo a L) (hb : TendsTo b M) :
    TendsTo (fun n => a n + b n) (L + M) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : |a n - L| < ε / 2 :=
    hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : |b n - M| < ε / 2 :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  calc
    |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by
      rw [show a n + b n - (L + M) = (a n - L) + (b n - M) from by ring]
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
```

This proof introduces three techniques you will reuse constantly from here on:

- **Halving**: split $\varepsilon$ into $\varepsilon/2 + \varepsilon/2$ so each sequence accounts for half;
- **Taking the larger of the two starting points**: `max N₁ N₂`, so that both inequalities hold at once;
- **The triangle inequality**: `abs_add_le`, which splits the error of a sum into the sum of the errors.

These three moves are the standard vocabulary of analysis proofs. Knowing them cold is worth more than knowing any single theorem. Paper against Lean:

| Paper reasoning | Lean step |
| --- | --- |
| use the convergence of $a$ and of $b$ with tolerance $\varepsilon/2$ | `have hε2 : 0 < ε / 2`, then `ha (ε / 2) hε2` and `hb (ε / 2) hε2`, each giving a starting point |
| take the larger of the two starting points so both inequalities hold at once | `refine ⟨max N₁ N₂, fun n hn => ?_⟩`, passing $n \ge \max(N_1, N_2)$ on with `le_max_left` and `le_max_right` |
| split the error of a sum into the sum of the errors (triangle inequality) | `abs_add_le _ _` |
| add the two halves $\varepsilon/2$ to get $\varepsilon$ | `linarith`, then `ring` to close |

## 4.1.25 The Interface to Mathlib

In Mathlib, convergence is written with filters:

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

For sequences, `Filter.Tendsto a atTop (𝓝 L)` is equivalent to our `TendsTo a L`. The advantage of the filter form is that one definition covers continuity, differentiability, integration, and every other limit concept. The disadvantage is that a beginner cannot see where $\varepsilon$ and $N$ went. **This book builds intuition with $\varepsilon$-$N$ first, so that when you move to Mathlib you will know exactly what sits behind those filters.**

## 4.1.26 Why This Section Comes Last in This Part

Because it uses everything that came before:

| Ingredient | Where it appears |
| --- | --- |
| Definitions and types (Chapter 1.2) | `def TendsTo` |
| Implication and universals (Sections 4.1.1–4.1.7) | `intro ε hε`, `intro n hn` |
| Existentials (Sections 4.1.8–4.1.13) | `refine ⟨N, ...⟩`, `obtain` |
| Rewriting and arithmetic (Chapter 3.1) | `rw`, `linarith`, `nlinarith` |
| Inequalities and absolute value | `abs_add_le`, `div_lt_iff₀` |

If you can write the proofs in Sections 4.1.23 and 4.1.24 on your own, you are ready to read the second half of *Mathematics in Lean* and the analysis directories of Mathlib.

## 4.1.27 Exercises

1. Prove that $a_n = \dfrac{1}{(n+1)^2}$ converges to $0$ (hint: the denominator is larger, so you can bound it by $\dfrac{1}{n+1}$).
2. Prove that `TendsTo` is closed under constant multiples: if $a_n \to L$, then $c \cdot a_n \to cL$.
3. Prove that $a_n = \dfrac{n}{n+1}$ converges to $1$ (hint: first compute $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$).
4. Use `#check` to find the Mathlib theorems for the arithmetic of limits of sequences, and compare their proof ideas with Section 4.1.24.
