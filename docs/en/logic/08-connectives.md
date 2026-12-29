# 4.2 Connectives and Sequences

Chapter 4.1 handled one quantifier at a time; this chapter stacks conjunctions, disjunctions, and biconditionals on top of each other, and finishes with the full proof that a sequence converges.

## 4.2.1 The Table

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

## 4.2.2 Conjunction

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

## 4.2.3 Disjunction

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

## 4.2.4 Biconditional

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

    You can `rw [h]` for `h : P ↔ Q` as well: it replaces `P` with `Q` in your goal. That treats an equivalence as a rewrite rule, reusing the rewriting machinery of Chapter 3.2 directly.

## 4.2.5 De Morgan’s Laws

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

## 4.2.6 `tauto`

If a statement is a **tautology of pure propositional logic** (it involves only `∧ ∨ → ¬ ↔` and no actual mathematical content), `tauto` usually finishes it in one step:

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

It knows nothing about quantifiers or arithmetic. **Write the proof by hand first, and try `tauto` only when you get stuck**—leaning on it teaches you nothing, though it is convenient for sweeping up side goals in a large proof.

## 4.2.7 Exercises

1. Prove `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`, then try proving it again with `tauto`.
2. Prove `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`.
3. Prove `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`, and identify which step uses classical logic.
4. Prove `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`. This points in the opposite direction from the De Morgan law in Section 4.2.5; note the difference.

With connectives and quantifiers in place, the first complete analysis proof is within reach: it needs no new tools, only the earlier sections arranged in the right order — definition, intro, witness, arithmetic.

## 4.2.8 The Definition

A sequence of real numbers $(a_n)$ converges to $L$ when, for every tolerance $\varepsilon > 0$, you can find a starting point $N$ such that every term from $N$ onward lies within the $\varepsilon$-neighborhood of $L$. Figure 4.2-1 draws these three steps.

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="The three steps of the ε-N definition of convergence">
  <figcaption>Figure 4.2-1. The three steps of the ε-N definition: fix a tolerance, find a starting point, stay close thereafter</figcaption>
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

## 4.2.9 The Simplest Example: A Constant Sequence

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

## 4.2.10 An Example That Really Computes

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

## 4.2.11 Limits Add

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

## 4.2.12 The Interface to Mathlib

In Mathlib, convergence is written with filters:

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

For sequences, `Filter.Tendsto a atTop (𝓝 L)` is equivalent to our `TendsTo a L`. The advantage of the filter form is that one definition covers continuity, differentiability, integration, and every other limit concept. The disadvantage is that a beginner cannot see where $\varepsilon$ and $N$ went. **This book builds intuition with $\varepsilon$-$N$ first, so that when you move to Mathlib you will know exactly what sits behind those filters.**

## 4.2.13 Why This Section Comes Last in This Part

Because it uses everything that came before:

| Ingredient | Where it appears |
| --- | --- |
| Definitions and types (Chapter 1.2) | `def TendsTo` |
| Implication and universals (Sections 4.1.1–4.1.7) | `intro ε hε`, `intro n hn` |
| Existentials (Sections 4.1.8–4.1.13) | `refine ⟨N, ...⟩`, `obtain` |
| Rewriting and arithmetic (Chapter 3.2) | `rw`, `linarith`, `nlinarith` |
| Inequalities and absolute value | `abs_add_le`, `div_lt_iff₀` |

If you can write the proofs in Sections 4.2.10 and 4.2.11 on your own, you are ready to read the second half of *Mathematics in Lean* and the analysis directories of Mathlib.

## 4.2.14 Exercises

1. Prove that $a_n = \dfrac{1}{(n+1)^2}$ converges to $0$ (hint: the denominator is larger, so you can bound it by $\dfrac{1}{n+1}$).
2. Prove that `TendsTo` is closed under constant multiples: if $a_n \to L$, then $c \cdot a_n \to cL$.
3. Prove that $a_n = \dfrac{n}{n+1}$ converges to $1$ (hint: first compute $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$).
4. Use `#check` to find the Mathlib theorems for the arithmetic of limits of sequences, and compare their proof ideas with Section 4.2.11.
