# 4.4 Sequences and Convergence

<p class="lede">This is the last chapter of the book and the first complete analysis proof. It needs no new tools: just the material of the previous nine chapters, arranged in the right order—definition, intro, witness, arithmetic.</p>

## 4.4.1 The Definition

A sequence of real numbers $(a_n)$ converges to $L$ when, for every tolerance $\varepsilon > 0$, you can find a starting point $N$ such that every term from $N$ onward lies within the $\varepsilon$-neighborhood of $L$.

<figure markdown="span">
  <img src="../assets/figures/f16-converge.svg" alt="The three steps of the ε-N definition of convergence">
  <figcaption>Figure 4.4-1. The three steps of the ε-N definition: fix a tolerance, find a starting point, stay close thereafter</figcaption>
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

## 4.4.2 The Simplest Example: A Constant Sequence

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

The value of this example is not mathematical. It confirms that **every quantifier in the definition has a fixed corresponding move in the proof.**

## 4.4.3 An Example That Really Computes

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

## 4.4.4 Limits Add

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

These three moves are the standard vocabulary of analysis proofs. Knowing them cold is worth more than knowing any single theorem.

## 4.4.5 The Interface to Mathlib

In Mathlib, convergence is written with filters:

```lean
#check Filter.Tendsto   -- Filter.Tendsto : (α → β) → Filter α → Filter β → Prop
```

For sequences, `Filter.Tendsto a atTop (𝓝 L)` is equivalent to our `TendsTo a L`. The advantage of the filter form is that one definition covers continuity, differentiability, integration, and every other limit concept. The disadvantage is that a beginner cannot see where $\varepsilon$ and $N$ went. **This book builds intuition with $\varepsilon$-$N$ first, so that when you move to Mathlib you will know exactly what sits behind those filters.**

## 4.4.6 Why This Chapter Comes Last

Because it uses everything that came before:

| Ingredient | Where it appears |
| --- | --- |
| Definitions and types (Chapter 1.2) | `def TendsTo` |
| Implication and universals (Chapter 4.1) | `intro ε hε`, `intro n hn` |
| Existentials (Chapter 4.2) | `refine ⟨N, ...⟩`, `obtain` |
| Rewriting and arithmetic (Chapters 4 and 5) | `rw`, `linarith`, `nlinarith` |
| Inequalities and absolute value | `abs_add_le`, `div_lt_iff₀` |

If you can write the proofs in 10.3 and 10.4 on your own, you are ready to read the second half of *Mathematics in Lean* and the analysis directories of Mathlib.

## 4.4.7 Exercises

1. Prove that $a_n = \dfrac{1}{(n+1)^2}$ converges to $0$ (hint: the denominator is larger, so you can bound it by $\dfrac{1}{n+1}$).
2. Prove that `TendsTo` is closed under constant multiples: if $a_n \to L$, then $c \cdot a_n \to cL$.
3. Prove that $a_n = \dfrac{n}{n+1}$ converges to $1$ (hint: first compute $\left|\dfrac{n}{n+1} - 1\right| = \dfrac{1}{n+1}$).
4. Use `#check` to find the Mathlib theorems for the arithmetic of limits of sequences, and compare their proof ideas with 10.4.
