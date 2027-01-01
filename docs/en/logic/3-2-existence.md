# 3.2 Existence and Negation

Chapter 3.1 reduced “if … then …” and “for every …” to functions; this chapter handles the other two structures that show up everywhere: existence and negation.

An existential statement asks you to exhibit a concrete object; a negated statement asks you to derive a contradiction from a hypothesis. They look different, but they share one skeleton: supply a witness, or destroy a hypothesis.

## 3.2.1 Proving an Existential: Supply a Witness

`∃` is read “there exists”, and `∃ n, P n` is spoken “there is an `n` with $P(n)$”.

Compare the sentences from Section 3.1.4: “some class has everyone passing” says “there is a class such that everyone in it passes”. To prove such a statement, saying “one surely exists” is not a proof; you must name the class.

To prove `∃ n, P n` there is only one way: produce a concrete `n` and then prove `P n` (Figure 3.2-1):

<figure markdown="span">
  <img src="../assets/figures/f12-exists.svg" alt="Introduction and use of the existential quantifier">
  <figcaption>Figure 3.2-1. To prove an existential, supply a witness; to use one, extract the witness</figcaption>
</figure>

- left, “prove”: starting from the goal `∃ n, P n`, `use 6` supplies the witness and the goal becomes `6 > 5`;
- right, “use”: a hypothesis `h : ∃ n, P n` is split by `obtain` into a witness and its property.

```lean
example : ∃ n : ℕ, n > 5 := by
  use 6
  norm_num
```

After `use`, the goal changes from `∃ n, n > 5` to `6 > 5`; `norm_num` does that purely numeric comparison and closes the goal. You can also build the pair directly:

```lean
example : ∃ n : ℕ, n ^ 2 = 49 := ⟨7, by norm_num⟩
```

- the two are equivalent: `use` goes step by step, `⟨7, by norm_num⟩` does it in one shot;
- `⟨7, by norm_num⟩` reveals the nature of the existential type: it is a **dependent pair**, whose first component is the witness and whose second component is a proof about that witness.

A witness need not be a literal; it can be computed:

```lean
example (a : ℕ) : ∃ n : ℕ, n > a := by
  use a + 1
  omega
```

- `use a + 1`: `use` substitutes the witness into the goal, leaving `a + 1 > a`;
- `omega`: the remaining goal `a + 1 > a` is pure arithmetic, so hand it over.

## 3.2.2 Using an Existential: `obtain` and `rcases`

When a hypothesis reads `h : ∃ n, P n`, you can split it into two parts with `obtain`:

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by omega⟩
```

- after `obtain ⟨n, hn⟩ := h`, the context gains `n : ℕ` and `hn : n > 100`;
- the original `h` is gone, so from now on only `n` and `hn` are available;
- `rcases h with ⟨n, hn⟩` does the same thing with different syntax.

```lean
example (h : ∃ n : ℕ, n > 100) : ∃ m : ℕ, m > 50 := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, by omega⟩
```

The two are interchangeable; by convention:

- **`obtain` reads like “take out”**, and is the most natural when you unpack one hypothesis;
- **`rcases` is more compact when you have several hypotheses to unpack** (`rcases h₁ with ⟨a, ha⟩; rcases h₂ with ⟨b, hb⟩` can be merged onto one line).

## 3.2.3 Negation Is an Implication

`¬P` is nothing new. It is notation for `P → False` (Figure 3.2-2):

<figure markdown="span">
  <img src="../assets/figures/f13-neg.svg" alt="The definition of negation and its two uses">
  <figcaption>Figure 3.2-2. ¬P unfolds to P → ⊥: proving it means assuming P, using it means supplying P</figcaption>
</figure>

- top: `¬P` is just `P → False`; the symbol changes, the rules do not;
- lower left, “prove”: `intro h` puts `P` into the context and the goal becomes `False`;
- lower right, “use”: hand the proof of `P` to it, get `False`, then finish with `exfalso`.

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

## 3.2.4 `exfalso` and Proof by Contradiction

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

Each of the three moves matches one rule:

- `intro h`: implication introduction; `¬¬P` enters the context;
- `by_contra hp`: assume `¬P` and replace the goal $P$ by `False`;
- `exact h hp`: apply `h` to `hp`, which yields exactly `False`, and the goal closes.

!!! warning "Proof by Contradiction Is Not Free"

    `by_contra` requires classical logic (`Classical`), which is available by default in Mathlib. In an intuitionistic setting, however, `¬¬P → P` does not hold. If you catch yourself reaching for `by_contra` over and over, stop and ask whether you have the proposition backwards. Many problems that seem to “need” contradiction are shorter with a plain `intro`.

## 3.2.5 Putting the Three Together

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

## 3.2.6 Exercises

1. Prove `example : ∃ n : ℕ, n ^ 2 + n = 6` (hint: `use 2`).
2. Prove `example : ¬ ∃ n : ℕ, n ^ 2 = 2` (hint: `obtain` first, then split into the even and odd cases for `n`; use `nlinarith` for the arithmetic).
3. Prove `example (P : Prop) : ¬(P ∧ ¬P)`.
4. Prove `example (P Q : Prop) (h : P → Q) (hnq : ¬Q) : ¬P`, and show that it is the same statement as the contrapositive in Section 3.1.3.

The connectives of the preceding sections came one layer deep: a single implication, a single universal. Real statements usually nest several connectives, and Chapter 3.3 lists how to introduce and eliminate each of them at once.
