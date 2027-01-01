# 3.3 Connectives

Chapters 3.1 and 3.2 handled one quantifier at a time; this chapter stacks conjunctions, disjunctions, and biconditionals on top of each other.

## 3.3.1 The Table

Read the symbols first: $\land$ is “and”, $\lor$ is “or”, $\leftrightarrow$ is “if and only if”, and $\bot$ is “false”. One high-school sentence for each:

- $2 < x \land x < 5$ says “$x$ is bigger than $2$ **and** smaller than $5$”; both conditions must hold;
- $x < 2 \lor x > 5$ says “$x$ is less than $2$ **or** bigger than $5$”; one side is enough;
- $x^2 = 4 \leftrightarrow (x = 2 \lor x = -2)$ says the two sides are **true together or false together**, and either direction can be used.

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

## 3.3.2 Conjunction

Proving `P ∧ Q` means packaging two proofs:

```lean
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  constructor
  · exact hp
  · exact hq
```

- `⟨hp, hq⟩` is the constructor written out; one line and you are done. The angle brackets read “pack up”: the two proofs go in, in order;
- the `constructor` version splits the goal into two subgoals, each filled with `·`.

Using one means taking a component:

```lean
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩

example (P Q : Prop) (h : P ∧ Q) : P := h.1
```

- `h.1` and `h.2` are the idiomatic forms, taking a component directly;
- `cases h with | intro hp hq => ...` also works, but with only two components there is no reason to bother.

## 3.3.3 Disjunction

To prove `P ∨ Q` you must say which side holds:

```lean
example (P Q : Prop) (hp : P) : P ∨ Q := Or.inl hp

example (P Q : Prop) (hq : Q) : P ∨ Q := Or.inr hq
```

In `Or.inl` the `inl` means “in left”, and `inr` means “in right”; keep the names straight and the branches stay straight too.

To use `P ∨ Q` you must **split into two cases**, because you do not yet know which side holds:

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
```

The `|` in `rcases h with hp | hq` marks the branches, but the two directions are easy to get backwards:

- the left branch receives `hp : P` (the `Or.inl` side), the right branch receives `hq : Q`;
- here the conclusion is the reversed `Q ∨ P`, so the left branch needs `Or.inr` and the right branch needs `Or.inl`; do not copy the left-to-right order of the hypothesis.

The full form with `cases` is:

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
```

The two are equivalent. **Whenever a disjunction appears in the goal, ask whether case analysis is coming; whenever one appears in a hypothesis, you almost certainly want `rcases`.**

## 3.3.4 Biconditional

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

    You can `rw [h]` for `h : P ↔ Q` as well: it replaces `P` with `Q` in your goal. That treats an equivalence as a rewrite rule, reusing the rewriting machinery of Chapter 2.2 directly.

## 3.3.5 De Morgan’s Laws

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

- `intro h` first turns `¬(P ∨ Q)` into a hypothesis;
- `constructor` splits the conjunctive goal into the two goals `¬P` and `¬Q`;
- each goal only needs one `intro`, after which the result of `Or.inl` or `Or.inr` is handed to `h`.

The converse needs a proof of its own. The goal `¬(P ∨ Q)` unfolds to `P ∨ Q → False`, so once `rintro` has put both ingredients into the context, the remaining goal is `False`:

```lean
example (P Q : Prop) : ¬P ∧ ¬Q → ¬(P ∨ Q) := by
  rintro ⟨hnp, hnq⟩ hpq
  rcases hpq with hp | hq
  · exact hnp hp
  · exact hnq hq
```

`rintro` merges `intro` and `rcases`:

- it unpacks the conjunctive hypothesis `⟨hnp, hnq⟩`, giving both negations at once;
- it then splits the disjunction `hpq` into branches, each clashing with its own negation.

**In intricate logic proofs, `rintro` removes a great deal of boilerplate.**

The paper reasoning of the two directions of De Morgan's law maps onto these moves:

| Paper reasoning | Lean step |
| --- | --- |
| suppose "neither $P$ nor $Q$ holds"; show "not $P$ and not $Q$" | `intro h`, then `constructor` to split into two goals |
| if $P$ held, it would clash with "$P$ or $Q$" | `intro hp`, then `exact h (Or.inl hp)` |
| if $Q$ held, the same clash | `intro hq`, then `exact h (Or.inr hq)` |
| the other direction: assume neither holds, and also assume "$P$ or $Q$" | `rintro ⟨hnp, hnq⟩ hpq`, unpacking the conjunction and introducing the disjunction at once |
| split into two cases, each clashing with its own negation | `rcases` splits `hpq` into two branches, then `exact hnp hp` and `exact hnq hq` |

## 3.3.6 `tauto`

If a statement is a **tautology of pure propositional logic** (it involves only `∧ ∨ → ¬ ↔` and no actual mathematical content), `tauto` usually finishes it in one step:

```lean
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by tauto

example (P : Prop) : ¬(P ∧ ¬P) := by tauto
```

- it knows nothing about quantifiers or arithmetic, only `∧ ∨ → ¬ ↔`;
- **write the proof by hand first, and try `tauto` only when you get stuck**—leaning on it teaches you nothing;
- it is nevertheless convenient for sweeping up side goals in a large proof.

## 3.3.7 Exercises

1. Prove `example (P Q : Prop) : P ∧ Q ↔ Q ∧ P`, then try proving it again with `tauto`.
2. Prove `example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)`.
3. Prove `example (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)`, and identify which step uses classical logic.
4. Prove `example (P Q : Prop) : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)`. This points in the opposite direction from the De Morgan law in Section 3.3.5; note the difference.

With connectives and quantifiers in place, the first complete analysis proof is within reach: it needs no new tools, only the earlier sections arranged in the right order — definition, intro, witness, arithmetic. Chapter 3.4 puts those four ingredients together into the ε-N convergence proof.
