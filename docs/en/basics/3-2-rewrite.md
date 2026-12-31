# 3.2 Rewriting and Applying

Chapter 3.1 settled the computing half; this chapter takes the other half — substituting a known equality and applying a known theorem.

## 3.2.1 Rewriting: Treating an Equality as a Rewrite Rule

An equality $x + 0 = x$ is a "fact" on paper and a "rewrite rule" in Lean (Figure 3.2-1):

<figure markdown="span">
  <img src="../assets/figures/f08-rw.svg" alt="rw replaces x + 0 in the goal with x">
  <figcaption>Figure 3.2-1. What rw really does: replace a subexpression according to an equality</figcaption>
</figure>

```lean
import Mathlib

example (x : ℕ) : x + 0 = x := by
  rw [Nat.add_zero]
```

- `rw [Nat.add_zero]` finds the part of the goal that matches `?n + 0` and replaces it with `?n`;
- the goal becomes `x = x`, and since both sides are literal, it closes automatically.

Rewriting also works on hypotheses:

```lean
example (a b : ℕ) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h
```

- `at h` means "change only hypothesis `h`, leave the goal alone";
- that use is especially common when you want to tidy up your assumptions first and decide on a route afterward.

## 3.2.2 Direction and Repeated Rewriting

Equalities have a direction. `rw [h]` replaces left with right; `rw [← h]` goes the other way:

```lean
example (a b : ℕ) (h : a = b) : b = a := by
  rw [← h]
```

You can also list several at once, and Lean runs them in order:

```lean
example (a b : ℕ) : a + 0 + b = a + b := by
  rw [Nat.add_zero]
```

- note that by default `rw` rewrites only the **first match**;
- if the goal contains several `x + 0`, write `rw [Nat.add_zero, Nat.add_zero]`, or just use `simp` and let it rewrite repeatedly.

!!! note "Division of Labor Between rw and simp"

    `rw` is precise, controllable, one step at a time. `simp` is blunt, automatic, and runs until it stalls. When writing proofs you want to maintain, reach for `rw` first, and keep `simp` for the final cleanup.

## 3.2.3 Applying Theorems: `exact` and `apply`

If you happen to hold a term whose type matches exactly, `exact` finishes in one step:

```lean
example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

- `Nat.add_comm a b` has exactly the type `a + b = b + a`, identical to the goal;
- so `exact` finishes in one step, with no `apply` and no subgoals to take apart.

If the theorem's conclusion is more general than the goal, use `apply` to swap the goal out (Figure 3.2-2):

<figure markdown="span">
  <img src="../assets/figures/f09-apply.svg" alt="apply replaces the goal Q with P">
  <figcaption>Figure 3.2-2. apply backs the goal up from Q to P, and then you take the pieces one at a time</figcaption>
</figure>

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

- the rule for `apply` is: **match the theorem's conclusion against the current goal, and turn the theorem's premises into the new goals**;
- if the theorem has several premises you get several subgoals at once; handle them in bulleted blocks with `·`:

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply le_trans
  · exact h₁
  · exact h₂
```

- `apply le_trans` turns the goal `a ≤ c` into two premises, `a ≤ b` and `b ≤ c`;
- each `·` opens a block that handles only the subgoal in front of it, the first with `h₁`, the second with `h₂`.

## 3.2.4 `have` and `show`: Writing a Proof in Paragraphs

Long proofs need intermediate results. `have` declares a local fact, and once declared you must prove it:

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  have h : a ≤ b := h₁
  exact le_trans h h₂
```

- `have h : a ≤ b := h₁` declares a local fact, and the right of `:=` must supply its proof;
- once declared, `h` joins the context, and `exact le_trans h h₂` can use it like any hypothesis.

The more common use is "compute the intermediate value first, then plug it in":

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by
  have h' : x = 3 - 1 := by linarith
  linarith
```

`show` works the other way around: it rewrites the goal into a form that is definitionally equal (but stated more clearly), so the next step is easier:

```lean
example (n : ℕ) : n + 0 = n := by
  show n = n
  rfl
```

The paper moves in these two examples line up with the code above:

| Paper reasoning | Lean step |
| --- | --- |
| first compute $x = 3 - 1$ from $x + 1 = 3$ | `have h' : x = 3 - 1 := by linarith` declares a local fact |
| then substitute $3 - 1 = 2$ to get $x = 2$ | a second `linarith` finishes |
| the goal $n + 0 = n$ is definitionally $n = n$, and the latter reads better | `show n = n` restates the goal, then `rfl` closes it |

## 3.2.5 `refine`: Build the Skeleton, Then Fill the Holes

`exact` wants the whole proof delivered at once; `refine` lets you hand over a skeleton and mark the unproven parts with `?_`:

```lean
example (m n : ℕ) (hm : ∃ a, m = 2 * a) : ∃ c, m + n = 2 * c + n := by
  obtain ⟨a, ha⟩ := hm
  refine ⟨a, ?_⟩
  rw [ha]
```

- `⟨a, ?_⟩` hands over the witness first, and `?_` becomes a subgoal of its own;
- what is left to prove is exactly `m + n = 2 * a + n`, and `rw [ha]` makes the two sides identical;
- the witness is yours to guess — the machine will not find it for you: **the conclusion is easy to state, the witness is hard to find**.

You can fill only some components and leave the rest as holes; `?_` is numbered from left to right:

```lean
example (a b : ℕ) (h : a = b) : a = b ∧ b = a := by
  refine ⟨h, ?_⟩
  exact h.symm
```

- both components are laid out at once: the first gets `h` outright, the second keeps a hole that `h.symm` fills;
- where you leave a hole decides which goal each later tactic fills, and a mismatched order reports a type mismatch.

Which one to pick:

- `exact` takes only a term that matches completely, with nothing left over; the `?_` holes are exactly the slack `refine` adds;
- `apply` can only back the goal up to its premises, while `refine` writes the witness and the shape of the constructor straight into the proof;
- `constructor` is the special case that leaves every component as a hole: for `∧` and `↔` it splits the goal by component, which Section 4.3.2 covers systematically, so it is not repeated here.

On `∃`, `constructor` does work, but it turns the witness into a goal of its own, placed after the body goal; so in practice you always write `refine ⟨witness, ?_⟩`.

## 3.2.6 `specialize`: Pinning a Hypothesis Down

When a universally quantified hypothesis has to land on one concrete value, `specialize` pins it right there:

```lean
example (f : ℕ → ℕ) (h : ∀ n, f n = n) : f 3 = 3 := by
  specialize h 3
  exact h
```

- `h : ∀ n, f n = n` says "for every `n`"; `specialize h 3` specialises it to `3`;
- it changes the hypothesis only and leaves the goal alone, so afterwards `h` is the goal itself and `exact h` finishes;
- the price is that the universal version is gone: if you need it again, keep a copy with `have h3 := h 3` first.

Which one to pick:

- if you use it only once, `exact h 3` is shorter and harder to get wrong;
- use `specialize` when you want that concrete fact to stay in the context for later `rw`s or for `linarith`;
- it does not touch the goal, so it cannot replace `apply`; and `apply` only touches the goal, so it cannot replace this.

## 3.2.7 Automation Tactics: Try First, Read Later

Three kinds of goals account for roughly ninety percent of the exercises, and each has a dedicated tactic:

| Goal shape | Tactic | What it does |
| --- | --- | --- |
| linear arithmetic (`+ - *` by constants and inequalities over `ℕ`, `ℤ`, `ℚ`, `ℝ`) | `linarith` | combines the hypotheses linearly to derive a contradiction or the conclusion |
| linear arithmetic over integers/naturals with `%`, `/`, `∣` | `omega` | steadier with divisibility and mod |
| polynomial identities | `ring` | expands both sides into normal form, then compares |
| positivity | `positivity` | squares, absolute values, exponentials, and so on |

```lean
example (x : ℝ) (h : x + 1 = 3) : x = 2 := by linarith

example (x y : ℝ) (h₁ : x ≤ y) (h₂ : y < x) : False := by linarith

example (n : ℕ) (h : n ≥ 3) : n ≥ 2 := by omega

example (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring

example (x : ℝ) : 0 < x ^ 2 + 1 := by positivity
```

- the five lines above follow the table in order: the first two are `linarith`, then `omega`, `ring`, and `positivity`;
- these tactics are not universal provers: `linarith` knows nothing about multiplication, `ring` knows nothing about inequalities, `positivity` knows nothing about subtraction;
- so **classify the goal first, then pick the tactic** — far faster than guessing.

## 3.2.8 A Full Collaboration

In real proofs these tools are mixed together. The following strings rewriting and arithmetic together:

```lean
example (a b : ℝ) (h : a + b = 0) : a = -b := by
  have h' : a = -b := by linarith
  exact h'

example (n : ℕ) (h : n + 1 = 5) : n = 4 := by
  omega
```

- the first one really only needs a single `linarith`; the `have` is there to show structure;
- the second shows what makes `omega` convenient on the naturals: it knows `+ 1` cannot overflow, and it does not choke on subtraction in `ℕ` the way `linarith` does.

Written out line by line, the paper reasoning of these two proofs is:

| Paper reasoning | Lean step |
| --- | --- |
| from $a + b = 0$, move the term across to get $a = -b$ | `have h' : a = -b := by linarith` |
| that intermediate conclusion is exactly the goal, hand it over | `exact h'` |
| from $n + 1 = 5$, subtract $1$ from both sides to get $n = 4$ | `omega` |

## 3.2.9 Exercises

1. Prove `example (a b : ℕ) (h : a = b) : a * 2 = b * 2` with `rw`.
2. Use `apply` to prove that if `a ∣ b` and `b ∣ c` then `a ∣ c` (hint: `dvd_trans`).
3. Rewrite exercise 2 using `have`, naming the intermediate result explicitly, and compare how readable the two versions are.
4. Decide which tactic each of the following needs, then verify:
   `(x : ℝ) (h : x ^ 2 + 1 = 0) : False`, `(n : ℕ) : n % 2 < 2`, `(a b : ℤ) : (a - b) ^ 2 ≥ 0`.

Once rewriting and applying are second nature, it is time to raise the viewpoint: instead of concrete types such as `Nat` or `ℝ`, pack the axioms into a type class and let one theorem hold for every instance at once. Chapter 3.3 is exactly that next level: structures pack the data, type classes pack the axioms.
