# 2.1 From Paper to Lean

The code in the first two chapters lives in plain Lean: no real numbers, no limits, no summation signs. Real mathematics needs Mathlib. This chapter does one thing — it translates a single sentence of paper mathematics, word for word, into a Lean proposition, and explains why each step of the translation is written the way it is.

## 2.1.1 What Mathlib Is

Mathlib is Lean's mathematics library. It covers a vast range, from the natural numbers to algebraic geometry, and all of it is machine-checked. Its size settles one thing: you cannot read it all before you start. You can only look things up on demand — know what a concept is called, which file it lives in, and what name it goes by.

Create a project with Mathlib:

```bash
lake new analysis math
cd analysis
lake update           # fetch the Mathlib sources
lake exe cache get    # download precompiled oleans instead of rebuilding for hours
lake build
```

`lake exe cache get` is the crucial step. Building Mathlib from source takes a very long time, but the official precompiled artifacts for each version download in minutes.

After that, start every file with:

```lean
import Mathlib
```

The first import is slower (Lean has to pull a large number of compiled files into memory); after that, things run normally.

## 2.1.2 Ask for the Type First, Write the Proof Second

When you meet a new concept, the first step is always `#check`:

```lean
import Mathlib

#check Nat.add_comm     -- Nat.add_comm (n m : ℕ) : n + m = m + n
#check Real.sqrt        -- Real.sqrt : ℝ → ℝ
#check Finset.sum       -- Finset.sum : Finset ?α → (?α → ?β) → ?β
```

The `?α` and `?β` in the output are undetermined type variables; Lean infers them when you use the lemma. The names themselves also display Mathlib's naming habits:

- `Nat.add_comm`: namespace, dot, name; `add` is the operation and `comm` is the property;
- `Real.sqrt`: the type first, the function second;
- `Finset.sum`: the object first, the operation second.

Learning these roots pays off far more than memorizing individual names: `_comm`, `_assoc`, `_zero`, `_one`, `_inv`, `_le`, `_lt`, `_mono`, `_subset`.

## 2.1.3 Propositions Are Types

Translating a mathematical statement into Lean is essentially a dictionary swap from logic to types:

| On paper | In Lean | What it means |
| --- | --- | --- |
| if $P$ then $Q$ | `P → Q` | takes a proof of `P`, returns a proof of `Q` |
| for every $x$, $P(x)$ | `∀ x, P x` | gives a proof of `P x` for each `x` |
| there is $x$ with $P(x)$ | `∃ x, P x` | hands you an `x` together with its proof, packed as a pair |
| $P$ and $Q$ | `P ∧ Q` | a pair of proofs |
| $P$ or $Q$ | `P ∨ Q` | a proof of one of the two, tagged with which side it is |
| not $P$ | `¬P`, that is `P → False` | derives a contradiction from `P` |
| $P$ if and only if $Q$ | `P ↔ Q` | a pair of functions, each deriving the other |

This table is the heart of the book. It explains why Chapter 1.2 insisted that every term has a type: **a proof is a term**, and a proposition is that term's type.

The correspondence is called the Curry–Howard correspondence. You do not need to remember the name; you only need to get used to "proving an implication = writing a function".

## 2.1.4 Translating a Sentence into a Proposition

Suppose the paper says:

> For every real number $x$, if $x^2 = 2$ then $x \ne 0$.

Piece by piece:

1. "for every real number $x$" → `∀ x : ℝ,`
2. "if $x^2 = 2$" → `x ^ 2 = 2 →`
3. "then $x \ne 0$" → `x ≠ 0`

Put them together:

```lean
example : ∀ x : ℝ, x ^ 2 = 2 → x ≠ 0 := by
  intro x hx h
  rw [h] at hx
  norm_num at hx
```

There are three steps here:

- `≠` is just `¬ (x = 0)`, that is, `x = 0 → False`;
- after `intro x hx` the context holds `x : ℝ` and `hx : x ^ 2 = 2`, and the goal is `x ≠ 0`;
- one more `intro h` gives you `h : x = 0`, with goal `False`.

This peeling, one layer at a time, is exactly how paper prose turns into a goal state. **The translation is not finished in one shot; it reveals itself step by step inside `intro`.** Laid out in two columns, the translation and the proof look like this:

| Paper reasoning | Lean step |
| --- | --- |
| "for every real number $x$" — let $x$ be arbitrary | `intro x` puts $x$ into the context |
| "if $x^2 = 2$" — record it as a hypothesis | `intro hx`, giving `hx : x ^ 2 = 2` |
| "then $x \ne 0$", which is "if $x = 0$ then a contradiction" | `intro h`, turning the goal `x ≠ 0` into `False` |
| substitute $x = 0$ into $x^2 = 2$ | `rw [h] at hx`, so `hx` becomes `0 ^ 2 = 2` |
| but $0^2 = 2$ is false, a contradiction | `norm_num at hx` closes the goal |

## 2.1.5 A Theorem That Runs

The theorem below carries one translation and one proof all the way through:

```lean
import Mathlib

theorem add_comm_example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

Three details worth noticing:

- `theorem` and `def` share exactly the same syntax; `theorem` is simply the conventional way to announce intent;
- the `a` and `b` in `(a b : ℕ)` become implicit arguments, so you need not pass them explicitly at the call site;
- `exact Nat.add_comm a b` shows that **this theorem already exists in the library under exactly this name**, so you hardly have to prove anything yourself.

Now one that takes a little work:

```lean
example (a b : ℕ) (h : a = b) : a + 1 = b + 1 := by
  rw [h]
```

- `rw [h]` replaces `a` with `b` in the goal (or the other way around), so the goal becomes `b + 1 = b + 1`;
- with both sides identical, the goal closes automatically.

Rewriting is the subject of Chapter 3.2; for now, just get the feel of it.

The paper reasoning behind these two theorems reads as:

| Paper reasoning | Lean step |
| --- | --- |
| the sum of two natural numbers does not depend on their order, and that is already known, so quote it | `exact Nat.add_comm a b` |
| from $a = b$, add $1$ to both sides, giving $a + 1 = b + 1$ | `rw [h]`, leaving `b + 1 = b + 1`, which closes automatically |

## 2.1.6 sorry: Leaving Gaps Honestly

When writing a large proof, the usual approach is to build the skeleton first and stub out the hard subgoals with `sorry`:

```lean
theorem hard_step (n : ℕ) : n + 0 = n := by
  sorry
```

Lean accepts the file, but every `sorry` produces a warning, and `#print axioms hard_step` shows that the theorem depends on `sorryAx`. That means:

- using it to make structural progress is reasonable;
- using it to "pretend the proof is done" is not — the warnings follow you around.

!!! warning "Don't Treat `sorry` as a License to Say Sorry"

    A theorem containing `sorry` cannot be published, and you cannot claim it is "verified". Later in this book, `sorry` occasionally marks steps that go beyond our scope; each of those is explicitly flagged as "omitted here".

## 2.1.7 Roadmap

By now you have the minimal toolkit for every chapter that follows. The chapters ahead belong to different parts, and each part tackles one kind of problem — Figure 2.1-1 shows the division of labor across the first four:

<figure markdown="span">
  <img src="../assets/figures/f06-roadmap.svg" alt="Roadmap of the first four parts">
  <figcaption>Figure 2.1-1. Division of labor across the first four parts: foundations, translation, calculation, logic</figcaption>
</figure>

The recommended way to read is **straight down one vertical line**:

- the computation of Chapter 3.1 gets used in the rewriting of Chapter 3.2 and the type classes of Chapter 3.3;
- the universal quantifiers of Chapter 4.1 reappear in the convergence proof of Chapter 4.4;
- and that convergence proof puts every earlier chapter to work.

## 2.1.8 Exercises

1. Translate "for every positive integer $n$ there is a positive integer $m$ with $m > n$" into a Lean proposition, and prove it (hint: `use n + 1`, then `omega`).
2. Use `#check` to find the types of `Nat.mul_comm`, `Nat.add_assoc`, and `Nat.mul_add`, and copy down their full signatures.
3. Write "the function $f : \mathbb{R} \to \mathbb{R}$ is continuous at $x_0$" using `ContinuousAt`, and compare it with the output of `#check ContinuousAt`.
4. Fill in the blanks of `example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by ...`; try `nlinarith` or `positivity`.
