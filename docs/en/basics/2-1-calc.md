# 2.1 Calculating and Simplifying

Mathematics has two kinds of "obvious": the kind you compute, and the kind you simplify away. Lean has a separate tool for each. Not knowing which one to reach for is the most common place beginners get stuck.

## 2.1.1 Computing and Proving Are Two Roads

The same proposition can be reached by computing or by proving (Figure 2.1-1):

<figure markdown="span">
  <img src="../assets/figures/f07-calc.svg" alt="Computing a value versus proving a proposition">
  <figcaption>Figure 2.1-1. Evaluating on the left, proving on the right; both roads end at "this proposition holds"</figcaption>
</figure>

The difference:

- **Computation** (`#eval`, `#reduce`) happens in Lean's evaluator, and what you get back is a value;
- **Proof** (tactics) happens in the proof library, and what you get back is a term whose type is the proposition.

`decide` is the bridge between the two: it evaluates a decidable proposition to `true`, then translates that boolean result back into a proof.

## 2.1.2 Things You Can Compute: `#eval` and `#reduce`

```lean
#eval (2 + 3) * 4          -- 20
#eval List.range 5         -- [0, 1, 2, 3, 4]
#eval (Finset.range 5).sum id   -- 10
#reduce 2 + 2              -- 4
```

- `#eval` runs compiled, efficient evaluation, `#reduce` runs term simplification in the kernel, and the former is much faster;
- simple expressions look identical, but push a `Finset.sum` to a thousand and the gap is stark;
- **the point of `#reduce` is that it shows definitional equality**, which is exactly the range where `rfl` works.

Some definitions are not computable — `Real.sqrt` on the reals, or anything that uses the axiom of choice. `#eval` errors out on them, and you have to go through proofs.

## 2.1.3 `decide`: Decidable Propositions

When a proposition's truth can be settled by a finite computation, `decide` gives you the answer directly:

```lean
example : 2 < 3 := by decide
example : Nat.Prime 97 := by decide
example : ¬ Nat.Prime 91 := by decide
```

The prerequisite is a `Decidable` instance for the proposition:

- for finitely checkable statements like `2 < 3` or `Nat.Prime 97`, the instance is generated automatically;
- for something like `∀ n, n + 0 = n`, which quantifies over infinitely many `n`, `decide` is either very slow or simply unavailable;
- the reason is that it would have to enumerate infinitely many natural numbers, and that enumeration cannot finish.

The test is simple: **a proposition `decide` can handle is one that on paper you settle by "plugging in the numbers and seeing".**

## 2.1.4 `norm_num`: Numerical Arithmetic

`norm_num` handles concrete numerical equalities and inequalities, normalizing the goal into a comparison of numbers:

```lean
example : (12345 : ℕ) * 6789 = 83810205 := by norm_num
example : (3 : ℝ) / 4 + 1 / 4 = 1 := by norm_num
example : (2 : ℤ) ^ 10 = 1024 := by norm_num
```

- `norm_num` also handles `Nat.Prime`, factorials, binomial coefficients, and other standard combinatorial quantities;
- the division of labor with `decide`: `decide` enumerates boolean values, while `norm_num` normalizes algebraically;
- on big numbers `norm_num` is usually faster; where modular arithmetic or divisibility is involved, `decide` is the safer choice.

## 2.1.5 `omega`: Linear Arithmetic

`omega` knows only linear arithmetic: addition, subtraction, a constant times a variable, and comparisons. It collects the linear constraints from the hypotheses and the goal, solves them, and hands back a proof term the kernel can check.

```lean
example (a b : ℕ) : a + b - b = a := by omega
example (n : ℕ) (h : n ≥ 3) : n ≥ 2 := by omega
example (a b : ℕ) (h₁ : a ≤ b) (h₂ : b < a) : False := by omega
```

- the three lines are an equality, an inequality, and a pair of contradictory hypotheses, and it takes all three shapes;
- it does not know names like "even" or "odd"; all it sees are linear constraints such as `n = 2 * a`;
- variable times variable, squares, and roots are non-linear, and it refuses them outright — tidy the goal with `rw` first.

Subtraction on `ℕ` truncates, which is the most common place to go wrong:

```lean
example (a b : ℕ) (h : b ≤ a) : a - b + b = a := by omega
```

- this line goes through because `b ≤ a` rules out truncation in `a - b`;
- drop that hypothesis and the goal is false on `ℕ` (when `a < b` the left side is just `b`), so `omega` refuses it;
- moving terms around freely over `ℤ` on paper needs a "there is enough to subtract" hypothesis once it lands on `ℕ`.

## 2.1.6 `simp`: Three Ways to Write It

`simp` rewrites repeatedly with a collection of lemmas (the simp set) until nothing more can be rewritten:

```lean
example (a : ℕ) : a + 0 = a := by simp
example (xs : List ℕ) : xs ++ [] = xs := by simp
```

- `simp` can even simplify `++` on lists, because lemmas like `List.append_nil` are tagged `@[simp]`;
- **it does not "understand" any mathematics; what it can do depends entirely on what is in the simp set**;
- so when it stalls, ask whether the lemma is tagged `@[simp]` at all, instead of rewriting by hand again.

The three forms decide which lemmas are used and what gets rewritten:

| Form | What it does | When to use it |
| --- | --- | --- |
| `simp` | the default set, on goal and hypotheses | final cleanup |
| `simp [l₁, l₂]` | the default set plus these lemmas | one lemma short |
| `simp only [l₁]` | only the listed lemmas | the default set over-simplifies |
| `simp at h` | simplify only hypothesis `h` | tidy the assumptions first |

```lean
example (a b : ℕ) (h : a + 0 + 0 = b) : a = b := by
  simp at h
  exact h

example (a b : ℕ) (h : a = b) : a + 0 = b + 0 := by
  simp [h]

example (a b : ℕ) : a + 0 + b = b + a := by
  simp only [Nat.add_zero, Nat.add_comm]
```

- `simp at h` simplifies the hypothesis only, leaves the goal as it was, and `exact h` then finishes;
- `simp [h]` treats the hypothesis as one more rewrite rule, so once `a` becomes `b` the two sides match;
- `simp only [...]` accepts nothing but the listed lemmas, so the default set cannot slip in an extra step.

!!! tip "Treat simp as a Search Engine"

    When you do not know which lemma to use, write `simp?`. Lean tells you which ones it actually used and prints a copy-pasteable `simp only [...]` version. This is the fastest way to learn the library's naming.

## 2.1.7 `calc`: Writing a Derivation as a Chain

When the proof is a chain of equalities (or inequalities) passed along, `calc` is far clearer than a sequence of `rw` steps:

```lean
example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  calc
    a = b := h₁
    _ = c := h₂
```

- `_` stands for "the right-hand side of the previous line", and Lean lines them up automatically;
- algebraic manipulations over the reals fit into the chain too:

```lean
example (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring

example (x : ℝ) : (x + 1) ^ 2 - 1 = x * (x + 2) := by
  calc
    (x + 1) ^ 2 - 1 = x ^ 2 + 2 * x + 1 - 1 := by ring
    _ = x * (x + 2) := by ring
```

- `ring` handles polynomial identities without caring about specific values;
- `norm_num` handles specific values, and `omega` handles linear integer arithmetic;
- their domains differ, and mixing them up fails.

The paper steps of the two chains sit next to the `calc` lines like this:

| Paper reasoning | Lean step |
| --- | --- |
| from $a = b$ and $b = c$, conclude $a = c$ (transitivity of equality) | two `calc` lines: the first uses `h₁`, the second starts from `_`, the right-hand side of the line above, and uses `h₂` |
| expand $(x + 1)^2$ and cancel the $+1$ against the $-1$ | `by ring` at the end of the first `calc` line |
| then factor $x$ out of $x^2 + 2x$, giving $x(x+2)$ | `by ring` at the end of the second `calc` line |

## 2.1.8 Three Common Traps

1. **`simp` reduces the goal to `True` but does not close it.** Older versions need a following `trivial`; new versions usually close it outright, but if they do not, add `trivial` or `done`.
2. **`simp` over-simplifies.** If `simp` rewrites a hypothesis you still need, take precise control with `simp only [...]`.
3. **`decide` hangs.** With big numbers or nested quantifiers the enumeration explodes; switch to `norm_num` or prove it by hand.

## 2.1.9 Exercises

1. Prove `Nat.Prime 101` with `decide`, then again with `norm_num`, and compare readability.
2. Use `calc` to prove that for every $x : \mathbb{R}$, $(x - 1)(x + 1) = x^2 - 1$.
3. Rewrite `example (a b : ℕ) : a + 0 + b = b + a` with `simp only`, using nothing but `Nat.add_comm` and `Nat.add_zero`.
4. Find an equality that `simp` cannot simplify, and explain which lemma is missing (hint: try `Nat.mul_comm`).

Most of what happens in a mathematical proof is just two moves: substitute a known equality, and apply a known theorem. Lean calls the first `rw` and the second `apply` — Chapter 2.2 drills both until you do them without thinking.
