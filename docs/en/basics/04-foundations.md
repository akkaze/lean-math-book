# 3.1 Calculating, Rewriting, and Structures

Mathematics has two kinds of "obvious": the kind you compute, and the kind you simplify away. Lean has a separate tool for each. Not knowing which one to reach for is the most common place beginners get stuck.

## 3.1.1 Computing and Proving Are Two Roads

The same proposition can be reached by computing or by proving (Figure 3.1-1):

<figure markdown="span">
  <img src="../assets/figures/f07-calc.svg" alt="Computing a value versus proving a proposition">
  <figcaption>Figure 3.1-1. Evaluating on the left, proving on the right; both roads end at "this proposition holds"</figcaption>
</figure>

The difference:

- **Computation** (`#eval`, `#reduce`) happens in Lean's evaluator, and what you get back is a value;
- **Proof** (tactics) happens in the proof library, and what you get back is a term whose type is the proposition.

`decide` is the bridge between the two: it evaluates a decidable proposition to `true`, then translates that boolean result back into a proof.

## 3.1.2 Things You Can Compute: `#eval` and `#reduce`

```lean
#eval (2 + 3) * 4          -- 20
#eval List.range 5         -- [0, 1, 2, 3, 4]
#eval (Finset.range 5).sum id   -- 10
#reduce 2 + 2              -- 4
```

`#eval` runs compiled, efficient evaluation; `#reduce` runs term simplification in the kernel. For simple expressions they print the same thing, but at scale (say a `Finset.sum` up to a thousand) the difference is stark: `#eval` is much faster. **The point of `#reduce` is that it shows definitional equality, which is exactly the range where `rfl` works.**

Some definitions are not computable — `Real.sqrt` on the reals, or anything that uses the axiom of choice. `#eval` errors out on them, and you have to go through proofs.

## 3.1.3 `decide`: Decidable Propositions

When a proposition's truth can be settled by a finite computation, `decide` gives you the answer directly:

```lean
example : 2 < 3 := by decide
example : Nat.Prime 97 := by decide
example : ¬ Nat.Prime 91 := by decide
```

The prerequisite is a `Decidable` instance for the proposition. For finitely checkable statements like `2 < 3` or `Nat.Prime 97`, the instance is generated automatically; for something like `∀ n, n + 0 = n`, which quantifies over infinitely many `n`, `decide` is either very slow or simply unavailable — it would have to enumerate infinitely many natural numbers.

The test is simple: **a proposition `decide` can handle is one that on paper you settle by "plugging in the numbers and seeing".**

## 3.1.4 `norm_num`: Numerical Arithmetic

`norm_num` handles concrete numerical equalities and inequalities, normalizing the goal into a comparison of numbers:

```lean
example : (12345 : ℕ) * 6789 = 83810205 := by norm_num
example : (3 : ℝ) / 4 + 1 / 4 = 1 := by norm_num
example : (2 : ℤ) ^ 10 = 1024 := by norm_num
```

It also handles `Nat.Prime`, factorials, binomial coefficients, and other standard combinatorial quantities. The division of labor with `decide`: `decide` enumerates boolean values, while `norm_num` normalizes algebraically. On big numbers `norm_num` is usually faster; where modular arithmetic or divisibility is involved, `decide` is less trouble.

## 3.1.5 `simp`: The Workhorse of Simplification

`simp` rewrites the goal repeatedly with a collection of lemmas (the simp set) until nothing more can be rewritten:

```lean
example (a : ℕ) : a + 0 = a := by simp
example (xs : List ℕ) : xs ++ [] = xs := by simp

example (a b : ℕ) : a + b - b = a := by omega
```

The second line deserves a pause: `simp` can even simplify `++` on lists, because lemmas like `List.append_nil` are tagged `@[simp]` in the library. **What `simp` can do depends entirely on what is in the simp set**; it does not "understand" any mathematics.

You can also specify which lemmas to use:

```lean
example (a b : ℕ) : a + 0 + b = b + a := by
  simp [Nat.add_comm]
```

`simp [...]` means "the default set plus these lemmas". Conversely, `simp only [...]` means "only these"; that is useful when debugging, because the default set sometimes simplifies too aggressively.

!!! tip "Treat simp as a Search Engine"

    When you do not know which lemma to use, write `simp?`. Lean tells you which ones it actually used and prints a copy-pasteable `simp only [...]` version. This is the fastest way to learn the library's naming.

## 3.1.6 `calc`: Writing a Derivation as a Chain

When the proof is a chain of equalities (or inequalities) passed along, `calc` is far clearer than a pile of `rw`s:

```lean
example (a b c : ℕ) (h₁ : a = b) (h₂ : b = c) : a = c := by
  calc
    a = b := h₁
    _ = c := h₂
```

`_` stands for "the right-hand side of the previous line", and Lean lines them up automatically. Algebraic manipulations over the reals fit into the chain too:

```lean
example (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring

example (x : ℝ) : (x + 1) ^ 2 - 1 = x * (x + 2) := by
  calc
    (x + 1) ^ 2 - 1 = x ^ 2 + 2 * x + 1 - 1 := by ring
    _ = x * (x + 2) := by ring
```

`ring` handles polynomial identities without caring about specific values; `norm_num` handles specific values; `omega` handles linear integer arithmetic. Their domains differ, and mixing them up fails. The paper steps of the two chains sit next to the `calc` lines like this:

| Paper reasoning | Lean step |
| --- | --- |
| from $a = b$ and $b = c$, conclude $a = c$ (transitivity of equality) | two `calc` lines: the first uses `h₁`, the second starts from `_`, the right-hand side of the line above, and uses `h₂` |
| expand $(x + 1)^2$ and cancel the $+1$ against the $-1$ | `by ring` at the end of the first `calc` line |
| then factor $x$ out of $x^2 + 2x$, giving $x(x+2)$ | `by ring` at the end of the second `calc` line |

## 3.1.7 Three Common Traps

1. **`simp` reduces the goal to `True` but does not close it.** Older versions need a following `trivial`; new versions usually close it outright, but if they do not, add `trivial` or `done`.
2. **`simp` over-simplifies.** If `simp` rewrites a hypothesis you still need, take precise control with `simp only [...]`.
3. **`decide` hangs.** With big numbers or nested quantifiers the enumeration explodes; switch to `norm_num` or prove it by hand.

## 3.1.8 Exercises

1. Prove `Nat.Prime 101` with `decide`, then again with `norm_num`, and compare readability.
2. Use `calc` to prove that for every $x : \mathbb{R}$, $(x - 1)(x + 1) = x^2 - 1$.
3. Rewrite `example (a b : ℕ) : a + 0 + b = b + a` with `simp only`, using nothing but `Nat.add_comm` and `Nat.add_zero`.
4. Find an equality that `simp` cannot simplify, and explain which lemma is missing (hint: try `Nat.mul_comm`).

Most of what happens in a mathematical proof is just two moves: substitute a known equality, and apply a known theorem. Lean calls the first `rw` and the second `apply` — the next few sections drill both until you do them without thinking.

## 3.1.9 Rewriting: Treating an Equality as a Rewrite Rule

An equality $x + 0 = x$ is a "fact" on paper and a "rewrite rule" in Lean (Figure 3.1-2):

<figure markdown="span">
  <img src="../assets/figures/f08-rw.svg" alt="rw replaces x + 0 in the goal with x">
  <figcaption>Figure 3.1-2. What rw really does: replace a subexpression according to an equality</figcaption>
</figure>

```lean
import Mathlib

example (x : ℕ) : x + 0 = x := by
  rw [Nat.add_zero]
```

`rw [Nat.add_zero]` finds the part of the goal that matches `?n + 0`, replaces it with `?n`, and the goal becomes `x = x`, which closes automatically.

Rewriting also works on hypotheses:

```lean
example (a b : ℕ) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h
```

`at h` means "change only hypothesis `h`, leave the goal alone". That use is especially common when you want to tidy up your assumptions first and decide on a route afterward.

## 3.1.10 Direction and Repeated Rewriting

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

Note that by default `rw` rewrites only the **first match**. If the goal contains several `x + 0`, write `rw [Nat.add_zero, Nat.add_zero]`, or just use `simp` and let it rewrite repeatedly.

!!! note "Division of Labor Between rw and simp"

    `rw` is precise, controllable, one step at a time. `simp` is blunt, automatic, and runs until it stalls. When writing proofs you want to maintain, reach for `rw` first, and keep `simp` for the final cleanup.

## 3.1.11 Applying Theorems: `exact` and `apply`

If you happen to hold a term whose type matches exactly, `exact` finishes in one step:

```lean
example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

If the theorem's conclusion is more general than the goal, use `apply` to swap the goal out (Figure 3.1-3):

<figure markdown="span">
  <img src="../assets/figures/f09-apply.svg" alt="apply replaces the goal Q with P">
  <figcaption>Figure 3.1-3. apply backs the goal up from Q to P, and then you take the pieces one at a time</figcaption>
</figure>

```lean
example (P Q : Prop) (h : P → Q) (hp : P) : Q := by
  apply h
  exact hp
```

The rule for `apply` is: **match the theorem's conclusion against the current goal, and turn the theorem's premises into the new goals**. If the theorem has several premises you get several subgoals at once; handle them in bulleted blocks with `·`:

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply le_trans
  · exact h₁
  · exact h₂
```

## 3.1.12 `have` and `show`: Writing a Proof in Paragraphs

Long proofs need intermediate results. `have` declares a local fact, and once declared you must prove it:

```lean
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  have h : a ≤ b := h₁
  exact le_trans h h₂
```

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

## 3.1.13 Automation Tactics: Try First, Read Later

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

These tactics are not universal provers: `linarith` knows nothing about multiplication, `ring` knows nothing about inequalities, `positivity` knows nothing about subtraction. **Classify the goal first, then pick the tactic** — far faster than guessing.

## 3.1.14 A Full Collaboration

In real proofs these tools are mixed together. The following strings rewriting and arithmetic together:

```lean
example (a b : ℝ) (h : a + b = 0) : a = -b := by
  have h' : a = -b := by linarith
  exact h'

example (n : ℕ) (h : n + 1 = 5) : n = 4 := by
  omega
```

The first one really only needs a single `linarith`; the `have` is there to show structure. The second shows what makes `omega` convenient on the naturals — it knows `+ 1` cannot overflow, and it does not choke on subtraction in `ℕ` the way `linarith` does.

Written out line by line, the paper reasoning of these two proofs is:

| Paper reasoning | Lean step |
| --- | --- |
| from $a + b = 0$, move the term across to get $a = -b$ | `have h' : a = -b := by linarith` |
| that intermediate conclusion is exactly the goal, hand it over | `exact h'` |
| from $n + 1 = 5$, subtract $1$ from both sides to get $n = 4$ | `omega` |

## 3.1.15 Exercises

1. Prove `example (a b : ℕ) (h : a = b) : a * 2 = b * 2` with `rw`.
2. Use `apply` to prove that if `a ∣ b` and `b ∣ c` then `a ∣ c` (hint: `dvd_trans`).
3. Rewrite exercise 2 using `have`, naming the intermediate result explicitly, and compare how readable the two versions are.
4. Decide which tactic each of the following needs, then verify:
   `(x : ℝ) (h : x ^ 2 + 1 = 0) : False`, `(n : ℕ) : n % 2 < 2`, `(a b : ℤ) : (a - b) ^ 2 ≥ 0`.

Once rewriting and applying are second nature, it is time to raise the viewpoint: instead of concrete types such as `Nat` or `ℝ`, pack the axioms into a type class and let one theorem hold for every instance at once.

## 3.1.16 Structures: Packing Data Together

You have already met `structure` in Chapter 1.2. It answers "what is this type made of":

```lean
import Mathlib

structure Point where
  x : Int
  y : Int
```

With fields in place, you can define operations on the structure:

```lean
def Point.add (p q : Point) : Point :=
  ⟨p.x + q.x, p.y + q.y⟩

def origin : Point := ⟨0, 0⟩

#eval Point.add ⟨1, 2⟩ ⟨3, 4⟩    -- { x := 4, y := 6 }
```

If you want to write `p + q` directly, register an `Add` instance for `Point`:

```lean
instance : Add Point where
  add := Point.add

#eval (⟨1, 2⟩ : Point) + ⟨3, 4⟩  -- { x := 4, y := 6 }
```

What `instance` does is tell Lean: "whenever you see `+` on `Point`, use this implementation". That is the entry point to the type class mechanism.

## 3.1.17 `variable`: Lifting Parameters to the Front

Writing `(α : Type) [AddMonoid α]` every time gets tedious. Declare it once with `variable`, and it is added automatically from then on:

```lean
variable {α : Type} [AddMonoid α]

example (a : α) : a + 0 = a := add_zero a
```

The difference between the two kinds of brackets is the key:

| Syntax | Meaning | At the call site |
| --- | --- | --- |
| `(a : α)` | explicit argument | must be passed |
| `{α : Type}` | implicit argument | inferred by Lean from context |
| `[AddMonoid α]` | instance argument | filled in automatically by type class synthesis |

So `add_zero a` looks like a single argument, but `α` and `AddMonoid α` are both filled in for you.

## 3.1.18 Type Classes: Packing Axioms Together

Figure 3.1-4 captures the division of labor between structures and type classes:

<figure markdown="span">
  <img src="../assets/figures/f15-struct.svg" alt="Structures contrasted with type classes">
  <figcaption>Figure 3.1-4. A structure answers "what is it made of"; a type class answers "which axioms does it satisfy"</figcaption>
</figure>

`AddMonoid α` packs in these pieces: an addition $+$, a zero $0$, associativity $(a + b) + c = a + (b + c)$, and the identity law $a + 0 = 0 + a = a$. So:

```lean
example (a b : α) : a + 0 + b = a + b := by
  rw [add_zero]
```

This proof holds for `ℕ`, `ℤ`, `ℝ`, and `Point` all at once — as long as each has an `AddMonoid` instance registered. **That is all "generalization" means: swap concrete types for type variables, and concrete properties for type class constraints.**

## 3.1.19 A Stronger Structure: Commutative Monoid

Add a commutativity law $a + b = b + a$ and you get `AddCommMonoid`:

```lean
variable {β : Type} [AddCommMonoid β]

example (a b : β) : a + b = b + a := add_comm a b
```

`ℕ`, `ℤ`, and `ℝ` are all commutative monoids. Note that `add_comm` is **not available** under `AddMonoid` — addition in a general monoid need not commute. **The stronger the constraint, the more theorems you can use**, and that is how you decide which type class to write when reading Mathlib.

## 3.1.20 Groups: One More Axiom for Inverses

A group adds one more thing on top of a monoid: every element has an inverse. The three axioms are associativity $(ab)c = a(bc)$, identity $1a = a1 = a$, and inverse $aa^{-1} = a^{-1}a = 1$ (Figure 3.1-5):

<figure markdown="span">
  <img src="../assets/figures/f17-group.svg" alt="The three group axioms and how they are written in Lean">
  <figcaption>Figure 3.1-5. The three group axioms, and how a single type class captures them in Lean</figcaption>
</figure>

```lean
variable {G : Type} [Group G]

example (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

example (a : G) : a⁻¹⁻¹ = a := inv_inv a
```

Note there is no `[CommGroup G]` here, so the result holds for non-commutative groups too, and the two factors in $(ab)^{-1} = b^{-1}a^{-1}$ must be reversed. With a commutative group you could write $(ab)^{-1} = a^{-1}b^{-1}$.

The first real exercise in group theory is "from $ab = 1$, derive $a = b^{-1}$". Its proof uses nothing but rewriting, which makes it a good test of the rewriting from Section 3.1.9 onwards:

```lean
example (a b : G) (h : a * b = 1) : a = b⁻¹ := by
  calc
    a = a * 1 := by rw [mul_one]
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel]
    _ = (a * b) * b⁻¹ := by rw [mul_assoc]
    _ = 1 * b⁻¹ := by rw [h]
    _ = b⁻¹ := by rw [one_mul]
```

Each step uses exactly one lemma, and the order cannot be shuffled: first replace `1` with `b * b⁻¹`, then reassociate, then use the hypothesis to replace `a * b` with `1`. **The skill of picking a lemma to fit the shape of the goal is what really starts to form in this chapter.**

Written out on paper, the five steps line up with the `calc` lines:

| Paper reasoning | Lean step |
| --- | --- |
| $a = a \cdot 1$: multiplying by the identity changes nothing | `rw [mul_one]` at the end of the first `calc` line |
| $1 = b \cdot b^{-1}$, so replace that $1$ | `rw [mul_inv_cancel]` |
| $a \cdot (b \cdot b^{-1}) = (a \cdot b) \cdot b^{-1}$: regroup by associativity | `rw [mul_assoc]` |
| the hypothesis says $a \cdot b = 1$, so replace the bracketed product by $1$ | `rw [h]` |
| $1 \cdot b^{-1} = b^{-1}$: the identity leaves the element alone | `rw [one_mul]` |

## 3.1.21 Why Organize Things This Way

If you have used a proof assistant without type classes, you know how painful it is to reprove everything for each concrete type. The value of type classes is:

1. **Theorems are proved once.** `mul_inv_rev` is proved once and shared by every group.
2. **Interfaces are stable.** As long as your lemma assumes `[Group G]`, anyone can use it with matrix groups or permutation groups.
3. **Discoverable.** When you write `exact?`, Lean searches the available lemmas using the current type class instances.

The price is that every `#check` shows a pile of bracketed arguments. Once you are used to them, brackets read as "an algebraic structure is needed here", not as noise.

!!! tip "Don't Sink into Group Theory in This Book"

    Group theory is a big course in its own right (normal subgroups, quotient groups, group actions). This book only uses it as **an example of type classes**: being able to write proofs under `[Group G]` and to read `mul_inv_rev` is enough. If you want more depth, Mathlib has a complete `GroupTheory` directory.

## 3.1.22 Exercises

1. Register `Zero` and `Neg` instances for `Point` so that it can take part in `AddCommGroup` (you only need the registration to succeed; axiom proofs may be stubbed with `sorry`, with a note on why).
2. Under `[Group G]`, prove `example (a b : G) (h : a * b = 1) : b = a⁻¹`.
3. Under `[AddCommMonoid β]`, prove `example (a b c : β) : a + b + c = c + b + a`.
4. Explain why `add_comm` cannot be used in a context that only has `[AddMonoid α]`, and give a counterexample (hint: matrix multiplication).
