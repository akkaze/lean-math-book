# 3.1 Implication and Universal Quantifiers

The two structures that appear most often in mathematical proofs are “if … then …” and “for every …”. In Lean they are the same thing: a function. This chapter takes both apart until they become reflexes.

## 3.1.1 Implication Is a Function

Read the symbol first: `→` is “implies”, and `P → Q` is spoken “if $P$ then $Q$”. The high-school sentence “if $x > 2$ then $x^2 > 4$” has exactly this shape.

A proof of `P → Q` is a function that takes a proof of `P` as input and returns a proof of `Q`. That explains three rules which otherwise look strange:

- To prove `P → Q`, assume `P` and prove `Q` (`intro`);
- To use `h : P → Q`, apply it to a proof of `P` (`h hp`);
- If the goal happens to be `Q` and you have `h : P → Q`, you can step back and prove `P` instead (`apply h`).

<figure markdown="span">
  <img src="../assets/figures/f10-impl.svg" alt="Introduction and elimination for implication">
  <figcaption>Figure 3.1-1. The two rules of implication: introduction (intro) and elimination (application)</figcaption>
</figure>

The two panels of Figure 3.1-1 are exactly these two directions:

- left, “introduction”: `intro h` turns $P$ into a hypothesis and backs the goal up to $Q$;
- right, “elimination”, first route: `exact h h_p` applies `h` to `h_p` and gives $Q$ outright;
- right, “elimination”, second route: `apply h` turns the goal $Q$ back into $P$, which is then proved on its own.

## 3.1.2 The Trio: `intro`, `apply`, `exact`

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

Here is how to remember the division of labor:

- `intro` adds something to the context, as in `intro hp _` in the third example;
- `apply` pushes the goal back one step, as in the second example, where $Q$ becomes $P$;
- `exact` closes it out, as in the single line `exact h hp` of the first example.

**Every proof of an implication is a sequence of these three moves.**

Notice `intro hp _` in the third example: `_` says “I will not use this hypothesis, and do not name it.” If you name both and use only one, Lean emits an unused variable warning. Correctness is unaffected, but a good proof leaves no such warnings.

## 3.1.3 Chaining Implications

What mathematicians call transitivity is just function composition in Lean:

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R := by
  intro hp
  exact h₂ (h₁ hp)
```

The two lines split the work: `intro hp` **introduces** the implication and turns $P$ into a hypothesis; `h₁ hp` **eliminates** once to get $Q$; wrapping it in `h₂` eliminates a second time to get $R$.

Written with `apply`, the same proof follows the backward direction more closely:

```lean
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (hp : P) : R := by
  apply h₂
  apply h₁
  exact hp
```

The two versions are equivalent. Which one to pick depends on whether you are thinking forward or backward. **Backward is usually faster**, because it starts at the goal, so you always know exactly what you need.

One more example, this time with a negation (`¬` reads “not”, `¬P` is spoken “$P$ does not hold”, and by definition it is `P → False`, so it is an implication as well):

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

## 3.1.4 Universal Quantification Is a Dependent Function

`∀` is read “for all”, and `∀ n : ℕ, P n` is spoken “for every natural number `n`, $P(n)$ holds”.

Two sentences that both say “someone” must be kept apart; they do not say the same thing:

- “every class has someone who passed”: you are given a class first, then you look for a person inside it, and the person may differ from class to class;
- “some class has everyone passing”: one class is fixed first, and every person in it (the weakest one included) passes.

The first wraps “for all” around “there exists”; the second wraps “there exists” around “for all”. The order of the quantifiers is the whole difference.

A proof of `∀ n : ℕ, P n` is a function that, for each `n`, produces a proof of `P n`. The two rules run exactly parallel to implication (Figure 3.1-2):

<figure markdown="span">
  <img src="../assets/figures/f11-forall.svg" alt="Introduction and use of the universal quantifier">
  <figcaption>Figure 3.1-2. The universal quantifier: intro picks an arbitrary element, and application plugs in a concrete value</figcaption>
</figure>

- left, “introduction”: `intro n` takes an arbitrary `n` and backs the goal up to `P n`;
- right, “use”: `h a` applies the universal statement to a concrete `a` and yields `P a`;
- `specialize h a` does the same thing, but replaces `h` in the context by `P a` on the spot.

```lean
example : ∀ n : ℕ, n + 0 = n := by
  intro n
  rfl
```

The `n` you introduce is **arbitrary**: you may assume nothing about its value. That is precisely the mathematician’s “let $n$ be an arbitrary natural number”.

`rfl` closes it because addition on the naturals computes `n + 0` to `n` by definition, so both sides are the same expression. This step is not “obvious”; it is an unfolding of the definition.

To use a universal statement, apply it to a concrete value:

```lean
example (f : ℕ → ℕ) (h : ∀ n, f n = n + 1) : f 3 = 4 := by
  rw [h]
```

This single line does two things:

- `rw [h]` applies `h` to `3` automatically (Lean infers that the instance you need is `h 3`), so `f 3` becomes `3 + 1`;
- the remaining `3 + 1 = 4` is a definitional equality, so the rewrite closes it with `rfl`.

If you want to specialize `h` permanently, use `specialize`:

```lean
example (h : ∀ n : ℕ, n + 0 = n) : 3 + 0 = 3 := by
  specialize h 3
  exact h
```

This step comes with a gain and a loss:

- the gain: `specialize h 3` replaces `h` in the context by `h : 3 + 0 = 3`, which keeps the goal state clean in a long proof;
- the loss: the generality of `h` is gone, and any other value later needs a fresh copy. Think before you do it.

## 3.1.5 Three Common Mistakes

1. **Getting the order of `intro` wrong.** With goal `P → Q → R`, `intro hq hp` gives you `hq : P` and `hp : Q`. Now the names fight your intuition, and everything downstream feels awkward.
2. **Calling `intro` on a goal that is not an implication.** If the goal is `P ∧ Q`, `intro` fails; for a conjunction you want `constructor` (Section 3.3.2).
3. **Confusing `∀ n, P n` with `P n`.** The former is a function; the latter requires a concrete `n` in hand. When you see `unknown identifier`, first check whether you forgot an `intro`.

## 3.1.6 A Complete Example

Putting implication and universal quantification together, here is a small statement about monotonicity: if $\forall n,\ f(n) \le g(n)$, then $f(n) \le g(n) + 1$.

```lean
example (f g : ℕ → ℕ) (h : ∀ n, f n ≤ g n) (n : ℕ) : f n ≤ g n + 1 := by
  have h' : f n ≤ g n := h n
  omega
```

The `∀ n` sits in a hypothesis; specialize it with `h n` and hand the rest to `omega`. `omega` only knows linear arithmetic over the naturals and integers (addition, subtraction, multiplication by constants) and cannot help with division or general multiplication. The shape of this proof is worth memorizing: **first use `have` to pull the one instance you need out of the universal statement, then hand it to the arithmetic tactic.**

| Paper reasoning | Lean step |
| --- | --- |
| the hypothesis is "for every $n$, $f(n) \le g(n)$", a universal statement | it is written `h : ∀ n, f n ≤ g n` |
| take the single instance $n$, giving $f(n) \le g(n)$ | `have h' : f n ≤ g n := h n` |
| from $f(n) \le g(n)$ and $g(n) \le g(n) + 1$, conclude $f(n) \le g(n) + 1$ | `omega` |

## 3.1.7 Exercises

1. Prove `example (P Q : Prop) : (P → Q) → (¬Q → ¬P)`.
2. Prove `example (P : Prop) : P → ¬¬P`, and explain why the converse `¬¬P → P` needs classical logic.
3. Prove `example (f : ℕ → ℕ) (h : ∀ n, f n = n) : f 7 = 7` twice, once with `rw` and once with `specialize`.
4. Use `have` to split the following proof into two steps: `example (f : ℕ → ℕ) (h : ∀ n, f (f n) = n) : ∀ n, f (f (f n)) = f n`.

Implication and universal quantification cover “if … then …” and “for every …”; the two other high-frequency structures in mathematics are existence and negation, and Chapter 3.2 takes them apart as well: supply a witness, or derive a contradiction from a hypothesis.
