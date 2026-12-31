# 2.1 From Paper to Lean

The code in the first two chapters lives in plain Lean: no real numbers, no limits, no summation signs. Real mathematics needs Mathlib. This chapter does one thing — it translates a single sentence of paper mathematics, word for word, into a Lean proposition, and explains why each step of the translation is written the way it is.

## 2.1.1 What Mathlib Is

Mathlib is Lean's mathematics library. It covers a vast range, from the natural numbers to algebraic geometry, and all of it is machine-checked. Its size settles one thing: you cannot read it all before you start. You can only look things up on demand — know what a concept is called, which file it lives in, and what name it goes by.

Create a project with Mathlib:

```bash
lake new analysis math
cd analysis
lake update           # fetch the Mathlib sources
lake exe cache get    # fetch precompiled oleans, skip the local rebuild
lake build
```

- `lake exe cache get` is the crucial step: building Mathlib from source takes a long time, while the official precompiled artifacts download in minutes.
- Skip it and go straight to `lake build`, and it looks stuck; it is in fact compiling the whole library locally.
- After that, start every file with `import Mathlib`. The first import is slower (Lean has to pull a large number of compiled files into memory); after that, things run normally.

## 2.1.2 Ask for the Type First, Write the Proof Second

When you meet a new concept, the first step is always `#check`:

```lean
import Mathlib

#check Nat.add_comm     -- Nat.add_comm (n m : ℕ) : n + m = m + n
#check Real.sqrt        -- Real.sqrt : ℝ → ℝ
#check Finset.sum       -- Finset.sum : Finset ?α → (?α → ?β) → ?β
```

- The `?α` and `?β` in the output are undetermined type variables; Lean infers them when you use the lemma.
- `Nat.add_comm`: namespace, dot, module name; `add` is the operation and `comm` is the property.
- `Real.sqrt` puts the type first and the function second; `Finset.sum` puts the object first and the operation second.

Learning these roots pays off far more than memorizing individual names: `_comm`, `_assoc`, `_zero`, `_one`, `_inv`, `_le`, `_lt`, `_mono`, `_subset`.

## 2.1.3 Propositions Are Types

On paper we speak in three layers: the proposition is "the sentence to be proved", the proof is "a piece of reasoning", and the check is "reading it once to see that nothing is missing".

Lean folds these three layers into one:

- a proposition is written as a **type**: `A : Prop` says "`A` is a proposition", and a proposition is itself a type;
- a proof is written as a **term**: `h : A` says "`h` is a proof of `A`", exactly the same shape as `n : ℕ`;
- checking a proof is **type checking**: the compiler only asks "is this term's type that proposition", and never guesses your intent.

The correspondence is called the Curry–Howard correspondence, and its whole content is one table:

| On paper | In Lean | Name in type theory |
| --- | --- | --- |
| proposition $P$ | type `A : Prop` | type |
| proof of $P$ | term `h : A` | term |
| implication $P \to Q$ | `A → B` | function type |
| conjunction $P \wedge Q$ | `A ∧ B` | pair type |
| disjunction $P \vee Q$ | `A ∨ B` | sum type |
| existence $\exists x, P(x)$ | `∃ x, P x` | dependent pair type |
| falsity $\bot$ | `False` | empty type |

This table is **not an analogy, it is literally the same thing**. `A ∧ B` is just notation for the inductive type `And A B`, and `h : A ∧ B` is the same kind of statement as `n : ℕ`; only the type on the right is a proposition in one case and a data type in the other. So Lean has no separate "logic layer" and "data layer" — there is one layer of types.

The shortest example is the identity implication:

```lean
theorem identity (A : Prop) : A → A :=
  fun a => a
```

- The goal `A → A` is a function type, so `fun a => a` is itself a complete proof.
- Here `a` is the hypothesis "assume $A$ holds"; handing `a` back unchanged proves the implication.
- There is no `by` here: the term is the proof, so there is no need to enter tactic mode.

Swapping a conjunction means unpacking the pair and packing it the other way round:

```lean
theorem and_swap (A B : Prop) : A ∧ B → B ∧ A :=
  fun h => ⟨h.2, h.1⟩
```

- `h` is a pair, with left component `h.1 : A` and right component `h.2 : B`.
- `⟨…⟩` is the anonymous way to build a pair; it is the same as `And.intro h.2 h.1`.
- The order inside the angle brackets must match the goal `B ∧ A`; write it the other way and you have merely copied `A ∧ B`.

A proof of a disjunction only says which side holds, so using one forces a case split:

```lean
theorem or_swap (A B : Prop) : A ∨ B → B ∨ A :=
  fun h =>
    match h with
    | Or.inl ha => Or.inr ha
    | Or.inr hb => Or.inl hb
```

- `Or.inl ha` means the left side holds with evidence `ha`; `Or.inr hb` means the right side holds with evidence `hb`.
- Swapping is just flipping the two tags and carrying the evidence across unchanged.
- Both branches must be given: a sum type is not an optional branch, and a missing case is an error.
- The tactic version is the same thing: `cases h with | inl ha => … | inr hb => …`.

Falsity is the empty type, and from it anything follows:

```lean
theorem from_false (A : Prop) (h : False) : A :=
  False.elim h
```

- `False` is a type with no elements, so "holding a proof of `False`" never happens.
- Precisely because it cannot happen, the return type of `False.elim h` is arbitrary; here it is `A`.
- Proof by contradiction rests on this: `¬A` is `A → False`, and once you hold both `h : A` and `hn : ¬A`, the term `hn h` gives `False`.

One natural question remains: if proofs are terms, why does the rest of the book teach tactics?

- The terms above take one or two lines, but a real theorem expands to dozens of nested layers, and nobody writes that by hand.
- The tactics after `by` are scaffolding that writes those terms for you; the end product is still a term.
- So `exact (fun a => a)` and `intro a; exact a` build the same thing; pick whichever reads better.
- Keep this in mind and every later tactic lines up with "which layer of the term it builds".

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

- `≠` is just `¬ (x = 0)`, that is, `x = 0 → False`.
- After `intro x hx` the context holds `x : ℝ` and `hx : x ^ 2 = 2`, and the goal is `x ≠ 0`.
- One more `intro h` gives you `h : x = 0`, with goal `False`.

This peeling, one layer at a time, is exactly how paper prose turns into a goal state. **The translation is not finished in one shot; it reveals itself step by step inside `intro`.** Laid out in two columns, the translation and the proof look like this:

| Paper reasoning | Lean step |
| --- | --- |
| "for every real number $x$" — let $x$ be arbitrary | `intro x` puts $x$ into the context |
| "if $x^2 = 2$" — record it as a hypothesis | `intro hx`, giving `hx : x ^ 2 = 2` |
| "then $x \ne 0$", which is "if $x = 0$ then a contradiction" | `intro h`, turning the goal `x ≠ 0` into `False` |
| substitute $x = 0$ into $x^2 = 2$ | `rw [h] at hx`, so `hx` becomes `0 ^ 2 = 2` |
| but $0^2 = 2$ is false, a contradiction | `norm_num at hx` closes the goal |

## 2.1.5 Notational Conventions

Most Lean symbols have one fixed reading, and mixing them up produces code that looks right and does not compile. The table below keeps only what has already appeared and what you will use every day.

| Syntax | Read as | One-line meaning |
| --- | --- | --- |
| `:` | "has type" | declares a type: `x : ℕ`; it is not an assignment |
| `:=` | "is defined as" | gives the body of a definition or proof: `def two := 2` |
| `=` | "equals" | an equality proposition `n = 2 * k`; it is itself a type |
| `→` | "if … then" or "function" | `P → Q` and `ℕ → ℕ` share one symbol; that is Curry–Howard |
| `∀` | "for all" | `∀ x, P x` is just a dependent function type |
| `∃` | "there exists" | `∃ k, n = 2 * k` packs a witness with its evidence |
| `∧` | "and" | a pair: build with `⟨hp, hq⟩`, unpack with `h.1`, `h.2` |
| `∨` | "or" | a sum type: build with `Or.inl`, `Or.inr`, unpack with `cases` |
| `¬` | "not" | only an abbreviation for `P → False`; nothing new |
| `⟨⟩` | "pack" | anonymous constructor, same as `And.intro`, `Exists.intro` |
| `_` | "you infer it" | `⟨_, hk⟩` lets Lean fill the hole; if it cannot, you get an error |

- The two classic pitfalls: `:` is not an assignment, and neither is `=`; in Lean only `:=` assigns.
- `→` and `¬` are both written as function types, so `intro` works on all of them.

To the right of a colon there can be a data type or a proposition itself. Writing `n : ℕ` says "`n` is a natural number"; writing `h : n = n` says "`h` is a proof of `n = n`". The difference is only whether the right-hand side lives in `Type` or in `Prop`: `ℕ : Type`, and `n = n : Prop`.

Lean nevertheless type-checks both in the same way. That is why one and the same `x : T` serves for programs and for proofs: put data in `T` and it is data, put a proposition in `T` and it is a proposition.

`:=` and `=` are often confused, yet they govern two different things:

- `:=` belongs to **definitions**: it says "the new name on the left is defined to be the value on the right", and the right side has to pass a type check.
- `=` belongs to **propositions**: `n = 2 * k` is a sentence with a truth value and no body.
- Their positions are fixed too: `:=` comes after the whole declaration that ends with a colon, while `=` sits to the right of that colon.

```lean
def two : ℕ := 2          -- colon gives the type, := the body
#check two                -- two : ℕ
theorem self_eq (n : ℕ) : n = n := rfl
```

- In `def two : ℕ := 2` the three parts sit in their places: the name `two`, the type `ℕ`, the body `2`.
- The output `two : ℕ` of `#check two` reads "`two` has type `ℕ`"; a colon is always read "has type".
- In `theorem self_eq … : n = n := rfl` the right of the colon is the proposition `n = n`, and the right of `:=` is its proof `rfl`.

Every connective involves only two things: how to build it and how to use it.

**Conjunction `A ∧ B`**

- Prove it with `⟨ha, hb⟩`, one proof in each slot.
- Use it with `h.1` for the left, `h.2` for the right, or `obtain ⟨ha, hb⟩ := h` to unpack once.

**Disjunction `A ∨ B`**

- Prove it with `Or.inl ha` or `Or.inr hb`: choose a side first, then hand over the evidence.
- Use it with `cases h with | inl ha => … | inr hb => …`; both branches need an answer.

**Implication `A → B`**

- Prove it with `intro ha`, moving the hypothesis into the context, then proving `B`.
- Use it with `f ha`, feeding it a proof of `A`.

**Existence `∃ x, P x`**

- Prove it with `⟨a, ha⟩`: the witness first, the evidence second.
- Use it with `obtain ⟨a, ha⟩ := h`, which takes out witness and evidence together.

- Note the strict symmetry: `∧` and `∃` both pack, `∨` and `→` both introduce; only branching differs.
- So you do not memorize tactics; you first read the shape of the goal.

A minimal example: prove one concrete existential statement.

```lean
theorem four_even : ∃ k : ℕ, 4 = 2 * k :=
  ⟨2, rfl⟩
```

- `⟨2, rfl⟩` is `Exists.intro 2 rfl`: the witness is `2`, the evidence is `4 = 2 * 2`.
- `rfl` suffices because `4` and `2 * 2` evaluate to the same number, which is definitional equality.
- To use it, write `obtain ⟨k, hk⟩ := four_even`; `k` and `hk` arrive together, exactly like "let $k$ satisfy $4 = 2k$".

## 2.1.6 A Theorem That Runs

The theorem below carries one translation and one proof all the way through:

```lean
theorem add_comm_example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

- `theorem` and `def` share exactly the same syntax; `theorem` is simply the conventional way to announce intent.
- The `a` and `b` in `(a b : ℕ)` become arguments, so you need not pass them explicitly at the call site.
- `exact Nat.add_comm a b` shows that **this theorem already exists in the library under exactly this name**, so you hardly have to prove anything yourself.

Now one that takes a little work:

```lean
example (a b : ℕ) (h : a = b) : a + 1 = b + 1 := by
  rw [h]
```

- `rw [h]` replaces `a` with `b` in the goal, so the goal becomes `b + 1 = b + 1`.
- With both sides identical, the goal closes automatically.

Rewriting is the subject of Chapter 3.2; for now, just get the feel of it. The paper reasoning behind these two theorems reads as:

| Paper reasoning | Lean step |
| --- | --- |
| the sum of two natural numbers does not depend on their order, and that is already known, so quote it | `exact Nat.add_comm a b` |
| from $a = b$, add $1$ to both sides, giving $a + 1 = b + 1$ | `rw [h]`, leaving `b + 1 = b + 1`, which closes automatically |

## 2.1.7 sorry: Leaving Gaps Honestly

When writing a large proof, the usual approach is to build the skeleton first and stub out the hard subgoals with `sorry`:

```lean
-- theorem hard_step (n : ℕ) : n + 0 = n := by
--   sorry
```

- Remove the comment markers and Lean accepts the file, but reports a `declaration uses 'sorry'` warning.
- Every `sorry` makes `#print axioms` list a `sorryAx`, which amounts to declaring "this step rests on an unchecked assumption".
- This book requires zero warnings, so the example is commented out; drop the leading `--` locally to try it.

!!! warning "Don't Treat `sorry` as a License to Say Sorry"

    A theorem containing `sorry` cannot be published, and you cannot claim it is "verified". Later in this book, `sorry` occasionally marks steps that go beyond our scope; each of those is explicitly flagged as "omitted here".

## 2.1.8 Roadmap

By now you have the minimal toolkit for every chapter that follows. The chapters ahead belong to different parts, and each part tackles one kind of problem — Figure 2.1-1 shows the division of labor across the first four:

<figure markdown="span">
  <img src="../assets/figures/f06-roadmap.svg" alt="Roadmap of the first four parts">
  <figcaption>Figure 2.1-1. Division of labor across the first four parts: foundations, translation, calculation, logic</figcaption>
</figure>

The recommended way to read is **straight down one vertical line**:

- the computation of Chapter 3.1 gets used in the rewriting of Chapter 3.2 and the type classes of Chapter 3.3;
- the universal quantifiers of Chapter 4.1 reappear in the convergence proof of Chapter 4.4;
- and that convergence proof puts every earlier chapter to work.

## 2.1.9 Exercises

1. Translate "for every positive integer $n$ there is a positive integer $m$ with $m > n$" into a Lean proposition, and prove it (hint: `use n + 1`, then `omega`).
2. Use `#check` to find the types of `Nat.mul_comm`, `Nat.add_assoc`, and `Nat.mul_add`, and copy down their full signatures.
3. Write "the function $f : \mathbb{R} \to \mathbb{R}$ is continuous at $x_0$" using `ContinuousAt`, and compare it with the output of `#check ContinuousAt`.
4. Prove `A ∧ B → A` in term style (no `by`), then rewrite it in tactic style and check that the two agree.
