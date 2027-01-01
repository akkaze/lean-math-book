# 1.3 Propositions Are Types, and a First Theorem

This chapter does one thing: translate one sentence of paper mathematics, word for word, into a Lean proposition, and then prove it. The translation rests on a single correspondence — propositions are types and proofs are terms. Chapter 1.2 covered terms and types; now we add the proposition layer. The later examples use real numbers, so the file starts with `import Mathlib`; most other chapters need only the core library.

## 1.3.1 Propositions Are Types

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


## 1.3.2 Translating a Sentence into a Proposition

Suppose the paper says:

> For every real number $x$, if $x^2 = 2$ then $x \ne 0$.

Piece by piece:

1. "for every real number $x$" → `∀ x : ℝ,`
2. "if $x^2 = 2$" → `x ^ 2 = 2 →`
3. "then $x \ne 0$" → `x ≠ 0`

Put them together:

```lean
import Mathlib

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


## 1.3.3 A Theorem That Runs

Section 1.2.7 introduced `intro`, `exact`, and `apply` as ways to finish a goal; here we string them into one complete proof and then look at one that needs work.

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

Rewriting is the subject of Chapter 2.2; for now, just get the feel of it. The paper reasoning behind these two theorems reads as:

| Paper reasoning | Lean step |
| --- | --- |
| the sum of two natural numbers does not depend on their order, and that is already known, so quote it | `exact Nat.add_comm a b` |
| from $a = b$, add $1$ to both sides, giving $a + 1 = b + 1$ | `rw [h]`, leaving `b + 1 = b + 1`, which closes automatically |


## 1.3.4 Notational Conventions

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


## 1.3.5 Roadmap
At this point you have the minimal toolkit for every later chapter. The book has twelve parts, and Figure 1.3-1 groups them into four blocks.

<figure markdown="span">
  <img src="../assets/figures/f06-roadmap.svg" alt="Roadmap of the book: Lean basics, proof techniques, Parts III to VII, and Parts VIII to XII">
  <figcaption>Figure 1.3-1　The twelve parts grouped into four blocks: build the base, walk through the mathematics, then enter algebra and analysis</figcaption>
</figure>

The suggested reading is one straight line:

- Computation and rewriting from Part II reappear in every proof in Part III on logic;
- The universal quantifier from Part III reappears in the sets of Part IV and in the convergence proof of Part XI;
- And that convergence proof uses every chapter up to that point.

## 1.3.6 Exercises

1. Translate "for every positive integer $n$ there is a positive integer $m$ with $m > n$" into a Lean proposition, and prove it (hint: `use n + 1`, then `omega`).
2. Use `#check` to find the types of `Nat.mul_comm`, `Nat.add_assoc`, and `Nat.mul_add`, and copy down their full signatures.
3. Write "the function $f : \mathbb{R} \to \mathbb{R}$ is continuous at $x_0$" using `ContinuousAt`, and compare it with the output of `#check ContinuousAt`.
4. Prove `A ∧ B → A` in term style (no `by`), then rewrite it in tactic style and check that the two agree.
