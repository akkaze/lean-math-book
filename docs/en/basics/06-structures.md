# 3.3 Structures and Generality

Chapter 3.2 drilled how to prove things about concrete types; this chapter swaps concrete types for type variables: pack data into structures, pack axioms into type classes, and let one theorem hold for every instance at once.

## 3.3.1 Structures: Packing Data Together

You have already met `structure` in Chapter 1.2. It answers "what is this type made of":

```lean
import Mathlib

structure Point where
  x : Int
  y : Int
```

- after `structure Point where` each line is one field, its type following the colon;
- two `Int` fields mean that every `Point` is one term built from two integers.

With fields in place, you can define operations on the structure:

```lean
def Point.add (p q : Point) : Point :=
  ⟨p.x + q.x, p.y + q.y⟩

def origin : Point := ⟨0, 0⟩

#eval Point.add ⟨1, 2⟩ ⟨3, 4⟩    -- { x := 4, y := 6 }
```

- `Point.add` uses the anonymous constructor `⟨…, …⟩` to pack the two new coordinates back into a `Point`;
- the two components are added separately, in the order the `structure` declares them, which is why `#eval` gives `{ x := 4, y := 6 }`.

If you want to write `p + q` directly, register an `Add` instance for `Point`:

```lean
instance : Add Point where
  add := Point.add

#eval (⟨1, 2⟩ : Point) + ⟨3, 4⟩  -- { x := 4, y := 6 }
```

- what `instance` does is tell Lean: "whenever you see `+` on `Point`, use this implementation";
- that is the entry point to the type class mechanism: register once, and the `+` notation works for this type.

## 3.3.2 `variable`: Lifting Parameters to the Front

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

## 3.3.3 Type Classes: Packing Axioms Together

Figure 3.3-1 captures the division of labor between structures and type classes:

<figure markdown="span">
  <img src="../assets/figures/f15-struct.svg" alt="Structures contrasted with type classes">
  <figcaption>Figure 3.3-1. A structure answers "what is it made of"; a type class answers "which axioms does it satisfy"</figcaption>
</figure>

`AddMonoid α` packs in these pieces: an addition $+$, a zero $0$, associativity $(a + b) + c = a + (b + c)$, and the identity law $a + 0 = 0 + a = a$. So:

```lean
example (a b : α) : a + 0 + b = a + b := by
  rw [add_zero]
```

- this proof holds for `ℕ`, `ℤ`, `ℝ`, and `Point` all at once, as long as each has an `AddMonoid` instance registered;
- **that is all "generalization" means**: swap concrete types for type variables, and concrete properties for type class constraints.

## 3.3.4 A Stronger Structure: Commutative Monoid

Add a commutativity law $a + b = b + a$ and you get `AddCommMonoid`:

```lean
variable {β : Type} [AddCommMonoid β]

example (a b : β) : a + b = b + a := add_comm a b
```

- `ℕ`, `ℤ`, and `ℝ` are all commutative monoids, so `add_comm` is available for them;
- note that `add_comm` is **not available** under `AddMonoid` — addition in a general monoid need not commute;
- **the stronger the constraint, the more theorems you can use**, and that is how you decide which type class to write when reading Mathlib.

## 3.3.5 Groups: One More Axiom for Inverses

A group adds one more thing on top of a monoid: every element has an inverse. The three axioms are associativity $(ab)c = a(bc)$, identity $1a = a1 = a$, and inverse $aa^{-1} = a^{-1}a = 1$ (Figure 3.3-2):

<figure markdown="span">
  <img src="../assets/figures/f17-group.svg" alt="The three group axioms and how they are written in Lean">
  <figcaption>Figure 3.3-2. The three group axioms, and how a single type class captures them in Lean</figcaption>
</figure>

```lean
variable {G : Type} [Group G]

example (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b

example (a : G) : a⁻¹⁻¹ = a := inv_inv a
```

- both proofs above quote library theorems (`mul_inv_rev`, `inv_inv`) and never build a term by hand;
- there is no `[CommGroup G]` here, so the result holds for non-commutative groups too, and the two factors in $(ab)^{-1} = b^{-1}a^{-1}$ must be reversed; with a commutative group you could write $(ab)^{-1} = a^{-1}b^{-1}$.

The first real exercise in group theory is "from $ab = 1$, derive $a = b^{-1}$". Its proof uses nothing but rewriting, which makes it a good test of the rewriting from Section 3.2.1 onwards:

```lean
example (a b : G) (h : a * b = 1) : a = b⁻¹ := by
  calc
    a = a * 1 := by rw [mul_one]
    _ = a * (b * b⁻¹) := by rw [mul_inv_cancel]
    _ = (a * b) * b⁻¹ := by rw [mul_assoc]
    _ = 1 * b⁻¹ := by rw [h]
    _ = b⁻¹ := by rw [one_mul]
```

- each step uses exactly one lemma, and the order cannot be shuffled: first replace `1` with `b * b⁻¹`, then reassociate, then use the hypothesis to replace `a * b` with `1`;
- **the skill of picking a lemma to fit the shape of the goal is what the rewriting of Chapter 3.2 really builds.**

Written out on paper, the five steps line up with the `calc` lines:

| Paper reasoning | Lean step |
| --- | --- |
| $a = a \cdot 1$: multiplying by the identity changes nothing | `rw [mul_one]` at the end of the first `calc` line |
| $1 = b \cdot b^{-1}$, so replace that $1$ | `rw [mul_inv_cancel]` |
| $a \cdot (b \cdot b^{-1}) = (a \cdot b) \cdot b^{-1}$: regroup by associativity | `rw [mul_assoc]` |
| the hypothesis says $a \cdot b = 1$, so replace the bracketed product by $1$ | `rw [h]` |
| $1 \cdot b^{-1} = b^{-1}$: the identity leaves the element alone | `rw [one_mul]` |

## 3.3.6 Why Organize Things This Way

If you have used a proof assistant without type classes, you know how painful it is to reprove everything for each concrete type. The value of type classes is:

1. **Theorems are proved once.** `mul_inv_rev` is proved once and shared by every group.
2. **Interfaces are stable.** As long as your lemma assumes `[Group G]`, anyone can use it with matrix groups or permutation groups.
3. **Discoverable.** When you write `exact?`, Lean searches the available lemmas using the current type class instances.

The price is that every `#check` shows a pile of bracketed arguments. Once you are used to them, brackets read as "an algebraic structure is needed here", not as noise.

!!! tip "Don't Sink into Group Theory in This Book"

    Group theory is a big course in its own right (normal subgroups, quotient groups, group actions). This book only uses it as **an example of type classes**: being able to write proofs under `[Group G]` and to read `mul_inv_rev` is enough. If you want more depth, Mathlib has a complete `GroupTheory` directory.

## 3.3.7 Exercises

1. Register `Zero` and `Neg` instances for `Point` so that it can take part in `AddCommGroup` (you only need the registration to succeed; axiom proofs may be stubbed with `sorry`, with a note on why).
2. Under `[Group G]`, prove `example (a b : G) (h : a * b = 1) : b = a⁻¹`.
3. Under `[AddCommMonoid β]`, prove `example (a b c : β) : a + b + c = c + b + a`.
4. Explain why `add_comm` cannot be used in a context that only has `[AddMonoid α]`, and give a counterexample (hint: matrix multiplication).
