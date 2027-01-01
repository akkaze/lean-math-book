# 8.2 Rings and Fields

Section 8.1 looked at a single operation: multiplication, unit, inverse. A ring adds the second operation, addition, and glues the two together with distributivity; a field is a commutative ring with one more axiom, "every nonzero element is invertible". Groups, rings and fields stack into three layers, with the additive group always at the bottom.

This chapter carries on inside the `AlgebraToy` namespace of 8.1: the `Ring`, `Ideal` and `Field` below all live in the same `namespace AlgebraToy`, the additive half of `structure Ring` is the group axioms of 8.1.1 rewritten additively plus one commutativity axiom, and the closing `end AlgebraToy` still lands at the end. So the code only compiles when the blocks of 8.1 are concatenated before those of 8.2.

The toolchain is unchanged: `Ring`, `Ideal` and `Field` are all absent from the core library (measured: `unknown identifier`), so the structures and predicates are hand-written again, and quotient rings and field extensions stay on paper.

Three points to remember:

- a ring is an additive abelian group plus a multiplicative monoid plus distributivity;
- an ideal is an additive subgroup absorbing multiplication on both sides, and quotient multiplication is well defined only because of it;
- a field is a commutative ring in which every nonzero element is invertible, and $\mathbb{Q}(\sqrt2)$ is the smallest field extension.

## 8.2.1 Rings and Commutative Rings

The most familiar example is the integers: addition, subtraction and multiplication are all closed, while division need not be ($1 \div 2$ is not an integer). A ring takes that property—addition, subtraction and multiplication all stay inside—and writes it down as rules.

Once groups are in place, a ring is just an additive group with a multiplication stacked on top, and distributivity $a(b+c) = ab + ac$, $(a+b)c = ac + bc$ glues the two operations together.

**A commutative ring is a ring whose multiplication also commutes.** Integers satisfy $3 \times 4 = 4 \times 3$, but $2\times2$ matrices generally have $AB \ne BA$, so matrix rings stop at the layer "ring" and never reach "commutative ring".

Lean splits this bundle into the layers `AddCommGroup`, `Monoid`, `Distrib` and `Ring`, so a proof has to know which layer a lemma belongs to. This chapter does not split it: one structure holds five data fields and ten axioms.

```lean
-- A ring: additive abelian group plus monoid, glued by distributivity
structure Ring (R : Type) where
  add : R → R → R
  zero : R
  neg : R → R
  mul : R → R → R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

-- The ring of integers: + and * as the operations
def intRing : Ring Int where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
```

- five additive axioms, three multiplicative ones, two distributive ones: ten in total, and `intRing` supplies each of them;
- `neg_add` is `Int.add_left_neg`, that is $(-a) + a = 0$, so name and direction line up;
- a commutative ring adds $ab = ba$, which `Int` also satisfies; this chapter adds that field only in `Field` (8.2.3), so the hierarchy shows through;
- matrix rings are not commutative, so they are rings and nothing more—which is exactly what the name "commutative ring" is for.

The first identity derived from the axioms is that zero times anything is zero, and on paper it takes three lines:

$$
0a + 0a = (0+0)a = 0a = 0a + 0 \ \Longrightarrow\ 0a = 0
$$

The middle steps are `add_mul`, `zero_add` and `add_zero`, and the last step removes $0a$ from both sides, which is the additive version of the cancellation law from 8.1.1. The Lean proof matches `mul_left_cancel` line for line, with `inv_mul` replaced by `neg_add`.

Set the additive cancellation law aside first, and $0a = 0$ is only three steps away.

```lean
namespace Ring

-- Additive cancellation: add -a to both sides
theorem add_left_cancel {R : Type} (r : Ring R) {a b c : R}
    (h : r.add a b = r.add a c) : b = c := by
  calc
    b = r.add r.zero b := by rw [r.zero_add]
    _ = r.add (r.add (r.neg a) a) b := by rw [r.neg_add]
    _ = r.add (r.neg a) (r.add a b) := by rw [r.add_assoc]
    _ = r.add (r.neg a) (r.add a c) := by rw [h]
    _ = r.add (r.add (r.neg a) a) c := by rw [← r.add_assoc]
    _ = r.add r.zero c := by rw [r.neg_add]
    _ = c := by rw [r.zero_add]

-- Zero times anything: 0a + 0a equals 0a + 0, then cancel the left 0a
theorem zero_mul {R : Type} (r : Ring R) (a : R) :
    r.mul r.zero a = r.zero := by
  have h : r.add (r.mul r.zero a) (r.mul r.zero a)
      = r.add (r.mul r.zero a) r.zero := by
    rw [← r.add_mul, r.zero_add, r.add_zero]
  exact r.add_left_cancel h

end Ring
```

- `namespace Ring` works like `namespace Group` in 8.1.1: the theorem lands under `AlgebraToy.Ring` and cannot clash with the additive lemmas of `Int.*`;
- the seven lines of `calc` match the chain in 8.1.1 line by line, with $a^{-1}$ replaced by $-a$ and `inv_mul` by `neg_add`; commutativity of addition is never used;
- `← r.add_mul` in `zero_mul` folds `add (mul 0 a) (mul 0 a)` back into `mul (add 0 0) a`, after which `zero_add` and `add_zero` close one side each;
- both sides of `h` carry `mul 0 a`, and only cancelling it lands the conclusion: the hypothesis shape of `add_left_cancel` is exactly "the same $a$ added on both sides".

| On paper | Lean tactic |
| --- | --- |
| A ring is an additive abelian group plus a monoid plus distributivity | `structure Ring`, fifteen fields |
| $\mathbb{Z}$ with $+$ and $*$ is a ring | `intRing`, axioms taken from `Int.*` |
| A commutative ring adds $ab = ba$ | written as `mul_comm`, added only in 8.2.3 |
| $0a + 0a = (0+0)a$ | `add_mul` |
| $0a = 0a + 0$ | `add_zero` |
| $0a = 0$ | `zero_mul`, finished by `add_left_cancel` |

## 8.2.2 Ideals and Quotient Rings

The computable example is the even numbers: even plus even is even, the negative of an even number is even, and an even number times any integer is still even—that last one, absorption, is the point of an ideal.

**An ideal is an additive subgroup that absorbs multiplication.** Absorption is what lets the whole subgroup be quotiented into a single zero element, so that quotient multiplication no longer depends on the representative.

A ring cannot be quotiented by an arbitrary subring: you must quotient by an additive subgroup that absorbs multiplication, that is, by an ideal: $I$ is an additive subgroup, and $a \in I$ forces $ax \in I$ and $xa \in I$. The first part gives $R/I$ its addition, the second keeps multiplication well defined on the quotient.

```lean
-- An ideal: additive subgroup, absorbing multiplication
def Ideal {R : Type} (r : Ring R) (I : R → Prop) : Prop :=
  I r.zero ∧
    (∀ a b, I a → I b → I (r.add a b)) ∧
    (∀ a, I a → I (r.neg a)) ∧
    (∀ a x, I a → I (r.mul a x)) ∧
    ∀ a x, I a → I (r.mul x a)

-- The even integers form an ideal
def evenIdeal : Int → Prop := fun n => ∃ k, n = 2 * k

theorem evenIdeal_isIdeal : Ideal intRing evenIdeal := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [hi, hj]
    show 2 * i + 2 * j = 2 * (i + j)
    rw [← Int.mul_add]
  · intro a ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    rw [hi]
    show -(2 * i) = 2 * -i
    rw [Int.mul_neg]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show 2 * i * x = 2 * (i * x)
    rw [Int.mul_assoc]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show x * (2 * i) = 2 * (i * x)
    rw [Int.mul_comm x (2 * i), Int.mul_assoc]
```

- the five components each do one job: contain zero, closed under addition, closed under negation, left absorption, right absorption; the last two coincide in a commutative ring and are both needed otherwise;
- the `show` line is there to turn `intRing.add` into `+`: a structure field does not become familiar notation in the goal, and `rw` matches shapes literally;
- each closure needs a witness: $i+j$ for addition, $-i$ for negation, $ix$ for multiplication, and right absorption needs one extra `Int.mul_comm`.

Why multiplication on a quotient is well defined is the real point of the section. Changing representatives changes the product by at most three terms:

$$
(a + i)(b + j) = ab + (aj + ib + ij)
$$

$aj$ and $ib$ fall into $I$ by absorption, and $ij$ falls into $I$ because $I$ is itself closed under multiplication, so all three terms stay in $I$ and the coset does not move. Quotient by a subring without absorption and those three terms fall outside $I$, the coset of the product depends on the representatives, and multiplication has no definition.

Each of the three terms has its own clause; line them up:

| Term | Why it lies in $I$ |
| --- | --- |
| $aj$ | right absorption: $j \in I$, $a$ arbitrary |
| $ib$ | left absorption: $i \in I$, $b$ arbitrary |
| $ij$ | left absorption again, with $x = j$ |

The third row is not a new axiom: closure of $I$ under multiplication follows from left absorption with $x = j$, so `Ideal` needs no extra field for it.

Why both sides are needed is now clear: keep only left absorption and $aj$ falls outside $I$; keep only right absorption and $ib$ falls outside $I$. Close both gaps and the coset of the product is determined—this is the watershed that says multiplication in a ring need not commute, so an ideal must absorb on both sides.

First, what $\mathbb{Q}[x]$ is: all polynomials with rational coefficients, such as $1$, $x$, and $x^2/2 + 3$, added and multiplied as polynomials; $x$ is a formal symbol, not a value to substitute. Keeping only the constant terms gives a copy of $\mathbb{Q}$, which looks like a subring.

A counterexample shows why a subring will not do: the constant field $\mathbb{Q}$ inside $\mathbb{Q}[x]$ is a subring but absorbs nothing, since $x \cdot 1 = x \notin \mathbb{Q}$; so $\mathbb{Q}[x]/\mathbb{Q}$ cannot even define multiplication.

**A quotient ring is obtained by quotienting the ideal into a new zero element.** Two elements that differ by an element of the ideal count as one point—that is exactly "taking cosets".

Kernels and ideals correspond one to one: the kernel $\{x \mid \varphi(x) = 0\}$ of a ring homomorphism is an ideal, and conversely every ideal $I$ is the kernel of the quotient map $R \to R/I$. This is the ring version of the diagram in 8.1.3, with "normal subgroup" replaced by "ideal".

<figure markdown="span">
  <img src="../assets/figures/f31-quotient-ring.svg" alt="The left box is the ring R with the ideal I shaded inside; an arrow quotients by I; the right box is R/I, where I collapses to a single point, the zero element">
  <figcaption>Figure 8.2-1　The quotient ring collapses the ideal to a point: I inside R becomes the zero element of R/I</figcaption>
</figure>

- The left box is the whole ring $R$, the shaded block is the ideal $I$, and the rest consists of the other cosets of $I$.
- The right box is the quotient ring $R/I$; the arrow takes cosets, so the coset $I$ itself lands on the zero element $0$.
- This is the ring version of the first isomorphism diagram in 8.1.3, with normal subgroups replaced by ideals.

| On paper | Lean tactic |
| --- | --- |
| An ideal is an additive subgroup plus absorption | `def Ideal`, five components |
| The even numbers form an ideal | `evenIdeal := fun n => ∃ k, n = 2 * k` |
| Closed under addition | witness $i+j$, `← Int.mul_add` |
| Absorbs multiplication | witness $ix$, right absorption adds `Int.mul_comm` |
| $aj$, $ib$, $ij$ all lie in $I$ | absorption used three times, paper only |
| Quotient multiplication is well defined | on paper only: needs quotient types |

## 8.2.3 Fields and Field Extensions

A set where all four operations work is called a field: in the rationals, $+$, $-$, $\times$ and $\div$ (by a nonzero number) never leave the set. Integers do not qualify, since $1 \div 2$ falls outside, so $\mathbb{Z}$ is only a ring.

A field is a commutative ring in which every nonzero element is invertible, two axioms beyond a ring: commutative multiplication, and inverses for nonzero elements $a \ne 0 \Rightarrow a^{-1}a = 1$. Commutativity gets a field of its own, because it is the only thing separating "commutative ring" from "ring".

```lean
-- A field: commutative ring, nonzero elements invertible
structure Field (F : Type) extends Ring F where
  mul_comm : ∀ a b, mul a b = mul b a
  inv : F → F
  inv_mul_cancel : ∀ a, ¬ a = zero → mul (inv a) a = one

-- The field of rational numbers
def ratField : Field Rat where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  neg_add := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_add := Rat.mul_add
  add_mul := Rat.add_mul
  mul_comm := Rat.mul_comm
  inv := fun a => a⁻¹
  inv_mul_cancel := Rat.inv_mul_cancel

namespace Field

-- In a field, multiplication cancels too
theorem mul_inv_cancel {F : Type} (f : Field F) {a : F}
    (h : ¬ a = f.zero) : f.mul a (f.inv a) = f.one := by
  rw [f.mul_comm, f.inv_mul_cancel a h]

end Field

end AlgebraToy
```

- `extends Ring F` lets `Field` inherit the ten ring axioms and adds only `mul_comm`, `inv` and `inv_mul_cancel`;
- `ratField` still has to list all eighteen fields, inherited ones included: that is the syntax of `extends`, not duplicated work;
- the hypothesis of `inv_mul_cancel` is written `¬ a = zero` rather than `a ≠ zero`, because inside a field the latter would need one more layer peeled off;
- `Field.mul_inv_cancel` turns $aa^{-1} = 1$ out of a single `mul_comm`, which is precisely where commutativity earns its keep.

With fields in place, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$ and the finite fields enter one language, and the linear algebra and Galois theory that follow start here.

**A field extension means adjoining one number to a small field and then filling in everything addition and multiplication can build.** Adjoin $\sqrt2$ to $\mathbb{Q}$ and the whole plane $a + b\sqrt2$ has to come along, because sums and products must stay inside.

A field extension is the simplest relation of the kind: if $K \subseteq L$ are both fields, $L/K$ is called an extension, and the smallest example is $\mathbb{Q}(\sqrt2) = \{\, a + b\sqrt2 \mid a, b \in \mathbb{Q} \,\}$.

"Adjoining $\sqrt2$" adjoins not one number but that whole plane: a field is closed under addition and multiplication, so once $\sqrt2$ is in, $2$, $1/\sqrt2$ and $a + b\sqrt2$ come along. Equivalently, $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2 - 2)$. The notation on the right reads "quotient the polynomial ring by $x^2 - 2$": inside the quotient we impose $x^2 - 2 = 0$, so $x$ plays the role of $\sqrt2$.

"This plane is a field" needs three checks. Let $a, b, c, d \in \mathbb{Q}$: addition works componentwise, and multiplication returns to the same shape via $\sqrt2 \cdot \sqrt2 = 2$.

$$
(a + b\sqrt2) + (c + d\sqrt2) = (a+c) + (b+d)\sqrt2
$$

$$
(a + b\sqrt2)(c + d\sqrt2) = (ac + 2bd) + (ad + bc)\sqrt2
$$

Both right-hand sides still have the shape $a' + b'\sqrt2$, so neither operation leaves the plane. In the product, $bd\sqrt2 \cdot \sqrt2 = 2bd$ is the whole use of $\sqrt2^2 = 2$.

An inverse is computed by multiplying by the conjugate:

$$
\frac{1}{a + b\sqrt2} = \frac{a - b\sqrt2}{a^2 - 2b^2}
$$

The denominator $a^2 - 2b^2$ is nonzero whenever $a, b$ are not both zero—otherwise $\sqrt2 = a/b$ would be rational, contradicting the irrationality of $\sqrt2$. So every nonzero element is invertible and $\mathbb{Q}(\sqrt2)$ is a field.

A structural fact falls out: each element is determined by one pair of rationals $(a, b)$, so $\mathbb{Q}(\sqrt2)$ is a two-dimensional space over $\mathbb{Q}$ and $\{1, \sqrt2\}$ is a basis. This is exactly the language Chapter 9.1 needs.

That isomorphism is stated only: the right side needs polynomial rings and quotient rings, and neither `Polynomial` nor quotient rings are in the core library.

| On paper | Lean tactic |
| --- | --- |
| Addition adds components | write elements as two `Rat`s as in 9.1.1, one `simp [add]` |
| Coefficients $ac + 2bd$ and $ad + bc$ | same `Vec2` style, expanded by `Rat.mul_add` |
| The conjugate yields $a^2 - 2b^2$ | paper: the core library has no `Real`, so $\sqrt2$ does not exist |
| $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2-2)$ | stated only: needs polynomial and quotient rings |

These computations stay on paper, because the core library has no `Real`, so $\sqrt2$ itself does not exist. The only field that compiles here is `Rat`, and `ratField` is the witness.

## 8.2.4 Summary and Exercises

This chapter compresses into one sentence: a ring is an additive abelian group with a multiplication stacked on top and glued by distributivity; an ideal is the closure that props up quotient rings, and the point is absorption on both sides; a field is a commutative ring in which every nonzero element is invertible.

Three exercises, all of them on paper:

1. Find all subgroups of $\mathbb{Z}/6\mathbb{Z}$ and check that each order divides $6$.
2. Prove that the constant field in $\mathbb{Q}[x]$ is not an ideal, and explain why $\mathbb{Q}[x]/\mathbb{Q}$ has no multiplication.
3. Compute the inverse of $1 + \sqrt2$ with the conjugate, then multiply the two numbers to check the product is $1$.

Exercise 1 puts Lagrange's theorem from 8.1.2 to work in a group that can be counted; exercise 2 expands the counterexample of 8.2.2; exercise 3 uses the conjugate formula of 8.2.3.

The interface to 9.1 is the question "where do the scalars come from": the numbers used for scalar multiplication in linear algebra are the fields of this chapter.

- `Vec2` in 9.1 uses `Rat` as scalars, and what it leans on is precisely the eighteen fields of `ratField`: commutative addition, associative multiplication, distributivity, none of them missing;
- addition of vectors is itself an abelian group; 9.1 simply does not put `Group` on stage and writes the axioms of `add` directly;
- a linear map preserves addition and scalar multiplication, and the addition half is exactly `map_mul` from 8.1.3, while kernels and images are defined word for word the same;
- the bases and dimensions left open in 9.1 still lack `Finset` and cardinalities, stuck at the same place as Lagrange's theorem.

So when reading 9.1, a vector space can be seen as two layers: the group of 8.1.1, and the field of 8.2.3 acting on it.

## 8.2.5 Further Reading

- the definition of a ring is in [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean);
- the definition of a field is in [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean);
- ideals are in [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) and quotient rings in [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean).

The code in 8.1 and 8.2 compiles with Lean 3.36.0 (`leanprover--lean4---v4.36.0`) by running `lean` directly, without loading Mathlib.