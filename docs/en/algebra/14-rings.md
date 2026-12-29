# 6.2 Rings and Fields

<p class="lede">Once groups are in place, a ring is just an additive group with a multiplication stacked on top, and a field is a ring where division is almost always available. This chapter sets out the three layers and explains why a quotient ring must be taken by an ideal rather than by an arbitrary subring. It depends on Chapter 6.1.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 6.2.1 Rings and Commutative Rings

Additively a ring is an abelian group, multiplicatively it is a monoid, and distributivity glues the two operations together. Lean splits this bundle into the layers `AddCommGroup`, `Monoid`, `Distrib`, and `Ring`, so when writing a proof you need to know which layer a lemma belongs to.

- The hierarchy `Semiring`, `Ring`, `CommRing`, and the extra axiom that separates `CommRing` from `Ring`;
- Examples: $\mathbb{Z}$, the polynomial ring $\mathbb{Z}[x]$, and the ring of $n \times n$ matrices over $\mathbb{R}$ (not commutative);
- Identities derived from the axioms, such as $0 \cdot a = 0$ and $(-a) \cdot b = -(a \cdot b)$.

## 6.2.2 Ideals and Quotient Rings

You cannot quotient a ring by an arbitrary subring: you must quotient by an additive subgroup closed under multiplication, that is, by an ideal. This section covers the definition of an ideal, why multiplication on the quotient is well defined, and the correspondence between kernels and ideals.

- The definition of `Ideal` and the construction of `Ideal.Quotient`;
- The point of the well-definedness proof for multiplication on a quotient: where the difference has to land;
- The kernel of a ring homomorphism is an ideal, and conversely every ideal is the kernel of some quotient map.

## 6.2.3 Fields and Field Extensions

A field is a commutative ring in which every nonzero element is invertible. With it, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$, and the finite fields all enter the same language, and the linear algebra and Galois theory that come later start from here.

- The definition of `Field`, and where `div` and `inv` come from in Lean;
- Prime fields, characteristic, and the finite fields $\mathbb{F}_p$ as examples;
- The shortest definition of a field extension, using $\mathbb{Q}(\sqrt{2})$ to explain what "adjoining one element" actually adjoins.

## 6.2.4 Further Reading

- *Mathematics in Lean*, Chapter 9 (Groups and Rings): [C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- The definition of a ring is in [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean);
- the definition of a field is in [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean);
- ideals and quotient rings are in [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) and [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean).
