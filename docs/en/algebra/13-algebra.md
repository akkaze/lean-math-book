# 9.1 Groups and Rings

Chapter 3.3 already used groups as a demonstration of type classes, with the emphasis on how to write the structure.

This chapter replaces the demonstration with the real content: the group axioms, subgroups, homomorphisms, and the first isomorphism theorem that ties the three together. It builds on the type class material of Chapter 3.3.

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 9.1.1 Groups: Definition and Examples

A group is a set with a multiplication, an identity, and inverses, subject to associativity and the expected laws. Chapter 3.3 had you prove one or two of these; this section completes the definition, gives a standard set of examples, and explains why multiplication is a `Mul` type class in Lean rather than an extra function argument.

- The correspondence between `Group` and `AddGroup`, and where `Monoid` sits in that hierarchy;
- Four examples: addition on $\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, permutation groups, and groups of invertible matrices;
- Which properties are structure fields and which must be proved (uniqueness of inverses, for instance).

## 9.1.2 Subgroups and Cosets

A subgroup is a nonempty subset closed under multiplication and inverses; the cheaper equivalent criterion is "$a b^{-1} \in H$ for all $a, b \in H$".

Cosets cut a group into blocks of equal size, which yields Lagrange's theorem: the order of a subgroup divides the order of the group.

- The definition of `Subgroup`, and the habit of unfolding membership with `Subgroup.mem`;
- Left cosets, the quotient set $G/H$, and the index $[G : H]$;
- The skeleton of the proof of Lagrange's theorem and its corollary: the order of an element divides the order of the group.

## 9.1.3 Homomorphisms, Kernels, and Images

A homomorphism is a map that preserves multiplication. Its kernel is a normal subgroup, its image is a subgroup, and "the kernel is trivial" characterizes injectivity — a chain that ends in the first isomorphism theorem.

- `MonoidHom` and `AddMonoidHom`, and how lemmas such as `map_mul` are used;
- Kernels, images, normal subgroups, and how they contain one another;
- The statement and proof route of the first isomorphism theorem $G/\ker\varphi \cong \operatorname{im}\varphi$: build the map, then prove well-definedness, injectivity, and surjectivity.

Once groups are in place, a ring is just an additive group with a multiplication stacked on top, and a field is a ring where division is almost always available.

The next three sections set out the three layers and explain why a quotient ring must be taken by an ideal rather than by an arbitrary subring.

## 9.1.4 Rings and Commutative Rings

Additively a ring is an abelian group, multiplicatively it is a monoid, and distributivity glues the two operations together. Lean splits this bundle into the layers `AddCommGroup`, `Monoid`, `Distrib`, and `Ring`, so when writing a proof you need to know which layer a lemma belongs to.

- The hierarchy `Semiring`, `Ring`, `CommRing`, and the extra axiom that separates `CommRing` from `Ring`;
- Examples: $\mathbb{Z}$, the polynomial ring $\mathbb{Z}[x]$, and the ring of $n \times n$ matrices over $\mathbb{R}$ (not commutative);
- Identities derived from the axioms, such as $0 \cdot a = 0$ and $(-a) \cdot b = -(a \cdot b)$.

## 9.1.5 Ideals and Quotient Rings

You cannot quotient a ring by an arbitrary subring: you must quotient by an additive subgroup closed under multiplication, that is, by an ideal. This section covers the definition of an ideal, why multiplication on the quotient is well defined, and the correspondence between kernels and ideals.

- The definition of `Ideal` and the construction of `Ideal.Quotient`;
- The point of the well-definedness proof for multiplication on a quotient: where the difference has to land;
- The kernel of a ring homomorphism is an ideal, and conversely every ideal is the kernel of some quotient map.

## 9.1.6 Fields and Field Extensions

A field is a commutative ring in which every nonzero element is invertible.

With it, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$, and the finite fields all enter the same language, and the linear algebra and Galois theory that come later start from here.

- The definition of `Field`, and where `div` and `inv` come from in Lean;
- Prime fields, characteristic, and the finite fields $\mathbb{F}_p$ as examples;
- The shortest definition of a field extension, using $\mathbb{Q}(\sqrt{2})$ to explain what "adjoining one element" actually adjoins.

## 9.1.7 Further Reading

- *Mathematics in Lean*, Chapter 9 (Groups and Rings): [C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- The definition of a group is in [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean);
- homomorphisms are in [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean);
- topological groups are in [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean), the interface to Chapter 10.1;
- the definition of a ring is in [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean);
- the definition of a field is in [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean);
- ideals and quotient rings are in [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) and [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean).
