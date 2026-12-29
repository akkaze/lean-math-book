# 6.1 Groups and Homomorphisms

<p class="lede">Chapter 3.3 already used groups as a demonstration of type classes, with the emphasis on how to write the structure. This chapter replaces the demonstration with the real content: the group axioms, subgroups, homomorphisms, and the first isomorphism theorem that ties the three together. It depends on Chapter 3.3.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 6.1.1 Groups: Definition and Examples

A group is a set with a multiplication, an identity, and inverses, subject to associativity and the expected laws. Chapter 3.3 had you prove one or two of these; this section completes the definition, gives a standard set of examples, and explains why multiplication is a `Mul` type class in Lean rather than an extra function argument.

- The correspondence between `Group` and `AddGroup`, and where `Monoid` sits in that hierarchy;
- Four examples: addition on $\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, permutation groups, and groups of invertible matrices;
- Which properties are structure fields and which must be proved (uniqueness of inverses, for instance).

## 6.1.2 Subgroups and Cosets

A subgroup is a nonempty subset closed under multiplication and inverses; the cheaper equivalent criterion is "$a b^{-1} \in H$ for all $a, b \in H$". Cosets cut a group into blocks of equal size, which yields Lagrange's theorem: the order of a subgroup divides the order of the group.

- The definition of `Subgroup`, and the habit of unfolding membership with `Subgroup.mem`;
- Left cosets, the quotient set $G/H$, and the index $[G : H]$;
- The skeleton of the proof of Lagrange's theorem and its corollary: the order of an element divides the order of the group.

## 6.1.3 Homomorphisms, Kernels, and Images

A homomorphism is a map that preserves multiplication. Its kernel is a normal subgroup, its image is a subgroup, and "the kernel is trivial" characterizes injectivity — a chain that ends in the first isomorphism theorem.

- `MonoidHom` and `AddMonoidHom`, and how lemmas such as `map_mul` are used;
- Kernels, images, normal subgroups, and how they contain one another;
- The statement and proof route of the first isomorphism theorem $G/\ker\varphi \cong \operatorname{im}\varphi$: build the map, then prove well-definedness, injectivity, and surjectivity.

## 6.1.4 Further Reading

- *Mathematics in Lean*, Chapter 9 (Groups and Rings): [C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- The definition of a group is in [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean);
- homomorphisms are in [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean);
- topological groups are in [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean), the interface to Chapter 5.1.
