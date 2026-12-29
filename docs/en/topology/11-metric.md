# 5.1 Metric Spaces and Open Sets

<p class="lede">Chapter 4.4 turned "being close" into a chain of inequalities involving ε and N. This chapter takes that chain apart: all it really used were three properties of distance, so the same statements carry over to function spaces, matrix spaces, and even discrete point sets.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 5.1.1 Distance and Metric Spaces

A metric space isolates distance as a mathematical object: keep only three axioms — a point is at distance zero from itself, distance is symmetric, and the triangle inequality — and ignore everything else. The payoff is that the absolute value on $\mathbb{R}$, the Euclidean distance on $\mathbb{R}^n$, and the supremum distance on a function space all fit the same definition, so the theorems about open sets and continuity need to be proved only once.

- State the three axioms as Lean propositions and match them against the `dist_self`, `dist_comm`, and `dist_triangle` fields of `MetricSpace`;
- Three examples — $\mathbb{R}$, $\mathbb{R}^n$, and the discrete metric — showing that one set can carry different distances;
- How the triangle inequality is used in proofs: why almost every estimate arranges it first.

## 5.1.2 Balls, Open Sets, and Neighborhoods

An open ball is the set of points whose distance to the centre is less than the radius, and an open set is one where every point comes with a small enough ball around it. This section turns "open" from an adjective into a property that can be checked quantifier by quantifier, and records that it is closed under arbitrary unions and finite intersections but not under infinite ones.

- The definitions of open ball and open set, plus the equivalent phrasing "an open set is one that contains a ball around each of its points";
- Arbitrary unions and finite intersections stay open; the counterexample is $\bigcap_{n \ge 1} \left(-\tfrac{1}{n}, \tfrac{1}{n}\right)$, whose intersection is the single point $\{0\}$;
- Closed sets as complements of open sets, and the shortest definitions of closure and interior.

## 5.1.3 From ε-N to Neighborhood Language

The `TendsTo` of Chapter 4.4 used nothing but "$|a_n - L| < \varepsilon$", that is, "$a_n$ lies in the $\varepsilon$-ball around $L$". Replace that phrase by "lies in some neighborhood" and the definition of convergence moves from $\mathbb{R}$ to any metric space, while the proof skeleton stays word for word the same.

- Restate `TendsTo` with open balls and compare it line by line with the definition in 4.4.1, checking that the order of the quantifiers is unchanged;
- A point lies in the closure if and only if some sequence converges to it — true in metric spaces, false in general topological spaces;
- Why the rewriting is worth doing: the later theorems are proved once and cover numbers and functions at the same time.

## 5.1.4 Further Reading

- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Basic.lean) is the main file for topological spaces;
- metric spaces themselves live in [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean);
- products, quotients, and subspaces are in [`Mathlib/Topology/Constructions.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Constructions.lean).
