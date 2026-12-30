# 10.1 Topology

Section 4.4.1 onwards turned "being close" into a chain of inequalities involving ε and N.

This chapter takes that chain apart: all it really used were three properties of distance, so the same statements carry over to function spaces, matrix spaces, and even discrete point sets.

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 10.1.1 Distance and Metric Spaces

A metric space isolates distance as a mathematical object: keep only three axioms — a point is at distance zero from itself, distance is symmetric, and the triangle inequality — and ignore everything else.

The payoff is that the absolute value on $\mathbb{R}$, the Euclidean distance on $\mathbb{R}^n$, and the supremum distance on a function space all fit the same definition, so the theorems about open sets and continuity need to be proved only once.

- State the three axioms as Lean propositions and match them against the `dist_self`, `dist_comm`, and `dist_triangle` fields of `MetricSpace`;
- Three examples — $\mathbb{R}$, $\mathbb{R}^n$, and the discrete metric — showing that one set can carry different distances;
- How the triangle inequality is used in proofs: why almost every estimate arranges it first.

## 10.1.2 Balls, Open Sets, and Neighborhoods

An open ball is the set of points whose distance to the centre is less than the radius, and an open set is one where every point comes with a small enough ball around it. This section turns "open" from an adjective into a property that can be checked quantifier by quantifier, and records that it is closed under arbitrary unions and finite intersections but not under infinite ones.

- The definitions of open ball and open set, plus the equivalent phrasing "an open set is one that contains a ball around each of its points";
- Arbitrary unions and finite intersections stay open; the counterexample is $\bigcap_{n \ge 1} \left(-\tfrac{1}{n}, \tfrac{1}{n}\right)$, whose intersection is the single point $\{0\}$;
- Closed sets as complements of open sets, and the shortest definitions of closure and interior.

## 10.1.3 From ε-N to Neighborhood Language

The `TendsTo` of Section 4.4.1 used nothing but "$|a_n - L| < \varepsilon$", that is, "$a_n$ lies in the $\varepsilon$-ball around $L$". Replace that phrase by "lies in some neighborhood" and the definition of convergence moves from $\mathbb{R}$ to any metric space, while the proof skeleton stays word for word the same.

- Restate `TendsTo` with open balls and compare it line by line with the definition in Section 4.4.1, checking that the order of the quantifiers is unchanged;
- A point lies in the closure if and only if some sequence converges to it — true in metric spaces, false in general topological spaces;
- Why the rewriting is worth doing: the later theorems are proved once and cover numbers and functions at the same time.

Once "being close" has been translated into open sets, open sets define continuity, and compactness then upgrades what holds point by point into what holds uniformly.

## 10.1.4 Continuity: From ε-δ to Preimages of Open Sets

In a metric space the $\varepsilon$-$\delta$ definition can be copied verbatim; the real upgrade is "the preimage of every open set is open", a definition with no $\varepsilon$ in it, which therefore also works where there is no distance at all.

This section explains why the two definitions agree, and why the second is the better shape for theorems.

- The $\varepsilon$-$\delta$ definition, and how `Continuous` is written in Mathlib;
- The open-preimage characterization, and the idea of the equivalence proof (pick a ball, then read off a radius);
- A minimal set of examples: the identity map, constant functions, and composites of continuous functions are all continuous.

## 10.1.5 Compactness: The Open Cover Definition

A compact set is one where every open cover has a finite subcover. The definition looks abstract, but its use is very concrete: it compresses local information into global information, which is where the extreme value theorem and uniform continuity come from.

- Open covers and finite subcovers, and the fact that a compact set need not be closed in a non-Hausdorff space;
- The Heine–Borel theorem: in $\mathbb{R}^n$, compact means bounded and closed;
- The continuous image of a compact set is compact, which yields "a continuous function on a closed interval attains its maximum".

## 10.1.6 Compactness and Sequences

In a metric space, compactness is equivalent to "every sequence has a convergent subsequence", which is the friendliest form for analysis, because the $\varepsilon$-$N$ language of Section 4.4.1 onwards applies directly. This section connects the two notions of compactness and only sketches the route, without full proofs.

- The route from sequential compactness to compactness: argue by contradiction and use a finite subcover to derive the contradiction;
- A continuous function on a compact set is uniformly continuous, the twin of the extreme value theorem;
- Why general topological spaces replace sequences by nets or filters.

## 10.1.7 Filters: One Language for Convergence

Section 10.1.6 ended with a question: what replaces sequences when they are no longer enough. Filters answer it in two parts:

- "eventually all" is abstracted into a family of sets closed under supersets and finite intersections;
- "arbitrarily close" is abstracted into a filter of neighborhoods.

So $\lim_{n \to \infty} a_n = L$ from Section 4.4.1, the limit of a function as $x \to a$, and even $h \to 0$ all become the same `Filter.Tendsto`.

- The definition of a filter, and the meaning of `Filter.Tendsto f l₁ l₂`: along $l_1$, the map $f$ eventually lands in every member of $l_2$;
- Two basic filters: the neighborhood filter `nhds a` and `atTop`. Convergence of a sequence is `Tendsto u atTop (nhds L)`, while $h \to 0$ is `nhds 0`;
- Rewriting Sections 4.4.1 and 10.1.4 with filters: the algebra of limits, continuity, and composition are proved once, and the sequence versions drop out as corollaries.

## 10.1.8 General Topological Spaces

Remove distance altogether and all that is left is "which subsets count as open"; a topological space is a set together with such a family. Section 10.1.4 already showed that continuity can be phrased with open preimages alone; this section turns that phrasing into `TopologicalSpace` itself, and records how compactness and separation are restated without a distance.

- The three axioms of a topology: the whole set and the empty set are open, arbitrary unions are open, finite intersections are open — the fields `IsOpen_univ`, `IsOpen_sUnion`, and `IsOpen_inter` of `TopologicalSpace`;
- Continuity and compactness in a general space: preimages of open sets are open, and every open cover has a finite subcover; the sequential characterization of Section 10.1.6 is in general no longer equivalent to it;
- Why metric spaces are not enough: the topology of pointwise convergence and the topology of uniform convergence on a function space are both given by open sets, yet no single distance expresses them both — this is where topological spaces earn their keep;
- The Hausdorff separation axiom: any two points have disjoint neighborhoods, which guarantees uniqueness of limits and is the hypothesis behind "a compact set is closed" in Section 10.1.5.

## 10.1.9 Further Reading

- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- [`Mathlib/Topology/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Basic.lean) is the main file for topological spaces;
- metric spaces themselves live in [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean);
- products, quotients, and subspaces are in [`Mathlib/Topology/Constructions.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Constructions.lean);
- continuity is in [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean);
- compactness is in [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean).
