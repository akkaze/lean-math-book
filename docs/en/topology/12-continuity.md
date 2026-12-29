# 5.2 Continuous Maps and Compactness

<p class="lede">The previous chapter translated "being close" into open sets; this one uses open sets to define continuity, and then uses compactness to upgrade statements that hold point by point into statements that hold uniformly. It depends on Chapter 5.1 and comes back to the sequence language of Chapter 4.4.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 5.2.1 Continuity: From ε-δ to Preimages of Open Sets

In a metric space the $\varepsilon$-$\delta$ definition can be copied verbatim; the real upgrade is "the preimage of every open set is open", a definition with no $\varepsilon$ in it, which therefore also works where there is no distance at all. This section explains why the two definitions agree, and why the second is the better shape for theorems.

- The $\varepsilon$-$\delta$ definition, and how `Continuous` is written in Mathlib;
- The open-preimage characterization, and the idea of the equivalence proof (pick a ball, then read off a radius);
- A minimal set of examples: the identity map, constant functions, and composites of continuous functions are all continuous.

## 5.2.2 Compactness: The Open Cover Definition

A compact set is one where every open cover has a finite subcover. The definition looks abstract, but its use is very concrete: it compresses local information into global information, which is where the extreme value theorem and uniform continuity come from.

- Open covers and finite subcovers, and the fact that a compact set need not be closed in a non-Hausdorff space;
- The Heine–Borel theorem: in $\mathbb{R}^n$, compact means bounded and closed;
- The continuous image of a compact set is compact, which yields "a continuous function on a closed interval attains its maximum".

## 5.2.3 Compactness and Sequences

In a metric space, compactness is equivalent to "every sequence has a convergent subsequence", which is the friendliest form for analysis, because the $\varepsilon$-$N$ language of Chapter 4.4 applies directly. This section connects the two notions of compactness and only sketches the route, without full proofs.

- The route from sequential compactness to compactness: argue by contradiction and use a finite subcover to derive the contradiction;
- A continuous function on a compact set is uniformly continuous, the twin of the extreme value theorem;
- Why general topological spaces replace sequences by nets or filters.

## 5.2.4 Further Reading

- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html)
- Continuity is in [`Mathlib/Topology/ContinuousOn.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/ContinuousOn.lean);
- compactness is in [`Mathlib/Topology/Compactness/Compact.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Compactness/Compact.lean);
- the metric space and sequence language is in [`Mathlib/Topology/MetricSpace/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/MetricSpace/Basic.lean).
