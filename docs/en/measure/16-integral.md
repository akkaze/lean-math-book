# 7.2 Measurable Functions and Integration

<p class="lede">With a measure in hand, integration no longer needs partitions and infima and suprema: integrate simple functions first, then extend by approximation to all measurable functions, and the question of when a limit may be exchanged with an integral gets a precise answer. It depends on Chapter 7.1.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 7.2.1 Measurable Functions

A measurable function is one that pulls measurable sets back to measurable sets; equivalently, the preimage of every interval is measurable. These are the objects the Lebesgue integral actually acts on: far wider than continuous functions, and far better behaved under limits.

- The definition and several equivalent characterizations (preimages of open sets, of intervals, are measurable);
- Sums, products, and pointwise limits of measurable functions are measurable;
- Continuous functions are Borel measurable — worth comparing with the continuity of Chapter 5.2.

## 7.2.2 From Simple Functions to the Integral

Integration proceeds in three steps: weighted sums of nonnegative simple functions, then a supremum over nonnegative measurable functions, then splitting a general function into positive and negative parts. Each step uses only the measure axioms of the previous chapter, and no partitioning tricks.

- The integral of a simple function $\sum_i c_i \mathbf{1}_{A_i}$;
- Monotone approximation: a nonnegative measurable function is the increasing limit of a sequence of simple functions;
- The definition of integrability, and how "finite integral" relates to absolute integrability.

## 7.2.3 The Three Convergence Theorems

The awkward part of the Riemann integral is that limits and integrals cannot be exchanged freely; the Lebesgue integral settles the matter with three theorems: monotone convergence, Fatou's lemma, and dominated convergence. This section states only the hypotheses and conclusions, and explains why the integrable dominating function in the last of them cannot be dropped.

- Monotone convergence: a monotone increasing sequence of nonnegative measurable functions may be integrated term by term in the limit;
- Fatou's lemma: the intermediate step on the way from monotone convergence to dominated convergence;
- The dominated convergence theorem, and a counterexample showing what fails once the dominating function is removed.

## 7.2.4 Further Reading

- *Mathematics in Lean*, Chapter 13 (Integration and Measure Theory): [C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- Simple functions are in [`Mathlib/MeasureTheory/Function/SimpleFunc.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Function/SimpleFunc.lean);
- the main file for the integral is [`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean);
- material specific to the Lebesgue integral is in [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean).
