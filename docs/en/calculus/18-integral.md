# 8.2 Integration and the Fundamental Theorem of Calculus

<p class="lede">Chapter 8.1 wrote the derivative as the limit of a difference quotient, and Chapters 7.1 and 7.2 built integration on measure. This chapter joins the two threads: the area under a curve is approached by sums over partitions, and differentiation and integration are inverse operations in the fundamental theorem.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 8.2.1 Partitions and Riemann Sums

Cut $[a,b]$ into finitely many pieces, pick a sample point in each, multiply the value of the function there by the length of the piece, and add. This section explains how such a sum stabilises as the partition is refined, and how it relates to the Lebesgue integral of Chapter 7.2.

- The definitions of a partition, of sample points, and of a Riemann sum, together with the precise statement that the sums tend to one value as the partition is refined;
- A continuous function on a closed interval is Riemann integrable, and its Riemann integral agrees with its Lebesgue integral;
- Why measure comes first: the Lebesgue integral replaces "length of a piece" by measure and "piecewise constant" by simple functions.

## 8.2.2 Definite Integrals and Interval Integrals

Mathlib treats "integrating over $[a,b]$" as a separate layer called the interval integral, written `∫ x in a..b, f x`, which is linked to the measure-theoretic integral of Chapter 7.2 by restrictions. This section records the definition of that notation and its basic properties.

- The definition of the interval integral, and the correspondence between $\int_a^b f$ and `∫ x in a..b, f x`;
- Linearity, additivity over adjacent intervals, and the sign convention when $a > b$;
- The lemmas converting an interval integral into the Lebesgue integral of Chapter 7.2.

## 8.2.3 The Two Directions of the Fundamental Theorem

The first direction reduces an integral to a difference of endpoint values: $\int_a^b f' = f(b) - f(a)$. The second differentiates the integral with respect to its upper limit and gets the integrand back. This section states both sentences precisely and records the hypotheses each one needs.

- The precise statements: the second direction needs only continuity of the integrand, while the first also needs the derivative to be integrable, or the hypothesis replaced by absolute continuity;
- Where these statements live in Mathlib and what they are called (names such as `integral_deriv_eq_sub` and `integral_eq_sub_of_hasDerivAt`);
- Using the theorem to compute a definite integral as a difference of primitives, and why it is the only bridge between "area" and "rate of change".

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="Approximating the area under a curve by a sum of five rectangles">
  <figcaption>Figure 8.2-1　Split the interval into five pieces and take the height at the left endpoint of each: the total rectangle area approaches the area under the curve, with error shrinking as the pieces get finer</figcaption>
</figure>

## 8.2.4 Further Reading

- *Mathematics in Lean*, Chapter 13 (Integration and Measure Theory): [C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- The main file for interval integrals in Mathlib is [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean);
- the fundamental theorem itself is in [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean);
- the construction of the Lebesgue integral is in [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean).
