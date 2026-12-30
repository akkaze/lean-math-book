# 11.2 Integrals and Series

Differentiation is only one instance of a limit; applied to sums over partitions it gives the integral, and the fundamental theorem makes differentiation and integration inverse operations.

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 11.2.1 Partitions and Riemann Sums

Cut $[a,b]$ into finitely many pieces, pick a sample point in each, multiply the value of the function there by the length of the piece, and add. This section explains how such a sum stabilises as the partition is refined, and how it relates to the Lebesgue integral of Chapter 12.1.

- The definitions of a partition, of sample points, and of a Riemann sum, together with the precise statement that the sums tend to one value as the partition is refined;
- A continuous function on a closed interval is Riemann integrable, and its Riemann integral agrees with its Lebesgue integral;
- Why measure comes first: the Lebesgue integral replaces "length of a piece" by measure and "piecewise constant" by simple functions.

## 11.2.2 Definite Integrals and Interval Integrals

Mathlib treats "integrating over $[a,b]$" as a separate layer called the interval integral, written `∫ x in a..b, f x`, which is linked to the measure-theoretic integral of Chapter 12.1 by restrictions. This section records the definition of that notation and its basic properties.

- The definition of the interval integral, and the correspondence between $\int_a^b f$ and `∫ x in a..b, f x`;
- Linearity, additivity over adjacent intervals, and the sign convention when $a > b$;
- The lemmas converting an interval integral into the Lebesgue integral of Chapter 12.1.

## 11.2.3 The Two Directions of the Fundamental Theorem

The first direction reduces an integral to a difference of endpoint values: $\int_a^b f' = f(b) - f(a)$. The second differentiates the integral with respect to its upper limit and gets the integrand back. This section states both sentences precisely and records the hypotheses each one needs.

- The precise statements: the second direction needs only continuity of the integrand, while the first also needs the derivative to be integrable, or the hypothesis replaced by absolute continuity;
- Where these statements live in Mathlib and what they are called (names such as `integral_deriv_eq_sub` and `integral_eq_sub_of_hasDerivAt`);
- Using the theorem to compute a definite integral as a difference of primitives, and why it is the only bridge between "area" and "rate of change".

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="Approximating the area under a curve by a sum of five rectangles">
  <figcaption>Figure 11.2-1　Split the interval into five pieces and take the height at the left endpoint of each: the total rectangle area approaches the area under the curve, with error shrinking as the pieces get finer</figcaption>
</figure>

The figure is the whole construction of a Riemann sum:

- split the interval into pieces, take one point per piece, multiply the value by the piece length, and get one small rectangle;
- adding the areas of the five rectangles gives that Riemann sum, and the finer the pieces, the smaller the error, up to the limit $\int_a^b f$.

Differentiation and integration are both built on limits, and Chapter 10.1 already ran into the difference between "point by point" and "as a whole" when discussing continuous maps. A series compresses infinitely many additions into a single limit; once every term is replaced by a function, whether one starting point works for all points at once becomes a question that has to be answered.

## 11.2.4 Series and Partial Sums

A series is not "adding forever" but the limit of a sequence of partial sums. This section writes $\sum_k a_k$ as `HasSum` and `Summable` in Lean, and separates absolute from conditional convergence.

- The definitions of the sequence of partial sums, of `HasSum`, and of `Summable`, and how the three relate;
- Absolute convergence implies convergence but not conversely; the alternating harmonic series is the standard counterexample;
- The comparison test and the $p$-series: $\sum 1/k^p$ converges if and only if $p > 1$.

## 11.2.5 Series of Functions and Pointwise Convergence

Replace each term by a function and you get a series of functions; with $x$ fixed it is just a numerical series. This section states the definition of pointwise convergence and explains why it does not preserve continuity.

- Pointwise convergence orders its quantifiers as $\forall x, \forall \varepsilon > 0, \exists N$: the starting point $N$ may depend on $x$;
- An example of a sequence of continuous functions converging pointwise to a discontinuous function;
- With pointwise convergence alone, limits cannot be exchanged with integrals or derivatives.

## 11.2.6 Uniform Convergence and Exchanging Limits

Uniform convergence asks one $N$ to work for every $x$; the price is a stronger hypothesis, and the reward is that limits may be exchanged with continuity, integration, and differentiation. This section compares the two modes side by side and records how the difference shows up in Lean.

- The definition of uniform convergence, and the fact that it is strictly stronger than pointwise convergence;
- The Weierstrass M-test: convergence of $\sum_k \lVert f_k \rVert_\infty$ gives uniform convergence of the series of functions;
- Uniform convergence preserves continuity, and it is the extra hypothesis needed to exchange a limit with a derivative.

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="Partial sums approaching the limit π²/6">
  <figcaption>Figure 11.2-2　The partial sums sₙ approach π²/6 as n grows: the points crowd towards the dashed line, and it is the sequence of partial sums that converges</figcaption>
</figure>

The figure is about convergence itself:

- every new term gives a new partial sum $s_n$, and the points crowd closer and closer to the dashed line;
- the target is $\pi^2/6$, that is, the sum of the series;
- "crowding towards one point" is exactly what `HasSum` says, and Section 11.2.4 writes it as the limit of the sequence of partial sums.

## 11.2.7 Further Reading

- *Mathematics in Lean*, Chapter 13 (Integration and Measure Theory): [C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- The main file for interval integrals in Mathlib is [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean);
- the fundamental theorem itself is in [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean);
- the construction of the Lebesgue integral is in [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean);
- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) covers uniform continuity and uniform spaces, the topological language that uniform convergence is phrased in;
- numerical series and $p$-series are in [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean);
- exchanging a limit with a derivative under uniform convergence is in [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean);
- the general framework for infinite sums is in [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean).
