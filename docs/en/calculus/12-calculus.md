# 11.1 Calculus

Section 4.1.21 onwards turned "being close" into a chain of inequalities in ε and N, and Chapter 10.1 abstracted that chain into neighborhoods. This chapter returns to the original quotient: $\tfrac{f(a+h)-f(a)}{h}$. The derivative is its limit as $h \to 0$, and the differential is the linear approximation that this limit provides.

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 11.1.1 Difference Quotients and Derivatives

The derivative writes "the rate of change at a point" as a limit: fix $a$, let the increment $h$ tend to zero, and the limit of the difference quotient is $f'(a)$. This section puts that definition into a form Lean can unfold, and connects it to the convergence definition of Section 4.1.21.

- The Mathlib definitions of difference quotient and derivative (`HasDerivAt`, `deriv`), together with the auxiliary notions `slope` and `dslope` that tie the slope of a secant to `deriv`;
- How the derivative relates to `TendsTo` from Section 4.1.21: $h \to 0$ is a limit in the filter sense, and a sequence is only one path through it;
- Differentiable implies continuous, but not conversely — the standard counterexample is $x \mapsto |x|$ at $0$.

## 11.1.2 Differentiation Rules

The rules of differentiation reduce the derivative of a complicated expression to the derivatives of simple ones. This section states the four rules — linearity, product, quotient, composition — in that order, and records the shape in which Lean lets you apply them.

- The four rules, and the trick every proof uses: rewrite the increment $h$ as a difference of two pieces (for the product rule the middle term is $f(x+h)g(x)$);
- The derivative table for elementary functions — polynomials, $\exp$, $\log$, $\sin$, $\cos$ — and how much of it `simp` handles on its own;
- The chain rule in change of coordinates, and its link to the linear approximation of Section 11.1.3.

## 11.1.3 Differentials and Linear Approximation

The derivative provides a linear approximation: $f(a+h) \approx f(a) + f'(a)h$, with an error that tends to zero faster than $h$. This section states the approximation as a first-order expansion, and explains why in higher dimensions the differential has to become a linear map.

- The first-order expansion $f(a+h) = f(a) + f'(a)h + o(h)$, and how it is written in Lean with little-o notation;
- Where the notation $\mathrm{d}f = f'(a)\,\mathrm{d}x$ comes from: it is precisely the linear function given by the tangent line;
- From the one-dimensional derivative to the Fréchet derivative on $\mathbb{R}^n$: in higher dimensions "divide by $h$" makes no sense any more, so one can only say "after subtracting a linear map the remainder is $o(h)$".

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="A secant tending to a tangent: the derivative as the limit of difference quotients">
  <figcaption>Figure 11.1-1　The slope of the secant PQ is the difference quotient; as Q slides along the curve towards P, the secant settles onto the tangent at P</figcaption>
</figure>

Differentiation is only one instance of a limit; applied to sums over partitions it gives the integral, and the fundamental theorem makes differentiation and integration inverse operations.

## 11.1.4 Partitions and Riemann Sums

Cut $[a,b]$ into finitely many pieces, pick a sample point in each, multiply the value of the function there by the length of the piece, and add. This section explains how such a sum stabilises as the partition is refined, and how it relates to the Lebesgue integral of Chapter 12.1.

- The definitions of a partition, of sample points, and of a Riemann sum, together with the precise statement that the sums tend to one value as the partition is refined;
- A continuous function on a closed interval is Riemann integrable, and its Riemann integral agrees with its Lebesgue integral;
- Why measure comes first: the Lebesgue integral replaces "length of a piece" by measure and "piecewise constant" by simple functions.

## 11.1.5 Definite Integrals and Interval Integrals

Mathlib treats "integrating over $[a,b]$" as a separate layer called the interval integral, written `∫ x in a..b, f x`, which is linked to the measure-theoretic integral of Chapter 12.1 by restrictions. This section records the definition of that notation and its basic properties.

- The definition of the interval integral, and the correspondence between $\int_a^b f$ and `∫ x in a..b, f x`;
- Linearity, additivity over adjacent intervals, and the sign convention when $a > b$;
- The lemmas converting an interval integral into the Lebesgue integral of Chapter 12.1.

## 11.1.6 The Two Directions of the Fundamental Theorem

The first direction reduces an integral to a difference of endpoint values: $\int_a^b f' = f(b) - f(a)$. The second differentiates the integral with respect to its upper limit and gets the integrand back. This section states both sentences precisely and records the hypotheses each one needs.

- The precise statements: the second direction needs only continuity of the integrand, while the first also needs the derivative to be integrable, or the hypothesis replaced by absolute continuity;
- Where these statements live in Mathlib and what they are called (names such as `integral_deriv_eq_sub` and `integral_eq_sub_of_hasDerivAt`);
- Using the theorem to compute a definite integral as a difference of primitives, and why it is the only bridge between "area" and "rate of change".

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="Approximating the area under a curve by a sum of five rectangles">
  <figcaption>Figure 11.1-2　Split the interval into five pieces and take the height at the left endpoint of each: the total rectangle area approaches the area under the curve, with error shrinking as the pieces get finer</figcaption>
</figure>

Differentiation and integration are both built on limits, and Chapter 10.1 already ran into the difference between "point by point" and "as a whole" when discussing continuous maps. A series compresses infinitely many additions into a single limit; once every term is replaced by a function, whether one starting point works for all points at once becomes a question that has to be answered.

## 11.1.7 Series and Partial Sums

A series is not "adding forever" but the limit of a sequence of partial sums. This section writes $\sum_k a_k$ as `HasSum` and `Summable` in Lean, and separates absolute from conditional convergence.

- The definitions of the sequence of partial sums, of `HasSum`, and of `Summable`, and how the three relate;
- Absolute convergence implies convergence but not conversely; the alternating harmonic series is the standard counterexample;
- The comparison test and the $p$-series: $\sum 1/k^p$ converges if and only if $p > 1$.

## 11.1.8 Series of Functions and Pointwise Convergence

Replace each term by a function and you get a series of functions; with $x$ fixed it is just a numerical series. This section states the definition of pointwise convergence and explains why it does not preserve continuity.

- Pointwise convergence orders its quantifiers as $\forall x, \forall \varepsilon > 0, \exists N$: the starting point $N$ may depend on $x$;
- An example of a sequence of continuous functions converging pointwise to a discontinuous function;
- With pointwise convergence alone, limits cannot be exchanged with integrals or derivatives.

## 11.1.9 Uniform Convergence and Exchanging Limits

Uniform convergence asks one $N$ to work for every $x$; the price is a stronger hypothesis, and the reward is that limits may be exchanged with continuity, integration, and differentiation. This section compares the two modes side by side and records how the difference shows up in Lean.

- The definition of uniform convergence, and the fact that it is strictly stronger than pointwise convergence;
- The Weierstrass M-test: convergence of $\sum_k \lVert f_k \rVert_\infty$ gives uniform convergence of the series of functions;
- Uniform convergence preserves continuity, and it is the extra hypothesis needed to exchange a limit with a derivative.

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="Partial sums approaching the limit π²/6">
  <figcaption>Figure 11.1-3　The partial sums sₙ approach π²/6 as n grows: the points crowd towards the dashed line, and it is the sequence of partial sums that converges</figcaption>
</figure>

## 11.1.10 The Mean Value Theorem

The differentiation rules of Section 11.1.2 tell you how to compute a derivative, not what the value of the derivative implies. The mean value theorem is the first result running the other way: the sign of the derivative controls whether a function grows or falls. Rolle's theorem is its prototype — equal values at the two endpoints force the derivative to vanish somewhere inside — and the Lagrange form follows from it by a single shift.

- A derivative vanishes at an interior extremum: $f'(c) = 0$ at an interior maximum or minimum, which is the entire raw material of Rolle's theorem;
- The geometric statement of the mean value theorem: there is $c \in (a,b)$ with $f'(c) = \dfrac{f(b) - f(a)}{b - a}$, that is, the tangent at some point is parallel to the secant through the endpoints — in Lean this is `exists_hasDerivAt_eq_slope`;
- The two usual corollaries: a strictly positive (or negative) derivative makes the function strictly monotone, and a vanishing derivative makes it constant on the interval; applying them still needs the rules of Section 11.1.2 to compute derivatives.

## 11.1.11 Normed Spaces and the Fréchet Derivative

Section 11.1.3 described the differential as "after subtracting a linear map the remainder is $o(h)$", and that sentence is itself the definition of the Fréchet derivative: no division by $h$, only a norm measuring the remainder. This section states `HasFDerivAt` and `fderiv` precisely, and explains why they reduce to `HasDerivAt` in one dimension.

- The relation to the one-dimensional derivative: over $\mathbb{R}$, `HasDerivAt f f' x` is equivalent to `HasFDerivAt f` for the linear map $h \mapsto f' \cdot h$ (a lemma of the `hasDerivAt_iff_hasFDerivAt` kind), so `deriv` and `fderiv` are two interfaces to the same derivative;
- The chain rule has the same shape as the one-dimensional version of Section 11.1.2: compose the two continuous linear maps and copy the rest of the proof;
- The mean value inequality $\lVert f x - f y \rVert \le C \lVert x - y \rVert$: in infinite dimensions the mean value theorem itself fails (closed balls are no longer compact, and an extremum need not be attained), so one falls back on an inequality instead of an equality;
- Higher derivatives via `iteratedFDeriv`: the $n$-th derivative becomes an $n$-fold continuous multilinear map, which is exactly what Taylor's formula of Section 11.1.12 is written with.

## 11.1.12 Taylor's Formula

A first-order expansion, as in Section 11.1.3, often suffices, but once the first derivative vanishes, or the order of the error has to be estimated, one has to add terms level by level. Taylor's formula writes $f$ as a polynomial plus a remainder; in Lean the relevant entry point is the remainder-carrying form such as `taylor_within_apply`.

- Why analysis needs approximation order by order: whether the remainder is $o(h^n)$ or $O(h^{n+1})$ decides the accuracy of a numerical computation and the speed of convergence, and the uniform estimates of Section 11.1.9 rely on bounds of this kind;
- Two kinds of remainder: the Peano form needs only $n$ differentiability and writes the remainder as $o(h^n)$, while the Lagrange form needs $n+1$ differentiability and gives $\dfrac{f^{(n+1)}(c)}{(n+1)!} h^{n+1}$ for some $c$ between $a$ and $a+h$;
- The standard expansions: $\exp x = \sum_{k \ge 0} \dfrac{x^k}{k!}$, together with the alternating series for $\sin$ and $\cos$, matched to the function values in Lean through `HasSum`;
- One dimension and many, unified: `iteratedFDeriv` from Section 11.1.11 keeps Taylor's formula in the same shape on a normed space.

## 11.1.13 Further Reading

- *Mathematics in Lean*, Chapter 12 (Differential Calculus): [C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- The main file for derivatives in Mathlib is [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean);
- the auxiliary notion of secant slope lives in [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean);
- the mean value theorem and its applications are in [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean);
- the Fréchet derivative in higher dimensions is in [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean);
- *Mathematics in Lean*, Chapter 13 (Integration and Measure Theory): [C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- The main file for interval integrals in Mathlib is [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean);
- the fundamental theorem itself is in [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean);
- the construction of the Lebesgue integral is in [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean);
- *Mathematics in Lean*, Chapter 11 (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) covers uniform continuity and uniform spaces, the topological language that uniform convergence is phrased in;
- numerical series and $p$-series are in [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean);
- exchanging a limit with a derivative under uniform convergence is in [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean);
- the general framework for infinite sums is in [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean).
