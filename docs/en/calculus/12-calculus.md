# 11.1 Derivatives and Differentials

Section 4.4.1 onwards turned "being close" into a chain of inequalities in ε and N, and Chapter 10.1 abstracted that chain into neighborhoods.

This chapter returns to the original quotient: $\tfrac{f(a+h)-f(a)}{h}$. The derivative is its limit as $h \to 0$, and the differential is the linear approximation that this limit provides.

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 11.1.1 Difference Quotients and Derivatives

The derivative writes "the rate of change at a point" as a limit: fix $a$, let the increment $h$ tend to zero, and the limit of the difference quotient is $f'(a)$. This section puts that definition into a form Lean can unfold, and connects it to the convergence definition of Section 4.4.1.

- The Mathlib definitions of difference quotient and derivative (`HasDerivAt`, `deriv`), together with the auxiliary notions `slope` and `dslope` that tie the slope of a secant to `deriv`;
- How the derivative relates to `TendsTo` from Section 4.4.1: $h \to 0$ is a limit in the filter sense, and a sequence is only one path through it;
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

The figure is the whole content of this section, with three elements in correspondence:

- the slope of the secant PQ is the difference quotient $\tfrac{f(a+h)-f(a)}{h}$;
- letting Q slide along the curve towards P, that is $h \to 0$, the secant settles onto the tangent at P;
- the slope of that tangent is $f'(a)$, which is also the coefficient in the linear approximation of Section 11.1.3.

## 11.1.4 The Mean Value Theorem

The differentiation rules of Section 11.1.2 tell you how to compute a derivative, not what the value of the derivative implies. The mean value theorem is the first result running the other way: the sign of the derivative controls whether a function grows or falls. Rolle's theorem is its prototype — equal values at the two endpoints force the derivative to vanish somewhere inside — and the Lagrange form follows from it by a single shift.

- A derivative vanishes at an interior extremum: $f'(c) = 0$ at an interior maximum or minimum, which is the entire raw material of Rolle's theorem;
- The geometric statement of the mean value theorem: there is $c \in (a,b)$ with $f'(c) = \dfrac{f(b) - f(a)}{b - a}$, that is, the tangent at some point is parallel to the secant through the endpoints — in Lean this is `exists_hasDerivAt_eq_slope`;
- The two usual corollaries: a strictly positive (or negative) derivative makes the function strictly monotone, and a vanishing derivative makes it constant on the interval; applying them still needs the rules of Section 11.1.2 to compute derivatives.

## 11.1.5 Normed Spaces and the Fréchet Derivative

Section 11.1.3 described the differential as "after subtracting a linear map the remainder is $o(h)$", and that sentence is itself the definition of the Fréchet derivative: no division by $h$, only a norm measuring the remainder. This section states `HasFDerivAt` and `fderiv` precisely, and explains why they reduce to `HasDerivAt` in one dimension.

- The relation to the one-dimensional derivative: over $\mathbb{R}$, `HasDerivAt f f' x` is equivalent to `HasFDerivAt f` for the linear map $h \mapsto f' \cdot h$ (a lemma of the `hasDerivAt_iff_hasFDerivAt` kind), so `deriv` and `fderiv` are two interfaces to the same derivative;
- The chain rule has the same shape as the one-dimensional version of Section 11.1.2: compose the two continuous linear maps and copy the rest of the proof;
- The mean value inequality $\lVert f x - f y \rVert \le C \lVert x - y \rVert$: in infinite dimensions the mean value theorem itself fails (closed balls are no longer compact, and an extremum need not be attained), so one falls back on an inequality instead of an equality;
- Higher derivatives via `iteratedFDeriv`: the $n$-th derivative becomes an $n$-fold continuous multilinear map, which is exactly what Taylor's formula of Section 11.1.6 is written with.

## 11.1.6 Taylor's Formula

A first-order expansion, as in Section 11.1.3, often suffices, but once the first derivative vanishes, or the order of the error has to be estimated, one has to add terms level by level. Taylor's formula writes $f$ as a polynomial plus a remainder; in Lean the relevant entry point is the remainder-carrying form such as `taylor_within_apply`.

- Why analysis needs approximation order by order: whether the remainder is $o(h^n)$ or $O(h^{n+1})$ decides the accuracy of a numerical computation and the speed of convergence, and the uniform estimates of Section 11.2.6 rely on bounds of this kind;
- Two kinds of remainder: the Peano form needs only $n$ differentiability and writes the remainder as $o(h^n)$, while the Lagrange form needs $n+1$ differentiability and gives $\dfrac{f^{(n+1)}(c)}{(n+1)!} h^{n+1}$ for some $c$ between $a$ and $a+h$;
- The standard expansions: $\exp x = \sum_{k \ge 0} \dfrac{x^k}{k!}$, together with the alternating series for $\sin$ and $\cos$, matched to the function values in Lean through `HasSum`;
- One dimension and many, unified: `iteratedFDeriv` from Section 11.1.5 keeps Taylor's formula in the same shape on a normed space.

Derivatives, differentials, the mean value theorem, and Taylor expansions all describe the local behaviour of a function near a single point; what comes next is the accumulated effect over a whole interval, which is the subject of Chapter 11.2.

## 11.1.7 Further Reading

- *Mathematics in Lean*, Chapter 12 (Differential Calculus): [C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- The main file for derivatives in Mathlib is [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean);
- the auxiliary notion of secant slope lives in [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean);
- the mean value theorem and its applications are in [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean);
- the Fréchet derivative in higher dimensions is in [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean).
