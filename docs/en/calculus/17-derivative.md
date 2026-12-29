# 8.1 Derivatives and Differentials

<p class="lede">Chapter 4.4 turned "being close" into a chain of inequalities in ε and N, and Chapter 5.1 abstracted that chain into neighborhoods. This chapter returns to the original quotient: $\tfrac{f(a+h)-f(a)}{h}$. The derivative is its limit as $h \to 0$, and the differential is the linear approximation that this limit provides.</p>

!!! note "Work in progress"

    This chapter currently has only its structural skeleton; the prose and figures are still being written.

## 8.1.1 Difference Quotients and Derivatives

The derivative writes "the rate of change at a point" as a limit: fix $a$, let the increment $h$ tend to zero, and the limit of the difference quotient is $f'(a)$. This section puts that definition into a form Lean can unfold, and connects it to the convergence definition of Chapter 4.4.

- The Mathlib definitions of difference quotient and derivative (`HasDerivAt`, `deriv`), together with the auxiliary notions `slope` and `dslope` that tie the slope of a secant to `deriv`;
- How the derivative relates to `TendsTo` from Chapter 4.4: $h \to 0$ is a limit in the filter sense, and a sequence is only one path through it;
- Differentiable implies continuous, but not conversely — the standard counterexample is $x \mapsto |x|$ at $0$.

## 8.1.2 Differentiation Rules

The rules of differentiation reduce the derivative of a complicated expression to the derivatives of simple ones. This section states the four rules — linearity, product, quotient, composition — in that order, and records the shape in which Lean lets you apply them.

- The four rules, and the trick every proof uses: rewrite the increment $h$ as a difference of two pieces (for the product rule the middle term is $f(x+h)g(x)$);
- The derivative table for elementary functions — polynomials, $\exp$, $\log$, $\sin$, $\cos$ — and how much of it `simp` handles on its own;
- The chain rule in change of coordinates, and its link to the linear approximation of Section 8.1.3.

## 8.1.3 Differentials and Linear Approximation

The derivative provides a linear approximation: $f(a+h) \approx f(a) + f'(a)h$, with an error that tends to zero faster than $h$. This section states the approximation as a first-order expansion, and explains why in higher dimensions the differential has to become a linear map.

- The first-order expansion $f(a+h) = f(a) + f'(a)h + o(h)$, and how it is written in Lean with little-o notation;
- Where the notation $\mathrm{d}f = f'(a)\,\mathrm{d}x$ comes from: it is precisely the linear function given by the tangent line;
- From the one-dimensional derivative to the Fréchet derivative on $\mathbb{R}^n$: in higher dimensions "divide by $h$" makes no sense any more, so one can only say "after subtracting a linear map the remainder is $o(h)$".

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="A secant tending to a tangent: the derivative as the limit of difference quotients">
  <figcaption>Figure 8.1-1　The slope of the secant PQ is the difference quotient; as Q slides along the curve towards P, the secant settles onto the tangent at P</figcaption>
</figure>

## 8.1.4 Further Reading

- *Mathematics in Lean*, Chapter 12 (Differential Calculus): [C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- The main file for derivatives in Mathlib is [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean);
- the auxiliary notion of secant slope lives in [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean);
- the mean value theorem and its applications are in [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean);
- the Fréchet derivative in higher dimensions is in [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean).
