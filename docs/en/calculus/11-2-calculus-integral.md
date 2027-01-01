# 11.2 Integrals and Series

The derivative is one special case of a limit; applying limits to sums over partitions gives the integral, and the fundamental theorem of calculus makes differentiation and integration inverse to each other.

Series are a third use: infinitely many additions compressed into one limit. Once every term becomes a function, "is the same starting point good for all points" becomes a question that has to be answered.

Only the core library is available here: `Real`, `MeasureTheory`, `intervalIntegral`, `HasSum`, and `Tendsto` are all missing (verified: unknown identifier). So this chapter writes finite sums by hand, states the definite integral and series convergence as ε-δ predicates, and proves what can be proved; whatever needs Mathlib is compared on paper only.

Three sentences to remember:

- the integral is "sum over a partition, then take the limit", $\int_a^b f = \lim \sum_k f(\xi_k)\,\Delta x_k$;
- the fundamental theorem, $\int_a^b f' = f(b)-f(a)$, computes an area as a difference of an antiderivative;
- a series is the limit of partial sums, and pointwise versus uniform convergence differ only in the position of one quantifier.

## 11.2.1 Partitions and Riemann Sums

Start with an example that needs no limit: let $f$ be $1$ on $[0,\tfrac12)$ and $3$ on $[\tfrac12,1]$. Its graph is two rectangles side by side, and the area is $1\times\tfrac12+3\times\tfrac12=2$.

The area under a curve is not that easy, so rectangles have to do the work. Take $f(x)=x$ on $[0,1]$ and cut it into four pieces, using the left endpoint as the height: the sum is $\tfrac14\bigl(0+\tfrac14+\tfrac12+\tfrac34\bigr)=\tfrac38$; eight pieces give $\tfrac7{16}$ and sixteen give $\tfrac{15}{32}$, creeping up on $\tfrac12$.

- each "height times width" is one small rectangle, and a piecewise constant function is computed exactly by finitely many rectangles;
- a general curve can only be squeezed by rectangles, and finer pieces give smaller errors;
- the sum of those rectangle areas is the Riemann sum, and the number it approaches is the integral.

Cut the interval $[a,b]$ into pieces, pick a point in each piece, multiply the value of the function there by the length of the piece, and add up:

$$
S = \sum_{k=0}^{n-1} f(\xi_k)\,\Delta x_k, \qquad \Delta x_k = x_{k+1}-x_k
$$

This is a Riemann sum. As the partition is refined, if all these sums are squeezed towards the same number, that number is the integral.

$$
\int_a^b f = \lim_{\max_k \Delta x_k \to 0} \sum_{k=0}^{n-1} f(\xi_k)\,\Delta x_k
$$

On paper, "refining" means sending the largest piece length to zero; in Lean the cheapest version is an equally spaced partition: a common step $\Delta$, with the $k$-th sample point at the left endpoint $a+k\Delta$.

The core library has no `Finset`, so a finite sum has to be defined by recursion, adding $n$ terms starting from $0$.

```lean
namespace Integ

-- Finite sums: a hand-written recursion, since the core library has no Finset
def sumRange (g : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumRange g n + g n

theorem sumRange_zero (g : Nat → Rat) : sumRange g 0 = 0 := rfl

theorem sumRange_succ (g : Nat → Rat) (n : Nat) :
    sumRange g (n + 1) = sumRange g n + g n := rfl

theorem sumRange_const (c : Rat) :
    ∀ n : Nat, sumRange (fun _ => c) n = (n : Rat) * c := by
  intro n
  induction n with
  | zero =>
    rw [sumRange_zero, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  | succ m ih =>
    rw [sumRange_succ, ih, Rat.natCast_add, Rat.add_mul,
      show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]

theorem sumRange_add (g h : Nat → Rat) : ∀ n : Nat,
    sumRange (fun k => g k + h k) n = sumRange g n + sumRange h n := by
  intro n
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, sumRange_zero, Rat.zero_add]
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    ac_rfl
```

- `sumRange g n` is $\sum_{k<n} g(k)$: a two-clause recursion, and `sumRange_succ` records what "one more term" looks like.
- `sumRange_const` is $\sum_{k<n} c = n\,c$: an induction whose only subtlety is writing $n+1$ as $n$ plus $1$, which `Rat.natCast_add` takes care of.
- `sumRange_add` says a finite sum is linear in the function: after the induction only one commutativity step is left, and `ac_rfl` closes it.
- Nothing here is infinite: every sum is finite, and the infinity only appears later, when the limit is taken.

With finite sums in hand, a Riemann sum is just "value at the sample point times step length", summed.

```lean
-- Riemann sum: left endpoints, step Δ, n pieces
def riemannSum (f : Rat → Rat) (a Δ : Rat) (n : Nat) : Rat :=
  sumRange (fun k => f (a + (k : Rat) * Δ) * Δ) n

theorem riemannSum_const (c a Δ : Rat) (n : Nat) :
    riemannSum (fun _ => c) a Δ n = (n : Rat) * (c * Δ) :=
  sumRange_const (c * Δ) n

theorem riemannSum_add (f g : Rat → Rat) (a Δ : Rat) (n : Nat) :
    riemannSum (fun x => f x + g x) a Δ n
      = riemannSum f a Δ n + riemannSum g a Δ n := by
  simp only [riemannSum, Rat.add_mul]
  exact sumRange_add _ _ n
```

- `riemannSum f a Δ n` samples at left endpoints: the $k$-th piece is $[a+k\Delta,\,a+(k+1)\Delta]$ and its height is $f(a+k\Delta)$.
- `riemannSum_const` quotes `sumRange_const`: for a constant function the Riemann sum is $n\cdot(c\Delta)$.
- `riemannSum_add` first splits $(f+g)\Delta$ into $f\Delta+g\Delta$ with `Rat.add_mul`, then applies linearity of finite sums.
- Together these two say "the Riemann sum is linear", the discrete shadow of linearity of the integral.

| Paper reasoning | Lean step |
| --- | --- |
| finite sum $\sum_{k<n} g(k)$ | `def sumRange`, two-clause recursion |
| $\sum_{k<n} c = nc$ | `sumRange_const`, induction plus `Rat.natCast_add` |
| linearity of sums | `sumRange_add`, `ac_rfl` |
| Riemann sum = sampled values times steps | `riemannSum f a Δ n`, left endpoints |
| linearity of Riemann sums | `riemannSum_add`, `Rat.add_mul` |

| Paper object | Mathlib counterpart |
| --- | --- |
| finite sums | `Finset.sum`, `Finset.range` |
| partitions and sample points | the partition structures of `BoxIntegral` |
| Riemann integral | `BoxIntegral.integral`, `MeasureTheory.integral` |
| continuous functions are integrable | `intervalIntegrable_of_continuousOn` and relatives |

## 11.2.2 Definite Integrals and Interval Integrals

Pushing the Riemann sum to a limit gives the definite integral: it is the name of the sentence "this limit exists".

$$
\forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\quad \left|\sum_{k=0}^{n-1} f(\xi_k)\Delta x_k - I\right| < \varepsilon
$$

Integrability in plain words: however the interval is cut and whichever point is taken in each piece, these sums all crowd towards the same number. Try $f(x)=3$ on $[0,1]$: every rectangle has height $3$, the total width is $1$, and the sum is always $3$, no matter how the cut is made.

Mathlib turns "integrate over $[a,b]$" into its own interval integral, written `∫ x in a..b, f x`; it is connected to the Lebesgue integral with respect to a measure by truncation.

The Lean definition has to dodge one trap: the step of an equally spaced partition is $\tfrac{b-a}{n}$, which is meaningless at $n=0$. So it uses $n+1$ pieces, whose denominator is never zero.

```lean
-- Division over the rationals: n * (c * (d / n)) = c * d
theorem mul_mul_div (c d n : Rat) (hn : n ≠ 0) : n * (c * (d / n)) = c * d := by
  rw [Rat.div_def, ← Rat.mul_assoc c d n⁻¹, ← Rat.mul_assoc n (c * d) n⁻¹,
    Rat.mul_comm n (c * d), Rat.mul_assoc (c * d) n n⁻¹,
    Rat.mul_inv_cancel n hn, Rat.mul_one]

theorem natCast_succ_ne_zero (n : Nat) : ((n + 1 : Nat) : Rat) ≠ 0 := by
  have h : 0 < ((n + 1 : Nat) : Rat) := by
    rw [Rat.natCast_pos]
    exact Nat.succ_pos n
  exact Rat.ne_of_gt h

-- Definite integral: the limit of Riemann sums
def HasIntegral (f : Rat → Rat) (a b I : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (riemannSum f a ((b - a) / ((n + 1 : Nat) : Rat)) (n + 1) - I).abs < ε

theorem hasIntegral_const (c a b : Rat) :
    HasIntegral (fun _ => c) a b (c * (b - a)) := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have hn : ((n + 1 : Nat) : Rat) ≠ 0 := natCast_succ_ne_zero n
  have h : riemannSum (fun _ => c) a ((b - a) / ((n + 1 : Nat) : Rat)) (n + 1)
      = c * (b - a) := by
    rw [riemannSum_const]
    exact mul_mul_div c (b - a) ((n + 1 : Nat) : Rat) hn
  rw [h, Rat.sub_self, Rat.abs_zero]
  exact hε
```

- `mul_mul_div` is a division patch: $n\cdot\bigl(c\cdot\tfrac{d}{n}\bigr)=c\,d$. The core library has no `ring`, so `Rat.div_def` is unfolded and the factors are reordered one step at a time.
- `natCast_succ_ne_zero` says $(n+1)$ is a nonzero rational: `Rat.natCast_pos` converts the claim to positivity of a natural number.
- `HasIntegral f a b I` writes the limit with $n+1$ pieces: $\forall \varepsilon\,\exists N\,\forall n\ge N$, the same quantifier pattern as sequence convergence in Section 3.4.1.
- `hasIntegral_const` computes the integral of a constant as $c\,(b-a)$: after simplifying, the Riemann sum equals $I$ and the remainder vanishes.

<figure markdown="span">
  <img src="../assets/figures/f19-integral.svg" alt="Approximating the area under a curve by five rectangles">
  <figcaption>Figure 11.2-1　Splitting the interval into five pieces and taking the height at the left endpoint of each, the sum of the rectangle areas approaches the area under the curve; finer partitions give smaller errors</figcaption>
</figure>

The figure is the whole construction of a Riemann sum:

- cut the interval into pieces, take a point in each piece, multiply the value there by the length of the piece to get one rectangle;
- the five rectangles add up to this Riemann sum, finer partitions shrink the error, and the limit is $\int_a^b f$;
- whether the rectangles sit above or below the curve decides whether the sum is an upper or a lower bound, and "the two bounds squeezing together" is exactly what integrability means.

Three standard properties of the interval integral follow from linearity of Riemann sums and from gluing intervals:

- linearity: $\int_a^b (f+g) = \int_a^b f + \int_a^b g$, the same idea as `riemannSum_add`;
- additivity: $\int_a^b f + \int_b^c f = \int_a^c f$, since the division point contributes no area;
- orientation: for $a > b$ one sets $\int_a^b f = -\int_b^a f$, which makes additivity hold for any three points.

| Paper reasoning | Lean step |
| --- | --- |
| definite integral = limit of Riemann sums | `HasIntegral f a b I`, $\forall \varepsilon\,\exists N$ |
| the step $\tfrac{b-a}{n+1}$ is nonzero | `natCast_succ_ne_zero` |
| integral of a constant | `hasIntegral_const`, vanishing remainder |
| linearity of the integral | paper: take the limit of `riemannSum_add` |
| additivity and orientation | paper: gluing and reversing |

| Paper object | Mathlib counterpart |
| --- | --- |
| interval integral | `∫ x in a..b, f x`, that is `intervalIntegral` |
| adjacent intervals | `integral_add_adjacent_intervals` |
| reversed interval | `integral_symm` |
| link to the Lebesgue integral | `integral_of_le`, `integral_Ioc_eq_integral_Ioo` |
| integrable on an interval | `IntervalIntegrable` |

## 11.2.3 The Two Directions of the Fundamental Theorem

The fundamental theorem says two things, in opposite directions.

The first direction reduces an integral to a difference of endpoint values:

$$
\int_a^b f' = f(b)-f(a)
$$

The second differentiates the integral with respect to its upper limit and returns the integrand:

$$
\frac{\mathrm{d}}{\mathrm{d}x}\int_a^x f = f(x)
$$

The second direction only needs $f$ continuous; the first also needs $f'$ to be integrable, or replaces that hypothesis by absolute continuity.

Walk through the first direction once with numbers: to compute $\int_0^1 2x\,\mathrm{d}x$, take $x^2$ as the antiderivative (its derivative is $2x$) and plug in the endpoints to get $1^2-0^2=1$, which is exactly the area of the triangle under $y=2x$ on $[0,1]$.

Both directions are the continuous version of "the sum of the differences is the difference of the endpoints". The discrete version can be proved first, and it needs only a telescoping sum.

$$
\sum_{k=0}^{n-1}\bigl(g(k)-g(k+1)\bigr) = g(0)-g(n)
$$

```lean
-- Summing differences: telescoping, the discrete fundamental theorem
theorem sumRange_telescope (g : Nat → Rat) : ∀ n : Nat,
    sumRange (fun k => g k - g (k + 1)) n = g 0 - g n := by
  intro n
  induction n with
  | zero => rw [sumRange_zero, Rat.sub_self]
  | succ m ih =>
    rw [sumRange_succ, ih]
    simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
    rw [show -g m + (g m + -g (m + 1)) = -g (m + 1) from by
      rw [← Rat.add_assoc (-g m) (g m) (-g (m + 1)), Rat.neg_add_cancel,
        Rat.zero_add]]
```

- The point of a telescoping sum is that the inner terms cancel pairwise: the induction step is left with $(g(0)-g(m))+(g(m)-g(m+1))$, and the middle term cancels itself.
- That cancellation is done by hand with `Rat.neg_add` and `Rat.neg_add_cancel`: the core library has no `ring`, so subtraction has to be spread into addition first.
- The conclusion is written $g(0)-g(n)$ rather than $g(n)-g(0)$: the direction of the difference matches the orientation convention for interval integrals, which are negative when $a>b$.
- In the continuous case the sum becomes an integral and the difference becomes a derivative, which is the first direction; the missing step in between is "Riemann sums converge to the integral", which needs integrability.

In Mathlib the first direction is `integral_deriv_eq_sub` or `integral_eq_sub_of_hasDerivAt`: given that $f$ is differentiable at each point of the interval and that $f'$ is integrable, the integral equals $f(b)-f(a)$.

Computing a definite integral then takes two steps: find an antiderivative and plug in the endpoints. The theorem matters because it is the only bridge between "area" and "rate of change": an area is a limit of sums over partitions, a rate of change is a limit of difference quotients, and a priori the two have nothing to do with each other.

| Paper reasoning | Lean step |
| --- | --- |
| sum of differences = endpoint difference | `sumRange_telescope`, induction plus cancellation |
| inner terms cancel pairwise | `Rat.neg_add_cancel`, by hand |
| integral = difference of antiderivative | paper: `integral_deriv_eq_sub` |
| differentiating the integral | paper: `integral_hasDerivAt_right` |
| the second direction only needs continuity | paper: continuity gives integrability |

| Paper object | Mathlib counterpart |
| --- | --- |
| first direction | `integral_deriv_eq_sub`, `integral_eq_sub_of_hasDerivAt` |
| second direction | `integral_hasDerivAt_right` and relatives |
| absolutely continuous version | `integral_eq_sub_of_absolutelyContinuous` and relatives |
| antiderivative | a combination of `Function.comp` and `deriv`, no separate type |

## 11.2.4 Series and Partial Sums

A series is not "adding forever"; it is the limit of the sequence of partial sums.

Compute the simplest one first: $1+\tfrac12+\tfrac14+\cdots$ has partial sums $1,\tfrac32,\tfrac74,\tfrac{15}8,\dots$, and each added term halves the distance to $2$. "Does adding on and on settle near one number" is exactly this question.

$$
\sum_{k\ge 0} a_k = s \iff \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ \left|\sum_{k<n} a_k - s\right| < \varepsilon
$$

The left-hand side is only a notation; the right-hand side is the definition. The `sumRange` written by hand in Section 11.2.1 is precisely the partial sum, so series need almost nothing new in this language.

```lean
-- Series: the limit of partial sums
def HasSum (a : Nat → Rat) (s : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (sumRange a n - s).abs < ε

theorem sumRange_stable {a : Nat → Rat} {N : Nat}
    (h : ∀ k : Nat, N ≤ k → a k = 0) :
    ∀ d : Nat, sumRange a (N + d) = sumRange a N := by
  intro d
  induction d with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
    rw [Nat.add_succ, sumRange_succ, ih, h (N + m) (Nat.le_add_right N m),
      Rat.add_zero]

theorem hasSum_of_eventually_zero {a : Nat → Rat} {N : Nat}
    (h : ∀ k : Nat, N ≤ k → a k = 0) : HasSum a (sumRange a N) := by
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ := Nat.le.dest hn
  rw [← hd, sumRange_stable h, Rat.sub_self, Rat.abs_zero]
  exact hε
```

- `HasSum a s` is the quantifier line above: the difference between a partial sum and $s$ is squeezed by $\varepsilon$, exactly as in sequence convergence in Section 3.4.1.
- `sumRange_stable` says "if all terms from $N$ on vanish, the partial sums stop changing from index $N$": the induction step kills the newly added term with one hypothesis.
- `hasSum_of_eventually_zero` then follows at once: the series converges to the $N$-th partial sum, and the remainder is identically zero.
- `Nat.le.dest` writes $N \le n$ as $n = N + d$, so the induction can run along $d$ instead of splitting into cases on $n$.

<figure markdown="span">
  <img src="../assets/figures/f20-series.svg" alt="Partial sums approaching the limit π²/6 term by term">
  <figcaption>Figure 11.2-2　The partial sums sₙ approach π²/6 as n grows: the dots crowd towards the dashed line, and it is this sequence of partial sums that converges</figcaption>
</figure>

The figure shows convergence itself:

- each added term gives a new partial sum $s_n$, and the dots get closer and closer to the dashed line;
- the target is $\pi^2/6$, the sum of the series;
- "crowding towards one point" is exactly the content of `HasSum`, which this section states as a limit of partial sums.

Two kinds of convergence have to be kept apart:

- absolute convergence: $\sum |a_k|$ converges, and then rearrangement and grouping are free;
- conditional convergence: $\sum a_k$ converges while $\sum |a_k|$ diverges; the alternating harmonic series $\sum (-1)^k/(k+1)$ is the standard example, and rearranging it changes the sum.

The comparison test and the $p$-series are the usual tools: $\sum 1/k^p$ converges exactly when $p>1$. The harmonic series $p=1$ diverges, while $p=2$ sums to $\pi^2/6$, which is the dashed line of Figure 11.2-2.

| Paper reasoning | Lean step |
| --- | --- |
| series = limit of partial sums | `HasSum a s`, $\forall \varepsilon\,\exists N$ |
| partial sums are finite sums | reuse `sumRange` |
| eventually zero ⇒ convergent | `hasSum_of_eventually_zero` |
| writing $N \le n$ as $n=N+d$ | `Nat.le.dest` |
| absolute convergence ⇒ convergence | paper: triangle inequality |

| Paper object | Mathlib counterpart |
| --- | --- |
| series converges to $s$ | `HasSum a s` |
| summable | `Summable a`, that is $\exists s,\ \texttt{HasSum}\ a\ s$ |
| $p$-series | `Real.summable_one_div_nat_rpow` |
| geometric series | `hasSum_geometric_of_lt_one` and relatives |
| absolute convergence | `Summable` applied to `‖·‖` |

## 11.2.5 Series of Functions and Pointwise Convergence

Replacing every term by a function gives a series of functions; once $x$ is fixed, it is just a numerical series.

The definition of pointwise convergence says exactly that:

$$
\forall x,\ \forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ |u_n(x)-g(x)| < \varepsilon
$$

The order of the quantifiers deserves attention: $N$ appears after $x$, so $N$ may depend on $x$.

Try $u_n(x)=x^n$ at two points: making $u_n(0.5)$ smaller than $0.01$ needs only $n\ge 7$, while making $u_n(0.99)$ smaller than $0.01$ needs $n\ge 459$. The starting index varies with $x$, so here $N$ must be allowed to depend on $x$.

```lean
-- Pointwise convergence: the starting index N may depend on x
def PointwiseConv (u : Nat → Rat → Rat) (g : Rat → Rat) : Prop :=
  ∀ x, ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → (u n x - g x).abs < ε
```

- `PointwiseConv u g` puts $\forall x$ outermost: fix the point first and talk about convergence afterwards, so the starting index $N$ may vary with $x$.
- Nothing in the definition asks for a single index working for all $x$ together, which is why pointwise convergence is a weak condition.
- Taking `u n` to be the partial sum $\sum_{k<n} f_k$ gives pointwise convergence of a series of functions, differing from `HasSum` in Section 11.2.4 by one $\forall x$.

The price of a weak condition is that good properties are not preserved. A counterexample fits on paper: $u_n(x) = x^n$ on $[0,1]$ converges pointwise to " $0$ for $x<1$ and $1$ at $x=1$ ", and every $u_n$ is continuous while the limit is not.

With pointwise convergence alone, limits cannot be exchanged with integrals or derivatives:

- $\lim_n \int_0^1 u_n \ne \int_0^1 \lim_n u_n$ can happen, and the exchange needs an extra uniform estimate;
- $\lim_n u_n' \ne (\lim_n u_n)'$ can happen as well, derivatives being more sensitive than values;
- to exchange, one has to upgrade "for each $x$ there is $N$" to "there is one $N$ that works for all $x$", which is the next section.

| Paper reasoning | Lean step |
| --- | --- |
| pointwise convergence: fix $x$ first | `PointwiseConv u g`, with $\forall x$ outermost |
| $N$ may depend on $x$ | quantifier order $\forall x\,\forall\varepsilon\,\exists N$ |
| pointwise convergence of a series of functions | take `u n` to be a partial sum, add $\forall x$ |
| continuous functions may converge to a discontinuous one | paper: $x^n$ on $[0,1]$ |

| Paper object | Mathlib counterpart |
| --- | --- |
| pointwise convergence | `∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))` |
| series of functions | `HasSum (fun k => f k x) (g x)`, pointwise |
| radius of convergence | `FormalMultilinearSeries.radius` and relatives |

## 11.2.6 Uniform Convergence and Exchanging Limits

Uniform convergence demands that one $N$ serves every $x$: move $\exists N$ in front of $\forall x$.

$$
\forall \varepsilon>0,\ \exists N,\ \forall n \ge N,\ \forall x,\ |u_n(x)-g(x)| < \varepsilon
$$

The two definitions differ only in the order of two quantifiers, but the content differs a lot: uniform convergence is strictly stronger than pointwise convergence.

The two points of the previous section already show the gap: $x=0.99$ needs $459$ terms, and an $x$ closer to $1$ needs even more. No fixed $N$ survives some $x$ closer to $1$, so $x^n$ converges pointwise to $0$ on $[0,1)$ but no single $N$ serves every $x$.

```lean
-- Uniform convergence: one N serves every x
def UniformConv (u : Nat → Rat → Rat) (g : Rat → Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ x, (u n x - g x).abs < ε

theorem pointwiseConv_of_uniformConv {u : Nat → Rat → Rat} {g : Rat → Rat}
    (h : UniformConv u g) : PointwiseConv u g := by
  intro x ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN n hn x⟩

end Integ
```

- `UniformConv u g` puts $\exists N$ before $\forall x$: one starting index controls every point.
- `pointwiseConv_of_uniformConv` only moves the quantifier: take $N$ first, then use it for each $x$.
- The converse fails, with $x^n$ as the counterexample: to converge uniformly to $0$, taking $\varepsilon=\tfrac12$ leaves no $N$ that works for all $x$.
- The proof uses nothing about $u$ and $g$; it is purely an exchange of quantifiers, which is the entire meaning of the word "uniform".

The payoff of uniform convergence is that limits commute with continuity, integrals, and derivatives:

- a uniformly convergent sequence of continuous functions has a continuous limit;
- under uniform convergence one may integrate term by term, $\int \sum f_k = \sum \int f_k$;
- differentiating term by term needs more: $f_k'$ must converge uniformly and $f_k$ must converge at one point, and then $(\sum f_k)' = \sum f_k'$.

The Weierstrass M-test is the handiest tool for uniform convergence: if $\sum_k \lVert f_k\rVert_\infty$ converges, then $\sum_k f_k$ converges uniformly.

$$
\sum_{k\ge 0} \sup_x |f_k(x)| < \infty \implies \sum_{k\ge 0} f_k \text{ converges uniformly}
$$

Its proof uses only "treat the supremum as a constant": $|\sum_{k<n} f_k(x)| \le \sum_{k<n}\lVert f_k\rVert_\infty$, and the right-hand side does not depend on $x$.

| Paper reasoning | Lean step |
| --- | --- |
| uniform: one $N$ for all $x$ | `UniformConv u g`, with $\exists N$ before $\forall x$ |
| uniform ⇒ pointwise | `pointwiseConv_of_uniformConv`, move the quantifier |
| pointwise $\not\Rightarrow$ uniform | paper: $x^n$ on $[0,1]$ |
| uniform convergence preserves continuity | paper: the $\varepsilon/3$ argument |
| M-test | paper: treat the supremum as a constant |

| Paper object | Mathlib counterpart |
| --- | --- |
| uniform convergence | `TendstoUniformly u g atTop` |
| uniform limits of continuous functions | `TendstoUniformly.continuous` and relatives |
| M-test | `tendstoUniformly_series_of_norm_bounded` and relatives |
| term-by-term integration | `intervalIntegral.integral_tsum` and relatives |
| term-by-term differentiation | `hasDerivAt_tsum_of_isUniform` and relatives |

## 11.2.7 Further Reading

- *Mathematics in Lean*, Chapter 13 (Integration and Measure Theory): [C13_Integration_and_Measure_Theory.html](https://leanprover-community.github.io/mathematics_in_lean/C13_Integration_and_Measure_Theory.html)
- The main file for interval integrals in Mathlib is [`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean);
- the fundamental theorem of calculus itself is in [`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean);
- the construction of the Lebesgue integral is in [`Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean);
- Chapter 11 of *Mathematics in Lean* (Topology): [C11_Topology.html](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) treats uniform continuity and uniform spaces, the topological language that uniform convergence is phrased in;
- numerical series and $p$-series are in [`Mathlib/Analysis/PSeries.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/PSeries.lean);
- exchanging limits with derivatives under uniform convergence is in [`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean);
- the general framework for infinite sums is in [`Mathlib/Topology/Algebra/InfiniteSum/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/InfiniteSum/Basic.lean).

The code in this chapter was compiled with `lean` from Lean 3.36.0 (`leanprover--lean4---v4.36.0`) directly, without loading Mathlib.
