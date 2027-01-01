# 11.1 Derivatives and Differentials

Section 3.4.1 onwards turned "being close" into a chain of inequalities in ε and N, and Chapter 10.1 abstracted that chain into neighborhoods.

This chapter returns to the original quotient: $\tfrac{f(a+h)-f(a)}{h}$. The derivative is its limit as $h \to 0$, and the differential is the linear approximation that this limit provides.

Only the core library is available here: `Real`, `HasDerivAt`, `Tendsto`, and `Filter` are all missing (verified: unknown identifier). So this chapter builds an ε-δ version of the derivative on `Rat`, where the theorems still go through; whatever needs Mathlib is compared on paper only, with the Mathlib names spelled out.

Three sentences to remember:

- the derivative is the limit of the difference quotient: $\forall \varepsilon>0,\ \exists \delta>0,\ 0<|h|<\delta \Rightarrow \left|\tfrac{f(x+h)-f(x)}{h}-f'(x)\right|<\varepsilon$;
- the differential replaces $f(x+h)$ by $f(x)+f'(x)h$, with a remainder that tends to zero faster than $h$;
- the mean value theorem translates "the sign of the derivative" into "growth or decay", and its proof needs completeness, so this chapter does it on paper only.

## 11.1.1 Difference Quotients and Derivatives

Start from the secant line you have drawn before. On $f(x)=x^2$ take $P=(3,9)$ and $Q=(3+h,(3+h)^2)$; the slope of the line through them is

$$
\frac{(3+h)^2-9}{h}=\frac{6h+h^2}{h}=6+h
$$

At $h=1$ the slope is $7$, at $h=0.1$ it is $6.1$, at $h=0.001$ it is $6.001$: the smaller $h$ is, the closer this line comes to a line of slope $6$.

- this slope is the difference quotient: how much $f$ gains per unit of $x$ while $x$ moves from $3$ to $3+h$;
- as $h\to 0$ the secant settles onto a line called the tangent, and its slope $6$ is the derivative of $f$ at $x=3$;
- "a sequence of numbers settling near one number" is all a limit is, and nobody has to say what $h$ equals.

The derivative writes "the rate of change at a point" as a limit: fix $a$ and let the increment $h$ tend to zero.

$$
f'(a) = \lim_{h \to 0} \frac{f(a+h)-f(a)}{h}
$$

The numerator is the increment of the function, the denominator the increment of the variable, and the quotient says how much function value one unit of variable buys. This quotient is the difference quotient; it uses only the four operations, so it can be written down over `Rat`.

To put "limit" into Lean, one only has to replace the ε-N statement of Section 3.4.1 by an ε-δ one: the index $n$ becomes a rational $h$, and $n \ge N$ becomes $0 < |h| < \delta$.

When the difference quotient has a limit, $f$ is called differentiable at $a$ and that limit is written $f'(a)$; when no limit exists, $f$ is not differentiable there, and $|x|$ at $0$ is such a case.

```lean
namespace Deriv

-- Difference quotient
def slope (f : Rat → Rat) (a h : Rat) : Rat := (f (a + h) - f a) / h

-- Differentiable: the ε-δ limit of the difference quotient
def HasDerivAt (f : Rat → Rat) (f' x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h ≠ 0 → h.abs < δ → (slope f x h - f').abs < ε

theorem hasDerivAt_const (c x : Rat) : HasDerivAt (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ _ => ?_⟩
  have h0 : slope (fun _ => c) x h - 0 = 0 := by
    rw [slope, Rat.sub_self]
    simp only [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, Rat.div_def,
      Rat.zero_mul]
  rw [h0, Rat.abs_zero]
  exact hε

theorem hasDerivAt_id (x : Rat) : HasDerivAt (fun y => y) 1 x := by
  intro ε hε
  refine ⟨1, by decide, fun h hh _ => ?_⟩
  have h0 : slope (fun y => y) x h - 1 = 0 := by
    rw [slope, Rat.add_comm x h, Rat.add_sub_cancel, Rat.div_def,
      Rat.mul_inv_cancel h hh, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact hε
```

- `slope f a h` is $\tfrac{f(a+h)-f(a)}{h}$; it gets its own name because every later proof refers to it instead of spelling it out.
- `HasDerivAt f f' x` says "once $h$ is small enough, the difference quotient is within $\varepsilon$ of $f'$", with the quantifiers in the same order as the convergence definition of Section 3.4.1.
- The difference quotient of a constant function is $0$, and that of the identity is $1$: both proofs only simplify the quotient to a constant and close with `Rat.abs_zero`.
- The hypothesis `h ≠ 0` cannot be dropped: the core library defines $1/0$ to be $0$, and allowing $h=0$ would let that artificial value pollute the definition.

A derivative, when it exists, is unique: two ε-δ statements squeeze the same difference quotient, so they can only squeeze out the same value.

$$
\left|f' - g'\right| \le \left|f' - q\right| + \left|q - g'\right| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon
$$

To move that paper argument into Lean, one first has to supply a few small tools the core library lacks: transitivity of the order, upper and lower bounds for the absolute value, and "adding two inequalities".

```lean
-- Patch: transitivity of the order and bounds for the absolute value

theorem lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h2, fun h => h1.2 (Rat.le_trans h2 h)⟩

theorem lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h2 ⊢
  exact ⟨Rat.le_trans h1 h2.1, fun h => h2.2 (Rat.le_trans h h1)⟩

theorem le_abs (x : Rat) : x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_refl
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_trans h (by simpa using Rat.neg_le_neg h)

theorem neg_le_abs (x : Rat) : -x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (by simpa using Rat.neg_le_neg h) h
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_refl

theorem abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  have hx := le_abs x
  have hy := le_abs y
  have hnx := neg_le_abs x
  have hny := neg_le_abs y
  rcases Rat.le_total (a := 0) (b := x + y) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hy)
      (Rat.add_le_add_right.mpr hx)
  · rw [Rat.abs_of_nonpos h, Rat.neg_add]
    exact Rat.le_trans (Rat.add_le_add_left.mpr hny)
      (Rat.add_le_add_right.mpr hnx)

theorem neg_lt_of_abs_lt {x ε : Rat} (hε : 0 < ε) (h : x.abs < ε) : -ε < x := by
  rw [Rat.abs] at h
  split at h
  · rename_i hx
    have h1 : -ε < 0 := by
      rw [Rat.neg_lt_iff, Rat.neg_zero]
      exact hε
    exact lt_of_lt_of_le h1 hx
  · have h1 : -x < -(-ε) := by
      rwa [Rat.neg_neg]
    exact Rat.neg_lt_neg_iff.mp h1
```

- `lt_of_lt_of_le` and `lt_of_le_of_lt` are patches: the core library has `Rat.le_trans` but no "less-than followed by less-or-equal", so one splits both sides with `Rat.lt_iff_le_and_not_ge` and glues the two halves.
- `abs_add_le` is the triangle inequality, written exactly as in Section 10.1.1: split on the sign of $x+y$ and finish with `Rat.abs_of_nonneg` and `Rat.abs_of_nonpos`.
- `neg_lt_of_abs_lt` turns $|x|<\varepsilon$ into $-\varepsilon<x$: the nonnegative branch first builds $-\varepsilon<0$ from $0<\varepsilon$, while the nonpositive branch aligns the signs with `Rat.neg_neg` and `Rat.neg_lt_neg_iff`.
- None of these is mathematics: they fill in arithmetic that the core library omits. In Mathlib they are called `lt_of_lt_of_le`, `abs_add`, and `abs_lt`.

```lean
-- Patch: combining two "add one more" steps

theorem add_lt_add_of_lt_of_le {a b c d : Rat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  lt_of_lt_of_le (Rat.add_lt_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem add_lt_add_of_lt_of_lt {a b c d : Rat} (h1 : a < b) (h2 : c < d) :
    a + c < b + d :=
  add_lt_add_of_lt_of_le h1 (Rat.le_of_lt h2)
```

- `add_lt_add_of_lt_of_le` is "less-than plus less-or-equal is less-than": add the right summand to both sides, then join with one `lt_of_lt_of_le`.
- `add_lt_add_of_lt_of_lt` is the fully strict version, one line away through `Rat.le_of_lt`.
- The core library has no `add_lt_add`, so "two halves of ε add up" has to be assembled by hand once.

Three more tools are needed: the decomposition $2 = 1+1$, halving, and "the smaller of two numbers". All three exist to split $\varepsilon$ into two parts and to merge two $\delta$ into one.

```lean
-- Patch: splitting 2, halving, the smaller of two, and rearrangement

theorem two_eq : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1

theorem two_mul (x : Rat) : (2 : Rat) * x = x + x := by
  rw [two_eq, Rat.add_mul, Rat.one_mul]

theorem half_pos {ε : Rat} (hε : 0 < ε) : 0 < ε / 2 := by
  rw [Rat.lt_div_iff (by decide : (0 : Rat) < 2), Rat.zero_mul]
  exact hε

theorem half_add_half (ε : Rat) : ε / 2 + ε / 2 = ε := by
  rw [Rat.div_def, ← Rat.add_mul]
  rw [show ε + ε = ε * 2 from by rw [two_eq, Rat.mul_add, Rat.mul_one]]
  rw [Rat.mul_assoc, Rat.mul_inv_cancel (2 : Rat) (by decide), Rat.mul_one]

theorem half_lt_self {δ : Rat} (hδ : 0 < δ) : δ / 2 < δ := by
  rw [Rat.div_lt_iff (by decide : (0 : Rat) < 2), Rat.mul_comm δ 2, two_mul]
  have h' : δ + 0 < δ + δ :=
    (Rat.add_lt_add_left (c := δ) (a := 0) (b := δ)).mpr hδ
  rwa [Rat.add_zero] at h'

theorem sub_add_sub_cancel (a b c : Rat) : (a - b) + (b - c) = a - c := by
  simp only [Rat.sub_eq_add_neg, Rat.add_assoc]
  rw [show -b + (b + -c) = -c from by
    rw [← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]]

theorem add_sub_self (p q : Rat) : p + q - p = q := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc]
  rw [Rat.add_comm q (-p), ← Rat.add_assoc p (-p) q, Rat.add_neg_cancel,
    Rat.zero_add]

def minRat (a b : Rat) : Rat := if a ≤ b then a else b

theorem minRat_le_left (a b : Rat) : minRat a b ≤ a := by
  unfold minRat
  split
  · exact Rat.le_refl
  · rename_i h
    exact Rat.le_of_lt (Rat.not_le.mp h)

theorem minRat_le_right (a b : Rat) : minRat a b ≤ b := by
  unfold minRat
  split
  · rename_i h
    exact h
  · exact Rat.le_refl

theorem minRat_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < minRat a b := by
  unfold minRat
  split
  · exact ha
  · exact hb
```

- `two_eq` obtains $2 = 1+1$ from `Rat.natCast_add`: `2` is a Nat literal, the core library does not offer this decomposition, and `decide` cannot settle it either.
- `half_add_half` is $\tfrac{\varepsilon}{2}+\tfrac{\varepsilon}{2}=\varepsilon$: `Rat.div_def` turns division into multiplication by an inverse, then `Rat.add_mul` pulls out the common factor.
- `minRat` and its three lemmas come from the same place as the smaller-radius trick of Section 10.1.2: to combine two "small enough" $\delta$ one always takes the smaller.
- `sub_add_sub_cancel` and `add_sub_self` are two rearrangements: the core library has no `ring`, and `ac_rfl` only knows addition, not subtraction, so identities such as $(a-b)+(b-c)=a-c$ have to be rewritten by hand.

With these tools, uniqueness is a single triangle inequality.

```lean
-- Uniqueness: two derivatives of one function at one point are equal
theorem deriv_unique {f : Rat → Rat} {f' g' x : Rat}
    (h1 : HasDerivAt f f' x) (h2 : HasDerivAt f g' x) : f' = g' := by
  have key : ∀ ε, 0 < ε → (f' - g').abs < ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, h1'⟩ := h1 (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, h2'⟩ := h2 (ε / 2) (half_pos hε)
    have hd : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
    have hpos : 0 < minRat δ1 δ2 / 2 := half_pos hd
    have hne : minRat δ1 δ2 / 2 ≠ 0 := Rat.ne_of_gt hpos
    have hlt : minRat δ1 δ2 / 2 < minRat δ1 δ2 := half_lt_self hd
    have habs : (minRat δ1 δ2 / 2).abs = minRat δ1 δ2 / 2 :=
      Rat.abs_of_nonneg (Rat.le_of_lt hpos)
    have ha := h1' _ hne (by
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_left δ1 δ2))
    have hb := h2' _ hne (by
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_right δ1 δ2))
    have hlow : (f' - slope f x (minRat δ1 δ2 / 2)).abs < ε / 2 := by
      rw [← Rat.neg_sub (slope f x (minRat δ1 δ2 / 2)) f', Rat.abs_neg]
      exact ha
    have hsum : (f' - slope f x (minRat δ1 δ2 / 2)).abs
        + (slope f x (minRat δ1 δ2 / 2) - g').abs < ε := by
      have h := add_lt_add_of_lt_of_lt hlow hb
      rwa [half_add_half ε] at h
    have hle : (f' - g').abs ≤ (f' - slope f x (minRat δ1 δ2 / 2)).abs
        + (slope f x (minRat δ1 δ2 / 2) - g').abs := by
      rw [← sub_add_sub_cancel f' (slope f x (minRat δ1 δ2 / 2)) g']
      exact abs_add_le _ _
    exact lt_of_le_of_lt hle hsum
  have h0 : f' - g' = 0 := by
    have hle : (f' - g').abs ≤ 0 := by
      rw [← Rat.not_lt]
      intro hpos
      exact Rat.lt_irrefl (a := (f' - g').abs) (key _ hpos)
    rw [← Rat.abs_eq_zero_iff]
    exact Rat.le_antisymm hle Rat.abs_nonneg
  have hfin : f' - g' + g' = 0 + g' := by rw [h0]
  rwa [Rat.sub_add_cancel, Rat.zero_add] at hfin
```

- The witness is $\delta=\min(\delta_1,\delta_2)/2$: it is smaller than both $\delta$ and still positive, so both derivative hypotheses apply to the same $h$.
- `ha` and `hb` replace $|f'-q|$ by $|q-f'|$ before using the hypotheses: `Rat.neg_sub` and `Rat.abs_neg` do nothing but move a sign.
- `hle` splits $f'-g'$ into two pieces with `sub_add_sub_cancel`, and `abs_add_le` gives the triangle inequality; `hsum` collects $\varepsilon$ with `add_lt_add_of_lt_of_lt` and `half_add_half`.
- The ending turns "for every $\varepsilon>0$, $|f'-g'|<\varepsilon$" into $f'=g'$: `Rat.not_lt` restates the goal as a contradiction, and taking $\varepsilon=|f'-g'|$ collides with `Rat.lt_irrefl`.

| Paper reasoning | Lean step |
| --- | --- |
| difference quotient = ratio of increments | `def slope f a h := (f (a + h) - f a) / h` |
| derivative = limit of difference quotients | `HasDerivAt`, $\forall \varepsilon\,\exists \delta$, with `h ≠ 0` in the definition |
| derivative of $c$ is $0$ | `hasDerivAt_const`, `Rat.sub_self` then `Rat.abs_zero` |
| derivative of $x$ is $1$ | `hasDerivAt_id`, `Rat.mul_inv_cancel` |
| the derivative is unique | triangle inequality plus halving, see `deriv_unique` |

| Paper object | Mathlib counterpart |
| --- | --- |
| difference quotient | `slope f a b`, and `dslope` |
| differentiable | `HasDerivAt f f' x` |
| derivative function | `deriv f` |
| limit as $h \to 0$ | `Tendsto (slope f a) (𝓝[≠] a) (𝓝 f')` |
| equivalence of the two | `hasDerivAt_iff_tendsto_slope` and relatives |

## 11.1.2 Differentiation Rules

The rules of differentiation reduce the derivative of a complicated expression to the derivatives of simple ones. This section lists the four rules — linearity, product, quotient, composition — in that order, and proves the two that fit in the core library.

Linearity has two halves: sums and constant multiples.

$$
(f+g)'(x) = f'(x) + g'(x), \qquad (c\,f)'(x) = c\,f'(x)
$$

The skeleton is the same in both cases: write the difference quotient as a sum of two pieces, then bound the two errors separately with the triangle inequality.

$$
\frac{(f+g)(x+h)-(f+g)(x)}{h} = \frac{f(x+h)-f(x)}{h} + \frac{g(x+h)-g(x)}{h}
$$

```lean
-- Derivatives of sums and constant multiples
theorem hasDerivAt_add {f g : Rat → Rat} {f' g' x : Rat}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε / 2) (half_pos hε)
  have hd : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
  refine ⟨minRat δ1 δ2, hd, fun h hh hlt => ?_⟩
  have h1' := h1 h hh (lt_of_lt_of_le hlt (minRat_le_left δ1 δ2))
  have h2' := h2 h hh (lt_of_lt_of_le hlt (minRat_le_right δ1 δ2))
  have hnum : f (x + h) + g (x + h) - (f x + g x)
      = (f (x + h) - f x) + (g (x + h) - g x) := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl
  have hs : slope (fun y => f y + g y) x h = slope f x h + slope g x h := by
    simp only [slope]
    rw [hnum]
    simp only [Rat.div_def]
    exact Rat.add_mul _ _ _
  have he : slope f x h + slope g x h - (f' + g')
      = (slope f x h - f') + (slope g x h - g') := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl
  rw [hs, he]
  have hle : ((slope f x h - f') + (slope g x h - g')).abs
      ≤ (slope f x h - f').abs + (slope g x h - g').abs := abs_add_le _ _
  have hlt : (slope f x h - f').abs + (slope g x h - g').abs < ε := by
    have h := add_lt_add_of_lt_of_lt h1' h2'
    rwa [half_add_half ε] at h
  exact lt_of_le_of_lt hle hlt

theorem hasDerivAt_const_mul (c x : Rat) : HasDerivAt (fun y => c * y) c x := by
  intro ε hε
  refine ⟨1, by decide, fun h hh _ => ?_⟩
  have hnum : c * (x + h) - c * x = c * h := by
    rw [Rat.mul_add]
    exact add_sub_self _ _
  have h0 : slope (fun y => c * y) x h - c = 0 := by
    rw [slope, hnum, Rat.mul_div_cancel hh, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact hε
```

- `hnum` is pure additive rearrangement: `Rat.neg_add` splits $-(f x+g x)$, and `ac_rfl` aligns the two sides by commutativity.
- `hs` shows the difference quotient is linear in the function: `Rat.div_def` turns all three divisions into multiplication by an inverse, and one `Rat.add_mul` pulls out the common factor.
- `he` pairs the two errors up again, and `hle`/`hlt` finish with the triangle inequality and halving, the same skeleton as the uniqueness proof of Section 11.1.1.
- In `hasDerivAt_const_mul` the difference quotient equals $c$ identically: `Rat.mul_add` expands, `add_sub_self` cancels $c x$, and `Rat.mul_div_cancel` cancels $h$.

The product rule and the chain rule stay on paper in this chapter: both proofs first write the increment as a difference of two pieces, the middle term being $f(x+h)g(x)$ for the product rule and $g(x+h)-g(x)$ for the chain rule.

$$
(fg)'(x) = f'(x)g(x) + f(x)g'(x), \qquad (f\circ g)'(x) = f'(g(x))\,g'(x)
$$

On paper these need only "add and subtract one term"; in Lean the same rearrangement becomes a dozen `rw` steps, because the core library has neither `ring` nor a commutative instance for multiplication that `ac_rfl` could use.

In plain words, continuity says that a small move in $x$ produces only a small move in $f(x)$: the graph has no break. Differentiability is stronger: $|x|$ is perfectly connected at $0$, yet the secant slopes are $-1$ on the left and $1$ on the right, so no single tangent exists and the function is not differentiable there.

Differentiable implies continuous: the difference quotient times $h$ is the increment of the function.

$$
f(x+h)-f(x) = \frac{f(x+h)-f(x)}{h}\cdot h
$$

The right-hand side is a bounded difference quotient times an $h$ that tends to zero, hence tends to zero. Writing this down requires $|ab| = |a||b|$ first.

```lean
theorem abs_mul_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y).abs = x.abs * y.abs := by
  rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg hy,
    Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]

theorem abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;>
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · exact abs_mul_of_nonneg hx hy
  · have hy' : 0 ≤ -y := by simpa using Rat.neg_le_neg hy
    have e : x * y = -(x * -y) := by rw [Rat.mul_neg, Rat.neg_neg]
    rw [e, Rat.abs_neg, abs_mul_of_nonneg hx hy', Rat.abs_neg]
  · have hx' : 0 ≤ -x := by simpa using Rat.neg_le_neg hx
    have e : x * y = -(-x * y) := by rw [Rat.neg_mul, Rat.neg_neg]
    rw [e, Rat.abs_neg, abs_mul_of_nonneg hx' hy, Rat.abs_neg]
  · have hx' : 0 ≤ -x := by simpa using Rat.neg_le_neg hx
    have hy' : 0 ≤ -y := by simpa using Rat.neg_le_neg hy
    have e : x * y = (-x) * (-y) := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [e, abs_mul_of_nonneg hx' hy', Rat.abs_neg, Rat.abs_neg]

-- Differentiable implies continuous
def ContinuousAt (f : Rat → Rat) (x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → (f (x + h) - f x).abs < ε

theorem continuousAt_of_hasDerivAt {f : Rat → Rat} {f' x : Rat}
    (hd : HasDerivAt f f' x) : ContinuousAt f x := by
  intro ε hε
  have hMpos : 0 < 1 + f'.abs := by
    have h1 : (1 : Rat) + 0 ≤ 1 + f'.abs :=
      Rat.add_le_add_left.mpr Rat.abs_nonneg
    have h2 : (0 : Rat) < 1 + 0 := by
      rw [Rat.add_zero]
      exact (by decide : (0 : Rat) < 1)
    exact lt_of_lt_of_le h2 h1
  obtain ⟨δ1, hδ1, h1⟩ := hd 1 (by decide : (0 : Rat) < 1)
  have hδ2 : 0 < ε / (1 + f'.abs) := by
    rw [Rat.lt_div_iff hMpos, Rat.zero_mul]
    exact hε
  refine ⟨minRat δ1 (ε / (1 + f'.abs)), minRat_pos hδ1 hδ2, fun h hlt => ?_⟩
  have e1 : h.abs < δ1 :=
    lt_of_lt_of_le hlt (minRat_le_left δ1 (ε / (1 + f'.abs)))
  have e2 : h.abs < ε / (1 + f'.abs) :=
    lt_of_lt_of_le hlt (minRat_le_right δ1 (ε / (1 + f'.abs)))
  by_cases hz : h = 0
  · rw [hz, Rat.add_zero, Rat.sub_self, Rat.abs_zero]
    exact hε
  · have hder := h1 h hz e1
    have hq : (slope f x h).abs < 1 + f'.abs := by
      have h1 := abs_add_le (slope f x h - f') f'
      rw [Rat.sub_add_cancel] at h1
      exact lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hder Rat.le_refl)
    have he : f (x + h) - f x = slope f x h * h := by
      rw [slope, Rat.div_mul_cancel hz]
    rw [he]
    calc (slope f x h * h).abs = (slope f x h).abs * h.abs := abs_mul _ _
      _ < (1 + f'.abs) * h.abs :=
        Rat.mul_lt_mul_of_pos_right hq (Rat.abs_pos_iff.mpr hz)
      _ < (1 + f'.abs) * (ε / (1 + f'.abs)) :=
        Rat.mul_lt_mul_of_pos_left e2 hMpos
      _ = ε := by
        rw [Rat.mul_comm (1 + f'.abs) (ε / (1 + f'.abs))]
        exact Rat.div_mul_cancel (Rat.ne_of_gt hMpos)
```

- `abs_mul` splits into four cases by the signs of $x$ and $y$; `abs_mul_of_nonneg` handles the doubly nonnegative case and the other three move signs out with `Rat.neg_mul` and `Rat.mul_neg`.
- Bounding the difference quotient is the key step: `hq` first turns "$|q-f'|<1$" into $|q|<1+|f'|$, then multiplies by $|h|$ with `Rat.mul_lt_mul_of_pos_right`.
- The radius is $\delta=\min\left(\delta_1,\varepsilon/(1+|f'|)\right)$: the first half bounds the quotient, the second makes $|h|\cdot(1+|f'|)<\varepsilon$.
- The case $h=0$ is separate: then $f(x+0)-f(x)=0$, closed in one line with `Rat.add_zero` and `Rat.sub_self`.

| Paper reasoning | Lean step |
| --- | --- |
| the quotient is linear in the function | `hs`: `Rat.div_def` then `Rat.add_mul` |
| two halves of ε make ε | `add_lt_add_of_lt_of_lt` with `half_add_half` |
| constant multiple: the quotient is $c$ | `hasDerivAt_const_mul`, `add_sub_self` |
| $\lvert ab\rvert=\lvert a\rvert\lvert b\rvert$ | `abs_mul`, four sign cases |
| differentiable ⇒ continuous | `continuousAt_of_hasDerivAt`, $\delta=\min\bigl(\delta_1,\varepsilon/(1+\lvert f'\rvert)\bigr)$ |

| Paper object | Mathlib counterpart |
| --- | --- |
| derivative of a sum | `HasDerivAt.add` |
| constant multiple | `HasDerivAt.const_mul` |
| product rule | `HasDerivAt.mul` |
| quotient rule | `HasDerivAt.div` |
| chain rule | `HasDerivAt.comp` |
| differentiable ⇒ continuous | `HasDerivAt.continuousAt` |

## 11.1.3 Differentials and Linear Approximation

The derivative provides a linear approximation: replace the curve at $a$ by its tangent, with a higher-order error.

$$
f(a+h) = f(a) + f'(a)\,h + o(h)
$$

"$o(h)$" is a quantifier in disguise: for every $\varepsilon>0$, once $|h|$ is small enough the remainder is bounded by $\varepsilon|h|$.

Check it on $f(x)=x^2$ at $x=3$: $(3+h)^2=9+6h+h^2$, the first two terms are exactly $f(3)+f'(3)h$, and the remainder is $h^2$. At $h=0.1$ the remainder $0.01$ is only a tenth of $|h|$; at $h=0.01$ it is only a hundredth—the remainder shrinks faster than $h$, which is what $o(h)$ means.

<figure markdown="span">
  <img src="../assets/figures/f18-derivative.svg" alt="A secant tending to a tangent: the derivative as the limit of difference quotients">
  <figcaption>Figure 11.1-1　The slope of the secant PQ is the difference quotient; as Q slides along the curve towards P, the secant settles onto the tangent at P</figcaption>
</figure>

The figure is the whole content of this section, with three elements in correspondence:

- the slope of the secant PQ is the difference quotient $\tfrac{f(a+h)-f(a)}{h}$;
- letting Q slide along the curve towards P, that is $h \to 0$, the secant settles onto the tangent at P;
- the slope of that tangent is $f'(a)$, which is also the coefficient in the linear approximation.

Writing "after subtracting the linear part" as a predicate gives the modern definition of the differential:

$$
\left|f(x+h)-\bigl(f(x)+c\,h\bigr)\right| \le \varepsilon\,|h|
$$

It is equivalent to the difference-quotient definition of Section 11.1.1: divide both sides by $|h|$ and $|\tfrac{f(x+h)-f(x)}{h}-c|\le\varepsilon$ comes back.

```lean
-- First-order linear approximation: f(x+h) = f x + c·h + o(h)
def HasLinApprox (f : Rat → Rat) (c x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ h, h.abs < δ → (f (x + h) - (f x + c * h)).abs ≤ ε * h.abs

theorem hasLinApprox_const (c x : Rat) : HasLinApprox (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  have h0 : c - (c + 0 * h) = 0 := by
    rw [Rat.zero_mul, Rat.add_zero, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

theorem hasLinApprox_const_mul (c x : Rat) :
    HasLinApprox (fun y => c * y) c x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  have h0 : c * (x + h) - (c * x + c * h) = 0 := by
    rw [Rat.mul_add, Rat.sub_self]
  rw [h0, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

-- With coefficient zero the remainder is bounded by |h| directly
theorem linApprox_zero_bound {f : Rat → Rat} {x : Rat}
    (h : HasLinApprox f 0 x) :
    ∃ δ, 0 < δ ∧ ∀ k, k.abs < δ → (f (x + k) - f x).abs ≤ k.abs := by
  obtain ⟨δ, hδ, hb⟩ := h 1 (by decide)
  refine ⟨δ, hδ, fun k hk => ?_⟩
  have hk' := hb k hk
  simpa [Rat.zero_mul, Rat.add_zero, Rat.one_mul] using hk'
```

- `HasLinApprox f c x` writes $\mathrm{d}f = c\,\mathrm{d}x$ as "after subtracting $c h$ the remainder is bounded by $\varepsilon|h|$", which generalises better to higher dimensions than the quotient form.
- Both examples have a remainder that vanishes identically: the coefficient is $0$ for a constant function and $c$ for $y \mapsto c\,y$, and `Rat.sub_self` finishes both after the simplification.
- `linApprox_zero_bound` takes $\varepsilon=1$ and reads "the remainder is $o(h)$" as $|f(x+h)-f(x)|\le|h|$: the quantitative version of "locally almost stationary" when the derivative vanishes.
- Note that both definitions use the same $\varepsilon$ and need no $\min$: the remainder of a linear approximation already carries a factor $|h|$, so the error shrinks together with $h$.

| Paper reasoning | Lean step |
| --- | --- |
| first-order expansion $f(x+h)=f(x)+f'(x)h+o(h)$ | `HasLinApprox f c x`, remainder bounded by $\varepsilon\lvert h\rvert$ |
| the remainder is $o(h)$ | `∀ ε > 0, ∃ δ, ...`, quantifiers inside the predicate |
| the differential of a constant is $0$ | `hasLinApprox_const` |
| the differential of $y \mapsto cy$ is $c\,\mathrm{d}y$ | `hasLinApprox_const_mul` |
| vanishing derivative ⇒ locally stationary | `linApprox_zero_bound`, with $\varepsilon=1$ |

| Paper object | Mathlib counterpart |
| --- | --- |
| little-o notation | `Asymptotics.IsLittleO`, written `=o[𝓝 0]` |
| first-order expansion | `HasDerivAt` together with `HasDerivAt.isLittleO` and relatives |
| the differential $\mathrm{d}f$ | `ContinuousLinearMap.smulRight 1 f'`, that is $h \mapsto f'\,h$ |
| tangent line and value | `HasDerivAt.tangentMap` and relatives |

## 11.1.4 The Mean Value Theorem

The rules of Section 11.1.2 tell you how to compute a derivative, not what the value of the derivative implies. The mean value theorem is the first result running the other way: the sign of the derivative controls growth.

Rolle's theorem is its prototype: equal values at the two endpoints force a horizontal tangent somewhere inside.

$$
f(a) = f(b) \implies \exists c \in (a,b),\ f'(c) = 0
$$

Its entire raw material is "the derivative vanishes at an interior extremum": the difference quotients on the two sides have opposite signs, and a limit of numbers with those signs can only be zero.

$$
\frac{f(c+h)-f(c)}{h} \begin{cases} \ge 0, & h < 0 \\ \le 0, & h > 0 \end{cases}
\implies f'(c) = 0
$$

```lean
theorem sub_lt_of_neg_lt {a b e : Rat} (h : -e < a - b) : b - a < e := by
  have h' : -(a - b) < -(-e) := Rat.neg_lt_neg h
  rwa [Rat.neg_neg, Rat.neg_sub] at h'

-- Local maximum
def LocalMax (f : Rat → Rat) (x : Rat) : Prop :=
  ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → f (x + h) ≤ f x

-- The derivative cannot be positive at a maximum (half of Fermat's theorem)
theorem deriv_nonpos_of_localMax {f : Rat → Rat} {f' x : Rat}
    (hd : HasDerivAt f f' x) (hm : LocalMax f x) : f' ≤ 0 := by
  have key : ∀ ε, 0 < ε → f' < ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hd ε hε
    obtain ⟨δ2, hδ2, h2⟩ := hm
    have hd' : 0 < minRat δ1 δ2 := minRat_pos hδ1 hδ2
    -- Choose an increment that is positive and smaller than both δ
    let s : Rat := minRat δ1 δ2 / 2
    have hpos : 0 < s := half_pos hd'
    have hne : s ≠ 0 := Rat.ne_of_gt hpos
    have hlt : s < minRat δ1 δ2 := half_lt_self hd'
    have habs : s.abs = s := Rat.abs_of_nonneg (Rat.le_of_lt hpos)
    have hder : (slope f x s - f').abs < ε := by
      refine h1 s hne ?_
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_left δ1 δ2)
    have hmax : f (x + s) ≤ f x := by
      refine h2 s ?_
      rw [habs]
      exact lt_of_lt_of_le hlt (minRat_le_right δ1 δ2)
    -- Maximality makes the difference quotient nonpositive
    have hA : f (x + s) - f x ≤ 0 := by
      have hle : 0 ≤ f x - f (x + s) :=
        (Rat.le_iff_sub_nonneg (f (x + s)) (f x)).mp hmax
      have hneg : -(f x - f (x + s)) ≤ -(0 : Rat) := Rat.neg_le_neg hle
      rwa [Rat.neg_sub, Rat.neg_zero] at hneg
    have hq : slope f x s ≤ 0 := by
      rcases Rat.le_total (a := 0) (b := slope f x s) with hq0 | hq0
      · have hprod : slope f x s * s = f (x + s) - f x := by
          rw [slope, Rat.div_mul_cancel hne]
        have hzero : slope f x s * s = 0 :=
          Rat.le_antisymm (by rw [hprod]; exact hA)
            (Rat.mul_nonneg hq0 (Rat.le_of_lt hpos))
        have hzero' : slope f x s = 0 := by
          rcases Rat.mul_eq_zero.mp hzero with h' | h'
          · exact h'
          · exact absurd h' hne
        rw [hzero']
        exact Rat.le_refl
      · exact hq0
    -- With the quotient nonpositive, the derivative can only be smaller
    have hlow : -ε < slope f x s - f' :=
      neg_lt_of_abs_lt (x := slope f x s - f') hε hder
    have h1' : f' - slope f x s < ε := sub_lt_of_neg_lt hlow
    have h2' : f' < ε + slope f x s := Rat.sub_lt_iff.mp h1'
    have h3' : ε + slope f x s ≤ ε + 0 := Rat.add_le_add_left.mpr hq
    have h4' : f' < ε + 0 := lt_of_lt_of_le h2' h3'
    rwa [Rat.add_zero] at h4'
  rw [← Rat.not_lt]
  intro hpos
  exact Rat.lt_irrefl (a := f') (key f' hpos)
```

- `sub_lt_of_neg_lt` is a sign patch: it turns $-\varepsilon<q-f'$ into $f'-q<\varepsilon$ by negating both sides with `Rat.neg_lt_neg`.
- `LocalMax` only says "nearby values do not exceed $f(x)$", which is weaker than "local maximum" but enough: the proof uses only the half $f(x+h)-f(x)\le 0$.
- The increment is $s=\min(\delta_1,\delta_2)/2$: it lies inside both $\delta$, so the derivative hypothesis and the extremum hypothesis can be used at the same point.
- The conclusion is $f'\le 0$, obtained by taking the limit of nonpositive quotients for $h>0$. Repeating the argument for $-f$ gives $0\le f'$, and the two halves together are $f'=0$, that is Fermat's theorem.

The mean value theorem itself follows from Rolle's theorem by a single shift: subtract the chord through the endpoints so that the two ends become level.

$$
\exists c \in (a,b),\quad f'(c) = \frac{f(b)-f(a)}{b-a}
$$

Geometrically, some tangent is parallel to the chord. In Lean this is a lemma of the `exists_deriv_eq_slope` kind; its proof needs "a continuous function on a closed interval attains its maximum", and that existence depends on completeness, which `Rat` in the core library does not have, so this section stays on paper.

It yields two standard corollaries: a strictly positive (or negative) derivative makes the function strictly monotone, and a vanishing derivative makes it constant on the interval. Both first compute derivatives with the rules of Section 11.1.2, then use the mean value theorem to trade "the sign of the derivative" for "a comparison of values".

| Paper reasoning | Lean step |
| --- | --- |
| derivative vanishes at an interior maximum | `deriv_nonpos_of_localMax` gives $f'\le 0$; repeat for $-f$ |
| the quotient changes sign around an extremum | `hq`: $f(x+h)\le f(x)$ makes the quotient nonpositive |
| a limit keeps the sign | `lt_of_lt_of_le` with `Rat.add_le_add_left` |
| Rolle's theorem | paper: extremum plus Fermat; Lean needs completeness |
| Lagrange form | paper: subtract the chord |

| Paper object | Mathlib counterpart |
| --- | --- |
| Rolle's theorem | `exists_deriv_eq_zero` |
| Lagrange form | `exists_deriv_eq_slope` |
| positive derivative ⇒ strictly monotone | `strictMono_of_deriv_pos` and relatives |
| vanishing derivative ⇒ constant | `is_const_of_deriv_eq_zero` and relatives |
| derivative vanishes at an extremum | `IsLocalMax.deriv_eq_zero` and relatives |

## 11.1.5 Normed Spaces and the Fréchet Derivative

Section 11.1.3 described the differential as "after subtracting a linear map the remainder is $o(h)$". That sentence is itself the definition of the Fréchet derivative: no division by $h$, only a norm measuring the remainder.

In one dimension a "linear map" is just "multiply by a constant", so the two definitions coincide.

$$
L(h) = c\,h, \qquad \left|f(x+h)-\bigl(f(x)+L(h)\bigr)\right| \le \varepsilon\,|h|
$$

Packing the linear map into a structure pays off: composition and addition can be written at the level of structures instead of going back to functions.

```lean
-- One-dimensional linear maps: multiply by a constant
structure LinMap where
  toFun : Rat → Rat
  map_add : ∀ a b : Rat, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (c a : Rat), toFun (c * a) = c * toFun a

def linMul (c : Rat) : LinMap where
  toFun := fun h => c * h
  map_add := fun a b => Rat.mul_add c a b
  map_smul := fun c' a => by
    rw [← Rat.mul_assoc, Rat.mul_comm c c', Rat.mul_assoc]

-- Fréchet derivative: after subtracting the linear map the remainder is o(h)
def HasFDerivAt (f : Rat → Rat) (L : LinMap) (x : Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ h, h.abs < δ → (f (x + h) - (f x + L.toFun h)).abs ≤ ε * h.abs

theorem hasFDerivAt_iff_hasLinApprox (f : Rat → Rat) (c x : Rat) :
    HasFDerivAt f (linMul c) x ↔ HasLinApprox f c x :=
  Iff.rfl
```

- `LinMap` has only three fields: the function itself, preservation of addition, and preservation of scalar multiplication; `map_add` and `map_smul` are all there is to linearity.
- `linMul c` is the one-dimensional linear map: `map_add` is `Rat.mul_add`, and `map_smul` only swaps the two constants.
- `HasFDerivAt` and `HasLinApprox` differ only in whether $L$ is a structure or a constant, so their equivalence is `Iff.rfl`: unfolded, the two statements are literally the same.
- That `Iff.rfl` is what "`deriv` and `fderiv` are two interfaces to one derivative" looks like in Lean: the bookkeeping changes, the content does not.

On a general normed space the chain rule has the same shape as in one dimension: compose the two continuous linear maps and copy the rest of the proof.

The mean value theorem fails in infinite dimensions: closed balls are no longer compact and an extremum need not be attained. One falls back on the mean value inequality

$$
\lVert f x - f y \rVert \le C\,\lVert x - y \rVert
$$

which follows from a bound on the norm of the derivative, uses integration or convexity, and never asks for an extremum. Higher derivatives become $n$-fold continuous multilinear maps, `iteratedFDeriv`, which is exactly what Taylor's formula of Section 11.1.6 is written with.

| Paper reasoning | Lean step |
| --- | --- |
| linear map = preserves addition and scalars | `structure LinMap`, two fields |
| a one-dimensional linear map is a constant multiple | `def linMul c`, `Rat.mul_add` |
| Fréchet derivative = $o(h)$ after subtracting a linear map | `HasFDerivAt f L x` |
| the two one-dimensional definitions coincide | `hasFDerivAt_iff_hasLinApprox`, `Iff.rfl` |
| chain rule composes linear maps | paper: `HasFDerivAt.comp` |

| Paper object | Mathlib counterpart |
| --- | --- |
| continuous linear map | `ContinuousLinearMap` |
| Fréchet derivative | `HasFDerivAt f L x` |
| derivative map | `fderiv 𝕜 f x` |
| one-dimensional degeneration | `hasDerivAt_iff_hasFDerivAt` |
| higher derivatives | `iteratedFDeriv 𝕜 n f x` |

## 11.1.6 Taylor's Formula

A first-order expansion, as in Section 11.1.3, often suffices, but once the first derivative vanishes, or the order of the error has to be estimated, one has to add terms level by level.

$$
f(a+h) = f(a) + f'(a)h + \frac{f''(a)}{2}h^2 + \cdots + \frac{f^{(n)}(a)}{n!}h^n + o(h^n)
$$

Whether the remainder is $o(h^n)$ or $O(h^{n+1})$ decides the accuracy of a numerical computation and the speed of convergence; the uniform estimates of Section 11.2.6 rely on bounds of this kind as well.

The same $f(x)=x^2$ at $x=3$ needs only two terms: $9+6h+h^2$ is $(3+h)^2$ itself and the remainder vanishes. With $\exp$ that fails, since $1+h+\tfrac{h^2}{2}+\cdots$ never ends, and only a remainder estimate can say how many terms are enough.

Two kinds of remainder are worth separating:

- the Peano form needs only $n$ differentiability and writes the remainder as $o(h^n)$, which is the right tool for "how many terms are enough";
- the Lagrange form needs $n+1$ differentiability and gives $\dfrac{f^{(n+1)}(c)}{(n+1)!}h^{n+1}$ for some $c$ between $a$ and $a+h$, which is the right tool for an explicit error bound.

What the two forms share is the quantifier "the remainder is $o(h^n)$", so that sentence is best isolated as a predicate first.

```lean
-- The remainder is o(h)
def IsLittleO (r : Rat → Rat) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ h, h.abs < δ → (r h).abs ≤ ε * h.abs

-- First-order expansion: f(x+h) = p(h) + o(h)
def HasExpansion (f p : Rat → Rat) (x : Rat) : Prop :=
  IsLittleO (fun h => f (x + h) - p h)

theorem hasExpansion_iff_hasLinApprox (f : Rat → Rat) (c x : Rat) :
    HasExpansion f (fun h => f x + c * h) x ↔ HasLinApprox f c x := Iff.rfl

theorem hasExpansion_const (c x : Rat) :
    HasExpansion (fun _ => c) (fun _ => c) x := by
  intro ε hε
  refine ⟨1, by decide, fun h _ => ?_⟩
  change (c - c).abs ≤ ε * h.abs
  rw [Rat.sub_self, Rat.abs_zero]
  exact Rat.mul_nonneg (Rat.le_of_lt hε) Rat.abs_nonneg

end Deriv
```

- `IsLittleO r` only says "the remainder $r(h)$ is bounded by $\varepsilon|h|$" and leaves the order to the caller; the first-order expansion is its first instance.
- `HasExpansion f p x` hands the difference between $f(x+h)$ and the expansion $p(h)$ to `IsLittleO`, so "Taylor's formula" becomes "find a polynomial $p$ whose difference is $o(h^n)$".
- `hasExpansion_iff_hasLinApprox` is `Iff.rfl` again: the first-order expansion and the linear approximation are two spellings of one proposition.
- `hasExpansion_const` is the smallest example: a constant function is expanded by itself, the remainder vanishes, and `Rat.mul_nonneg` supplies $0\le\varepsilon|h|$ in one line.

Among the standard expansions, $\exp x = \sum_{k\ge 0}\frac{x^k}{k!}$ and the alternating series for $\sin$ and $\cos$ can only be written cleanly with series theory, which is the subject of Chapter 11.2: in Lean they are matched to the function values through `HasSum`.

One dimension and many are unified by `iteratedFDeriv` from Section 11.1.5: the $n$-th derivative is an $n$-fold continuous multilinear map, so Taylor's formula keeps the same shape on a normed space.

| Paper reasoning | Lean step |
| --- | --- |
| first-order expansion | `HasExpansion`, that is `HasLinApprox` |
| the remainder is $o(h^n)$ | `IsLittleO`, order left to the caller |
| expansion of a constant function | `hasExpansion_const`, zero remainder |
| two kinds of remainder (Peano / Lagrange) | paper: different hypotheses, same shape |
| matching an expansion to a value | paper: `HasSum`, see Section 11.2.4 |

| Paper object | Mathlib counterpart |
| --- | --- |
| Taylor polynomial | `taylor 𝕜 f x n` |
| Taylor's formula with remainder | `taylor_within_apply` and relatives |
| higher derivatives | `iteratedFDeriv 𝕜 n f x` |
| exponential and trigonometric expansions | `Real.hasSum_exp`, `Real.hasSum_sin` and relatives |

Derivatives, differentials, the mean value theorem, and Taylor expansions all describe local behaviour near a single point; what comes next is the accumulated effect over a whole interval, which is the subject of Chapter 11.2.

## 11.1.7 Further Reading

- *Mathematics in Lean*, Chapter 12 (Differential Calculus): [C12_Differential_Calculus.html](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html)
- The main file for derivatives in Mathlib is [`Mathlib/Analysis/Calculus/Deriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean);
- the auxiliary notion of secant slope lives in [`Mathlib/Analysis/Calculus/DSlope.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/DSlope.lean);
- the mean value theorem and its applications are in [`Mathlib/Analysis/Calculus/MeanValue.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/MeanValue.lean);
- the Fréchet derivative in higher dimensions is in [`Mathlib/Analysis/Calculus/FDeriv/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/FDeriv/Basic.lean);
- Taylor's formula with remainder is in [`Mathlib/Analysis/Calculus/Taylor.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Taylor.lean).

The code in this chapter was compiled with `lean` from Lean 3.36.0 (`leanprover--lean4---v4.36.0`) directly, without loading Mathlib.
