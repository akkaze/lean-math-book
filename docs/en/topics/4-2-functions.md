# 4.2 Functions and Images

Chapter 4.1 turned sets into predicates, so that membership became function application. The next question is whether sets can be mapped to one another. This chapter puts "function" back into Lean's type system and looks at it once more — it is a first-class citizen, and composition, injectivity, surjectivity, images and preimages are just a few definitions gathered around it.

The code still uses only the core library, so there is no `Set`; sets are always written as `Nat → Prop`.

## 4.2.1 A function is a map

A function is a rule that assigns to each input an output, and as a type it reads $\alpha \to \beta$:

$$
f : \alpha \to \beta,\qquad f(a) \in \beta \quad (a \in \alpha)
$$

In Lean the right-hand side of an arrow must be a type, so $\alpha \to \beta$ is itself a type and a function is one of its values.

$\mathrm{Prop}$ gets exactly the same treatment: the predicate $\alpha \to \mathrm{Prop}$ is a type too, which is where the "sets" of 4.1 come from.

```lean
-- A function is a value: it takes a Nat and returns a Nat
def double : Nat → Nat := fun n => 2 * n
def inc : Nat → Nat := fun n => n + 1

#check double        -- double : Nat → Nat
#check double 3      -- double 3 : Nat
#eval double 3       -- 6
```

`double 3` has type `Nat`, and `#eval` computes it to `6`. Two things here are worth keeping:

- applying a function needs no notation at all — a space is application;
- what makes functions genuinely useful is β-reduction: substituting the argument into the body, which in Lean is definitional equality, so `rfl` is enough.

```lean
-- β-reduction: (fun n => 2 * n) 3 unfolds to 2 * 3, then computes to 6
example : double 3 = 6 := rfl
example : (fun n : Nat => 2 * n) 3 = 6 := rfl
```

It is judged to be `6` for exactly two reasons:

- `double` is a `def`, so `rfl` unfolds it first;
- the resulting `2 * 3` then follows the recursive definition of `Nat.mul`, which is why neither `simp` nor `decide` appears.

Since a function is a value, it can be passed as an argument, returned, and written anonymously:

```lean
-- Equality of functions is definitional too: double is that lambda
example : double = fun n => 2 * n := rfl

-- A function as an argument: the type (Nat → Nat) → Nat is perfectly legal
#check (fun (g : Nat → Nat) => g 0)

def twice (f : Nat → Nat) : Nat → Nat := fun n => f (f n)

example : twice inc 3 = 5 := rfl
```

That is what "first-class" means:

- there is no special function syntax; `def`, `fun` and `#check` treat a function exactly like `Nat`;
- the type of `twice`, `(Nat → Nat) → Nat → Nat`, reads as "eats a function, returns a function", with arrows associating to the right by default.

| Paper reasoning | Lean tactic |
| --- | --- |
| A function is a rule $f : \alpha \to \beta$ | Write `def double : Nat → Nat := fun n => 2 * n` |
| Evaluating $f(a)$ means substituting into the body | `double 3`; a space is application, the result has type `Nat` |
| β-reduction $(\lambda n.\ 2n)\ 3 = 6$ is definitional | `rfl`, with neither `simp` nor `decide` |
| A function is a value and can be an argument | `(fun (g : Nat → Nat) => g 0) : (Nat → Nat) → Nat` |
| A function can return a function; arrows associate right | `twice : (Nat → Nat) → Nat → Nat` |

## 4.2.2 Composition and identity

Composition glues two functions together; the definition is "first $g$, then $f$":

$$
(f \circ g)(x) = f(g(x))
$$

The order is easy to flip: $f \circ g$ reads "$f$ composed with $g$", and the one that acts first is $g$ on the right. The identity function $\mathrm{id}$ does nothing, so $f \circ \mathrm{id} = \mathrm{id} \circ f = f$.

```lean
-- Unit laws: hanging an id on either side changes nothing
example (f : Nat → Nat) : f ∘ id = f := rfl
example (f : Nat → Nat) : id ∘ f = f := rfl

-- Associativity: it does not matter which pair is glued first
example (f g h : Nat → Nat) : (f ∘ g) ∘ h = f ∘ (g ∘ h) := rfl
```

All three go through by `rfl`, because composition computes nothing — it only keeps books: $(f \circ g)(x)$ is by definition $f(g(x))$, so both sides unfold to the same layers. The core library names this bookkeeping rule `Function.comp_apply`:

```lean
example (f g : Nat → Nat) (x : Nat) : (f ∘ g) x = f (g x) :=
  Function.comp_apply
```

The boundary of `rfl` is whether the two function bodies are written the same way. As soon as a hypothesis is needed, you have to go pointwise first:

```lean
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f ∘ id = g := by
  funext n
  exact h n
```

`funext n` lowers the function equation to the pointwise equation `f n = g n`, and what is left is exactly `h n` — the same move that lowered a set equation to a propositional equivalence in 4.1.

| Paper reasoning | Lean tactic |
| --- | --- |
| Unit laws $f \circ \mathrm{id} = f$, $\mathrm{id} \circ f = f$ | `rfl`; both sides are the same function definitionally |
| Associativity $(f \circ g) \circ h = f \circ (g \circ h)$ | `rfl`; composition only keeps books |
| Unfold one composition $(f \circ g)(x) = f(g(x))$ | `Function.comp_apply`, or just `rfl` |
| Different bodies that need a hypothesis: go pointwise | `funext n`, then `exact h n` |

## 4.2.3 Injectivity

Injectivity says "different inputs give different outputs". The contrapositive form suits Lean better — recover equal inputs from equal outputs:

$$
\mathrm{Injective}(f) \iff \forall a_1\, a_2,\ f(a_1) = f(a_2) \to a_1 = a_2
$$

`Function.Injective` is already in the core library, no Mathlib needed. Its two arguments are implicit (the source writes `∀ ⦃a₁ a₂⦄`), and `intro` can still bring them into the context:

```lean
theorem succ_injective : Function.Injective (fun n : Nat => n + 1) := by
  intro a₁ a₂ h
  exact Nat.succ.inj h
```

`n + 1` is definitionally `Nat.succ n`, so `Nat.succ.inj` matches exactly: it turns `a₁.succ = a₂.succ` into `a₁ = a₂`.

Using injectivity is even simpler — it is a $\forall$ statement, so given equal outputs you call it directly:

```lean
example (a b : Nat) (h : a + 1 = b + 1) : a = b := succ_injective h
```

Injectivity also composes, and the core library provides `Function.Injective.comp`:

```lean
example : Function.Injective (fun n : Nat => (n + 1) + 1) :=
  Function.Injective.comp succ_injective succ_injective
```

`succ_injective` composed with itself is `(n + 1) + 1`. Note the order of hypotheses in `comp`, outer first: `(hg : Injective g) (hf : Injective f) : Injective (g ∘ f)`.

| Paper reasoning | Lean tactic |
| --- | --- |
| Injective: $f(a_1) = f(a_2)$ gives $a_1 = a_2$ | The definition is that very $\forall$; `intro a₁ a₂ h` lands on the hypothesis |
| $a_1 + 1 = a_2 + 1 \Rightarrow a_1 = a_2$ | `Nat.succ.inj h`, since `n + 1` is definitionally `Nat.succ n` |
| With injectivity, recover equal inputs from equal outputs | Use the theorem as a function: `succ_injective h` |
| A composite of injective maps is injective | `Function.Injective.comp`, outer hypothesis first |

## 4.2.4 Surjectivity and bijectivity

Surjectivity says "every element of $B$ is hit"; the quantifier structure is "for all … there exists …", which is one `intro` plus a witness $\langle a,\ \text{equation}\rangle$:

$$
\mathrm{Surjective}(f) \iff \forall b,\ \exists a,\ f(a) = b
$$

`Function.Surjective` is in the core library too. `Function.Bijective` is **not**: on the 3.36 core library, `#check Function.Bijective` reports `unknown identifier`.

The Mathlib version is just a same-named wrapper around "injective and surjective", so we copy a minimal definition:

```lean
def Bijective (f : Nat → Nat) : Prop :=
  Function.Injective f ∧ Function.Surjective f
```

First a surjective example. `Nat.pred` sends `b + 1` back to `b`:

```lean
example : Function.Surjective Nat.pred := by
  intro b
  exact ⟨b + 1, rfl⟩
```

- after `intro b` the goal is `∃ a, Nat.pred a = b`, so the witness is `b + 1`;
- `Nat.pred (b + 1)` is definitionally `b`, so the second component is `rfl`.

The counterexample is more common: `n ↦ n + 1` never reaches `0`.

```lean
example : ¬ Function.Surjective (fun n : Nat => n + 1) := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  exact Nat.noConfusion ha
```

`h 0` asserts some `a` with `a + 1 = 0`; but `a + 1` is `Nat.succ a`, a different constructor from `0`, so `Nat.noConfusion` closes the goal.

Bijectivity asks for both halves:

```lean
example : Bijective id := by
  constructor
  · intro a₁ a₂ h
    exact h
  · intro b
    exact ⟨b, rfl⟩
```

`constructor` splits the conjunction into two goals that match "injective" and "surjective"; the injective half for `id` does not even need `Nat.succ.inj`, since the hypothesis is the conclusion.

| Paper reasoning | Lean tactic |
| --- | --- |
| Surjective: every $b$ has a preimage | `intro b`; the goal becomes `∃ a, f a = b` |
| A preimage needs both an element and the equation $f(a) = b$ | `exact ⟨b + 1, rfl⟩` |
| Refute surjectivity: pick a $b$ that is never hit | `obtain ⟨a, ha⟩ := h 0`, then `Nat.noConfusion ha` |
| Bijective = injective and surjective | `def Bijective` yourself, then `constructor` splits it |

## 4.2.5 Images and preimages

Given $f : \alpha \to \beta$, there are two operations at the level of sets: image and preimage (Figure 4.2-1).

$$
f(S) = \{\, y \mid \exists x,\ S(x) \wedge f(x) = y \,\}
$$

$$
f^{-1}(T) = \{\, x \mid T(f(x)) \,\}
$$

The two directions are opposite: the image follows $f$ and pushes $S$ to the right, the preimage goes against $f$.

<figure markdown="span">
  <img src="../assets/figures/f23-image-preimage.svg" alt="A map from set A to set B, with the predicate definitions of image and preimage">
  <figcaption>Figure 4.2-1　A map from set A to set B: the image f(S) follows f and pushes elements into B, while the preimage f⁻¹(T) only substitutes f(x) into the predicate</figcaption>
</figure>

The figure only asks you to keep the two directions apart:

- the image follows $f$: to produce $y$ you must first find some $x$ in $S$ and then check $f(x) = y$;
- the preimage goes against $f$, yet in the predicate version no inverse is ever needed — just substitute $f(x)$ into $T$.

Copying the right-hand sides gives the two definitions:

```lean
def image (f : Nat → Nat) (S : Nat → Prop) : Nat → Prop :=
  fun y => ∃ x, S x ∧ f x = y

def preimage (f : Nat → Nat) (T : Nat → Prop) : Nat → Prop :=
  fun x => T (f x)
```

The preimage is a single line: `x` belongs to `preimage f T` exactly when `f x` belongs to `T`. The image needs an existential: give `x`, say it lies in `S`, and say `f x` is exactly `y`.

The first inclusion holds for every function: every point of $S$ lies in the preimage of its image.

$$
S \subseteq f^{-1}(f(S))
$$

```lean
theorem subset_preimage_image (f : Nat → Nat) (S : Nat → Prop) :
    ∀ x, S x → preimage f (image f S) x := by
  intro x hx
  exact ⟨x, hx, rfl⟩
```

The witness is `x` itself: `hx` says it lies in `S`, and `rfl` says `f x = f x`. Unfolded, `preimage f (image f S) x` is $\exists x',\ S(x') \wedge f(x') = f(x)$, and the three pieces fit.

There is a companion inclusion in the other direction, also without extra hypotheses:

$$
f(f^{-1}(T)) \subseteq T
$$

```lean
theorem image_preimage_subset (f : Nat → Nat) (T : Nat → Prop) :
    ∀ y, image f (preimage f T) y → T y := by
  rintro y ⟨x, hx, rfl⟩
  exact hx
```

`rintro` dismantles the existential and the conjunction in one go, `rfl` substitutes `f x = y` away, and `hx`, which was `preimage f T x`, unfolds to `T (f x)`, i.e. `T y`.

Images also grow monotonically with the set:

```lean
theorem image_mono {f : Nat → Nat} {S T : Nat → Prop}
    (h : ∀ x, S x → T x) : ∀ y, image f S y → image f T y := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h x hx, rfl⟩
```

On a concrete element both directions compute directly:

```lean
example : image (fun n : Nat => n + 1) (fun n => 2 < n) 4 :=
  ⟨3, by decide, rfl⟩
```

The other two inclusions do **not** hold in general: $f^{-1}(f(S)) \subseteq S$ needs $f$ injective, and $T \subseteq f(f^{-1}(T))$ needs $f$ surjective. Those are precisely where the definitions of 4.2.3 and 4.2.4 earn their keep.

| Paper reasoning | Lean tactic |
| --- | --- |
| Image: $y = f(x)$ with $x \in S$ | `fun y => ∃ x, S x ∧ f x = y` |
| Preimage: $f(x) \in T$, no inverse needed | `fun x => T (f x)` |
| From $x \in S$ get $x \in f^{-1}(f(S))$ | `exact ⟨x, hx, rfl⟩`, witness `x` itself |
| Unpack $y \in f(f^{-1}(T))$: existential, then conjunction | `rintro y ⟨x, hx, rfl⟩`; `rfl` substitutes `f x = y` |
| Images grow monotonically | Same `rintro` split, then `h x hx` swaps the membership proof |
| The reverse inclusions need injectivity or surjectivity | What is missing is the hypothesis from 4.2.3 and 4.2.4 |

## 4.2.6 Summary and exercises

This chapter is three sentences long as well:

1. `α → β` is an ordinary type and a function is its value; composition and identity are settled by `rfl`;
2. injectivity and surjectivity are one `intro` plus one substitution each, bijectivity is their conjunction, and in the core library you `def` it yourself;
3. images use an existential, preimages just substitute `f x` into the predicate, and the two unconditional inclusions go one way each.

Exercises (core library only):

1. Prove `Function.Injective (fun n : Nat => 3 * n)` (hint: after `intro a₁ a₂ h`, `Nat.mul_left_cancel` wants a proof of `0 < 3`; build one with `decide`).
2. Use `succ_injective` and `Function.Injective.comp` to prove that `(fun n : Nat => (n + 1) + 1)` is injective, and explain why `comp` takes the outer hypothesis first.
3. Prove that the image of the empty set is empty: `∀ y, ¬ image f (fun _ => False) y` (hint: `rintro y ⟨x, hx, _⟩`; `hx` is itself `False`, so `exact hx`).
4. Give a counterexample showing that $f^{-1}(f(S)) \subseteq S$ fails when $f$ is not injective: take the constant function `fun _ => 0` and `S := fun n => n = 1`, then check that `0` is on the left but not on the right (hint: the left side is witnessed by `⟨1, rfl, rfl⟩`, the right side reduces to `0 = 1`, which `Nat.noConfusion` handles).
