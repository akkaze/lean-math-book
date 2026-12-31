# 9.1 Groups and Rings

Chapter 3.3 used groups to demonstrate type classes, with the emphasis on how to write the structure; this chapter switches to the real content: the group axioms, subgroups, homomorphisms, and the first isomorphism theorem that ties the three together.

The toolchain changed too. The `Group` and `Subgroup` of Chapter 3.3, and Mathlib as a whole, are absent locally (measured: `unknown identifier`), so every structure and predicate here is hand-written and compiles against the core library alone:

- a group is a type plus multiplication, unit and inverse, with three axioms;
- subgroups, ideals and kernels are predicates; quotient structures stay on paper;
- the kernel of a homomorphism is trivial exactly when the map is injective.

## 9.1.1 Groups: Definition and Examples

On paper a group is a set with three operations $(G, \cdot, 1, {}^{-1})$ and three axioms: associativity $(ab)c = a(bc)$, the unit laws $1a = a1 = a$, and the inverse laws $a^{-1}a = aa^{-1} = 1$.

Lean packs the operations and the axioms into fields, so the axioms can be used by `rw` directly. It is a `structure` rather than a `class`, because this chapter works with concrete examples and does not need instance search.

```lean
namespace AlgebraToy

-- A group: multiplication, unit, inverse, three axioms
structure Group (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
```

- the first three fields `mul`, `one`, `inv` are data and the last five are obligations: building a `Group` means discharging all of them;
- `one_mul` and `inv_mul` state only the left half, and the right half comes from the cancellation law at the end of this section;
- the field names live inside `Group` and never clash with the `*` and `1` notation of the core library; the `[Group G]` of Chapter 3.3 is a type class, whereas `Group G` here is an ordinary parameter.

The four standard examples on paper are addition on $\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, permutation groups, and groups of invertible matrices; only the first lives in the core library, where addition is spelled `+` rather than our `mul`.

What can be checked outright is XOR on `Bool`: two elements, unit `false`, and every element its own inverse.

```lean
-- XOR on Bool: unit false, each element its own inverse
def bxor (a b : Bool) : Bool := a ^^ b

def bxorGroup : Group Bool where
  mul := bxor
  one := false
  inv := fun a => a
  assoc := by simp [bxor]
  one_mul := by simp [bxor]
  mul_one := by simp [bxor]
  inv_mul := by simp [bxor]
  mul_inv := by simp [bxor]

#check @Group.mul
#eval bxorGroup.mul true true     -- false
#eval bxorGroup.mul true false    -- true
```

- `bxor` just gives `^^` a name, which is what lets `simp [bxor]` unfold something;
- all five proof fields are discharged by `simp`: associativity by `Bool.xor_assoc`, the unit laws by `false_xor` and `xor_false`, the inverse laws by `xor_self`;
- `#check @Group.mul` prints `{G : Type} → Group G → G → G → G`: the first argument is the group itself, so the operation is not searched for; the two `#eval` lines compute "the inverse is negation" on the spot.

With the axioms in place, the first thing to prove is that inverses are unique: prove left cancellation, then use it once.

$$
b = 1b = (a^{-1}a)b = a^{-1}(ab) = a^{-1}(ac) = (a^{-1}a)c = 1c = c
$$

```lean
namespace Group

-- Left cancellation: multiply both sides by a⁻¹
theorem mul_left_cancel {G : Type} (g : Group G) {a b c : G}
    (h : g.mul a b = g.mul a c) : b = c := by
  calc
    b = g.mul g.one b := by rw [g.one_mul]
    _ = g.mul (g.mul (g.inv a) a) b := by rw [g.inv_mul]
    _ = g.mul (g.inv a) (g.mul a b) := by rw [g.assoc]
    _ = g.mul (g.inv a) (g.mul a c) := by rw [h]
    _ = g.mul (g.mul (g.inv a) a) c := by rw [← g.assoc]
    _ = g.mul g.one c := by rw [g.inv_mul]
    _ = c := by rw [g.one_mul]

-- Inverses are unique: if a * b = 1 then b = a⁻¹
theorem inv_eq_of_mul_eq_one {G : Type} (g : Group G) {a b : G}
    (h : g.mul a b = g.one) : b = g.inv a := by
  have h2 : g.mul a b = g.mul a (g.inv a) := by rw [h, g.mul_inv]
  exact g.mul_left_cancel h2

-- The inverse of the inverse
theorem inv_inv {G : Type} (g : Group G) (a : G) : g.inv (g.inv a) = a :=
  (g.inv_eq_of_mul_eq_one (g.inv_mul a)).symm

end Group
```

- the seven lines of `calc` match the chain above one for one, one axiom per step, with no commutativity anywhere;
- the first step turns the $1b$ on the right into $b$, so the goal collapses to $b = b$;
- the fifth step must be written `← g.assoc`, because associativity regroups from the left by default;
- `inv_eq_of_mul_eq_one` leans on it once: align the left sides of $ab = 1$ and $aa^{-1} = 1$, then hand the result to cancellation.

| On paper | Lean tactic |
| --- | --- |
| A group is a type, three operations, three axioms | `structure Group`, eight fields |
| $1b = b$ | `rw [g.one_mul]` |
| $a^{-1}a = 1$ | `rw [g.inv_mul]` |
| $(a^{-1}a)b = a^{-1}(ab)$ | `rw [g.assoc]` |
| Regrouping the other way | `rw [← g.assoc]` |
| $ab = ac$ gives $b = c$ | `g.mul_left_cancel` |
| Inverses are unique | `inv_eq_of_mul_eq_one` |

## 9.1.2 Subgroups and Cosets

A subgroup is a subset containing the unit and closed under multiplication and inverses: $1 \in H$, and $ab \in H$ and $a^{-1} \in H$ whenever $a, b \in H$. The core library has no `Subgroup`, so it is written as a predicate.

The cheaper equivalent criterion is "$ab^{-1} \in H$ for all $a, b \in H$"; we do not use it here, because the three conditions line up with the field names.

```lean
-- A subgroup: unit, closed under multiplication, inverses
def Subgroup {G : Type} (g : Group G) (H : G → Prop) : Prop :=
  H g.one ∧ (∀ a b, H a → H b → H (g.mul a b)) ∧
    ∀ a, H a → H (g.inv a)

-- The left coset aH = { a * h | h ∈ H }
def coset {G : Type} (g : Group G) (a : G) (H : G → Prop) : G → Prop :=
  fun x => ∃ h, H h ∧ x = g.mul a h

-- a lies in its own coset when H contains the unit
theorem mem_coset_self {G : Type} (g : Group G) {H : G → Prop} {a : G}
    (h1 : H g.one) : coset g a H a :=
  ⟨g.one, h1, by rw [g.mul_one]⟩

-- The smallest subgroup of the Bool xor group
def trivSub : Bool → Prop := fun b => b = false

theorem trivSub_isSubgroup : Subgroup bxorGroup trivSub := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a b ha hb
    show bxor a b = false
    rw [show a = false from ha, show b = false from hb]
    decide
  · intro a ha
    exact ha
```

- the three components are chained with `∧`, and `refine ⟨rfl, ?_, ?_⟩` leaves three goals in that order;
- `coset g a H` is a `G → Prop`, not a subtype: `∃ h, H h ∧ x = a * h` is the full spelling of $x \in aH$;
- the witness for `mem_coset_self` is the unit: $a = a \cdot 1$, so $a$ always sits in its own coset;
- the third goal of `trivSub_isSubgroup` is handed over by `ha` itself, because in the xor group the inverse of an element is the element.

Cosets cut a group into blocks of equal size, and two blocks relate in only two ways: $aH = bH$ or $aH \cap bH = \varnothing$.

The proof takes two steps: if $c \in aH \cap bH$, then $a^{-1}b = (a^{-1}c)(c^{-1}b) \in H$, hence $b = a(a^{-1}b) \in aH$ and the blocks coincide; otherwise they are disjoint. So every block has size $|H|$, and Lagrange's theorem follows: $|G| = [G : H] \cdot |H|$.

But "counting blocks" needs finite sets and cardinalities, and neither `Set` nor `Finset` is in the core library, so this statement stays on paper.

Take a group whose elements can be counted: in the additive group $\mathbb{Z}/6\mathbb{Z}$, let $H = \{0, 3\}$. It contains $0$, and $3 + 3 = 0$, so every element is its own inverse; hence $H$ is a subgroup.

Three left cosets cover the six elements, two in each:

- $0 + H = \{0, 3\}$;
- $1 + H = \{1, 4\}$;
- $2 + H = \{2, 5\}$, because $2 + 3 = 5$.

$6 = 3 \times 2$, which is exactly $\lvert G \rvert = [G:H] \cdot \lvert H \rvert$: the number of blocks times the size of one block.

Lagrange's theorem has two conclusions, so conditions and conclusions go into one table:

| Hypothesis | Conclusion |
| --- | --- |
| $H \le G$ | $G$ is a disjoint union of left cosets |
| plus "$G$ is finite" | $\lvert G \rvert = [G:H] \cdot \lvert H \rvert$, so $\lvert H \rvert$ divides $\lvert G \rvert$ |

The second row cannot be written in the core library: `Set` and `Finset` are both `unknown identifier`, so "finite" and "cardinality" have nothing to stand on.

The sentence above—"the two blocks coincide or are disjoint"—has half a Lean version: if $b \in aH$ then $bH \subseteq aH$, and the proof needs only closure under multiplication.

```lean
-- b ∈ aH ⟹ bH ⊆ aH: cosets either coincide or are disjoint
theorem coset_subset_of_mem {G : Type} (g : Group G) {H : G → Prop}
    (hs : Subgroup g H) {a b : G} (hb : coset g a H b) :
    ∀ x, coset g b H x → coset g a H x := by
  intro x hx
  obtain ⟨h1, hh1, rfl⟩ := hb
  obtain ⟨h2, hh2, rfl⟩ := hx
  refine ⟨g.mul h1 h2, hs.2.1 h1 h2 hh1 hh2, ?_⟩
  rw [g.assoc]
```

- both `obtain` steps are followed by `rfl`: it replaces $b$ and $x$ outright, so the goal no longer carries the wrapping "$b$ equals some $a h_1$";
- the witness is $h_1 h_2$ and closure comes from `hs.2.1`: the second component of `Subgroup` is exactly closure under multiplication, and `.2.1` is the path down the `∧` tree;
- the final step is nothing but associativity $(a h_1)h_2 = a(h_1 h_2)$, the same `assoc` field as in 9.1.1;
- the other direction $aH \subseteq bH$ needs a symmetric proof; only the two together give $aH = bH$, and the paper phrase "otherwise disjoint" hides right behind this step.

| On paper | Lean tactic |
| --- | --- |
| A subgroup has the unit and is closed | `def Subgroup`, three components |
| Each obligation is discharged in turn | `refine ⟨rfl, ?_, ?_⟩` |
| $x \in aH$ means $x = ah$ | `∃ h, H h ∧ x = g.mul a h` |
| $a \in aH$ | take $h = 1$, `rw [g.mul_one]` |
| The two blocks coincide if they meet | `coset_subset_of_mem`, only the inclusion half |
| The two blocks coincide or are disjoint | needs the negative half too, paper only |
| $\lvert G \rvert = [G:H]\lvert H \rvert$ | needs finite sets, absent from core |

## 9.1.3 Homomorphisms, Kernels and Images

A homomorphism is a map preserving multiplication, with a single obligation $\varphi(ab) = \varphi(a)\varphi(b)$. Fewer fields does not mean less to prove: preservation of the unit and of inverses must be supplied by hand, they are not fields.

```lean
-- A homomorphism: one field, preserving multiplication
structure Hom {G H : Type} (g : Group G) (h : Group H) where
  toFun : G → H
  map_mul : ∀ a b, toFun (g.mul a b) = h.mul (toFun a) (toFun b)

namespace Hom

-- A homomorphism sends the unit to the unit
theorem map_one {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    φ.toFun g.one = h.one := by
  have h1 : h.mul (φ.toFun g.one) (φ.toFun g.one)
      = h.mul (φ.toFun g.one) h.one := by
    rw [← φ.map_mul, g.one_mul, h.mul_one]
  exact h.mul_left_cancel h1

-- A homomorphism sends inverses to inverses
theorem map_inv {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h)
    (a : G) : φ.toFun (g.inv a) = h.inv (φ.toFun a) := by
  have h1 : h.mul (φ.toFun a) (φ.toFun (g.inv a)) = h.one := by
    rw [← φ.map_mul, g.mul_inv, φ.map_one]
  exact h.inv_eq_of_mul_eq_one h1
```

- the paper version of `map_one` is $\varphi(1) = \varphi(1\cdot1) = \varphi(1)\varphi(1)$, set beside $\varphi(1) = \varphi(1)\cdot1$ so that the left factor cancels;
- that cancellation is `mul_left_cancel` from 9.1.1, so work done once pays off again here;
- `map_inv` uses uniqueness of inverses in the other direction: $\varphi(a)\varphi(a^{-1}) = \varphi(aa^{-1}) = 1$, hence $\varphi(a^{-1}) = \varphi(a)^{-1}$.

With those two in hand, kernel and image are one-line definitions each:

$$
\ker\varphi = \{\, x \mid \varphi(x) = 1 \,\}, \qquad
\operatorname{im}\varphi = \{\, y \mid \exists x,\ \varphi(x) = y \,\}
$$

```lean
-- Kernel and image, both written as predicates
def ker {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) : G → Prop :=
  fun x => φ.toFun x = h.one

def image {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    H → Prop :=
  fun y => ∃ x, φ.toFun x = y

-- The kernel is closed under multiplication
theorem ker_mul_closed {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) {x y : G} (hx : ker φ x) (hy : ker φ y) :
    ker φ (g.mul x y) := by
  show φ.toFun (g.mul x y) = h.one
  rw [φ.map_mul, hx, hy, h.one_mul]
```

- `ker` and `image` are both `def ... : G → Prop`, transcribed from the formulas, with nothing new;
- `ker_mul_closed` is one half of "the kernel is a subgroup": $\varphi(xy) = \varphi x\,\varphi y = 1\cdot1 = 1$, and the four rewrites are exactly those four factors;
- the last step uses `h.one_mul` rather than `rfl`, because the left side is a unit law in an arbitrary group `H` and the core library does not know it equals itself;
- a kernel can be large: the constant map $\varphi(x) = 1$ has the whole group as kernel, and its `map_mul` is discharged by `rfl` too.

What "quotienting by the kernel" actually does is settled at a glance by Figure 9.1-1.

<figure markdown="span">
  <img src="../assets/figures/f30-quotient-hom.svg" alt="A commutative diagram of four objects: G maps to H by φ, the quotient by the kernel is isomorphic to the image, and the image includes into H">
  <figcaption>Figure 9.1-1　The four objects of the first isomorphism theorem: G maps into H by φ, the quotient by the kernel is isomorphic to the image, and the image includes back into H</figcaption>
</figure>

- the four objects are $G$, $H$, the quotient group $G/\ker\varphi$ and the image $\operatorname{im}\varphi$, the middle two built by $\varphi$;
- the four arrows: $\varphi$ is the original homomorphism, $\pi$ sends an element to its coset, $\cong$ is the isomorphism still to be proved, and $\iota$ includes the image back into $H$;
- why quotienting by the kernel makes $\varphi$ injective: two elements have the same image exactly when their quotient lies in the kernel; after quotienting, that case collapses into one coset, so different cosets get different images;
- going $G \to H$ and going $G \to G/\ker\varphi \to \operatorname{im}\varphi \to H$ agree, which is what "commutative" means.

To land that $\cong$, we first need the equivalence below:

$$
\ker\varphi = \{1\}
\quad\Longleftrightarrow\quad
\bigl(\forall a\,b,\ \varphi(a) = \varphi(b) \Rightarrow a = b\bigr)
$$

```lean
-- Injective: different inputs, different images
def Injective {G H : Type} {g : Group G} {h : Group H} (φ : Hom g h) :
    Prop := ∀ a b, φ.toFun a = φ.toFun b → a = b

-- Trivial kernel implies injective: use a⁻¹ * b
theorem injective_of_ker {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) (hker : ∀ x, ker φ x → x = g.one) : Injective φ := by
  intro a b hab
  have hz : ker φ (g.mul (g.inv a) b) := by
    show φ.toFun (g.mul (g.inv a) b) = h.one
    rw [φ.map_mul, φ.map_inv, hab, h.inv_mul]
  have hb : b = g.inv (g.inv a) := g.inv_eq_of_mul_eq_one (hker _ hz)
  rw [hb, g.inv_inv]

-- Injective implies a trivial kernel
theorem ker_of_injective {G H : Type} {g : Group G} {h : Group H}
    (φ : Hom g h) (hinj : Injective φ) : ∀ x, ker φ x → x = g.one := by
  intro x hx
  exact hinj x g.one (by rw [φ.map_one, hx])

end Hom
```

- the key step of `injective_of_ker` sends the difference into the kernel: when $\varphi(a) = \varphi(b)$, the element $a^{-1}b$ lands in the kernel;
- that step needs three ingredients: `map_mul` to split, `map_inv` to move the inverse outside, and `h.inv_mul` to finish;
- once $a^{-1}b = 1$, `inv_eq_of_mul_eq_one` gives $b = (a^{-1})^{-1}$, and `inv_inv` turns that into $a$;
- the other direction is a single line: $\varphi(x) = 1 = \varphi(1)$, so injectivity gives $x = 1$.

The two halves together are the paper version of the first isomorphism theorem:

$$
G/\ker\varphi \;\cong\; \operatorname{im}\varphi
$$

The proof has four steps: build the map $\bar\varphi(a\ker\varphi) = \varphi(a)$, prove it well defined, prove it injective, prove it surjective. The last two use the equivalence above and the definition of the image; the first two need quotient types and lie beyond this chapter.

The four steps one by one; the second bridge is the one called well defined:

1. Construct: define $\bar\varphi(a\ker\varphi) = \varphi(a)$ on cosets, taking $\operatorname{im}\varphi$ itself as the codomain.
2. Well defined: if $a\ker\varphi = a'\ker\varphi$, then $a'^{-1}a \in \ker\varphi$, so $\varphi(a) = \varphi(a')$ and the value does not depend on the representative.
3. Injective: $\bar\varphi(a\ker\varphi) = 1$ says $a \in \ker\varphi$, so that coset is the kernel itself; a trivial kernel is equivalent to injectivity, which is the equivalence above.
4. Surjective: an element $y$ of the image has a preimage $x$, and $\bar\varphi(x\ker\varphi) = \varphi(x) = y$; taking the image as codomain already makes the map surjective.

Step 2 is the only one that takes real work: it is not an equation manipulation but the assertion that the definition does not depend on the representative. The hypothesis is only "$\varphi$ is a homomorphism" and the conclusion is "$\bar\varphi$ is an isomorphism"; all four bridges sit in between.

In Lean the mechanism for step 2 is `Quotient.lift`: first prove that "being in the same coset" is a `Setoid`, then let `lift` swallow well-definedness. The core library has `Quotient` but no `Set`, and building that scaffolding is beyond this chapter.

Homomorphisms can be composed too, and the two plainest constructions are composition and the constant map.

```lean
namespace Hom

-- Composition of homomorphisms is a homomorphism
def comp {G H K : Type} {g : Group G} {h : Group H} {k : Group K}
    (ψ : Hom h k) (φ : Hom g h) : Hom g k where
  toFun := fun x => ψ.toFun (φ.toFun x)
  map_mul := by
    intro a b
    rw [φ.map_mul, ψ.map_mul]

-- The constant homomorphism: the whole group collapses to the unit
def constHom {G H : Type} (g : Group G) (h : Group H) : Hom g h where
  toFun := fun _ => h.one
  map_mul := by
    intro a b
    rw [h.one_mul]

-- The kernel of the constant homomorphism is the whole group
theorem ker_constHom {G H : Type} (g : Group G) (h : Group H) (x : G) :
    ker (constHom g h) x := rfl

end Hom
```

- this block opens `namespace Hom` a second time: the previous block already closed it with `end Hom`, reopening is legal, and the names still land under `Hom`;
- `comp` takes `ψ` on the left and `φ` on the right, so `toFun` is `ψ.toFun (φ.toFun x)`; the two rewrites peel from the inside out, `φ` first and then `ψ`;
- the `map_mul` of `constHom` is just $1 = 1 \cdot 1$; mind the direction, the goal is `h.one = h.mul h.one h.one`, so `rw [h.one_mul]` applies directly;
- `ker_constHom` closes with `rfl`, because the value of `toFun` is `h.one` and the two sides are definitionally equal.

| On paper | Lean tactic |
| --- | --- |
| A homomorphism preserves multiplication | the field `map_mul` |
| It preserves the unit | `map_one`, build $\varphi(1)\varphi(1)$ and cancel |
| It preserves inverses | `map_inv` via `inv_eq_of_mul_eq_one` |
| Kernel = elements sent to $1$ | `def ker φ := fun x => φ.toFun x = h.one` |
| The kernel is closed under multiplication | `ker_mul_closed`, four rewrites |
| Trivial kernel iff injective | `injective_of_ker` and `ker_of_injective` |

## 9.1.4 Rings and Commutative Rings

Once groups are in place, a ring is just an additive group with a multiplication stacked on top, and distributivity $a(b+c) = ab + ac$, $(a+b)c = ac + bc$ glues the two operations together.

Lean splits this bundle into the layers `AddCommGroup`, `Monoid`, `Distrib` and `Ring`, so a proof has to know which layer a lemma belongs to. This chapter does not split it: one structure holds five data fields and ten axioms.

```lean
-- A ring: additive abelian group plus monoid, glued by distributivity
structure Ring (R : Type) where
  add : R → R → R
  zero : R
  neg : R → R
  mul : R → R → R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

-- The ring of integers: + and * as the operations
def intRing : Ring Int where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
```

- five additive axioms, three multiplicative ones, two distributive ones: ten in total, and `intRing` supplies each of them;
- `neg_add` is `Int.add_left_neg`, that is $(-a) + a = 0$, so name and direction line up;
- a commutative ring adds $ab = ba$, which `Int` also satisfies; this chapter adds that field only in `Field` (9.1.6), so the hierarchy shows through;
- matrix rings are not commutative, so they are rings and nothing more—which is exactly what the name "commutative ring" is for.

The first identity derived from the axioms is that zero times anything is zero, and on paper it takes three lines:

$$
0a + 0a = (0+0)a = 0a = 0a + 0 \ \Longrightarrow\ 0a = 0
$$

The middle steps are `add_mul`, `zero_add` and `add_zero`, and the last step removes $0a$ from both sides, which is the additive version of the cancellation law from 9.1.1. The Lean proof has exactly the skeleton of `mul_left_cancel` with `inv_mul` replaced by `neg_add`.

Set the additive cancellation law aside first, and $0a = 0$ is only three steps away.

```lean
namespace Ring

-- Additive cancellation: add -a to both sides
theorem add_left_cancel {R : Type} (r : Ring R) {a b c : R}
    (h : r.add a b = r.add a c) : b = c := by
  calc
    b = r.add r.zero b := by rw [r.zero_add]
    _ = r.add (r.add (r.neg a) a) b := by rw [r.neg_add]
    _ = r.add (r.neg a) (r.add a b) := by rw [r.add_assoc]
    _ = r.add (r.neg a) (r.add a c) := by rw [h]
    _ = r.add (r.add (r.neg a) a) c := by rw [← r.add_assoc]
    _ = r.add r.zero c := by rw [r.neg_add]
    _ = c := by rw [r.zero_add]

-- Zero times anything: 0a + 0a equals 0a + 0, then cancel the left 0a
theorem zero_mul {R : Type} (r : Ring R) (a : R) :
    r.mul r.zero a = r.zero := by
  have h : r.add (r.mul r.zero a) (r.mul r.zero a)
      = r.add (r.mul r.zero a) r.zero := by
    rw [← r.add_mul, r.zero_add, r.add_zero]
  exact r.add_left_cancel h

end Ring
```

- `namespace Ring` works like `namespace Group` in 9.1.1: the theorem lands under `AlgebraToy.Ring` and cannot clash with the additive lemmas of `Int.*`;
- the seven lines of `calc` match the chain in 9.1.1 line by line, with $a^{-1}$ replaced by $-a$ and `inv_mul` by `neg_add`; commutativity of addition is never used;
- `← r.add_mul` in `zero_mul` folds `add (mul 0 a) (mul 0 a)` back into `mul (add 0 0) a`, after which `zero_add` and `add_zero` close one side each;
- both sides of `h` carry `mul 0 a`, and only cancelling it lands the conclusion: the hypothesis shape of `add_left_cancel` is exactly "the same $a$ added on both sides".

| On paper | Lean tactic |
| --- | --- |
| A ring is an additive abelian group plus a monoid plus distributivity | `structure Ring`, fifteen fields |
| $\mathbb{Z}$ with $+$ and $*$ is a ring | `intRing`, axioms taken from `Int.*` |
| A commutative ring adds $ab = ba$ | written as `mul_comm`, added only in 9.1.6 |
| $0a + 0a = (0+0)a$ | `add_mul` |
| $0a = 0a + 0$ | `add_zero` |
| $0a = 0$ | `zero_mul`, finished by `add_left_cancel` |

## 9.1.5 Ideals and Quotient Rings

A ring cannot be quotiented by an arbitrary subring: you must quotient by an additive subgroup that absorbs multiplication, that is, by an ideal: $I$ is an additive subgroup, and $a \in I$ forces $ax \in I$ and $xa \in I$. The first part gives $R/I$ its addition, the second keeps multiplication well defined on the quotient.

```lean
-- An ideal: additive subgroup, absorbing multiplication
def Ideal {R : Type} (r : Ring R) (I : R → Prop) : Prop :=
  I r.zero ∧
    (∀ a b, I a → I b → I (r.add a b)) ∧
    (∀ a, I a → I (r.neg a)) ∧
    (∀ a x, I a → I (r.mul a x)) ∧
    ∀ a x, I a → I (r.mul x a)

-- The even integers form an ideal
def evenIdeal : Int → Prop := fun n => ∃ k, n = 2 * k

theorem evenIdeal_isIdeal : Ideal intRing evenIdeal := by
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [hi, hj]
    show 2 * i + 2 * j = 2 * (i + j)
    rw [← Int.mul_add]
  · intro a ⟨i, hi⟩
    refine ⟨-i, ?_⟩
    rw [hi]
    show -(2 * i) = 2 * -i
    rw [Int.mul_neg]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show 2 * i * x = 2 * (i * x)
    rw [Int.mul_assoc]
  · intro a x ⟨i, hi⟩
    refine ⟨i * x, ?_⟩
    rw [hi]
    show x * (2 * i) = 2 * (i * x)
    rw [Int.mul_comm x (2 * i), Int.mul_assoc]
```

- the five components each do one job: contain zero, closed under addition, closed under negation, left absorption, right absorption; the last two coincide in a commutative ring and are both needed otherwise;
- the `show` line is there to turn `intRing.add` into `+`: a structure field does not become familiar notation in the goal, and `rw` matches shapes literally;
- each closure needs a witness: $i+j$ for addition, $-i$ for negation, $ix$ for multiplication, and right absorption needs one extra `Int.mul_comm`.

Why multiplication on a quotient is well defined is the real point of the section. Changing representatives changes the product by at most three terms:

$$
(a + i)(b + j) = ab + (aj + ib + ij)
$$

$aj$ and $ib$ fall into $I$ by absorption, and $ij$ falls into $I$ because $I$ is itself closed under multiplication, so all three terms stay in $I$ and the coset does not move. Quotient by a subring without absorption and those three terms leak outside $I$, the coset of the product depends on the representatives, and multiplication has no definition.

Each of the three terms has its own clause; line them up:

| Term | Why it lies in $I$ |
| --- | --- |
| $aj$ | right absorption: $j \in I$, $a$ arbitrary |
| $ib$ | left absorption: $i \in I$, $b$ arbitrary |
| $ij$ | left absorption again, with $x = j$ |

The third row is not a new axiom: closure of $I$ under multiplication follows from left absorption with $x = j$, so `Ideal` needs no extra field for it.

Why both sides are needed is now clear: keep only left absorption and $aj$ leaks out; keep only right absorption and $ib$ leaks out. Plug both holes and the coset of the product stays put—this is the watershed that says multiplication in a ring need not commute, so an ideal must absorb on both sides.

A counterexample shows why a subring will not do: the constant field $\mathbb{Q}$ inside $\mathbb{Q}[x]$ is a subring but absorbs nothing, since $x \cdot 1 = x \notin \mathbb{Q}$; so $\mathbb{Q}[x]/\mathbb{Q}$ cannot even define multiplication.

Kernels and ideals correspond one to one: the kernel $\{x \mid \varphi(x) = 0\}$ of a ring homomorphism is an ideal, and conversely every ideal $I$ is the kernel of the quotient map $R \to R/I$. This is the ring version of the diagram in 9.1.3, with "normal subgroup" replaced by "ideal".

| On paper | Lean tactic |
| --- | --- |
| An ideal is an additive subgroup plus absorption | `def Ideal`, five components |
| The even numbers form an ideal | `evenIdeal := fun n => ∃ k, n = 2 * k` |
| Closed under addition | witness $i+j$, `← Int.mul_add` |
| Absorbs multiplication | witness $ix$, right absorption adds `Int.mul_comm` |
| $aj$, $ib$, $ij$ all lie in $I$ | absorption used three times, paper only |
| Quotient multiplication is well defined | on paper only: needs quotient types |

## 9.1.6 Fields and Field Extensions

A field is a commutative ring in which every nonzero element is invertible, two axioms beyond a ring: commutative multiplication, and inverses for nonzero elements $a \ne 0 \Rightarrow a^{-1}a = 1$. Commutativity gets a field of its own, because it is the only thing separating "commutative ring" from "ring".

```lean
-- A field: commutative ring, nonzero elements invertible
structure Field (F : Type) extends Ring F where
  mul_comm : ∀ a b, mul a b = mul b a
  inv : F → F
  inv_mul_cancel : ∀ a, ¬ a = zero → mul (inv a) a = one

-- The field of rational numbers
def ratField : Field Rat where
  add := fun a b => a + b
  zero := 0
  neg := fun a => -a
  mul := fun a b => a * b
  one := 1
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  neg_add := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_add := Rat.mul_add
  add_mul := Rat.add_mul
  mul_comm := Rat.mul_comm
  inv := fun a => a⁻¹
  inv_mul_cancel := Rat.inv_mul_cancel

namespace Field

-- In a field, multiplication cancels too
theorem mul_inv_cancel {F : Type} (f : Field F) {a : F}
    (h : ¬ a = f.zero) : f.mul a (f.inv a) = f.one := by
  rw [f.mul_comm, f.inv_mul_cancel a h]

end Field

end AlgebraToy
```

- `extends Ring F` lets `Field` inherit the ten ring axioms and adds only `mul_comm`, `inv` and `inv_mul_cancel`;
- `ratField` still has to list all eighteen fields, inherited ones included: that is the syntax of `extends`, not duplicated work;
- the hypothesis of `inv_mul_cancel` is written `¬ a = zero` rather than `a ≠ zero`, because inside a field the latter would need one more layer peeled off;
- `Field.mul_inv_cancel` turns $aa^{-1} = 1$ out of a single `mul_comm`, which is precisely where commutativity earns its keep.

With fields in place, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$ and the finite fields enter one language, and the linear algebra and Galois theory that follow start here.

A field extension is the simplest relation of the kind: if $K \subseteq L$ are both fields, $L/K$ is called an extension, and the smallest example is $\mathbb{Q}(\sqrt2) = \{\, a + b\sqrt2 \mid a, b \in \mathbb{Q} \,\}$.

"Adjoining $\sqrt2$" adjoins not one number but that whole plane: a field is closed under addition and multiplication, so once $\sqrt2$ is in, $2$, $1/\sqrt2$ and $a + b\sqrt2$ come along. Equivalently, $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2 - 2)$: replace $x$ by $\sqrt2$ and quotient by the ideal "$x^2 - 2 = 0$".

"This plane is a field" needs three checks. Let $a, b, c, d \in \mathbb{Q}$: addition works componentwise, and multiplication returns to the same shape via $\sqrt2 \cdot \sqrt2 = 2$.

$$
(a + b\sqrt2) + (c + d\sqrt2) = (a+c) + (b+d)\sqrt2
$$

$$
(a + b\sqrt2)(c + d\sqrt2) = (ac + 2bd) + (ad + bc)\sqrt2
$$

Both right-hand sides still have the shape $a' + b'\sqrt2$, so neither operation leaves the plane. In the product, $bd\sqrt2 \cdot \sqrt2 = 2bd$ is the whole use of $\sqrt2^2 = 2$.

An inverse is computed by multiplying by the conjugate:

$$
\frac{1}{a + b\sqrt2} = \frac{a - b\sqrt2}{a^2 - 2b^2}
$$

The denominator $a^2 - 2b^2$ is nonzero whenever $a, b$ are not both zero—otherwise $\sqrt2 = a/b$ would be rational, contradicting the irrationality of $\sqrt2$. So every nonzero element is invertible and $\mathbb{Q}(\sqrt2)$ is a field.

A structural fact falls out: each element is determined by one pair of rationals $(a, b)$, so $\mathbb{Q}(\sqrt2)$ is a two-dimensional space over $\mathbb{Q}$ and $\{1, \sqrt2\}$ is a basis. This is exactly the language Chapter 10.1 needs.

That isomorphism is stated only: the right side needs polynomial rings and quotient rings, and neither `Polynomial` nor quotient rings are in the core library.

| On paper | Lean tactic |
| --- | --- |
| Addition adds components | write elements as two `Rat`s as in 10.1.1, one `simp [add]` |
| Coefficients $ac + 2bd$ and $ad + bc$ | same `Vec2` style, expanded by `Rat.mul_add` |
| The conjugate yields $a^2 - 2b^2$ | paper: the core library has no `Real`, so $\sqrt2$ does not exist |
| $\mathbb{Q}(\sqrt2) \cong \mathbb{Q}[x]/(x^2-2)$ | stated only: needs polynomial and quotient rings |

These computations stay on paper, because the core library has no `Real`, so $\sqrt2$ itself does not exist. The only field that compiles here is `Rat`, and `ratField` is the witness.

## 9.1.7 Summary and Exercises

The previous six sections compress into one sentence: a group is a type with three operations and three axioms; subgroups and ideals are the closure that props up quotient structures; a homomorphism links two structures; and the first isomorphism theorem erases the difference between kernel and image.

Six exercises: the first three can be done in Lean, the last three on paper.

1. Prove right cancellation: $ab = cb \Rightarrow a = c$. Hint: mirror the `calc` chain of 9.1.1 and switch to `mul_inv` and `mul_one`.
2. Prove $(ab)^{-1} = b^{-1}a^{-1}$. Hint: `inv_eq_of_mul_eq_one` only asks for $ab \cdot b^{-1}a^{-1} = 1$, and two `assoc` rewrites get there.
3. Prove the kernel is closed under inverses: `ker φ (g.inv x)`. Hint: `rw [φ.map_inv]` turns the goal into $(\varphi x)^{-1} = 1$, then `inv_eq_of_mul_eq_one` with `h.one_mul` shows $\varphi(1)^{-1} = \varphi(1)$.
4. Find all subgroups of $\mathbb{Z}/6\mathbb{Z}$ and check that each order divides $6$.
5. Prove that the constant field in $\mathbb{Q}[x]$ is not an ideal, and explain why $\mathbb{Q}[x]/\mathbb{Q}$ has no multiplication.
6. Compute the inverse of $1 + \sqrt2$ with the conjugate, then multiply the two numbers to check the product is $1$.

Exercise 3 supplies the last of the three conditions from 9.1.2: the kernel contains the unit and is closed under multiplication already, and only with all three may we call it a subgroup.

The interface to 10.1 is the question "where do the scalars come from": the numbers used for scalar multiplication in linear algebra are the fields of this chapter.

- `Vec2` in 10.1 uses `Rat` as scalars, and what it leans on is precisely the eighteen fields of `ratField`: commutative addition, associative multiplication, distributivity, none of them missing;
- addition of vectors is itself an abelian group; 10.1 simply does not put `Group` on stage and writes the axioms of `add` directly;
- a linear map preserves addition and scalar multiplication, and the addition half is exactly `map_mul` from 9.1.3, while kernels and images are defined word for word the same;
- the bases and dimensions left open in 10.1 still lack `Finset` and cardinalities, stuck at the same place as Lagrange's theorem.

So when reading 10.1, a vector space can be seen as two layers: the group of 9.1.1, and the field of 9.1.6 acting on it.

## 9.1.8 Further Reading

- *Mathematics in Lean*, Chapter 9 (Groups and Rings): [C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- The definition of a group is in [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean);
- subgroups and cosets are in [`Mathlib/Algebra/Group/Subgroup/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Subgroup/Defs.lean);
- homomorphisms are in [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean);
- topological groups are in [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean), the interface to Chapter 11.1;
- the definition of a ring is in [`Mathlib/Algebra/Ring/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Ring/Defs.lean);
- the definition of a field is in [`Mathlib/Algebra/Field/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Field/Defs.lean);
- ideals are in [`Mathlib/RingTheory/Ideal/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Basic.lean) and quotient rings in [`Mathlib/RingTheory/Ideal/Quotient/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/Ideal/Quotient/Basic.lean).

The code in this chapter compiles with Lean 4.36.0 (`leanprover--lean4---v4.36.0`) by running `lean` directly, without loading Mathlib.
