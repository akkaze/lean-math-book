# 8.1 Groups

Chapter 2.3 used groups to demonstrate type classes, with the emphasis on how to write the structure; this chapter switches to the real content: the group axioms, subgroups, homomorphisms, and the first isomorphism theorem that ties the three together.

The toolchain changed too. The `Group` and `Subgroup` of Chapter 2.3, and Mathlib as a whole, are absent locally (measured: `unknown identifier`), so every structure and predicate here is hand-written and compiles against the core library alone:

- a group is a type plus multiplication, unit and inverse, with three axioms;
- subgroups and kernels are predicates; quotient structures stay on paper;
- the kernel of a homomorphism is trivial exactly when the map is injective.

## 8.1.1 Groups: Definition and Examples

Start with something computable: clock arithmetic, where five hours after 3 o'clock is 2 o'clock, that is $3 + 5 = 2$ (mod $6$). The numbers take only the values $0$ to $5$, a sum past the top wraps around to the bottom, the unit is $0$, and every number has an inverse that brings it back to $0$.

**A group abstracts exactly this kind of operation—one that can be applied repeatedly and undone—and keeps three rules.** The rules are associativity, a unit, and inverses; closure—two elements combining to an element of the set—is already built into the type of the operation, so it needs no axiom of its own. The abstract name asks only two things of an example: how two elements combine, and how a composite is restored.

On paper a group is a set with three operations $(G, \cdot, 1, {}^{-1})$ and three axioms: associativity $(ab)c = a(bc)$, the unit laws $1a = a1 = a$, and the inverse laws $a^{-1}a = aa^{-1} = 1$.

Lean packs the operations and the axioms into fields, so the axioms can be used by `rw` directly. It is a `structure` rather than a `class`, because this chapter works with concrete examples: a `class` exists to be found by automatic search, whereas every theorem here takes a `Group G` explicitly and never needs a search.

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
- the field names live inside `Group` and never clash with the `*` and `1` notation of the core library; the `[Group G]` of Chapter 2.3 is a type class, whereas `Group G` here is an ordinary parameter.

The four standard examples on paper are addition on $\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, permutation groups, and groups of invertible matrices; only the first lives in the core library, where addition is spelled `+` rather than our `mul`.

- A permutation group consists of all rearrangements of a finite set, with "perform one rearrangement, then another" as the operation;
- the invertible matrix group consists of all invertible $n \times n$ matrices, with matrix multiplication as the operation and the matrix inverse as the inverse element; readers who have not met matrices may skip it for now, and Chapter 9 fills them in.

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

## 8.1.2 Subgroups and Cosets

"Subgroup" means a piece carved out of a group, and the carving must leave it a group in its own right: the product of two elements of the piece stays in the piece, and so does the inverse of any element in it.

A subgroup is a subset containing the unit and closed under multiplication and inverses: $1 \in H$, and $ab \in H$ and $a^{-1} \in H$ whenever $a, b \in H$. The core library has no `Subgroup`, so it is written as a predicate.

The cheaper equivalent criterion is "$ab^{-1} \in H$ for all $a, b \in H$"; we do not use it here, because the three conditions line up with the field names.

**A coset is a subgroup shifted as a whole.** $aH$ means "multiply $a$ by every element of $H$": the block keeps its size and only moves. The claim to be proved below—two blocks either coincide or are disjoint—says exactly that these shifted blocks never overlap.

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
- the witness for `mem_coset_self` is the unit: $a = a \cdot 1$, so $a$ always belongs to its own coset;
- the third goal of `trivSub_isSubgroup` is handed over by `ha` itself, because in the xor group the inverse of an element is the element.

Cosets cut a group into blocks of equal size, and two blocks relate in only two ways: $aH = bH$ or $aH \cap bH = \varnothing$.

The proof has four steps:

1. Take $c \in aH \cap bH$. From $c = a h_1$ we get $a^{-1}c = h_1 \in H$; from $c = b h_2$ we solve $b = c h_2^{-1}$, so $c^{-1}b = h_2^{-1} \in H$;
2. a subgroup is closed under multiplication, hence $a^{-1}b = (a^{-1}c)(c^{-1}b) \in H$;
3. therefore $b = a(a^{-1}b) \in aH$, that is $bH \subseteq aH$; swapping $a$ and $b$ gives the reverse inclusion, so the blocks coincide. If the intersection is empty, they are disjoint;
4. every block has size $|H|$, so $G$ splits into $[G : H]$ blocks and $|G| = [G : H] \cdot |H|$.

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

Lean proves only half of the claim above—the inclusion half: if $b \in aH$ then $bH \subseteq aH$, and the proof needs only closure under multiplication.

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
- the final step is nothing but associativity $(a h_1)h_2 = a(h_1 h_2)$, the same `assoc` field as in 8.1.1;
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

## 8.1.3 Homomorphisms, Kernels and Images

A "homomorphism" is a map between two groups that preserves the operation: multiplying first in $G$ and then mapping gives the same result as mapping first and multiplying in $H$. So it carries the structure of one group over to the other, and along the way it may merge information but never reorder it.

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
- that cancellation is `mul_left_cancel` from 8.1.1, so a result proved once is used again here;
- `map_inv` uses uniqueness of inverses in the other direction: $\varphi(a)\varphi(a^{-1}) = \varphi(aa^{-1}) = 1$, hence $\varphi(a^{-1}) = \varphi(a)^{-1}$.

Along a homomorphism, two sets are worth watching. The **kernel** collects everything sent to the unit—the information the homomorphism loses—so a bigger kernel means more information erased. The **image** is the set of values the map actually takes, the part of $H$ that is hit.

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

**The quotient group $G/\ker\varphi$ is the group obtained after the whole kernel is quotiented into a single element.** Elements of a single coset count as one point, so the kernel itself becomes the unit of the quotient.

What "quotienting by the kernel" actually does is settled at a glance by Figure 8.1-1.

<figure markdown="span">
  <img src="../assets/figures/f30-quotient-hom.svg" alt="A commutative diagram of four objects: G maps to H by φ, the quotient by the kernel is isomorphic to the image, and the image includes into H">
  <figcaption>Figure 8.1-1　The four objects of the first isomorphism theorem: G maps into H by φ, the quotient by the kernel is isomorphic to the image, and the image includes back into H</figcaption>
</figure>

- the four objects are $G$, $H$, the quotient group $G/\ker\varphi$ and the image $\operatorname{im}\varphi$, the middle two built by $\varphi$;
- the four arrows: $\varphi$ is the original homomorphism, $\pi$ sends an element to its coset, $\cong$ is the isomorphism still to be proved, and $\iota$ includes the image back into $H$;
- why quotienting by the kernel makes $\varphi$ injective: two elements have the same image exactly when their quotient lies in the kernel; after quotienting, that case collapses into one coset, so different cosets get different images;
- going $G \to H$ and going $G \to G/\ker\varphi \to \operatorname{im}\varphi \to H$ agree, which is what "commutative" means.

Injective here means "different inputs, different outputs": the map never merges two inputs into one output. A kernel of just the unit says exactly that—apart from the unit, nothing else is mapped to $1$.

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

In Lean the mechanism for step 2 is `Quotient.lift`: first prove that "being in the same coset" is a `Setoid`, then let `lift` take care of well-definedness. The core library has `Quotient` but no `Set`, and building that scaffolding is beyond this chapter.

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

## 8.1.4 Summary and Exercises

The previous three sections compress into one sentence: a group is a type with three operations and three axioms; a subgroup is the closure that props up quotient structures; a homomorphism links two groups; and the first isomorphism theorem erases the difference between kernel and image.

Three exercises, all of them doable in Lean:

1. Prove right cancellation: $ab = cb \Rightarrow a = c$. Hint: mirror the `calc` chain of 8.1.1 and switch to `mul_inv` and `mul_one`.
2. Prove $(ab)^{-1} = b^{-1}a^{-1}$. Hint: `inv_eq_of_mul_eq_one` only asks for $ab \cdot b^{-1}a^{-1} = 1$, and two `assoc` rewrites get there.
3. Prove the kernel is closed under inverses: `ker φ (g.inv x)`. Hint: `rw [φ.map_inv]` turns the goal into $(\varphi x)^{-1} = 1$, then `inv_eq_of_mul_eq_one` with `h.one_mul` shows $\varphi(1)^{-1} = \varphi(1)$.

Exercise 3 supplies the last of the three conditions from 8.1.2: the kernel contains the unit and is closed under multiplication already, and only with all three may we call it a subgroup.

The next chapter, 8.2, puts addition and multiplication on the same footing: a ring is an additive abelian group with a multiplication stacked on top, and a field is a commutative ring in which every nonzero element is invertible.

## 8.1.5 Further Reading

- *Mathematics in Lean*, Chapter 9 (Groups and Rings): [C09_Groups_and_Rings.html](https://leanprover-community.github.io/mathematics_in_lean/C09_Groups_and_Rings.html)
- The definition of a group is in [`Mathlib/Algebra/Group/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Defs.lean);
- subgroups and cosets are in [`Mathlib/Algebra/Group/Subgroup/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Subgroup/Defs.lean);
- homomorphisms are in [`Mathlib/Algebra/Group/Hom/Defs.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/Hom/Defs.lean);
- topological groups are in [`Mathlib/Topology/Algebra/Group/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Algebra/Group/Basic.lean), the interface to Chapter 10.1.