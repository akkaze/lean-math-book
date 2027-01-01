# 9.1 Linear Algebra

Linear algebra is the subject most easily rewritten as a collection of type classes. A vector space needs a bundle of axioms for addition and another for scalar multiplication; matrix multiplication needs associativity.

"The basis has finitely many vectors" is itself a requirement that can be written as a field. Each of these can be packed into a `class`, which makes the subject a natural testing ground for type-class design.

That is exactly what Mathlib does: `Module` bundles "additive group plus scalar action", `Basis` records a basis, `finrank` gives the dimension, and `Matrix` and `LinearMap` are two views of the same object.

The price is size. The definition of `Module` drags in a dozen layers of parent classes, and reading its inheritance chain costs more than reading a textbook section.

This chapter does not move that machinery here. The local toolchain ships only the core library, and `Module`, `Basis`, `Matrix`, `LinearMap`, `finrank` are all absent (measured: `unknown identifier`).

So we take another route: build a two-dimensional space out of two rational components and put addition, scalar multiplication, linear maps, matrices, kernel and range on top of it. Bases and dimension, the characteristic polynomial and Gram–Schmidt stay on paper, with a pointer to the Mathlib name for each.

Three sentences to keep:

- a vector space is a type plus axioms for addition and scalar multiplication;
- a linear map is a function preserving both, recorded as two fields;
- a matrix records a linear map in coordinates, and composition becomes matrix multiplication.

## 9.1.1 A Vector Space as a Structure

An arrow in the plane is the best example: joining two arrows tip to tail is addition, stretching one by a factor is scalar multiplication, and $u+v=v+u$ and $c(u+v)=cu+cv$ both hold. Collect those rules and you have a *vector space*; $\mathbb{R}^2$ is read "R two" and means the set of all arrows in the plane.

On paper, "let $V$ be a vector space over $\mathbb{Q}$" says three things: a set, two operations, and eight axioms. In Lean the first two are fields of a `structure`, and the third is a list of theorems proved one by one.

$$
\texttt{Vec2} := \{\, x : \mathbb{Q},\ y : \mathbb{Q} \,\}
$$

The scalars are $\mathbb{Q}$ rather than $\mathbb{R}$ because the core library has `Rat` and no `Real` (`#check Real` reports unknown identifier; it lives in Mathlib).

Two dimensions mean every statement can be told in terms of two components, without first building a theory of finite dimension.

```lean
-- A two-dimensional toy space: two rational components
structure Vec2 where
  x : Rat
  y : Rat
deriving Repr, BEq

namespace Vec2

def zero : Vec2 := ⟨0, 0⟩

def add (u v : Vec2) : Vec2 := ⟨u.x + v.x, u.y + v.y⟩

def smul (c : Rat) (u : Vec2) : Vec2 := ⟨c * u.x, c * u.y⟩

#check @add                  -- add : Vec2 → Vec2 → Vec2
#check @smul                 -- smul : Rat → Vec2 → Vec2
#eval add ⟨1, 2⟩ ⟨3, 4⟩      -- { x := 4, y := 6 }
#eval smul 2 ⟨1, 2⟩          -- { x := 2, y := 4 }
```

- `structure` bundles data only; no axiom sits inside the box, and `zero`, `add`, `smul` are written outside it;
- `deriving Repr, BEq` buys printing and `==` only; there is no `deriving DecidableEq`, because even if it were derived, `decide` would still stall on `Rat` (9.1.4 explains why);
- `#check @add` shows the signature: both explicit arguments are `Vec2` and there is no instance argument, because these operations are written by hand rather than searched for;
- the two `#eval` lines print `{ x := 4, y := 6 }` and `{ x := 2, y := 4 }`: components added and scaled one by one.

The axioms can be checked one at a time. Three are enough: commutativity, associativity, and distributivity of scalars over vector addition.

$$
(u+v)+w = u+(v+w), \qquad u+v = v+u, \qquad c\,(u+v) = c\,u + c\,v
$$

```lean
-- Axiom one: addition commutes
theorem add_comm (u v : Vec2) : add u v = add v u := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      simp [add, Rat.add_comm]

-- Axiom two: addition is associative
theorem add_assoc (u v w : Vec2) :
    add (add u v) w = add u (add v w) := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      cases w with
      | mk wx wy =>
        simp [add, Rat.add_assoc]

-- Axiom three: scalars distribute over vector addition
theorem smul_add (c : Rat) (u v : Vec2) :
    smul c (add u v) = add (smul c u) (smul c v) := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      simp [add, smul, Rat.mul_add]
```

- every proof starts with `cases`, splitting the structure into two `Rat`s; the names in `| mk ux uy =>` are exactly the components;
- after the split the goal becomes two `Rat` equations, and `simp` unfolds the definitions of `add` and `smul`;
- what remains is a ready-made `Rat` lemma, so the job is to hand `simp` its name: `Rat.add_comm`, `Rat.add_assoc`, `Rat.mul_add`;
- the core library has no `Rat.left_distrib` or `Rat.right_distrib` (measured: unknown identifier); distributivity is spelled `Rat.mul_add` and `Rat.add_mul`.

The zero vector and negation get their own block, because the next two sections both use them.

$$
c \cdot 0 = 0, \qquad 0 \cdot u = 0, \qquad u + (-u) = 0
$$

```lean
-- The zero vector and negation
theorem smul_zero (c : Rat) : smul c zero = zero := by
  simp [smul, zero, Rat.mul_zero]

theorem zero_smul (u : Vec2) : smul 0 u = zero := by
  simp [smul, zero, Rat.zero_mul]

-- Negation is multiplication by -1
def neg (u : Vec2) : Vec2 := smul (-1) u

theorem add_neg_cancel (u : Vec2) : add u (neg u) = zero := by
  cases u with
  | mk ux uy =>
    simp [add, neg, smul, zero, Rat.neg_mul, Rat.one_mul,
      Rat.add_neg_cancel]

end Vec2
```

- `smul_zero` and `zero_smul` are two different statements: $c \cdot 0 = 0$ and $0 \cdot u = 0$; merged into one they would not be provable;
- `neg` does not introduce subtraction: it is `smul (-1) u`, so a minus sign and a scalar action become the same thing, which 9.1.4 collects for free;
- `add_neg_cancel` unfolds to $u_x + (-1)u_x = 0$: `simp` first turns $(-1)x$ into $-x$ with `Rat.neg_mul` and `Rat.one_mul`, then applies `Rat.add_neg_cancel`;
- the core library has no `Rat.add_left_neg` and no `Rat.neg_one_mul` (measured: unknown identifier), so this step is not free.

| On paper | Lean tactic |
| --- | --- |
| A vector space is a set, two operations, axioms | `structure Vec2` with fields `x`, `y` |
| $u+v$ adds component by component | `def add u v := ⟨u.x + v.x, u.y + v.y⟩` |
| Scaling multiplies component by component | `def smul c u := ⟨c * u.x, c * u.y⟩` |
| Axioms are goals, not fields | `theorem add_comm`, then `cases` and `simp` |
| Zero vector and negation | `zero` and `neg := smul (-1)` |
| Scalars form a field | `Rat` (in core; `Real` is not) |

## 9.1.2 Linear Maps

A linear map is a transformation such as stretching or turning the whole plane: add first and then map gives the same as map first and then add, so straight grid lines stay straight.

Try $T(x,y)=(2x,2y)$ once: $T((1,2)+(3,4)) = T(4,6) = (8,12)$, while $T(1,2)+T(3,4) = (2,4)+(6,8) = (8,12)$, the same by both routes. Scaling behaves the same way: $T(3\cdot(1,2)) = T(3,6) = (6,12) = 3\cdot(2,4)$.

A map between two vector spaces has to carry the structure along, that is, preserve addition and scalar multiplication:

$$
T(u+v) = T(u) + T(v), \qquad T(c\,u) = c\,T(u)
$$

Written as two fields of a structure, these two lines define a linear map.

```lean
-- Linear maps preserve addition and scalar multiplication
structure LinMap where
  toFun : Vec2 → Vec2
  map_add : ∀ u v, toFun (Vec2.add u v) = Vec2.add (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (Vec2.smul c u) = Vec2.smul c (toFun u)

namespace LinMap

def id : LinMap where
  toFun := fun u => u
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp (g f : LinMap) : LinMap where
  toFun := fun u => g.toFun (f.toFun u)
  map_add := fun u v => by rw [f.map_add, g.map_add]
  map_smul := fun c u => by rw [f.map_smul, g.map_smul]

-- A linear map sends the zero vector to the zero vector
theorem map_zero (f : LinMap) : f.toFun Vec2.zero = Vec2.zero := by
  have h := f.map_smul 0 Vec2.zero
  rw [Vec2.zero_smul] at h
  rw [Vec2.zero_smul] at h
  exact h

end LinMap
```

- `map_add` and `map_smul` are the two obligations you pay when building a `LinMap`; `toFun` is the underlying function;
- both fields of `id` are `rfl`: the identity hands `add u v` straight back, so the two sides are definitionally equal;
- `comp g f` uses one `rw` per field: the inner map is consumed first, then the outer one;
- `map_zero` uses `map_smul 0` once plus two `Vec2.zero_smul`: both occurrences of $0 \cdot \square$ are replaced, and what is left is the goal.

On paper the same argument is usually written as a chain; in Lean the chain is the three tactics above.

$$
T(0) = T(0 \cdot 0) = 0 \cdot T(0) = 0
$$

The middle equality is `map_smul 0`, and the two ends $0 \cdot \square = 0$ are `zero_smul`. There is no `cases` and no arithmetic in the proof—only axioms.

| On paper | Lean tactic |
| --- | --- |
| $T$ preserves addition | the field `map_add` |
| $T$ preserves scaling | the field `map_smul` |
| The identity map is linear | `LinMap.id`, both fields by `rfl` |
| A composite is still linear | `LinMap.comp`, one `rw` per field |
| $T(0) = 0 \cdot T(0) = 0$ | `f.map_smul 0` plus two `Vec2.zero_smul` |

## 9.1.3 Matrices and Composition

Once a basis is fixed, a linear map is determined by where the basis vectors go. In two dimensions that is two columns:

$$
A = \begin{pmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{pmatrix},\qquad
A e_1 = \begin{pmatrix} a_{11} \\ a_{21} \end{pmatrix},\qquad
A e_2 = \begin{pmatrix} a_{12} \\ a_{22} \end{pmatrix}
$$

Since $u = u_1 e_1 + u_2 e_2$ and $T$ preserves both operations—first split into two pieces by addition, then pull the coefficients out by scaling—$T(u) = u_1 T(e_1) + u_2 T(e_2)$, which componentwise reads

$$
(Au)_1 = a_{11}u_1 + a_{12}u_2, \qquad (Au)_2 = a_{21}u_1 + a_{22}u_2
$$

Matrix multiplication looks at first like a string of index operations, but it amounts to applying two transformations in succession. A matrix is just two columns written side by side as a table, with $a_{11}$ read "a one one" and $a_{12}$ read "a one two".

One entry by hand is enough: the shear $\begin{pmatrix}1&1\\0&1\end{pmatrix}$ following the diagonal $\begin{pmatrix}2&0\\0&3\end{pmatrix}$ has top-left entry $1\cdot2+1\cdot0=2$—every entry is "a row of the left matrix against a column of the right one".

Composing two maps and reading off the new columns gives matrix multiplication, row $i$ against column $j$:

$$
(MN)_{ij} = \sum_{k=1}^{2} m_{ik}\,n_{kj}
$$

```lean
-- A 2×2 matrix: the four entries of the table
structure Mat2 where
  a11 : Rat
  a12 : Rat
  a21 : Rat
  a22 : Rat
deriving Repr

namespace Mat2

def mulVec (m : Mat2) (u : Vec2) : Vec2 :=
  ⟨m.a11 * u.x + m.a12 * u.y, m.a21 * u.x + m.a22 * u.y⟩

def mul (m n : Mat2) : Mat2 where
  a11 := m.a11 * n.a11 + m.a12 * n.a21
  a12 := m.a11 * n.a12 + m.a12 * n.a22
  a21 := m.a21 * n.a11 + m.a22 * n.a21
  a22 := m.a21 * n.a12 + m.a22 * n.a22

-- The shear of Figure 9.1-1, plus a diagonal matrix
def shear : Mat2 := ⟨1, 1, 0, 1⟩

def diag : Mat2 := ⟨2, 0, 0, 3⟩

#eval mulVec shear ⟨3, 4⟩                -- { x := 7, y := 4 }
#eval mulVec (mul shear diag) ⟨1, 1⟩     -- { x := 5, y := 3 }
#eval mulVec shear (mulVec diag ⟨1, 1⟩)  -- { x := 5, y := 3 }
#eval mulVec shear (mulVec diag ⟨1, 1⟩) ==
  mulVec (mul shear diag) ⟨1, 1⟩         -- true

end Mat2
```

- `mulVec` is the two formulas above transcribed, with field names matching the indices; no transposition convention hides in it;
- each of the four fields of `mul` is one row-times-column product: row $i$ against column $j$;
- `shear` is the shear matrix of Figure 9.1-1: it fixes $e_1$ and tilts $e_2$ to $(1,1)$;
- the third and fourth `#eval` lines take different routes—diagonal first, or multiply the matrices first—and both land on `{ x := 5, y := 3 }`; the last line prints `true`.

Figure 9.1-1 draws this `shear` in coordinates.

<figure markdown="span">
  <img src="../assets/figures/f27-linear-map.svg" alt="The unit square sheared into a parallelogram: e₁ stays put and e₂ moves to (1,1)">
  <figcaption>Figure 9.1-1　A shear turns the unit square into a parallelogram: dashed grey is the preimage, blue is its image, e₁ stays put, e₂ tilts to (1,1), and the area is unchanged</figcaption>
</figure>

- the dashed grey square is the unit square and the blue frame is its image; the square is pushed sideways, only its top and bottom edges stay horizontal;
- $e_1$ comes back to itself and $e_2$ lands on $(1,1)$: **where the basis vectors go decides the whole map**, since every other point follows by linearity;
- a check: `#eval mulVec shear ⟨3, 4⟩` gives `{ x := 7, y := 4 }`, which is $3e_1 + 4e_2$ with the $4$ added to the first component;
- the shear tilts the square: the shape changes while the area does not—base and height are untouched, which is what a determinant of $1$ means.

| On paper | Lean tactic |
| --- | --- |
| A matrix is a record of two columns | `structure Mat2` with four fields |
| $T(u)$ combines the two columns | `mulVec`, written componentwise |
| Composition is matrix multiplication | `mul`, four fields, each one row-times-column |
| The shear tilts $e_2$ | `shear := ⟨1, 1, 0, 1⟩` |
| Two routes give the same vector | two `#eval` runs plus one `==`, printing `true` |

## 9.1.4 Kernel and Range

An image for the term: a map that projects the plane onto a line, say $T(x,y)=(x,0)$, sends every vector perpendicular to that line to zero, and those inputs are the kernel; the points actually reached (here the $x$-axis) form the image.

The kernel collects the vectors sent to zero, the range collects all images:

$$
\ker T = \{\, u \mid T(u) = 0 \,\}, \qquad
\operatorname{im} T = \{\, v \mid \exists u,\ T(u) = v \,\}
$$

Where each region sits determines what it can tell you:

<figure markdown="span">
  <img src="../assets/figures/f34-rank-nullity.svg" alt="The left box is V with the kernel marked inside; the right box is W with the image marked inside; the arrow between them is labelled T">
  <figcaption>Figure 9.1-2　The two exceptional regions of a linear map: what V loses is the kernel, what W actually receives is the image</figcaption>
</figure>

- The kernel lives in the source $V$ and measures what $T$ loses; the image lives in the target $W$ and measures what $T$ produces.
- Injectivity is the same as a kernel containing only zero: with no loss, distinct inputs cannot collide on one output.
- In finite dimension $\dim V = \dim \ker T + \dim \operatorname{im} T$, the rank-nullity theorem; the core library has no dimension, so this stays a statement here.

Both are written as predicates. The core library has no submodules (`Submodule` is Mathlib), so "the kernel is a set" becomes `Vec2 → Prop`.

The statement to prove is a miniature of the first big theorem of linear algebra: injectivity is equivalent to a trivial kernel.

$$
\forall u\,v,\ T(u) = T(v) \Rightarrow u = v
\quad\Longleftrightarrow\quad
\ker T = \{0\}
$$

```lean
-- Cancellation for addition, component by component
namespace Vec2

theorem add_right_cancel {u v w : Vec2} (h : Vec2.add u w = Vec2.add v w) :
    u = v := by
  cases u with
  | mk ux uy =>
    cases v with
    | mk vx vy =>
      cases w with
      | mk wx wy =>
        simp [Vec2.add] at h
        obtain ⟨h1, h2⟩ := h
        rw [Rat.add_right_cancel wx h1, Rat.add_right_cancel wy h2]

end Vec2

namespace LinMap

-- Kernel and range, both as predicates
def ker (f : LinMap) : Vec2 → Prop := fun u => f.toFun u = Vec2.zero

def range (f : LinMap) : Vec2 → Prop := fun v => ∃ u, f.toFun u = v

def Injective (f : LinMap) : Prop :=
  ∀ u v, f.toFun u = f.toFun v → u = v

theorem mem_range_apply (f : LinMap) (u : Vec2) : f.range (f.toFun u) :=
  ⟨u, rfl⟩

theorem mem_range_zero (f : LinMap) : f.range Vec2.zero :=
  ⟨Vec2.zero, f.map_zero⟩

-- Injective implies the kernel is trivial
theorem ker_of_injective (f : LinMap) (hinj : f.Injective) :
    ∀ u, f.ker u → u = Vec2.zero := by
  intro u hu
  exact hinj u Vec2.zero (by rw [f.map_zero, hu])

-- Trivial kernel implies injective
theorem injective_of_ker (f : LinMap)
    (h : ∀ u, f.ker u → u = Vec2.zero) : f.Injective := by
  intro u v huv
  have hk : f.ker (Vec2.add u (Vec2.neg v)) := by
    show f.toFun (Vec2.add u (Vec2.neg v)) = Vec2.zero
    rw [f.map_add, huv]
    rw [show f.toFun (Vec2.neg v) = Vec2.neg (f.toFun v) from
      f.map_smul (-1) v]
    exact Vec2.add_neg_cancel (f.toFun v)
  exact Vec2.add_right_cancel (by rw [h _ hk, Vec2.add_neg_cancel])

theorem injective_iff_ker (f : LinMap) :
    f.Injective ↔ ∀ u, f.ker u → u = Vec2.zero :=
  ⟨ker_of_injective f, injective_of_ker f⟩

end LinMap
```

- `ker`, `range` and `Injective` are plain `def`s, copied from the formulas above; there is no new technique;
- `mem_range_zero` says the zero vector is always in the range, and the witness is `map_zero` from 9.1.2;
- `ker_of_injective` is one line: from $T(u) = 0$ and $T(0) = 0$, hand the two equalities to injectivity; `rw [f.map_zero, hu]` reduces the goal to $T(u) = T(0)$;
- the key step of `injective_of_ker` is "send the difference into the kernel": the image of $u + (-v)$ is $T(u) - T(v) = 0$, so $u + (-v)$ itself is $0$, and cancellation gives $u = v$;
- that step needs three ingredients: negation (`Vec2.neg`, i.e. scaling by $-1$), preservation of negation (`map_smul (-1)` gives it outright), and cancellation (`Vec2.add_right_cancel`, using `Rat.add_right_cancel` componentwise).

This is as far as the local library goes; two hard walls stand beyond it:

- the rank–nullity theorem $\dim V = \dim \ker T + \dim \operatorname{im} T$ needs bases and dimension, i.e. the paper material of the next section, and none of it is in core;
- `decide` cannot settle `Rat` equations: measured, `by decide` gets `reduction stuck` at the `.num` match of `Rat`—which is why the computations in 9.1.3 use `#eval` instead.

| On paper | Lean tactic |
| --- | --- |
| Kernel = vectors sent to zero | `def ker f := fun u => f.toFun u = Vec2.zero` |
| Range = points with a preimage | `def range f := fun v => ∃ u, f.toFun u = v` |
| Injective: $T(u) = T(v)$ implies $u = v$ | `def Injective f := ∀ u v, … → u = v` |
| Zero lies in the range | `mem_range_zero`, witnessed by `map_zero` |
| Injective implies trivial kernel | `ker_of_injective`, `rw [f.map_zero, hu]` |
| Trivial kernel implies injective | `injective_of_ker`: send $u+(-v)$ to the kernel, then cancel |
| Cancellation is componentwise | `Vec2.add_right_cancel` with `Rat.add_right_cancel` |

## 9.1.5 Bases and Dimension

A basis is a set of reference vectors: every vector can be written as a linear combination of them, and in only one way. In the plane the two standard basis vectors are $e_1=(1,0)$ and $e_2=(0,1)$, and $(3,4)$ is written as $3e_1+4e_2$; the number of vectors cannot change, and that number is the dimension.

A list of vectors $e_1,\dots,e_n$ is a basis exactly when every $u$ can be written as below, with the coefficients $c_1,\dots,c_n$ unique:

$$
u = c_1 e_1 + \cdots + c_n e_n
$$

Split into two conditions, this is "spans" plus "linearly independent". Spanning is the line above; independence says the coefficients can only all be $0$:

$$
c_1 e_1 + \cdots + c_n e_n = 0 \ \Longrightarrow\ c_1 = \cdots = c_n = 0
$$

The dimension is the number of vectors in a basis. It deserves the name invariant because any two bases have the same size—and that is proved by the exchange argument, of which the core library contains not a single line.

In the toy space, the basis is simply the two vectors that put a $1$ in one component each.

```lean
-- The standard basis: unit in one component
namespace Vec2

def e1 : Vec2 := ⟨1, 0⟩

def e2 : Vec2 := ⟨0, 1⟩

#eval add (smul 3 e1) (smul 4 e2)     -- { x := 3, y := 4 }

-- Every vector is a combination of the basis, with components as coefficients
theorem eq_comb (u : Vec2) : add (smul u.x e1) (smul u.y e2) = u := by
  cases u with
  | mk ux uy =>
    simp [add, smul, e1, e2, Rat.mul_one, Rat.mul_zero,
      Rat.add_zero, Rat.zero_add]

end Vec2
```

- `e1` and `e2` are the standard basis; the `#eval` line computes $3e_1 + 4e_2$ to `{ x := 3, y := 4 }`, so coefficients turn into components;
- `eq_comb` is the other direction: every vector equals $u_x e_1 + u_y e_2$, and the coefficients are its two components;
- that `simp` needs four `Rat` lemmas: multiplying by $1$ and by $0$ kills the cross terms, adding $0$ puts things back;
- uniqueness—if $a e_1 + b e_2 = u$ then $a = u_x$ and $b = u_y$—is just splitting one equality into two components here, longer to state than to see, so it stays unproved.

So $\dim \texttt{Vec2} = 2$: one basis vector per component, and `eq_comb` shows these two suffice to express every vector, while the uniqueness half above shows that one fewer cannot express them all. The genuine invariance statement needs abstract spaces, and that machinery lives in Mathlib:

| On paper | Mathlib counterpart |
| --- | --- |
| A vector space | `Module R M`, a `class` with parent `AddCommMonoid M` |
| A basis | `Basis ι R M`, indexed by the type `ι` |
| "This module has a basis" | `Module.Free R M`, a `Prop`-valued class |
| The dimension | `finrank K V : ℕ` |
| The kernel as a submodule | `LinearMap.ker f : Submodule K V` |
| Matrices and maps, both ways | `Matrix`, `LinearMap.toMatrix`, `Matrix.toLin` |
| Dimension is invariant | two bases of one space have the same cardinality, via exchange |

Two differences are worth remembering:

- our kernel is a predicate `Vec2 → Prop`, Mathlib's is a submodule, because a subspace must itself be usable as a type (`↥(ker f)`);
- our dimension is counted by hand as $2$, whereas `finrank` asks for a `Module.Free` instance first and then counts a basis.

## 9.1.6 Eigenvalues and Diagonalization

An eigenvector is a direction that is not turned, only stretched or squeezed. The diagonal matrix $\begin{pmatrix}2&0\\0&3\end{pmatrix}$ sends $(1,0)$ to $(2,0)$ and $(0,1)$ to $(0,3)$, so neither direction turns and the eigenvalues are $2$ and $3$; $\lambda$ is read "lambda".

Some vectors only change length under a map and keep their direction, and as a formula that sentence is $T(v) = \lambda v$. Here $\lambda$ is an eigenvalue and $v$ an eigenvector.

When $v = 0$ every $\lambda$ satisfies it, so the definition has to rule out the zero vector:

$$
T(v) = \lambda v, \qquad v \neq 0
$$

Move the right side over and $T(v) - \lambda v = 0$ becomes a homogeneous system. It has a nonzero solution exactly when the coefficient matrix is singular, which in two dimensions is the characteristic equation:

$$
\lambda^{2} - \operatorname{tr}(A)\,\lambda + \det(A) = 0
$$

Here $\operatorname{tr}(A) = a_{11} + a_{22}$ is the trace and $\det(A) = a_{11}a_{22} - a_{12}a_{21}$ the determinant. The code below does only what the core library allows: the definition of an eigenvector, plus hand computations for two concrete matrices.

```lean
-- An eigenvector: sent to a multiple of itself, and not zero
namespace Mat2

def IsEigen (m : Mat2) (lam : Rat) (v : Vec2) : Prop :=
  ¬ v = Vec2.zero ∧ mulVec m v = Vec2.smul lam v

-- e1 is not the zero vector: look at its first component
theorem e1_ne_zero : ¬ Vec2.e1 = Vec2.zero := by
  intro h
  have h1 : (1 : Int) = 0 := congrArg (fun v : Vec2 => v.x.num) h
  exact absurd h1 (by decide)

-- The shear keeps e1: eigenvalue 1
theorem eigen_shear : IsEigen shear 1 Vec2.e1 := by
  refine ⟨e1_ne_zero, ?_⟩
  simp [mulVec, shear, Vec2.e1, Vec2.smul, Rat.mul_one,
    Rat.mul_zero, Rat.add_zero]

-- The diagonal matrix keeps e2: eigenvalue 3
theorem eigen_diag : IsEigen diag 3 Vec2.e2 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : Int) = 0 := congrArg (fun v : Vec2 => v.y.num) h
    exact absurd h1 (by decide)
  · simp [mulVec, diag, Vec2.e2, Vec2.smul, Rat.mul_one,
      Rat.mul_zero, Rat.add_zero, Rat.zero_add]

-- Trace and determinant: the two coefficients of the equation
def trace (m : Mat2) : Rat := m.a11 + m.a22

def det (m : Mat2) : Rat := m.a11 * m.a22 - m.a12 * m.a21

#eval mulVec shear Vec2.e2                -- { x := 1, y := 1 }
#eval mulVec (mul shear shear) Vec2.e2    -- { x := 2, y := 1 }
#eval trace shear                         -- 2
#eval det shear                           -- 1
-- The characteristic equation vanishes at λ = 1
#eval (1 : Rat) * 1 - trace shear * 1 + det shear   -- 0

end Mat2
```

- `IsEigen` is the formula transcribed, with `¬ v = Vec2.zero` playing the role of $v \neq 0$; writing `¬ v = zero` rather than `v ≠ zero` lets it be handed over as a witness to `refine`;
- `e1_ne_zero` is the one trap in this section: a structure equality cannot produce a numerical contradiction, so the proof takes the `num` of the first component (an `Int`), turns the equation into $1 = 0$, and lets `decide` finish;
- `eigen_shear` takes two steps: hand over the witness that the vector is nonzero, then unfold `mulVec` and `smul`, where both sides are $\langle 1,0 \rangle$;
- the five `#eval` lines are arithmetic: $e_2$ is sheared to $(1,1)$, two shears take it to $(2,1)$, $\operatorname{tr} = 2$ and $\det = 1$, and the characteristic equation gives $0$ at $\lambda = 1$.

For the shear, $a_{11} = a_{22} = 1$ and $\det = 1$, so the characteristic equation becomes $(\lambda - 1)^{2} = 0$: a single eigenvalue $1$ with multiplicity $2$.

But the null space of $A - I$ is one line ($y = 0$), not two eigen-directions: enough multiplicity, too few eigenvectors, which is what "not diagonalizable" means. Diagonalizing means finding a basis of eigenvectors, in which the matrix becomes diagonal; `diag` is the ready-made example, with $e_1$ and $e_2$ as eigenvectors for $2$ and $3$.

| On paper | Lean tactic |
| --- | --- |
| Eigenvector: $T(v) = \lambda v$ with $v \neq 0$ | `def IsEigen m lam v := ¬ v = Vec2.zero ∧ …` |
| The zero vector is not an eigenvector | `e1_ne_zero`: read the component `num`, then `decide` on $1 = 0$ |
| Both matrices have eigenvectors | `eigen_shear`, `eigen_diag`, with `simp` unfolding `mulVec` and `smul` |
| Characteristic coefficients and polynomial | `trace` and `det` by hand; `charpoly` only in Mathlib |

What is missing in both places comes down to one word, so the characteristic equation is only ever computed for concrete matrices:

- the core library has only basic data structures such as `Rat`, `List` and `Array`, no `Polynomial`, and no determinant for a general matrix;
- a determinant first needs multilinearity and alternation, then a sum of $n!$ terms; all of that lives in Mathlib and cannot be called here.

Mathlib has the three counterparts and every name is checked: `LinearMap.charpoly : R[X]` (`Mathlib/LinearAlgebra/Charpoly/Basic.lean`), `Matrix.det` (`Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`), `Matrix.trace` (`Mathlib/LinearAlgebra/Matrix/Trace.lean`); the scalars are still 8.2.3's `ratField`, used by `trace` for addition and by `det` for multiplication, so the same definitions survive a change of field.

## 9.1.7 Inner Products and Orthogonality

The inner product is the dot product from high school and can be used to compute work: a force $(3,4)$ acting on a displacement $(1,2)$ does $3\cdot1+4\cdot2=11$ units of work. Length is written $\lVert u\rVert$ and read "the norm of $u$"; $\lVert(3,4)\rVert=\sqrt{3^2+4^2}=5$, while this chapter keeps only the square, $25$.

The inner product maps two vectors to one number: multiply matching components and add.

$$
\langle u, v \rangle = u_x v_x + u_y v_y
$$

Length is the square root of the inner product, $\lVert u \rVert = \sqrt{\langle u, u \rangle}$. The core library has no `Real`, so no square root is available and only the square is kept.

$$
\lVert u \rVert^{2} = \langle u, u \rangle, \qquad u \perp v \iff \langle u, v \rangle = 0
$$

```lean
-- Inner product: multiply components and add
namespace Vec2

def dot (u v : Vec2) : Rat := u.x * v.x + u.y * v.y

def Orth (u v : Vec2) : Prop := dot u v = 0

def lenSq (u : Vec2) : Rat := dot u u

theorem dot_comm (u v : Vec2) : dot u v = dot v u := by
  simp [dot, Rat.mul_comm]

-- The standard basis vectors are orthogonal, both of length 1
theorem orth_e1_e2 : Orth e1 e2 := by
  simp [Orth, dot, e1, e2, Rat.mul_zero, Rat.add_zero]

theorem lenSq_e1 : lenSq e1 = 1 := by
  simp [lenSq, dot, e1, Rat.mul_one, Rat.mul_zero, Rat.add_zero]

theorem lenSq_e2 : lenSq e2 = 1 := by
  simp [lenSq, dot, e2, Rat.mul_one, Rat.mul_zero, Rat.zero_add]

-- The inner product is linear in its first argument
theorem dot_add_left (u v w : Vec2) :
    dot (add u v) w = dot u w + dot v w := by
  simp [dot, add, Rat.add_mul, Rat.add_assoc, Rat.add_left_comm]

theorem dot_smul_left (c : Rat) (u v : Vec2) :
    dot (smul c u) v = c * dot u v := by
  simp [dot, smul, Rat.mul_assoc, Rat.mul_add]

#eval dot ⟨3, 4⟩ ⟨1, 2⟩        -- 11
#eval dot ⟨3, 4⟩ ⟨4, -3⟩       -- 0
#eval lenSq ⟨3, 4⟩             -- 25
-- The second Gram-Schmidt vector is orthogonal to v1
#eval dot ⟨4/5, -2/5⟩ ⟨1, 2⟩  -- 0

end Vec2
```

- `dot` is the first formula transcribed, one product and one sum per pair of components, with no transposition convention hiding in it;
- `Orth` and `lenSq` are plain `def`s: orthogonality is a vanishing inner product, and length is only its square because a square root needs `Real`;
- `orth_e1_e2` together with the two `lenSq` lemmas says the standard basis is orthonormal: $e_1 \perp e_2$ and both squared lengths are $1$;
- `dot_add_left` and `dot_smul_left` make the inner product linear in its first argument, with `simp` unfolding through `Rat.add_mul` and `Rat.mul_add`; the four `#eval` lines print $11$, $0$, $25$, $0$.

With an inner product, "orthonormal basis" adds two requirements: pairwise orthogonal, each of length $1$. The standard basis of 9.1.5 already satisfies them, while an arbitrary basis is turned into one by Gram–Schmidt, which takes two steps in the plane:

1. take $w_1 = v_1$;
2. subtract the projection of $v_2$ onto $w_1$: $w_2 = v_2 - \dfrac{\langle v_2, w_1 \rangle}{\langle w_1, w_1 \rangle}\, w_1$.

Run it on $v_1 = (1,2)$ and $v_2 = (3,4)$: $\langle v_1, v_1 \rangle = 5$ and $\langle v_2, v_1 \rangle = 11$, so $w_2 = (3,4) - \frac{11}{5}(1,2) = (\frac{4}{5}, -\frac{2}{5})$, and the last `#eval` line checks exactly that $\langle (4/5, -2/5), (1,2) \rangle = 0$.

This step uses the `inv` field of `ratField`: division is multiplication by an inverse, and the field definition of 8.2.3 supplies exactly that. Its relation to 9.1.5 is "change the basis, keep the dimension": every step swaps vectors inside the same span, so the span and the independence are unchanged, and the number of basis vectors stays the same.

The payoff is simpler coefficients: in an orthonormal basis the coefficients of $u = c_1 e_1 + \cdots + c_n e_n$ are read off with the inner product, $c_i = \langle u, e_i \rangle$, with no linear system to solve. The reason is the line above: distinct basis vectors have inner product $0$, so only the $e_i$ term survives.

| On paper | Lean tactic |
| --- | --- |
| Inner product = multiply and add | `def dot u v := u.x * v.x + u.y * v.y` |
| The inner product is symmetric | `dot_comm`, one `Rat.mul_comm` |
| $e_1 \perp e_2$ | `orth_e1_e2`, via `Rat.mul_zero` and `Rat.add_zero` |
| Length is replaced by its square | `lenSq`, with `lenSq_e1` and `lenSq_e2` both $1$ |
| Linearity in the first argument | `dot_add_left`, `dot_smul_left` |
| Gram–Schmidt and square roots | paper only: needs division and `Real` |

The Mathlib counterparts: inner product spaces are the class `InnerProductSpace 𝕜 E` (`Mathlib/Analysis/InnerProductSpace/Defs.lean`), orthonormal bases are the structure `OrthonormalBasis` (`Mathlib/Analysis/InnerProductSpace/PiL2.lean`), and Gram–Schmidt is `gramSchmidt` (`Mathlib/Analysis/InnerProductSpace/GramSchmidtOrtho.lean`).

`EuclideanSpace 𝕜 n` lives in `PiL2.lean`, defined as `PiLp 2 (n → 𝕜)`; the `Vec2` of this chapter is its two-dimensional toy version, with `Rat` in place of the component type.

## 9.1.8 Summary and Exercises

Three sentences for this chapter:

1. a vector space is a type plus addition and scaling; every axiom is proved by `cases` on components and `simp` with a `Rat` lemma;
2. a linear map is two fields; $T(0) = 0$ is `map_smul 0` plus two `zero_smul`, and injectivity is equivalent to a trivial kernel;
3. a matrix records a map in coordinates and composition is multiplication; bases and dimension wait for Mathlib's `Basis` and `finrank`.

Exercises (core library only, hints only):

1. Prove that scaling distributes over addition of coefficients: `smul (a + b) u = add (smul a u) (smul b u)` (hint: `cases u`, then `simp [smul, add, Rat.add_mul]`; distributivity here is "a sum times a number").
2. Prove that scalings compose: `smul a (smul b u) = smul (a * b) u` (hint: the shape of `Rat.mul_assoc` is exactly $a(bc) = (ab)c$, matching the goal, so hand it to `simp`).
3. Define the projection `proj : LinMap` with `toFun := fun u => ⟨u.x, 0⟩` and discharge both fields (hint: `map_add` produces an extra $0 = 0+0$, so add `Rat.zero_add`; `simp` handles the rest). Then show its kernel is nontrivial—`⟨0, 1⟩` lies in it (hint: `simp [proj, Vec2.zero]`).
4. The diagonal matrix `diag` sends `⟨1, 2⟩` to `⟨2, 6⟩`: check it with `#eval`, then try to prove the same equation with `by decide` (hint: `decide` gets stuck on the `.num` of `Rat`; instead prove one component equation, where `simp [mulVec, diag, Rat.mul_one, Rat.add_zero]` goes through).

The code in this chapter compiles with Lean 3.36.0 (`leanprover--lean4---v4.36.0`) by running `lean` directly, without loading Mathlib.
