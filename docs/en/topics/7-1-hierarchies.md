# 7.1 Type Class Hierarchies

Mathematical objects rarely stand alone: wherever there is addition there is usually a zero first, and wherever there is a group there is a monoid underneath. Lean writes this "first" as `extends`, and a family of type classes automatically grows into a tree.

Here is an example that runs: `double 3` gives `6`, `double (2 * 5 : Int)` gives `20`, and the same `double` and the same `+` land on two different additions. **A type class is a list of the operations a type supports, and an instance is one entry in that list**; you never name the entry, Lean looks it up by type.

Section 2.3 covered the minimal usage—`structure` bundles data, `class` bundles axioms, `instance` registers an implementation. This chapter goes one level deeper: when classes have parent–child relations, and when one type carries several implementations, why does instance search still pick the right one?

Three sentences are worth keeping in mind:

- `[C α]` is an implicit parameter, not an annotation;
- `class` is a structure that instance search can find, and `extends` is a projection to the parent;
- instance search is a matching process with priorities, and the target of the match is fixed by the type ascription.

## 7.1.1 From Parameters to Instances

On paper we say "assume $\alpha$ carries an addition". In Lean this is not a comment but a parameter.

$$
\texttt{double} : \{\alpha : \mathrm{Type}\} \to [\texttt{Add}\ \alpha] \to \alpha \to \alpha
$$

The `Add α` inside the brackets is a value of a structure type, and it carries a binary operation. The notation $a + a$ is only `Add.add a a`; the symbol `+` itself carries no algorithm.

```lean
-- Addition is not primitive: it is a field inside an instance parameter
#check @Add.add
#check @inferInstance

def double {α : Type} [Add α] (a : α) : α := a + a

#check @double
```

- the type of `@Add.add` is `{α : Type} → [Add α] → α → α → α`: the operation lives in the bracketed parameter, not in `α`;
- the shape of `@inferInstance` is `{α : Sort u} → [i : α] → α`, which states in the open that an instance is just an argument filled in automatically; `Sort u` names the level a type lives in — `Type` itself has a type and `u` is the level number, to be read as "any level";
- `#check @double` lays both hidden layers bare—`α` and `Add α` are both there, we simply never write them.

The same `double` used on different types lands on different instances:

```lean
#eval double 3                -- 6
#eval double (2 * 5 : Int)    -- 20

-- The same notation lands on different instances
#check (inferInstance : Add Nat)
#check (inferInstance : Add Int)
```

- `double 3` and `double (2 * 5 : Int)` go through two different `Add` instances, so `+` resolves to different implementations;
- both `#check` lines print `inferInstance`, but the type ascriptions differ, and so do the search targets;
- `Add String` does not exist in the core library (measured: `failed to synthesize`), so `+` is not meaningful for every type.

| On paper | Lean tactic |
| --- | --- |
| "Assume $\alpha$ carries an addition" is a hypothesis | `{α : Type} [Add α]`, brackets mark an instance parameter |
| $x + y$ applies some binary operation | `@Add.add`, the field `add : α → α → α` |
| Which operation it is depends on the type | the ascription `(inferInstance : Add Nat)` |
| Write out the automatically filled argument | `#check @double` |

## 7.1.2 Defining Classes and Registering Instances

`class` and `structure` differ in one sentence: a `class` is entered into the instance registry, a `structure` is not. The field syntax is identical.

$$
\texttt{MyZero}\ \alpha := \{\, \texttt{zero} : \alpha \,\}
$$

Registering an instance means attaching such a structure value to a concrete type; from then on, whenever "the zero of $\alpha$" is needed, Lean fetches it itself.

```lean
-- A type class: a structure found by instance search
class MyZero (α : Type) where
  zero : α

instance : MyZero Nat where
  zero := 0

#check @MyZero.zero
#synth MyZero Nat

def myZeroOf (α : Type) [MyZero α] : α := MyZero.zero

#eval myZeroOf Nat            -- 0
example : myZeroOf Nat = 0 := rfl
```

- every field after `class ... where` is an obligation, and `instance ... where` discharges them one by one;
- `#synth MyZero Nat` prints `instMyZeroNat`: instances have names, so they can be searched for and recognised in error messages;
- `myZeroOf` writes `MyZero.zero` rather than `0`, which is why it holds for every `[MyZero α]`;
- the last line needs only `rfl`, since the field of the instance is literally `0` and both sides are definitionally equal.

| On paper | Lean tactic |
| --- | --- |
| Define "a type with a zero" | `class MyZero (α : Type) where zero : α` |
| Declare $\mathbb{N}$ to be such a type | `instance : MyZero Nat where zero := 0` |
| Talk about the zero of any such type | `def myZeroOf (α : Type) [MyZero α] : α := MyZero.zero` |
| Check whether an instance is registered | `#synth MyZero Nat` |

## 7.1.3 Class Inheritance

**Inheritance copies the parent fields into the child and adds the child's own fields.** So handing in one subclass instance fills in the parent half automatically.

An additive monoid gives a type one more operation than "a type with a zero" (one operation, plus a unit law and associativity), and a group adds inverses on top of a monoid. On paper we say "on top of …, add …"; in Lean this is `extends`:

$$
\texttt{MyAddMonoid}\ \alpha \ \text{extends}\ \texttt{MyZero}\ \alpha,
\qquad
\texttt{MyMonoid}\ \alpha \ \text{extends}\ \texttt{MyAddMonoid}\ \alpha
$$

Stacking the three layers gives the chain in Figure 7.1-1.

```lean
-- Three layers: MyZero → MyAddMonoid → MyMonoid
class MyAddMonoid (α : Type) extends MyZero α where
  add : α → α → α
  add_zero : ∀ a, add a zero = a

class MyMonoid (α : Type) extends MyAddMonoid α where
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)

instance : MyMonoid Nat where
  zero := 0
  add := Nat.add
  add_zero := Nat.add_zero
  add_assoc := Nat.add_assoc
```

- `extends` merges the parent fields in, so the `zero` inside `add_zero` needs no second declaration;
- registering `MyMonoid Nat` requires handing over the parent field (`zero`) as well, while the child fields are filled by ready theorems such as `Nat.add_assoc`;
- a single `instMyMonoidNat` covers all three layers, the parent instances are derived from it, and no separate `MyAddMonoid Nat` has to be written.

<figure markdown="span">
  <img src="../assets/figures/f26-class-hierarchy.svg" alt="Three type classes MyZero, MyAddMonoid, MyMonoid, with arrows labelled extends">
  <figcaption>Figure 7.1-1　Three layers of type classes: MyZero records the zero, MyAddMonoid adds an operation and the zero law, MyMonoid adds associativity; arrows run from subclass to superclass, and one subclass instance also serves the two parents</figcaption>
</figure>

Two things to read off the figure:

- each box lists only the fields that class introduces; parent fields arrive through `extends`;
- the arrows point upwards, from subclass to superclass, matching the direction of `toMyAddMonoid` in `#check`.

A parent field is a projection on the child instance:

```lean
-- Parent classes are projections: toMyAddMonoid, toMyZero
#check @MyMonoid.toMyAddMonoid
#check @MyAddMonoid.toMyZero
#synth MyAddMonoid Nat

example (a : Nat) : MyAddMonoid.add a MyZero.zero = a :=
  MyAddMonoid.add_zero a

example (a b c : Nat) :
    MyAddMonoid.add (MyAddMonoid.add a b) c =
      MyAddMonoid.add a (MyAddMonoid.add b c) :=
  MyMonoid.add_assoc a b c
```

- `toMyAddMonoid : [MyMonoid α] → MyAddMonoid α` is exactly "take the parent out of the child", generated automatically by every `extends`;
- `#synth MyAddMonoid Nat` prints `instMyMonoidNat.toMyAddMonoid`: the parent instance is computed from the child instance;
- the `MyZero Nat` from 7.1.2 coexists with this derived path, and `#synth` still takes the directly registered one, so the two paths do not interfere;
- one `example` uses the parent law and the other the child law; neither names an instance, because the type in parentheses already fixes the target.

| On paper | Lean tactic |
| --- | --- |
| A monoid adds an operation on top of a zero | `class MyAddMonoid extends MyZero α` with a new field `add` |
| A subclass may refer to parent fields directly | the `zero` in `add_zero : ∀ a, add a zero = a` |
| Go from the subclass back to the parent | `MyMonoid.toMyAddMonoid`, `MyAddMonoid.toMyZero` |
| Registering a subclass fills the whole chain | `instance : MyMonoid Nat where zero := … add := …` |
| The parent instance is derived from the child | `#synth MyAddMonoid Nat` gives `instMyMonoidNat.toMyAddMonoid` |

## 7.1.4 Instance Resolution and Priority

**Instance search means taking a target (say `Add Nat`) to the list and looking for a matching entry**, much like finding an implementation by interface name; only when several entries match do priorities decide.

One type may carry several implementations: the same $\mathbb{N}$ can be printed in decimal or in some other format. How does search choose? Priorities first—the larger `priority` is tried first.

$$
\texttt{instance (priority := 100)} : \texttt{Pretty}\ \mathbb{N}
\quad\text{beats}\quad
\texttt{instance (priority := 50)} : \texttt{Pretty}\ \mathbb{N}
$$

```lean
-- Two instances for one type: the higher priority wins
class Pretty (α : Type) where
  pretty : α → String

instance (priority := 100) : Pretty Nat where
  pretty n := "nat:" ++ toString n

instance (priority := 50) : Pretty Nat where
  pretty n := "low:" ++ toString n

#eval Pretty.pretty 7            -- "nat:7"
```

- two instances for the same type raise no error: both are in the list, and the conflict is settled only at search time;
- `#eval` yields `"nat:7"`, so the one with `priority := 100` was chosen;
- priorities are compared only for the same search target, so `Pretty Nat` and `Pretty Int` never interfere.

Switch to another type and the ascription, not the notation, decides the result:

```lean
-- The type ascription fixes α, so the search has a unique target
instance : Pretty Int where
  pretty n := "int:" ++ toString n

#check (inferInstance : Pretty Nat)
#eval Pretty.pretty (7 : Nat)    -- "nat:7"
#eval Pretty.pretty (7 : Int)    -- "int:7"
```

- a numeric literal defaults to `Nat`; only `(7 : Int)` walks down the other instance;
- `#check (inferInstance : Pretty Nat)` reports that the type has an instance, without displaying the implementation;
- to watch the whole search, temporarily enable `set_option trace.Meta.synthInstance true`, which prints every attempt.

| On paper | Lean tactic |
| --- | --- |
| One structure may have several implementations | two `instance : Pretty Nat` declarations |
| Conflicts are settled by priority | `instance (priority := 100)` beats `:= 50` |
| The result depends on the type, not the notation | `Pretty.pretty (7 : Nat)` versus `(7 : Int)` |
| Only confirm that an instance exists | `#check (inferInstance : Pretty Nat)` |

## 7.1.5 Common Pitfalls

By now three pitfalls are the most common: the result type is outside the search target (`outParam`), `simp` refuses to unfold instances, and propositional instances such as `DecidableEq`.

First, `Encode α β` has $\beta$ as its result type; at the call site only $\alpha$ is known, so `β` must be read back off the instance that is found—**`outParam` marks exactly this kind of parameter, one that stays outside the search target and is read off the output**:

```lean
-- β is not part of the search target, so mark it outParam
class Encode (α : Type) (β : outParam (Type)) where
  encode : α → β

instance : Encode Nat String where
  encode n := "n" ++ toString n

#check @Encode.encode
#eval Encode.encode 42           -- "n42"
```

- at `Encode.encode 42` only `α = Nat` is known and `β` is still open; `outParam` lets search fix `α` first and read `β` off the instance it finds;
- in the `#check` output `{β : outParam Type}` is still an implicit parameter, it just takes no part in deciding which instance to look for;
- drop `outParam` and `#eval Encode.encode 42` reports `synthInstanceFailed`: `β` can only be guessed from the context.

The second pitfall is `simp` versus unfolding. Instance fields are not in the default simp set, and `def`s are not unfolded on their own:

```lean
-- simp does not unfold instances unless you hand it the field name
example (a : Nat) : MyAddMonoid.add a MyZero.zero = a := by
  simp [MyAddMonoid.add_zero]

example : myZeroOf Nat = 0 := by
  simp [myZeroOf, MyZero.zero]
```

- a bare `simp` reports `made no progress` on both goals, because it has no rewrite rule to work with;
- only naming the field or the definition inside `simp [...]` unfolds it—the same lesson as `FSet.mem` in 6.1.1;
- a related trap is a circular instance: `instance : MyZero Nat := inferInstance` points at itself and is rejected at the declaration (measured: `synthInstanceFailed`).

The third is propositional instances. `DecidableEq` and `Decidable` are instances too; they produce a way to decide, not data:

```lean
-- Propositional instances: the decision procedure is itself an instance
#synth DecidableEq Nat
#check (inferInstance : Decidable (3 = 3))
example : decide (3 = 3) = true := rfl
#eval ([1, 2, 1] : List Nat).count 1     -- 2
```

- `decide` uses a `Decidable` instance to turn a proposition into a `Bool`, which is why "$3 = 3$" can be decided outright;
- `List.count` asks for `[BEq α]`—comparable, not provable; the two are different classes;
- once a `def` appears inside the proposition, `Decidable` can no longer be synthesized and must be unfolded first with `simp` or `unfold`.

| On paper | Lean tactic |
| --- | --- |
| The result type is not fixed by the search target | `outParam`, `{β : outParam Type}` |
| Deciding "$3 = 3$" needs a procedure | `Decidable (3 = 3)`, `DecidableEq Nat` |
| Comparable and provable are two things | `List.count` needs `[BEq α]`, `decide` needs `Decidable` |
| A definition blocks unfolding | `simp [myZeroOf, MyZero.zero]` |
| An instance pointing at itself | a recursive `instance` fails at the declaration |

## 7.1.6 Summary and Exercises

Three sentences for this chapter:

1. `[C α]` is an implicit parameter: `#check @double` exposes both `α` and `Add α`;
2. `class` is a structure that instance search can find, `extends` generates a `toXxx` projection, and one subclass instance covers the whole chain;
3. instance search picks by priority and the target is fixed by the type ascription; when the result type is not in the target, use `outParam`.

Exercises (core library only, hints only):

1. Register a `MyZero` instance for `Bool` (zero is `false`) and prove `myZeroOf Bool = false` (hint: the instance field is literally `false`, so `rfl` closes it).
2. Define `class MyNeg (α : Type) extends MyZero α where neg : α → α` and register it for `Int` (hint: `zero := 0`, `neg := Int.neg`; `#synth MyNeg Int` prints `instMyNegInt`, and `MyNeg.neg (3 : Int)` can be checked by `rfl`).
3. Extend `Pretty` to lists: `instance [Pretty α] : Pretty (List α)` (hint: `pretty xs := "[" ++ String.join (xs.map Pretty.pretty) ++ "]"`; `String.join` only concatenates without separators, so `#eval Pretty.pretty [1, 2]` gives `[nat:1nat:2]`).
4. Add `instance (priority := 200) : Pretty Nat` to the example in 7.1.4 and explain why `#eval Pretty.pretty 7` changes (hint: the larger priority wins, regardless of declaration order).

The code in this chapter compiles with `lean` on Lean 3.36.0 (`leanprover--lean4---v4.36.0`), without loading Mathlib.
