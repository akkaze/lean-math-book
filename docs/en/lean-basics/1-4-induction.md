# 1.4 Induction and Recursion

Chapter 1.2 explained how an inductive type is declared: list the constructors, and the kernel generates the eliminator. This chapter takes the next step and shows how to write functions and prove theorems on an inductive type.

The three things turn out to be one thing: building values by constructor, defining functions by constructor, and proving by cases on constructors. Learn one, and the other two follow.

## 1.4.1 Structural Recursion and the Termination Check

<figure markdown="span">
  <img src="../assets/figures/f35-induction-faces.svg" alt="Three faces of an inductive type: building values, defining by recursion, proving by induction, all sharing one branch per constructor">
  <figcaption>Figure 1.4-1　Three faces of an inductive type: building values, defining by recursion, proving by induction, all sharing the rule of one branch per constructor</figcaption>
</figure>

Figure 1.4-1 is worth reading box by box:

- the top is the only entrance: `inductive Nat` has exactly two constructors, `zero` and `succ`, and no third source;
- the three middle boxes are its three uses — building values, defining by recursion, proving by induction — three exits of one set of branches;
- all three arrows leave from that single entrance, because all three can only walk along constructors and along nothing else;
- the rule at the bottom ties the three together: one branch per constructor, so `False` has zero branches and closes itself.

The part to remember is the three boxes standing side by side: they are not three techniques but three uses of one rule.

Start with building values and defining by recursion. Section 1.2.4 wrote `sumTo`; here is a function of the same shape, to make the rule "recursion must get smaller" visible. All code in this chapter sits inside `namespace InductToy`, so it cannot collide with core library names.

```lean
namespace InductToy

def twoPow : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * twoPow n

#eval twoPow 10    -- 1024
```

- two branches for two constructors: `0` takes the base case and `n + 1` the recursive one;
- the argument `n` of the recursive call `twoPow n` is the immediate predecessor in the pattern, so Lean sees at once that it is smaller;
- the termination check therefore needs no help from you: it passes while the definition is elaborated, and `#eval` really does compute 1024.

Put another way, Lean only sees constructors. When the pattern contains `0` or `n + 1` it can take the argument apart, and every recursive argument obtained that way is a subterm, hence smaller.

Write the same function with `n - 1` and the situation changes completely:

```text
def bad (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n => bad (n - 1)
```

Lean rejects it, and the first two of the three parts of the error are the informative ones:

```text
error: fail to show termination for bad
failed to infer structural recursion:
Cannot use parameter n:
  failed to eliminate recursive application
    bad (n - 1)
```

- `n - 1` is a function application, not a constructor pattern, so Lean cannot see that it is smaller than `n`;
- the last line of the error hands you the goal it would need: `n - 1 < n`, which is simply false at `n = 0`;
- the difference is not semantic but a matter of **shape**: a constructor in the pattern passes the check automatically, while an ordinary expression makes you supply the proof.

!!! note "Why n - 1 truncates"

    Subtraction on the natural numbers stops at `0`: `0 - 1 = 0` and `1 - 1 = 0`. So `n - 1` need not be the predecessor of `n`, and Lean cannot pin down a decreasing relation. `n + 1` has no such problem: the shape of the pattern itself guarantees that it is the successor of `n`.

To write genuinely non-structural recursion you can add a `termination_by` line naming a decreasing measure; this chapter does not go into it. Proofs have the same flexibility, and that is strong induction in 1.4.3.

| Paper reasoning | Lean step |
| --- | --- |
| the function only calls itself on smaller numbers, so it stops | the pattern is written `n + 1`, and the structural check passes by itself |
| the argument is `n - 1`, which is smaller than `n` | false: `0 - 1 = 0`, so the check refuses and asks for a proof |

The next section moves the same set of branches up to the level of proofs, where recursion is called induction.

## 1.4.2 induction: Proving by Constructor

Proofs and definitions share one set of branches. `induction` splits the goal into one subgoal per constructor:

```lean
theorem zero_or_succ (n : Nat) : n = 0 ∨ ∃ k, n = k + 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih => exact Or.inr ⟨k, rfl⟩
```

- `| zero` matches the constructor `zero` and `| succ k ih` matches `succ`, so the branch count equals the constructor count;
- `ih` is the induction hypothesis; in the `succ` branch it says "the statement holds for `k`";
- this branch does not actually need `ih` — `k + 1` is a successor already, and the hypothesis sits **in reserve** rather than being something you must consume.

The angle brackets in `⟨k, rfl⟩` are the anonymous form of `Exists.intro`: the first component is the witness $k$ and the second is the evidence. Here the evidence is `rfl`, because the statement to prove is exactly `k + 1 = k + 1`, which is definitionally equal on both sides.

Writing `induction n with` turns the goal from "holds for `n`" into two subgoals, each with a context of its own. The `succ` branch carries `k : Nat` plus one extra line `ih`, and nothing else changes.

`ih` earns its keep when the conclusion has to go back to a smaller argument:

```lean
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

#eval tri 10    -- 55

theorem le_tri (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [tri]
      omega
```

- `tri n` is just $1 + 2 + \dots + n$, whose paper closed form is $\sum_{i=1}^{n} i = \frac{n(n+1)}{2}$;
- checking that closed form means distributing a multiplication ($2 \cdot \mathrm{tri}(n) = n(n+1)$), which belongs to the simplification of 2.1; here we prove only a linear inequality, enough to run the induction skeleton;
- `simp only [tri]` unfolds `tri` by exactly one step, turning `tri (k+1)` into `tri k + (k+1)` and touching nothing else;
- `omega` finishes with `ih : k ≤ tri k`; this is linear arithmetic, it ships with the core library, and no Mathlib is needed.

The difference between `simp only` and `simp` is worth remembering: the first allows only the rules you list, so the goal state stays readable; the second also uses the hypotheses in the context, which is shorter to write but harder to explain afterwards.

There is one more line to draw: `rfl` in 1.2.7 only handles definitional equality, so a statement such as `tri`'s, which needs induction, has to go through `induction`.

!!! note "How induction and cases divide the work"

    `cases n` also splits the goal into a `zero` and a `succ` branch, but it does **not** give you `ih`: it is pure case analysis. Whenever you need "the statement already holds on a smaller argument", reach for `induction`; when you only want to replace a hypothesis, `cases` is lighter.

| Paper reasoning | Lean step |
| --- | --- |
| induct on $n$: prove $n = 0$, then assume the case $n = k$ to prove $n = k + 1$ | the `zero` and `succ k ih` branches of `induction n with` |
| base case: $0 = 0$, take the left conclusion | `exact Or.inl rfl` |
| step: $k + 1$ is itself the successor of some number | `exact Or.inr ⟨k, rfl⟩`, with `ih` left unused |
| step: split `tri (k + 1)` into `tri k + (k + 1)`, then use the hypothesis | `simp only [tri]`, then `omega` puts `ih` to work |

## 1.4.3 Strong Induction

The `ih` of ordinary induction only concerns the **immediate predecessor**: in `succ k ih` the hypothesis speaks about `k`. Strong induction changes the assumption to "everything smaller already holds".

The rule in the core library is called `Nat.strongRecOn`:

```lean
#check @Nat.strongRecOn
-- @Nat.strongRecOn : {motive : Nat → Sort u_1} →
--   (n : Nat) →
--   ((n : Nat) → ((m : Nat) → m < n → motive m) → motive n) →
--   motive n
```

- `motive` is the property to prove, playing the same role as the parameter of `Nat.rec` in 1.2.5;
- the step receives not "$P(n - 1)$" but "for **every** $m < n$, $P(m)$", that is $\forall m < n,\ P(m) \Rightarrow P(n)$;
- the price is that each use of the hypothesis must hand over evidence of `m < n`; `Nat.strongRecOn` does not accept "obviously smaller";
- it is `noncomputable` as well: strong induction is for proving, not for computing.

Set it next to `Nat.rec` and the shape is clear: the base case sits in the same place, and only the step differs — `Nat.rec` hands you one premise `motive n`, strong induction hands you a function with premise `m < n`.

The example below is awkward for ordinary induction. The claim is that every natural number is either even or odd:

$$
\forall n,\ (\exists k,\ n = 2k) \lor (\exists k,\ n = 2k + 1)
$$

On the surface subtracting 1 would do, but to keep the same parity you have to walk down two at a time:

```lean
theorem even_or_odd (n : Nat) :
    (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => exact Or.inl ⟨0, rfl⟩
      | 1 => exact Or.inr ⟨0, rfl⟩
      | m + 2 =>
          have h : m < m + 2 := by omega
          rcases ih m h with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact Or.inl ⟨k + 1, by omega⟩
          · exact Or.inr ⟨k + 1, by omega⟩
```

- `induction n using Nat.strongRecOn with | ind n ih` replaces the goal by the step, and `ih` has type `(m : Nat) → m < n → motive m`;
- `match n with` separates the two base cases `0` and `1` from the branch `m + 2`, which is "walk down two steps at a time";
- `ih m h` applies the hypothesis at `m = n - 2`, and `h` is the evidence that it is smaller; ordinary induction only offers `n - 1`, which is useless here;
- the last two lines are "even plus 2 is still even" and "odd plus 2 is still odd", with `by omega` turning $2k + 2$ into $2(k+1)$.

!!! warning "Every use of the hypothesis needs evidence"

    The `h` in `ih m h` is not decoration. The strong hypothesis is a function whose premise is `<`; without `m < n` it returns nothing. That is also the benefit: as long as you can prove `m < n`, the `m` may be `n - 2`, `n / 2`, any smaller number.

| Paper reasoning | Lean step |
| --- | --- |
| assume everything below $n$ holds, then prove $n$ | `induction n using Nat.strongRecOn` |
| base case $n = 0$: take $k = 0$ | `exact Or.inl ⟨0, rfl⟩` |
| write $n = m + 2$, so that $m < n$ | `have h : m < m + 2 := by omega` |
| apply the hypothesis at $m$: $m = 2k$ or $m = 2k + 1$ | `rcases ih m h` splits into two branches |
| add 2 in both cases, parity unchanged | `⟨k + 1, by omega⟩` |

The more common use of strong induction in number theory is "a prime divisor exists": let $n > 1$ and look for a prime $p$ with $p \mid n$. The paper argument takes two lines:

- if $n$ is itself prime, take $p = n$ and stop;
- otherwise $n = ab$ with $1 < a < n$; strong induction at $a$ gives a prime divisor of $a$, and it divides $n$ as well.

Ordinary induction is no help here, because $a$ can be far smaller than $n$ rather than equal to $n - 1$. This stays on paper; the Lean version waits for the number theory tools of 5.1.

## 1.4.4 Lists and Mutual Recursion

After `Nat`, the inductive type you meet most is the list. `List α` has just two constructors, `[]` and `x :: xs`.

```lean
#check @List.rec
-- @List.rec : {α : Type u_2} →
--   {motive : List α → Sort u_1} →
--     motive [] →
--     ((head : α) → (tail : List α) → motive tail → motive (head :: tail)) →
--     (t : List α) → motive t
```

- it matches `Nat.rec` item by item: the base case is handed `motive []`, the step is handed `head :: tail`;
- the step carries one more parameter, `motive tail`, which is the list version of the induction hypothesis;
- so `induction xs` yields the two branches `nil` and `cons x xs ih`, and the branch count is still the constructor count.

Induction on lists is no different in kind from induction on numbers: read `[]` as `0` and `::` as `succ`, and `ih` still says "the statement holds for the tail".

One detail: the `α` in `List.rec` appears before `motive`, so it is a **parameter** and not the object of induction. The element type stays fixed while the recursion walks the spine of `[]` and `::`.

The most typical use of list induction is a definition and a theorem working together:

```lean
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

#eval total [1, 2, 3, 4]    -- 10

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih]; omega
```

- `total` adds up the entries, and the recursion happens on `tail`, the same shape as `twoPow`;
- the theorem inducts on `xs` while `ys` stays fixed: it is a parameter, not the inducted object;
- the `nil` branch has to prove `total ys = 0 + total ys`, and `simp [total]` unfolds the definition and simplifies;
- the `cons` branch turns `(x :: xs) ++ ys` into `x :: (xs ++ ys)`; after substituting `ih` the two sides differ only by associativity of addition, and `omega` closes it.

| Paper reasoning | Lean step |
| --- | --- |
| induct on the list structure: empty list and `x :: xs` | the `nil` and `cons x xs ih` branches of `induction xs with` |
| empty list: `[] ++ ys = ys`, so the left side is `total ys` and the right is `0 + total ys` | `simp [total]` |
| step: `(x :: xs) ++ ys = x :: (xs ++ ys)`, then use the hypothesis | `simp [total, ih]` |
| what is left is $(a + b) + c = a + (b + c)$, pure arithmetic | `omega` |

Mutual recursion is the other case: two functions calling each other. Lean accepts it, as long as every call is on a smaller constructor:

```lean
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n

  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

#eval isEven 10    -- true

end InductToy
```

- `mutual ... end` puts both definitions in one block so that each one can see the other;
- every recursive call is on `n`, one constructor below `n + 1`, so the termination check passes as before;
- drop `mutual` and keep only `isEven`, and `isOdd` becomes an undefined name — mutual calls must be declared together;
- the same form can declare mutually referential inductive types; this book does not need it, but the form exists.

Mutual recursion makes the termination check a little pickier: Lean has to see the decreasing relation of both functions at once, so every recursive call must sit on a constructor. With `n - 1` or any other expression, the `mutual` block is rejected just the same.

## 1.4.5 Summary and Exercises

Three sentences sum up the chapter:

1. building values, defining by recursion and proving by induction all walk along constructors, one branch per constructor;
2. a recursive call must land on a smaller constructor; write `n + 1` rather than `n - 1` and the termination check passes by itself;
3. `ih` guarantees only one cell back, while a strong `ih` guarantees every smaller cell, at the price of handing over `m < n` each time.

For the first two exercises, write the goal states on paper before opening the editor: a branch you cannot write on paper is a branch you cannot write in Lean.

Exercises (still no Mathlib, hints only):

1. Prove `example (n : Nat) : 0 + n = n`. Hint: in the `succ` branch `0 + (k + 1)` becomes `(0 + k) + 1`; try `rw [ih]`.
2. Add `theorem twoPow_pos (n : Nat) : 0 < twoPow n` for `twoPow`. Hint: the goal in the `succ` branch is `0 < 2 * twoPow k`.
3. Define `def count : List Nat → Nat` counting the positive entries, then prove `count (xs ++ ys) = count xs + count ys`. Hint: copy the skeleton of `total_append`.
4. Use `Nat.strongRecOn` to prove `∀ n, n < 2 → n = 0 ∨ n = 1`, and feel what the strong hypothesis offers beyond the ordinary one.
5. Induct on `Color` from 1.2.4 and prove `∀ c : Color, c = .red ∨ c = .green ∨ c = .blue`. Hint: `induction c` gives three branches.

By now it should be clear where `ih` lives: always among the hypotheses of the `succ` or `cons` branch, its position decided by the constructors rather than by you.

## 1.4.6 Further Reading

- the signature of `Nat.rec` and why it is a kernel primitive: see 1.2.5; this chapter only uses it as a tool;
- `List.rec` against `Nat.rec` is just `zero`/`succ` replaced by `[]`/`::`, with no new mechanism;
- 1.4.2 proves only a linear inequality about `tri`; the closed form $2 \cdot \mathrm{tri}(n) = n(n+1)$ needs the multiplication expanded, so come back to it after the simplification of 2.1;
- core library files: `Init/Data/Nat/Basic.lean` (recursion and induction lemmas for `Nat`), `Init/Data/List/Basic.lean` (lists), `Init/WF.lean` (where `WellFounded` and `Nat.strongRecOn` come from);
- Chapter 3.4, "Sequences and Convergence", does the same induction on indices, with $\varepsilon$-$N$ estimates;
- with Mathlib installed, `Mathlib/Data/Nat/Basic.lean` and `Mathlib/Data/List/Basic.lean` are the shared homes of these lemmas, and summation notation lives under `Mathlib/Algebra/BigOperators/`.

After this chapter you should be able to recite the branch names of `induction ... with`: `zero` and `succ` for `Nat`, `nil` and `cons` for `List`, and your own constructor names for a type you declared.
