# 6.1 Elementary Number Theory

Number theory is the best first playground for a "real theorem": the objects are just natural numbers, and the definitions are almost primary-school vocabulary — divisibility, remainder, prime. But the moment you prove something, every definition unfolds into an existential quantifier, and every theorem becomes one of two moves — build a witness, or use one.

The tactics collected in earlier parts all appear here at once, and none of it needs Mathlib: `∣`, `Nat.gcd` and `Nat.add_mod` are all in the core library. Only two definitions are missing — primality and congruence — so we write them ourselves. The order is divisibility, greatest common divisor, primes, congruence, strong induction.

## 6.1.1 Divisibility

$a$ divides $b$ means "$b$ is some multiple of $a$":

$$
a \mid b \iff \exists c,\ b = a \cdot c
$$

The definition turns divisibility into an existential quantifier, so every proof about it has only two moves, plus one ready-made fact:

- when proving, produce a $c$; when using, unpack a $c$;
- in the core library `∣` already is this definition, which `Iff.rfl` confirms — both sides are definitionally the same, so the right-hand side can simply be copied.

```lean
-- Divisibility: b is some multiple of a
example (a b : Nat) : a ∣ b ↔ ∃ c, b = a * c := Iff.rfl
```

The core library also makes the relation decidable, so concrete divisibility can be computed outright:

```lean
#eval (3 : Nat) ∣ 21        -- true
#check @Nat.decidable_dvd   -- divisibility is decidable

example : 3 ∣ 21 := by decide
```

`decide` only works while both sides are literals. As soon as variables appear, the $\exists c$ in the goal has to be filled in by hand, and then there are only two routes:

- hand over a witness with `exact ⟨c, rfl⟩`;
- consume an existing divisibility hypothesis with `rw`.

Reflexivity and transitivity come first:

```lean
-- Reflexivity: the witness is 1
example (a : Nat) : a ∣ a := Nat.dvd_refl a

-- Transitivity: multiply the two witnesses
theorem dvd_trans' {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) :
    a ∣ c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k * l, by rw [hl, hk, Nat.mul_assoc]⟩
```

The paper reasoning for transitivity is "$b = ak$ and $c = bl$, hence $c = a(kl)$". In Lean it takes three steps:

1. `obtain` turns the two hypotheses into two equations;
2. `exact ⟨k * l, …⟩` hands the product over as the witness;
3. all that is left is substituting $b$ away, namely `rw [hl, hk]`, and `Nat.mul_assoc` matches $a(kl)$ against $(ak)l$.

`a ∣ a * b` is even easier: no equation needs proving, the other factor is the witness:

```lean
-- Hand over a factor directly; no need to expand the product
example (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩
example (a b : Nat) : a ∣ b * a := ⟨b, by rw [Nat.mul_comm]⟩
```

These two lines are worth spelling out, because they explain why we do not just reach for `simp`:

- `rfl` succeeds because `a * b` and `a * b` are the same expression, and the logical structure (the existential) is built by `⟨b, rfl⟩` itself;
- in the core library `simp` cannot even move `a ∣ a * b` — it reports `simp made no progress`, because lemmas about divisibility of products are not in the simp set;
- the advantage of `exact` plus a witness is that the line shows who the witness is: $c = b$.

Divisibility of a sum costs one extra distributivity step; the idea is unchanged:

```lean
-- Divisibility of a sum: add the two witnesses
theorem dvd_add' {a b c : Nat} (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hac
  exact ⟨k + l, by rw [hk, hl, Nat.mul_add]⟩

-- The core library already has both lemmas; write them to see the witness
example {a b c : Nat} (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := Nat.dvd_add hab hac
example {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) :
    a ∣ c := Nat.dvd_trans hab hbc
```

| Paper reasoning | Lean tactic |
| --- | --- |
| $a \mid b$ is "there is $c$ with $b = ac$" | `Iff.rfl` against `∃ c, b = a * c`; both sides are definitionally equal |
| To prove $a \mid ab$, hand over the factor $b$ | `exact ⟨b, rfl⟩`; the witness is the other factor |
| Transitivity: $b = ak$, $c = bl$, so $c = a(kl)$ | `obtain` unpacks both witnesses, `exact ⟨k * l, …⟩` |
| Substitute the two equations, then align by associativity | `rw [hl, hk, Nat.mul_assoc]` |
| Divisibility of a sum: add witnesses, then distribute | `rw [hk, hl, Nat.mul_add]` |
| The core library already has both, no need to rewrite them | `Nat.dvd_trans`, `Nat.dvd_add` |

## 6.1.2 Euclid's algorithm and gcd

The greatest common divisor $\gcd(a,b)$ is "the largest number dividing both $a$ and $b$". The core library already implements `Nat.gcd` and gives it the one property that matters: taking a remainder does not change the answer.

$$
\gcd(a, b) = \gcd(b \bmod a,\ a), \qquad \gcd(a, 0) = a
$$

That equation is Euclid's algorithm: repeatedly replace "dividend and divisor" by "divisor and remainder"; when the remainder hits zero, the remaining divisor is the answer. For $462$ and $1071$ three rounds suffice (Figure 6.1-1):

<figure markdown="span">
  <img src="../assets/figures/f24-euclid.svg" alt="Three rounds of division with remainder in Euclid's algorithm for gcd(462, 1071)">
  <figcaption>Figure 6.1-1　Euclid's algorithm for the greatest common divisor: each round feeds the divisor and the remainder into the next one, and when the remainder is 0 the remaining divisor is the answer</figcaption>
</figure>

Each round in the figure follows two rules:

- the dividend becomes the divisor and the divisor becomes the remainder, nothing else moves;
- once the remainder is $0$ it stops, and the divisor left from the previous round is the answer.

Lean can compute the answer directly, and `#check` shows the exact shape of each lemma:

```lean
#eval Nat.gcd 462 1071      -- 21
#check @Nat.gcd_dvd_left    -- ∀ (m n : Nat), m.gcd n ∣ m
#check @Nat.gcd_rec         -- m.gcd n = (n % m).gcd m
#check @Nat.dvd_gcd         -- a common divisor always divides the gcd

-- One remainder step: gcd 462 1071 becomes gcd 147 462
example : 1071 % 462 = 147 := by decide
example : Nat.gcd 462 1071 = Nat.gcd 147 462 := Nat.gcd_rec 462 1071
example : Nat.gcd 462 1071 = 21 := by decide
```

- the right-hand side of `Nat.gcd_rec 462 1071` is `Nat.gcd (1071 % 462) 462`, and Lean simplifies `1071 % 462` to `147` while checking, so the statement matches the first hand-computed line word for word;
- the three `example`s cover one round of the algorithm: the remainder, the swap, and the final value.

The word "greatest" has two halves, and the core library states one lemma for each: the gcd divides both numbers, and every common divisor divides the gcd. Only together do they say the gcd is the largest of the common divisors:

```lean
-- The gcd divides both sides
theorem gcd_dvd_both (m n : Nat) :
    Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n :=
  ⟨Nat.gcd_dvd_left m n, Nat.gcd_dvd_right m n⟩

-- Every common divisor divides the gcd: that is what "greatest" means
theorem gcd_greatest {k m n : Nat} (hm : k ∣ m) (hn : k ∣ n) :
    k ∣ Nat.gcd m n :=
  Nat.dvd_gcd hm hn
```

- the first is just packaging two lemmas into a conjunction, so the order of `⟨_, _⟩` must match the two halves of `∧`;
- the second almost copies the hypotheses of `Nat.dvd_gcd` verbatim: where the hypotheses of a theorem are precisely the premises at hand, `exact` is less work than `apply`.

| Paper reasoning | Lean tactic |
| --- | --- |
| One Euclid step: $\gcd(a,b) = \gcd(b \bmod a, a)$ | `Nat.gcd_rec`; the remainder on the right is reduced to `147` while checking |
| First hand-computed round: $1071 = 2 \cdot 462 + 147$ | `example : 1071 % 462 = 147 := by decide` |
| The result can simply be evaluated | `#eval Nat.gcd 462 1071` gives `21` |
| The gcd divides both numbers | `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, combined with `⟨_, _⟩` |
| Every common divisor divides the gcd — that is "greatest" | `Nat.dvd_gcd`; premise and conclusion line up, so `exact` finishes |

## 6.1.3 Infinitely many primes

A prime is "a number greater than 1 whose only divisors are 1 and itself". The core library has no such definition — `#check Nat.Prime` reports unknown constant — so here is a minimal version:

```lean
-- The core library has no Nat.Prime, so here is a minimal definition
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
```

The definition is a conjunction: the first half rules out $0$ and $1$, the second says every divisor degenerates to $1$ or $p$. With it we can verify small primes, and `2` is the cheapest one:

```lean
-- The only divisors of 2 are 1 and 2
theorem dvd_two {d : Nat} (h : d ∣ 2) : d = 1 ∨ d = 2 := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    rw [Nat.zero_mul] at hc
    exact absurd hc (by decide)
  · have hle : d ≤ 2 := Nat.le_of_dvd (by decide) ⟨c, hc⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (by omega)
    · exact Or.inr heq

theorem prime_two : Prime 2 := ⟨by decide, fun d hd => dvd_two hd⟩
```

The paper version of `dvd_two` is short, two steps suffice:

1. $d \mid 2$ gives $2 = dc$, and $d$ cannot be $0$ (otherwise the right side would be zero), so $d \ge 1$;
2. `Nat.le_of_dvd` then gives $d \le 2$, leaving only $1$ or $2$.

In Lean those two steps land on `by decide` and `omega`, while `rcases` separates the cases $d = 0$ and $d > 0$.

Conversely, showing that a number is **not** prime only needs one bad divisor:

```lean
-- 4 is not prime: 2 divides it, yet 2 is neither 1 nor 4
example : ¬ Prime 4 := by
  intro h
  rcases h.2 2 (by decide) with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
```

`h.2 2 (by decide)` applies the second half of the definition to $d = 2$, yielding $2 = 1 \lor 2 = 4$; `decide` kills both branches.

The classical proof that there are infinitely many primes is Euclid's. Suppose there are only finitely many, $p_1, \dots, p_k$, and let

$$
N = p_1 p_2 \cdots p_k + 1
$$

Since $N > 1$, it has a prime factor $q$; by assumption $q$ is some $p_i$. The next three steps are all divisibility arithmetic:

1. $p_i \mid N$ and $p_i \mid N - 1$;
2. subtracting the two gives $p_i \mid 1$;
3. this contradicts $p_i \ge 2$.

The last step is pure divisibility arithmetic, and that small piece can be written in the core library:

```lean
-- Consecutive numbers share only the divisor 1: Euclid's last step
theorem dvd_succ_eq_one {d n : Nat} (h₁ : d ∣ n) (h₂ : d ∣ n + 1) :
    d = 1 := by
  have h : d ∣ (n + 1) - n := Nat.dvd_sub h₂ h₁
  have hn : (n + 1) - n = 1 := by omega
  rw [hn] at h
  exact Nat.dvd_one.mp h
```

The two facts beyond this step — "$N$ has a prime factor" and "there are only finitely many primes" — both require a theory of prime existence first. Measured in the core library, `#check Nat.exists_infinite_primes` is also an unknown constant, so that theorem has to wait for Mathlib; this chapter leaves it on paper.

| Paper reasoning | Lean tactic |
| --- | --- |
| A prime is "$p \ge 2$ with only the divisors 1 and $p$" | Custom `Prime p := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` |
| The divisors of $2$ are only $1$ and $2$ | `dvd_two`: unpack the witness, `Nat.le_of_dvd` gives $d \le 2$, `omega` finishes |
| $4$ is not prime because $2$ divides it | Split `h.2 2 (by decide)` into two branches, both contradict `decide` |
| Two consecutive numbers share only the divisor $1$ | `Nat.dvd_sub` gives $d \mid 1$, then `Nat.dvd_one` |
| Infinitely many primes needs "$N$ has a prime factor" | Not in the core library; it has to wait for Mathlib |

## 6.1.4 Congruence and modular arithmetic

Congruence says "two numbers leave the same remainder modulo $n$", and as a formula it is a single equation:

$$
a \equiv b \pmod n \iff a \bmod n = b \bmod n
$$

The core library has no `Nat.ModEq` (`#check` reports unknown constant), but the definition is one line, and writing it ourselves is clearer anyway:

```lean
-- Congruence: the two numbers leave the same remainder modulo n
def ModEq (n a b : Nat) : Prop := a % n = b % n

-- Reflexivity, symmetry, transitivity are just properties of equality
theorem modEq_refl (n a : Nat) : ModEq n a a := rfl
theorem modEq_symm {n a b : Nat} (h : ModEq n a b) : ModEq n b a := h.symm
theorem modEq_trans {n a b c : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n b c) : ModEq n a c := h₁.trans h₂
```

The three basic properties take one line each, because they are not properties of congruence at all but of equality: after `unfold ModEq` the two sides are equalities of `%` values.

What is genuinely useful is that the operations preserve congruence. The paper version of the addition case is "$a \equiv b$ and $c \equiv d$ imply $a + c \equiv b + d$", the reason being that taking remainders on both sides and then adding them changes nothing after one more reduction:

```lean
-- Addition preserves congruence
theorem modEq_add {n a b c d : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n c d) : ModEq n (a + c) (b + d) := by
  unfold ModEq
  rw [Nat.add_mod a c n, Nat.add_mod b d n, h₁, h₂]

-- Multiplication preserves congruence
theorem modEq_mul {n a b c d : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n c d) : ModEq n (a * c) (b * d) := by
  unfold ModEq
  rw [Nat.mul_mod a c n, Nat.mul_mod b d n, h₁, h₂]
```

Both proofs have exactly the same shape: `unfold ModEq` flattens the goal into an equality of remainders, then `Nat.add_mod` or `Nat.mul_mod` pushes the outer reduction onto each term, and finally the two hypotheses are substituted. The core lemmas `Nat.add_mod` and `Nat.mul_mod` say precisely "reduce after computing equals reduce before computing", which is the whole reason modular arithmetic works.

Two concrete evaluations confirm that $462$ and $1071$ really are congruent modulo $21$:

```lean
#eval 462 % 21              -- 0
#eval 1071 % 21             -- 0
```

| Paper reasoning | Lean tactic |
| --- | --- |
| $a \equiv b \pmod n$ means equal remainders | `def ModEq n a b := a % n = b % n` |
| Reflexivity, symmetry, transitivity are properties of equality | `rfl`, `h.symm`, `h.trans` |
| Addition preserves congruence: adding before reducing changes no remainder | `rw [Nat.add_mod a c n, Nat.add_mod b d n, h₁, h₂]` |
| Multiplication preserves congruence: same idea with distribution | `rw [Nat.mul_mod a c n, Nat.mul_mod b d n, h₁, h₂]` |
| Unfolding the definition is always the first move | `unfold ModEq`; afterwards the goal is an equality of `%` |

## 6.1.5 Strong induction in number theory

Ordinary induction only hands "$n$ holds" to "$n+1$"; recursion in number theory often jumps — splitting $n$ into two smaller factors, or halving it. That is where **strong induction** comes in: assume everything below $n$ holds, then prove $n$.

$$
\big(\forall n,\ (\forall m < n,\ P(m)) \to P(n)\big) \to \forall n,\ P(n)
$$

In the core library this principle is called `Nat.strongRecOn`; the other common name `Nat.strong_induction_on` does **not** exist, and `#check` reports an unknown constant. Wrapping it as an ordinary theorem is just handing the function over:

```lean
#check @Nat.strongRecOn

-- The strong induction template: assume all smaller cases hold
theorem strong_induction (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h
```

`Nat.strongRecOn` takes the number to induct on, then a function that, given $n$ and the evidence for all smaller numbers, builds $P(n)$. The form `induction n using Nat.strongRecOn` wraps this in the familiar `| ind n ih` shape, where `ih : ∀ m, m < n → P m`.

Here is a small example that actually needs it: every natural number is below some power of 2. The key is $n/2 < n$, so the induction hypothesis must be available at $n/2$ — ordinary induction cannot supply that.

```lean
-- Every natural number is below a power of 2: the hypothesis is used at n / 2
theorem lt_two_pow (n : Nat) : ∃ k, n < 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨1, by decide⟩
    · obtain ⟨k, hk⟩ := ih (n / 2) (Nat.div_lt_self hpos (by decide))
      refine ⟨k + 1, ?_⟩
      rw [Nat.pow_succ]
      have hd := Nat.div_add_mod n 2
      have hm := Nat.mod_lt n (by decide : 0 < 2)
      omega
```

The last three steps deserve a word: `Nat.div_add_mod` states $2 \cdot (n/2) + n \bmod 2 = n$ and `Nat.mod_lt` states $n \bmod 2 < 2$, so $n < 2 \cdot (n/2 + 1) \le 2 \cdot 2^k = 2^{k+1}$, and that whole inequality argument is handed to `omega`.

The same shape carries over to prime factorisation: every natural number greater than 1 is a product of primes. Induct strongly on $n$ — if $n$ is prime, it is the answer itself; otherwise $n = ab$ with $1 < a, b < n$, apply the hypothesis once to $a$ and once to $b$, then concatenate the two products. Writing it as a Lean theorem first needs a decision procedure for "$n$ is prime" and a way to extract a proper factor, so this chapter only leaves the skeleton.

| Paper reasoning | Lean tactic |
| --- | --- |
| Strong induction: assume all $m < n$ hold, then prove $n$ | `Nat.strongRecOn` (`Nat.strong_induction_on` does not exist in the core library) |
| Turn strong induction into a reusable theorem | `fun n => Nat.strongRecOn n h` |
| The hypothesis has to be used at $n/2$ | `ih (n / 2) (Nat.div_lt_self hpos (by decide))` |
| Closing arithmetic: $2(n/2) + n\%2 = n$ and $n\%2 < 2$ | `Nat.div_add_mod`, `Nat.mod_lt`, then `omega` |
| The power recursion $2^{k+1} = 2^k \cdot 2$ | `rw [Nat.pow_succ]` |

## 6.1.6 Summary and exercises

Three sentences for this chapter:

1. Divisibility is an existential quantifier, so a proof either builds a witness or uses one; `exact ⟨c, rfl⟩` says more than any search tactic.
2. Computing `Nat.gcd` rests on "a remainder changes nothing", and its two properties (dividing both sides, being divisible by every common divisor) are the entire content of "greatest common divisor".
3. Primality and congruence are both missing from the core library, and one line of definition each is enough to start; strong induction is called `Nat.strongRecOn`, and its value is that the hypothesis may be used at any smaller number.

Exercises (core library only):

1. Prove "$a \mid b$ implies $a \mid bc$": `example {a b c : Nat} (h : a ∣ b) : a ∣ b * c` (hint: `Nat.dvd_trans h (Nat.dvd_mul_right b c)`).
2. Prove that the gcd divides the sum: `example (m n : Nat) : Nat.gcd m n ∣ m + n` (hint: take the two halves from `gcd_dvd_both`, then use `Nat.dvd_add`).
3. Prove `Prime 3` (hint: mimic `dvd_two` with a `dvd_three`, use `Nat.le_of_dvd` to get `d ≤ 3`; in the branch `d = 2`, start from `3 = 2 * c` and let `omega` rule it out).
4. Derive `∀ n, ∃ k, n ≤ 2 ^ k` from `lt_two_pow` (hint: `Nat.le_of_lt`. Then think about where the proof would get stuck if the induction were plain `Nat.rec`).

The code in this chapter was compiled with `lean` from Lean 4.36.0 (`leanprover--lean4---v4.36.0`), without Mathlib.
