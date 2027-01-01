# 5.1 初等数论

数论是最好的第一个「真定理」练习场：对象只有自然数，定义几乎是小学词汇——整除、余数、素数——可一旦要证，每个定义都摊开成一个存在量词，每条定理都落成一次「造见证」或「用见证」。

前面几部分攒下的策略在这里第一次全员上场，而且都不需要 Mathlib：`∣`、`Nat.gcd`、`Nat.add_mod` 都在核心库里。缺的只有两个定义——素数与同余——本章自己写，顺序是整除、最大公因数、素数、同余、强归纳。

## 5.1.1 整除

$a$ 整除 $b$ 的意思是「$b$ 是 $a$ 的某个倍数」：

$$
a \mid b \iff \exists c,\ b = a \cdot c
$$

定义把整除翻成了一个存在量词，于是每条关于整除的证明只剩两个动作，外加一条现成事实：

- 证的时候造一个 $c$，用的时候拆出一个 $c$；
- 核心库里 `∣` 已经就是这条定义，可以拿 `Iff.rfl` 对一下——两边定义上相同，右边复制粘贴即可。

```lean
-- 整除的定义：b 是 a 的某个倍数
example (a b : Nat) : a ∣ b ↔ ∃ c, b = a * c := Iff.rfl
```

核心库还顺手给了可判定性，所以具体的整除能直接算：

```lean
#eval (3 : Nat) ∣ 21        -- true
#check @Nat.decidable_dvd   -- 整除可以判定

example : 3 ∣ 21 := by decide
```

`decide` 只在两边都是字面量时好用；一旦出现变量，目标里的 $\exists c$ 就要自己去填，这时只有两条路：

- `exact ⟨c, rfl⟩` 交出见证；
- `rw` 用掉已有的整除假设。

先看反身与传递：

```lean
-- 反身：见证取 1
example (a : Nat) : a ∣ a := Nat.dvd_refl a

-- 传递：两个见证相乘
theorem dvd_trans' {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) :
    a ∣ c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k * l, by rw [hl, hk, Nat.mul_assoc]⟩
```

传递性的纸面推理是「$b = ak$ 且 $c = bl$，所以 $c = a(kl)$」。在 Lean 里分三步：

1. `obtain` 把两个假设拆成两个等式；
2. `exact ⟨k * l, …⟩` 把乘积交出去当见证；
3. 剩下只是把 $b$ 代掉，也就是 `rw [hl, hk]`，最后 `Nat.mul_assoc` 把 $a(kl)$ 与 $(ak)l$ 对上。

``a ∣ a * b`` 更简单，连等式都不用证，见证就是另一个因子：

```lean
-- 一个因子直接给见证，不必把乘法算开
example (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩
example (a b : Nat) : a ∣ b * a := ⟨b, by rw [Nat.mul_comm]⟩
```

这两行为什么不用 `simp` 一把梭，值得说清楚：

- `rfl` 能过关，是因为 `a * b` 与 `a * b` 本来就是同一个表达式，逻辑结构（存在量词）由 `⟨b, rfl⟩` 直接搭好；
- 而在核心库里 `simp` 连 `a ∣ a * b` 都推不动，实测报 `simp made no progress`，因为乘法整除这类引理没有被收进 simp 集合；
- `exact` 加见证的好处是：读完这一行就知道见证是谁，$c = b$。

和的整除多一步分配律，思路完全一样：

```lean
-- 和的整除：两个见证相加
theorem dvd_add' {a b c : Nat} (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hac
  exact ⟨k + l, by rw [hk, hl, Nat.mul_add]⟩

-- 核心库已经备好这两条，自己写只为看清见证
example {a b c : Nat} (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := Nat.dvd_add hab hac
example {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) :
    a ∣ c := Nat.dvd_trans hab hbc
```

| 纸面推理 | Lean 策略 |
| --- | --- |
| $a \mid b$ 就是「存在 $c$ 使 $b = ac$」 | `Iff.rfl` 对照 `∃ c, b = a * c`，两边定义上相同 |
| 要证 $a \mid ab$，把因子 $b$ 交出去 | `exact ⟨b, rfl⟩`，见证就是另一个因子 |
| 传递性：$b = ak$、$c = bl$，则 $c = a(kl)$ | `obtain` 拆两个见证，`exact ⟨k * l, …⟩` |
| 把两个等式代进目标，再用结合律对齐 | `rw [hl, hk, Nat.mul_assoc]` |
| 和的整除：见证相加，再用分配律 | `rw [hk, hl, Nat.mul_add]` |
| 核心库已有现成版本，不必重写 | `Nat.dvd_trans`、`Nat.dvd_add` |

## 5.1.2 欧几里得算法与 gcd

最大公因数 $\gcd(a,b)$ 是「同时整除 $a$ 与 $b$ 的最大的数」，核心库已经实现好 `Nat.gcd`，并且给了它最关键的一条性质：取模不改变答案。

$$
\gcd(a, b) = \gcd(b \bmod a,\ a), \qquad \gcd(a, 0) = a
$$

这条等式就是欧几里得算法：反复把「被除数与除数」换成「除数与余数」，余数归零时留下的除数就是答案。手算 $462$ 与 $1071$ 只需三轮（图 5.1-1）：

<figure markdown="span">
  <img src="../assets/figures/f24-euclid.svg" alt="欧几里得算法求 gcd(462, 1071) 的三轮带余除法">
  <figcaption>图 5.1-1　欧几里得算法求两个数的最大公因数：每轮把除数与余数当成下一轮的输入，余数为 0 时留下的除数就是答案</figcaption>
</figure>

图里每一轮的规则只有两条：

- 被除数换成除数、除数换成余数，其余不动；
- 余数为 $0$ 时停下，上一轮留下的除数就是答案。

Lean 一边能直接算出结果，一边能用 `#check` 问清每条引理的形状：

```lean
#eval Nat.gcd 462 1071      -- 21
#check @Nat.gcd_dvd_left    -- ∀ (m n : Nat), m.gcd n ∣ m
#check @Nat.gcd_rec         -- m.gcd n = (n % m).gcd m
#check @Nat.dvd_gcd         -- 公约数一定整除最大公因数

-- 余数一步：gcd 462 1071 换成 gcd 147 462
example : 1071 % 462 = 147 := by decide
example : Nat.gcd 462 1071 = Nat.gcd 147 462 := Nat.gcd_rec 462 1071
example : Nat.gcd 462 1071 = 21 := by decide
```

- `Nat.gcd_rec 462 1071` 的类型右边是 `Nat.gcd (1071 % 462) 462`，Lean 在检查时把 `1071 % 462` 化简成 `147`，于是这一步与手算的第一行逐字对上；
- 三条 `example` 正好覆盖算法的一轮：取模、换序、以及最终结果。

「最大」这两个字有两半，核心库各给了一条：一半是 gcd 整除两个数，另一半是任何公约数都整除 gcd。两者合起来才说明 gcd 是公约数里最大的那个：

```lean
-- gcd 同时整除两边
theorem gcd_dvd_both (m n : Nat) :
    Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n :=
  ⟨Nat.gcd_dvd_left m n, Nat.gcd_dvd_right m n⟩

-- 任何公约数都整除 gcd：这就是「最大」的意思
theorem gcd_greatest {k m n : Nat} (hm : k ∣ m) (hn : k ∣ n) :
    k ∣ Nat.gcd m n :=
  Nat.dvd_gcd hm hn
```

- 第一条只是把两条引理打包成合取，`⟨_, _⟩` 的顺序要和目标里 `∧` 的两半一致；
- 第二条几乎是把 `Nat.dvd_gcd` 的假设原样搬过来：这类「定理的假设正好是我想用的前提」的情形，`exact` 比 `apply` 更省事。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 欧几里得的一步：$\gcd(a,b) = \gcd(b \bmod a, a)$ | `Nat.gcd_rec`，右侧的取模在检查时化简成 `147` |
| 手算第一轮：$1071 = 2 \cdot 462 + 147$ | `example : 1071 % 462 = 147 := by decide` |
| 结果可以直接求值 | `#eval Nat.gcd 462 1071` 得 `21` |
| gcd 同时整除两个数 | `Nat.gcd_dvd_left`、`Nat.gcd_dvd_right`，用 `⟨_, _⟩` 合成合取 |
| 任何公约数都整除 gcd，这才是「最大」 | `Nat.dvd_gcd`，假设与结论正好对接，`exact` 收尾 |

## 5.1.3 素数无穷多

素数是「大于 1、且只有 1 与自身两个因子」的数。核心库里没有这个定义——`#check Nat.Prime` 报 unknown constant——所以这里写一个最小版本：

```lean
-- 核心库没有 Nat.Prime，这里给出最小定义
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
```

定义是合取：前一半排除 $0$ 与 $1$，后一半说每个因子都退化成 $1$ 或 $p$。有了它就能验证具体的小素数，`2` 是最省事的一个：

```lean
-- 2 的因子只有 1 和 2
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

`dvd_two` 的纸面版很短，两步就够：

1. $d \mid 2$ 给出 $2 = dc$，$d$ 不能是 $0$（否则右边也是零），于是 $d \ge 1$；
2. 再用 `Nat.le_of_dvd` 得 $d \le 2$，$d$ 只能是 $1$ 或 $2$。

Lean 里这两步分别落在 `by decide` 与 `omega` 上，`rcases` 负责把 $d = 0$ 与 $d > 0$ 分开。

反过来，证明某个数**不是**素数只要挑出一个不合格的因子：

```lean
-- 4 不是素数：2 是它的因子，却不是 1 也不是 4
example : ¬ Prime 4 := by
  intro h
  rcases h.2 2 (by decide) with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
```

`h.2 2 (by decide)` 就是「把定义的后一半用在 $d = 2$ 上」，得到 $2 = 1 \lor 2 = 4$；两支都被 `decide` 判死。

素数无穷多的经典证明是欧几里得给出的。假设素数只有 $p_1, \dots, p_k$ 这有限个，令

$$
N = p_1 p_2 \cdots p_k + 1
$$

$N > 1$，所以它有一个素因子 $q$；按假设 $q$ 是某个 $p_i$。接下来三步都是整除运算：

1. $p_i \mid N$ 且 $p_i \mid N - 1$；
2. 两式相减得 $p_i \mid 1$；
3. 与 $p_i \ge 2$ 矛盾。

证明的最后一步是纯整除运算，这一小段在核心库里就能写出来：

```lean
-- 相邻两数的公约数只有 1：欧几里得证明的最后一步
theorem dvd_succ_eq_one {d n : Nat} (h₁ : d ∣ n) (h₂ : d ∣ n + 1) :
    d = 1 := by
  have h : d ∣ (n + 1) - n := Nat.dvd_sub h₂ h₁
  have hn : (n + 1) - n = 1 := by omega
  rw [hn] at h
  exact Nat.dvd_one.mp h
```

证明里另外两件事——「$N$ 有素因子」和「素数只有有限个」——都要先有素数的存在性理论。实测核心库里 `#check Nat.exists_infinite_primes` 也是 unknown constant，所以这条定理要等 Mathlib；本章把它留在纸面上。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 素数是「$p \ge 2$ 且因子只有 1 与 $p$」 | 自定义 `Prime p := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p` |
| $2$ 的因子只能是 $1$ 或 $2$ | `dvd_two`：拆见证，`Nat.le_of_dvd` 给 $d \le 2$，`omega` 收尾 |
| $4$ 不是素数，因为 $2$ 是因子 | 把 `h.2 2 (by decide)` 拆成两支，都与 `decide` 冲突 |
| 相邻两数的公约数只有 $1$ | `Nat.dvd_sub` 得 $d \mid 1$，再用 `Nat.dvd_one` |
| 素数无穷多需要「$N$ 有素因子」 | 核心库没有，要等 Mathlib |

## 5.1.4 同余与模算术

同余说的是「两个数除以 $n$ 的余数相同」，写成公式就是一条等式：

$$
a \equiv b \pmod n \iff a \bmod n = b \bmod n
$$

核心库里没有 `Nat.ModEq`（`#check` 报 unknown constant），但定义只有一行，自己写反而更清楚：

```lean
-- 同余：两个数除以 n 的余数相同
def ModEq (n a b : Nat) : Prop := a % n = b % n

-- 反身、对称、传递都只是等号的性质
theorem modEq_refl (n a : Nat) : ModEq n a a := rfl
theorem modEq_symm {n a b : Nat} (h : ModEq n a b) : ModEq n b a := h.symm
theorem modEq_trans {n a b c : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n b c) : ModEq n a c := h₁.trans h₂
```

三条基本性质一行一条，因为它们根本不是「同余」的性质，而是等号的性质：`unfold ModEq` 之后两边就是 `%` 值的相等。

真正有用的是运算保持同余。加法这一条的纸面版本是「$a \equiv b$、$c \equiv d$，则 $a + c \equiv b + d$」，理由是把两边都取模一次，余数先加起来再取模不变：

```lean
-- 加法保持同余
theorem modEq_add {n a b c d : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n c d) : ModEq n (a + c) (b + d) := by
  unfold ModEq
  rw [Nat.add_mod a c n, Nat.add_mod b d n, h₁, h₂]

-- 乘法保持同余
theorem modEq_mul {n a b c d : Nat} (h₁ : ModEq n a b)
    (h₂ : ModEq n c d) : ModEq n (a * c) (b * d) := by
  unfold ModEq
  rw [Nat.mul_mod a c n, Nat.mul_mod b d n, h₁, h₂]
```

两条证明的形状完全一样：先 `unfold ModEq` 把目标摊成余数等式，再用 `Nat.add_mod` 或 `Nat.mul_mod` 把外面的取模推到每一项上，最后代入两条假设。核心库的 `Nat.add_mod` 与 `Nat.mul_mod` 正是「先算后取模等于先取模再算」，这也是模算术能成立的全部理由。

算两个具体例子，验证 $462$ 与 $1071$ 确实关于 $21$ 同余：

```lean
#eval 462 % 21              -- 0
#eval 1071 % 21             -- 0
```

| 纸面推理 | Lean 策略 |
| --- | --- |
| $a \equiv b \pmod n$ 就是余数相同 | `def ModEq n a b := a % n = b % n` |
| 反身、对称、传递是等号的性质 | `rfl`、`h.symm`、`h.trans` |
| 加法保持同余：先加再取模不改变余数 | `rw [Nat.add_mod a c n, Nat.add_mod b d n, h₁, h₂]` |
| 乘法保持同余：同理换成分配后的取模 | `rw [Nat.mul_mod a c n, Nat.mul_mod b d n, h₁, h₂]` |
| 摊开定义是每次的第一步 | `unfold ModEq`，之后目标就是 `%` 的等式 |

## 5.1.5 强归纳在数论里的用法

普通归纳只把「$n$ 成立」交给「$n+1$」；数论里的递归却常常跳着走——把 $n$ 拆成两个更小的因子，或者除以 $2$，这时需要的是**强归纳**：假设所有小于 $n$ 的都成立，再证 $n$。

$$
\big(\forall n,\ (\forall m < n,\ P(m)) \to P(n)\big) \to \forall n,\ P(n)
$$

核心库里这条原理叫 `Nat.strongRecOn`；常见的另一个名字 `Nat.strong_induction_on` **不**存在，`#check` 会报 unknown constant。把它包成一条普通定理，写法就是把函数原样交出去：

```lean
#check @Nat.strongRecOn

-- 强归纳模板：假设所有更小的都成立
theorem strong_induction (P : Nat → Prop)
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h
```

`Nat.strongRecOn` 的第一个参数是要归纳的数，第二个是「给定 $n$、给定所有更小项的证据，造出 $P(n)$」的函数；`induction n using Nat.strongRecOn` 会把这件事包装成熟悉的 `| ind n ih` 形式，其中 `ih : ∀ m, m < n → P m`。

一个真用得上的小例子：每个自然数都小于某个 $2$ 的幂。证明的关键是 $n/2 < n$，所以归纳假设必须能给到 $n/2$ 上——普通归纳给不了。

```lean
-- 每个自然数都小于某个 2 的幂：归纳假设用在 n / 2 上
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

最后三步值得单独说：`Nat.div_add_mod` 给出 $2 \cdot (n/2) + n \bmod 2 = n$，`Nat.mod_lt` 给出 $n \bmod 2 < 2$，于是 $n < 2 \cdot (n/2 + 1) \le 2 \cdot 2^k = 2^{k+1}$，这段不等式推理整段交给 `omega`。

同样的形状可以推到素数分解上：每个大于 $1$ 的自然数都能写成若干素数的乘积。对 $n$ 强归纳——若 $n$ 是素数，它自己就是答案；否则 $n = ab$ 且 $1 < a, b < n$，对 $a$ 与 $b$ 各用一次归纳假设，再把两段乘积接起来。Lean 里要写成定理，先得有「$n$ 是否素数」的判定与取出真因子的手段，本章不展开，只留这个骨架。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 强归纳：假设所有 $m < n$ 成立，推出 $n$ | `Nat.strongRecOn`（`Nat.strong_induction_on` 在核心库里不存在） |
| 把强归纳写成一条可复用的定理 | `fun n => Nat.strongRecOn n h` |
| 归纳假设要用在 $n/2$ 上 | `ih (n / 2) (Nat.div_lt_self hpos (by decide))` |
| 收尾的算术：$2(n/2) + n\%2 = n$，$n\%2 < 2$ | `Nat.div_add_mod`、`Nat.mod_lt`，交给 `omega` |
| 幂的递推 $2^{k+1} = 2^k \cdot 2$ | `rw [Nat.pow_succ]` |

## 5.1.6 小结与练习

这一章的三句话：

1. 整除是一个存在量词，证明就是造见证或用见证，`exact ⟨c, rfl⟩` 比任何搜索策略都更说明问题；
2. `Nat.gcd` 的计算靠「取模不改变答案」，它的两条性质（整除两边、被一切公约数整除）就是「最大公因数」四个字的全部内容；
3. 素数与同余核心库里都没有，各写一行定义即可开工；强归纳叫 `Nat.strongRecOn`，它的价值在于归纳假设能给到任意更小的数。

练习（都只需要核心库）：

1. 证明「$a \mid b$ 则 $a \mid bc$」：`example {a b c : Nat} (h : a ∣ b) : a ∣ b * c`（提示：`Nat.dvd_trans h (Nat.dvd_mul_right b c)`）。
2. 证明 gcd 整除两数之和：`example (m n : Nat) : Nat.gcd m n ∣ m + n`（提示：先用 `gcd_dvd_both` 取两半，再交给 `Nat.dvd_add`）。
3. 证明 `Prime 3`（提示：照 `dvd_two` 写一个 `dvd_three`，用 `Nat.le_of_dvd` 得 `d ≤ 3`；`d = 2` 那一支从 `3 = 2 * c` 出发，`omega` 能判掉）。
4. 从 `lt_two_pow` 推出 `∀ n, ∃ k, n ≤ 2 ^ k`（提示：`Nat.le_of_lt`。再想一想：如果把归纳换成普通的 `Nat.rec`，会在哪一步卡住）。

本章代码在 Lean 3.36.0（`leanprover--lean4---v4.36.0`）下用 `lean` 直接编译通过，没有加载 Mathlib。
