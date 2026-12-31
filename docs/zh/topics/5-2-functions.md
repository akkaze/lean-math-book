# 5.2 函数与像

5.1 把集合写成了谓词，成员关系变成了函数应用。接着要问：集合之间能不能建立映射？这一章把「函数」放回 Lean 的类型系统里重新看一遍——它是一等公民，而复合、单射、满射、像与原像都只是围着它转的几个定义。

代码仍然只用核心库，所以不写 `Set`，集合一律写成 `Nat → Prop`。

## 5.2.1 函数即映射

函数是「给每个输入指定一个输出」的规则，写成类型就是 $\alpha \to \beta$：

$$
f : \alpha \to \beta,\qquad f(a) \in \beta \quad (a \in \alpha)
$$

Lean 的箭头右边必须是类型，于是 $\alpha \to \beta$ 本身就是一个类型，函数就是它的一个值。

这和 $\mathrm{Prop}$ 是同一种待遇：谓词 $\alpha \to \mathrm{Prop}$ 也是类型，5.1 节的「集合」就是这么来的。

```lean
-- 函数是一个值：输入 Nat，输出 Nat
def double : Nat → Nat := fun n => 2 * n
def inc : Nat → Nat := fun n => n + 1

#check double        -- double : Nat → Nat
#check double 3      -- double 3 : Nat
#eval double 3       -- 6
```

`double 3` 的类型是 `Nat`，`#eval` 顺手算出 `6`。这一段有两件事要记住：

- 应用一个函数不需要任何记号，空格就是应用；
- 真正让函数好用是 β-归约：把实参代进函数体，这条规则在 Lean 里是定义上的相等，`rfl` 就够。

```lean
-- β-归约：(fun n => 2 * n) 3 展开成 2 * 3，再算成 6
example : double 3 = 6 := rfl
example : (fun n : Nat => 2 * n) 3 = 6 := rfl
```

能直接判成 `6`，原因就两条：

- `double` 是个 `def`，`rfl` 会先展开它；
- 展开后的 `2 * 3` 再按 `Nat.mul` 的递归定义算下去，所以既不用 `simp` 也不用 `decide`。

函数既然是值，就能当参数、当返回值，也能被匿名地写出来：

```lean
-- 函数相等也是定义上的相等：double 就是那个 lambda
example : double = fun n => 2 * n := rfl

-- 函数当参数：类型 (Nat → Nat) → Nat 完全合法
#check (fun (g : Nat → Nat) => g 0)

def twice (f : Nat → Nat) : Nat → Nat := fun n => f (f n)

example : twice inc 3 = 5 := rfl
```

这就是「一等公民」的意思：

- 没有专门的函数语法，`def`、`fun`、`#check` 对函数和对 `Nat` 一模一样；
- `twice` 的类型 `(Nat → Nat) → Nat → Nat` 读作「吃一个函数，吐一个函数」，箭头默认右结合。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 函数是 $f : \alpha \to \beta$ 的规则 | 写成 `def double : Nat → Nat := fun n => 2 * n` |
| 求值 $f(a)$ 就是代入函数体 | `double 3`，空格即应用，结果类型 `Nat` |
| β-归约 $(\lambda n.\ 2n)\ 3 = 6$ 是定义上的相等 | `rfl`，既不用 `simp` 也不用 `decide` |
| 函数本身是值，可作参数 | `(fun (g : Nat → Nat) => g 0) : (Nat → Nat) → Nat` |
| 函数可以返回函数，箭头右结合 | `twice : (Nat → Nat) → Nat → Nat` |

## 5.2.2 复合与恒等

复合把两个函数接起来，定义就是「先 $g$ 后 $f$」：

$$
(f \circ g)(x) = f(g(x))
$$

顺序容易写反：$f \circ g$ 读作「$f$ 复合 $g$」，先作用的是右边的 $g$。恒等函数 $\mathrm{id}$ 什么都不做，于是 $f \circ \mathrm{id} = \mathrm{id} \circ f = f$。

```lean
-- 单位律：左右两侧挂上 id 都不动
example (f : Nat → Nat) : f ∘ id = f := rfl
example (f : Nat → Nat) : id ∘ f = f := rfl

-- 结合律：先接哪一对都一样
example (f g h : Nat → Nat) : (f ∘ g) ∘ h = f ∘ (g ∘ h) := rfl
```

三条都靠 `rfl`，因为复合根本不计算，它只是记账：$(f \circ g)(x)$ 定义上就是 $f(g(x))$，两边展开后逐层相同。核心库把这条记账规则单独拎出来叫 `Function.comp_apply`：

```lean
example (f g : Nat → Nat) (x : Nat) : (f ∘ g) x = f (g x) :=
  Function.comp_apply
```

`rfl` 能过关的边界在「两边函数体写法是否一样」。一旦需要用到假设，就必须先逐点化：

```lean
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f ∘ id = g := by
  funext n
  exact h n
```

`funext n` 把函数等式降成 `f n = g n` 这种逐点等式，剩下的正是 `h n`——和 5.1 节把集合等式降成命题等价是同一招。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 单位律 $f \circ \mathrm{id} = f$、$\mathrm{id} \circ f = f$ | `rfl`，两边定义上是同一个函数 |
| 结合律 $(f \circ g) \circ h = f \circ (g \circ h)$ | `rfl`，复合只记账不计算 |
| 展开一次复合 $(f \circ g)(x) = f(g(x))$ | `Function.comp_apply`，也可以直接 `rfl` |
| 两边写法不同、要用假设时，函数等式要逐点看 | `funext n`，再用 `exact h n` |

## 5.2.3 单射

单射说的是「不同的输入给不同的输出」。逆否写法更适合 Lean——从输出相等反推输入相等：

$$
\mathrm{Injective}(f) \iff \forall a_1\, a_2,\ f(a_1) = f(a_2) \to a_1 = a_2
$$

`Function.Injective` 这个名字核心库里就有，不必等 Mathlib。它两个输入是隐式的（源码里写作 `∀ ⦃a₁ a₂⦄`），`intro` 照样能把它们引进上下文：

```lean
theorem succ_injective : Function.Injective (fun n : Nat => n + 1) := by
  intro a₁ a₂ h
  exact Nat.succ.inj h
```

`n + 1` 定义上就是 `Nat.succ n`，所以 `Nat.succ.inj` 正好对得上：它从 `a₁.succ = a₂.succ` 给出 `a₁ = a₂`。

反过来「用」单射更简单——它是一条 $\forall$ 命题，拿到两个相等的输出就能直接调用：

```lean
example (a b : Nat) (h : a + 1 = b + 1) : a = b := succ_injective h
```

单射还可以复合，核心库给了 `Function.Injective.comp`：

```lean
example : Function.Injective (fun n : Nat => (n + 1) + 1) :=
  Function.Injective.comp succ_injective succ_injective
```

`succ_injective` 复合自己就是 `(n + 1) + 1`。注意 `comp` 的假设顺序是外层在前：`(hg : Injective g) (hf : Injective f) : Injective (g ∘ f)`。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 单射：$f(a_1) = f(a_2)$ 就有 $a_1 = a_2$ | 定义本身就是这个 $\forall$ 命题，`intro a₁ a₂ h` 落到假设 |
| $a_1 + 1 = a_2 + 1 \Rightarrow a_1 = a_2$ | `Nat.succ.inj h`，因为 `n + 1` 定义上是 `Nat.succ n` |
| 有单射假设就能从输出相等反推输入相等 | 把定理当函数用：`succ_injective h` |
| 单射的复合仍单射 | `Function.Injective.comp`，先外层后内层 |

## 5.2.4 满射与双射

满射说的是「$B$ 里每个元素都被击中」，量词结构是「任意…存在…」，对应一次 `intro` 加一个见证 $\langle a,\ \text{等式}\rangle$：

$$
\mathrm{Surjective}(f) \iff \forall b,\ \exists a,\ f(a) = b
$$

`Function.Surjective` 也在核心库里。但 `Function.Bijective` **不在**：在 4.36 的核心库里 `#check Function.Bijective` 会报 `unknown identifier`。

Mathlib 里的 `Function.Bijective` 只是「单射且满射」的同名包装，这里照抄一份最小定义：

```lean
def Bijective (f : Nat → Nat) : Prop :=
  Function.Injective f ∧ Function.Surjective f
```

先看一个满射的例子。`Nat.pred` 把 `b + 1` 送回 `b`：

```lean
example : Function.Surjective Nat.pred := by
  intro b
  exact ⟨b + 1, rfl⟩
```

- `intro b` 之后目标变成 `∃ a, Nat.pred a = b`，见证取 `b + 1`；
- `Nat.pred (b + 1)` 定义上就是 `b`，所以第二项用 `rfl`。

反例更常见：`n ↦ n + 1` 永远碰不到 `0`。

```lean
example : ¬ Function.Surjective (fun n : Nat => n + 1) := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  exact Nat.noConfusion ha
```

`h 0` 断言存在某个 `a` 使 `a + 1 = 0`；可 `a + 1` 是 `Nat.succ a`，和 `0` 构造不同，`Nat.noConfusion` 直接收尾。

双射就是两边都交：

```lean
example : Bijective id := by
  constructor
  · intro a₁ a₂ h
    exact h
  · intro b
    exact ⟨b, rfl⟩
```

`constructor` 把一个合取拆成两个目标，正好对应「单射」与「满射」两半；`id` 的单射那一半连 `Nat.succ.inj` 都不需要，假设本身就是要证的结论。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 满射：每个 $b$ 都有原像 | `intro b`，目标变成 `∃ a, f a = b` |
| 造原像要同时给元素与等式 $f(a) = b$ | `exact ⟨b + 1, rfl⟩` |
| 反证不满射：挑一个没被击中的 $b$ | `obtain ⟨a, ha⟩ := h 0`，再 `Nat.noConfusion ha` |
| 双射 = 单射且满射 | 自己 `def Bijective`，`constructor` 拆成两半 |

## 5.2.5 像与原像

给定 $f : \alpha \to \beta$，集合层面有两个操作：像与原像（图 5.2-1）。

$$
f(S) = \{\, y \mid \exists x,\ S(x) \wedge f(x) = y \,\}
$$

$$
f^{-1}(T) = \{\, x \mid T(f(x)) \,\}
$$

两者的方向相反：像顺着 $f$ 走，把 $S$ 推到右边；原像逆着 $f$ 走。

<figure markdown="span">
  <img src="../assets/figures/f23-image-preimage.svg" alt="集合 A 到集合 B 的映射，以及像与原像的谓词定义">
  <figcaption>图 5.2-1　集合 A 到集合 B 的映射：像 f(S) 顺着 f 把元素推到 B，原像 f⁻¹(T) 只把 f(x) 代进谓词</figcaption>
</figure>

看图时只需分清两个方向：

- 像顺着 $f$ 走：要给出 $y$，得先在 $S$ 里找到一个 $x$，再验证 $f(x) = y$；
- 原像逆着 $f$ 走，但在谓词版本里根本不需要求逆——把 $f(x)$ 代进 $T$ 就完事。

照抄右端就是两个定义：

```lean
def image (f : Nat → Nat) (S : Nat → Prop) : Nat → Prop :=
  fun y => ∃ x, S x ∧ f x = y

def preimage (f : Nat → Nat) (T : Nat → Prop) : Nat → Prop :=
  fun x => T (f x)
```

原像只有一行：`x` 属于 `preimage f T`，当且仅当 `f x` 属于 `T`。像则要存在量词：给出 `x`、说明它在 `S` 里、并且 `f x` 正好是 `y`。

第一条包含关系对任何函数都成立：$S$ 里每个点都落在「$f(S)$ 的原像」里。

$$
S \subseteq f^{-1}(f(S))
$$

```lean
theorem subset_preimage_image (f : Nat → Nat) (S : Nat → Prop) :
    ∀ x, S x → preimage f (image f S) x := by
  intro x hx
  exact ⟨x, hx, rfl⟩
```

见证取 `x` 自己：`hx` 说明它在 `S` 里，`rfl` 说明 `f x = f x`。展开后 `preimage f (image f S) x` 就是 $\exists x',\ S(x') \wedge f(x') = f(x)$，三件东西刚好凑齐。

反方向也有一条，同样不需要额外假设：

$$
f(f^{-1}(T)) \subseteq T
$$

```lean
theorem image_preimage_subset (f : Nat → Nat) (T : Nat → Prop) :
    ∀ y, image f (preimage f T) y → T y := by
  rintro y ⟨x, hx, rfl⟩
  exact hx
```

`rintro` 一次拆掉存在量词与合取，`rfl` 把 `f x = y` 代掉，`hx` 本来是 `preimage f T x`，展开就是 `T (f x)`，正好等于 `T y`。

像还随集合单调增长：

```lean
theorem image_mono {f : Nat → Nat} {S T : Nat → Prop}
    (h : ∀ x, S x → T x) : ∀ y, image f S y → image f T y := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h x hx, rfl⟩
```

落到具体元素上，两个方向都能直接算：

```lean
example : image (fun n : Nat => n + 1) (fun n => 2 < n) 4 :=
  ⟨3, by decide, rfl⟩
```

另外两个反向包含**不**普遍成立：$f^{-1}(f(S)) \subseteq S$ 只在 $f$ 单射时才对，$T \subseteq f(f^{-1}(T))$ 只在 $f$ 满射时才对。这两条正是 5.2.3、5.2.4 的定义派上用场的地方。

| 纸面推理 | Lean 策略 |
| --- | --- |
| 像：$y = f(x)$ 且 $x \in S$ | `fun y => ∃ x, S x ∧ f x = y` |
| 原像：$f(x) \in T$，不用求逆 | `fun x => T (f x)` |
| $x \in S$ 就有 $x \in f^{-1}(f(S))$ | `exact ⟨x, hx, rfl⟩`，见证是 `x` 本身 |
| 拆 $(y \in f(f^{-1}(T)))$：先存在、再合取 | `rintro y ⟨x, hx, rfl⟩`，`rfl` 把 `f x = y` 代掉 |
| 像随集合单调 | 同样 `rintro` 拆开，再用 `h x hx` 换掉成员证据 |
| 反向包含要单射或满射 | 缺的就是 5.2.3、5.2.4 的假设 |

## 5.2.6 小结与练习

这一章还是三句话：

1. `α → β` 是普通类型，函数是它的值，复合与恒等靠 `rfl` 就能证；
2. 单射、满射都是一次 `intro` 加一次代入，双射是两者的合取，核心库里要自己 `def`；
3. 像用存在量词，原像只是把 `f x` 代进谓词，两条无条件包含关系各占一个方向。

练习（都只需要核心库）：

1. 证明 `Function.Injective (fun n : Nat => 3 * n)`（提示：`intro a₁ a₂ h` 后，`Nat.mul_left_cancel` 需要一个 `0 < 3` 的证据，用 `decide` 现造一个）。
2. 用 `succ_injective` 与 `Function.Injective.comp` 证明 `(fun n : Nat => (n + 1) + 1)` 单射，并解释为什么 `comp` 的假设顺序是「外层在前」。
3. 证明空集的像还是空集：`∀ y, ¬ image f (fun _ => False) y`（提示：`rintro y ⟨x, hx, _⟩`，`hx` 本身就是 `False`，直接 `exact hx`）。
4. 用反例说明 $f^{-1}(f(S)) \subseteq S$ 在 $f$ 不单射时不成立：取常函数 `fun _ => 0` 与 `S := fun n => n = 1`，验证 `0` 在左边、不在右边（提示：左边用 `⟨1, rfl, rfl⟩`，右边化简成 `0 = 1`，交给 `Nat.noConfusion`）。
