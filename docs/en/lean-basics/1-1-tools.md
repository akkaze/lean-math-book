# 1.1 Tools and Your First File

Set up the environment before you write your first proof. The goal of this chapter is small: install Lean, open a file, and get the editor to tell you the type and the result of every line. Once that works, every later chapter is only a matter of adding content.

## 1.1.1 You Need Three Things

Lean is not a "program" installed on your system; it is a trio of cooperating pieces:

| Component | Role | How to install |
| --- | --- | --- |
| Lean compiler | checks files, runs `#eval`, produces error messages | managed by `elan` |
| Editor extension | wires the compiler into VS Code and shows the goal state | the VS Code extension `leanprover.lean4` |
| A project directory | holds `.lean` files and the dependency manifest | created by `lake new` |

Version management is left to `elan`: it works like `rustup`, letting different projects use different Lean versions without fighting each other.

## 1.1.2 Installing Lean

Run the official install script in a terminal:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

When it finishes, open a fresh terminal and confirm the versions:

```bash
lean --version
lake --version
```

`lean` is the compiler; `lake` is Lean's build tool and package manager (the counterpart of `cargo`). Both come from the toolchain that `elan` manages.

!!! tip "What if the download is slow"

    `elan` pulls toolchains from GitHub by default. If it stalls, set proxy environment variables and try again, or download the archive for that version and drop it into `~/.elan/toolchains/` by hand. Mirrors change availability quickly, so no specific address is given here, to keep this page from going stale.

Next, install the extension `leanprover.lean4` in VS Code (or any editor that speaks LSP). Open any `.lean` file and a Lean status indicator appears in the bottom right; rest the cursor on an expression and its type is shown.

## 1.1.3 The First File

Create a new directory and initialize it with `lake`:

```bash
lake new hello
cd hello
```

Inside there is a `.lean` file named after the project. Empty it and write these four lines:

```lean
#check 2 + 2
#eval 2 + 2
#check (fun x : Nat => x + 1)
#eval (2 + 3) * 4
```

Save the file. You should see two types and two results in the editor:

```text
2 + 2 : Nat
4
fun x => x + 1 : Nat → Nat
20
```

The division of labor between the two commands is worth memorizing:

- `#check` asks "what is the type of this" and reports only the type;
- `#eval` asks "what does it compute to" and reports only the result;
- the output has one line per command, so you can line them up to find the bad one.

They stay with you through the whole book, and they are the cheapest and the most effective debugging tools you have.

## 1.1.4 How an Expression Is Computed

`#eval (2 + 3) * 4` gives `20` because Lean computes the addition inside the parentheses first, then the multiplication. Any expression can be drawn as a tree: leaves are literals, inner nodes are operations, and evaluation walks from the leaves to the root.

<figure markdown="span">
  <img src="../assets/figures/f02-expr.svg" alt="The syntax tree of the expression (2 + 3) * 4">
  <figcaption>Figure 1.1-1. The expression as a syntax tree: leaves first, then the root</figcaption>
</figure>

This figure gives two observations you will keep using:

- an expression is a tree: leaves are literals, inner nodes are operations, evaluation runs from the leaves up;
- **an expression in Lean has no notion of "statement", only of "term"**: `2 + 3` is a value, not a command, and it can appear anywhere a `Nat` is expected;
- "computing" means simplifying this tree until the root is a literal.

From there you can write your first definition:

```lean
def square (n : Nat) : Nat := n * n

#eval square 7        -- 49
#check square         -- square : Nat → Nat
```

- `(n : Nat) : Nat` makes `square` a function `Nat → Nat`, which is exactly what `#check` reports;
- the body `n * n` goes through the evaluator under `#eval` and lands on `49`;
- the two commands answer two different questions, a type and a value, and that is where the answers in the comments come from.

and your first theorem:

```lean
example : square 3 = 9 := rfl
```

`rfl` means "after simplification the two sides are literally the same". It goes through because `square 3` computes to `3 * 3`, which computes to `9`. Laid out in two columns:

| Paper reasoning | Lean step |
| --- | --- |
| $3 \times 3 = 9$; just multiply it out | unfold the definition of `square`: `square 3` simplifies to `3 * 3`, then to `9` |
| after simplification both sides are the same number, so the statement holds | `rfl`, which accepts exactly this definitional equality |

## 1.1.5 Edit, Check, Feedback

Day-to-day Lean work is not "getting it right in one pass"; it is a very short loop:

<figure markdown="span">
  <img src="../assets/figures/f01-workflow.svg" alt="The edit, check, feedback loop">
  <figcaption>Figure 1.1-2. Edit, check, feedback: every time you save, Lean rechecks the whole file</figcaption>
</figure>

The loop has three properties worth noticing:

1. **Checking is incremental.** The editor rechecks only what changed, so a bigger file does not get noticeably slower.
2. **Error locations are exact to the character.** The red squiggle usually points at the smallest fragment that actually went wrong, not at the whole line.
3. **Feedback is not only about errors.** Put the cursor after a `by` and the info panel shows the current goal; that is more useful than reading the error message.

## 1.1.6 Files, Namespaces, and Project Layout

`lake new hello` in 1.1.3 produced a directory. This section takes it apart: a project stands on three things — `lakefile.toml` says which targets exist, the `import` lines at the top of a file say what came in from outside, and `namespace` says whom a name belongs to.

The smallest `lakefile.toml` is a handful of lines:

```toml
name = "hello"
version = "0.1.0"
defaultTargets = ["Hello"]

[[lean_lib]]
name = "Hello"
```

- `name` is the project name: `lake` identifies the project by it, and it is what another project writes in `require`;
- `[[lean_lib]]` declares a source library, and `name = "Hello"` matches `Hello.lean` (or a `Hello/` directory) at the root;
- `defaultTargets` says what `lake build` builds by default; without it, `lake` first warns that no targets are configured.

`import` may only appear at the very top of a file; anywhere else it is an error:

```text
def one : Nat := 1
import Mathlib
```

The error reads `error: invalid 'import' command, it must be used in the beginning of the file`. The reason is concrete: `import` decides which names are available below, so the libraries must be loaded before any declaration can be read.

- with no `import` at all, only what the core library ships with is available: `Nat`, `List`, `simp`, `#check`, `#eval`;
- `import Mathlib` pulls in the whole of Mathlib — the reals, algebra, analysis — at the price of a very long first build;
- so import on demand: a chapter that only needs the natural numbers does not write that line, and the early chapters of this book are all of that kind.
Mathlib is Lean's mathematics library, covering everything from the natural numbers to algebraic geometry, all machine-checked and maintained by the community. `import Mathlib` reads the whole thing, so the first build is slow; in daily work you import only the modules you need, for example `Mathlib/Algebra/Group/Defs.lean`. Most chapters here use only the core library, so the code can go straight to `lean` without waiting for Mathlib.

`namespace ... end` is the answer to name collisions:

```lean
namespace Demo

def double (n : Nat) : Nat := n + n

theorem double_zero : double 0 = 0 := rfl

end Demo

#check Demo.double
-- Demo.double (n : Nat) : Nat
```

- every name defined between `namespace Demo` and `end Demo` gains the prefix `Demo.` automatically, and that full name is what the outside sees;
- common names such as `double` already exist in libraries, and one layer of prefix is enough to avoid a collision;
- after `end Demo` the short name `double` needs an `open Demo` first — that drops the prefix for now, without changing the name;
- `open` is convenience only: `#check` still prints `Demo.double`, and without `open` you write the full name.

| Paper statement | Lean counterpart |
| --- | --- |
| which folder the files of this chapter sit in | `[[lean_lib]]` in `lakefile.toml` |
| read the cited book first, then the text | `import` at the top of the file |
| which system this name belongs to | `namespace X` prefixes the name |

Together the three things are what a "project" means: `lakefile.toml` fixes the targets, `import` fixes the dependencies, `namespace` fixes the ownership. The next section returns to the most common errors.

## 1.1.7 Reading Your First Error

What stops beginners is not that they cannot write proofs; it is that they cannot read the errors. Here are two almost everyone meets:

```lean
-- Error: failed to synthesize HAdd Nat Bool
#check 2 + true
```

```text
failed to synthesize instance
  HAdd Nat Bool ?m
```

What this error says:

- `+` needs both sides to have the same type (more precisely, it needs an instance of `HAdd Nat Bool ?`), and `Nat` and `Bool` do not fit together;
- **Lean's addition is not universal; it dispatches on types**, so this kind of error usually means one argument has the wrong type.

```lean
-- Error: The rfl tactic failed. Possible reasons:
--        the goal is not a definitional equality.
example : 2 + 2 = 5 := rfl
```

- `rfl` only accepts "literally identical after simplification": `2 + 2` simplifies to `4`, and `4` is not `5`, so the step fails;
- errors of this kind say **the strength of the tool you reached for does not match the goal** — either the goal is wrong, or you need a stronger tactic.

## 1.1.8 Summary and Exercises

This chapter has no mathematics in it, but it establishes the precondition for everything that follows: the file compiles, `#check` reports types, `#eval` computes values, and errors can be read.

Exercises (all of them in an empty file; no Mathlib needed):

1. Define `cube (n : Nat) : Nat` and prove `cube 2 = 8`.
2. Use `#check` to inspect the types of `Nat.succ`, `Nat.add`, and `Function.comp`, and guess what they do.
3. Deliberately write `example : 3 * 3 = 10 := rfl`, read the error, then use `#eval` to check the correct answer.
4. Replace `#eval` with `#reduce`, observe how the output differs, and think about why it differs.
