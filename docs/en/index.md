# Relearning Math with Lean

This is an introduction to Lean 4 written for readers who come from mathematics. It assumes no functional programming background, and it does not ask you to finish a textbook on type theory first; it starts from "writing one proposition correctly" and carries you all the way to "finishing an ε-N convergence proof."

## What this book tries to solve

The hardest part of learning Lean is usually not some tactic. It is sitting in front of an empty file with no idea what to write first. Most material out there assumes you already know a functional language, or opens with dependent types and universe levels. This book reverses that order:

1. First you get a real piece of mathematics into a file that passes the checker;
2. then it explains why Lean accepts or rejects that file;
3. only at the end do the underlying mechanisms appear — the ones you are allowed to understand later.

So every chapter is built around **one small goal you can verify immediately**. When you finish a section, you should be able to open your editor, type that section's code in verbatim, and watch it turn green.

## Who this book is for

- High-school students with a little programming experience who want to write textbook proofs in a form a machine can check;
- early undergraduates meeting abstract algebra, linear algebra, or analysis for the first time;
- graduate students and researchers whose mathematics is solid but who have never written a formal proof or used Lean, and who want their own proofs machine-checked;
- self-learners and teachers who want to show that a proof, too, can be checked by a machine.

The book assumes only high-school mathematics and simple programming: formal proofs and Lean start from scratch, and every mathematical concept gets an intuitive, high-school-level description before its formal definition.

## How the book is organized

The book has twelve parts and twenty-four chapters, all with finished prose and figures.

<div class="grid cards" markdown>

-   **Part I · Lean Basics**

    ---

    Install the toolchain, understand terms, types, definitions, and the shape of a proof, then work through propositions as types, structural recursion, induction, and trust. This part needs no math library.

-   **Part II · Proof Techniques**

    ---

    Computation and simplification, rewriting and applying theorems, structures and type classes. The moves used in almost every proof live here.

-   **Part III · Logic**

    ---

    Implication, universal and existential quantifiers, negation, and connectives, ending with a complete proof of convergence.

-   **Part IV · Sets and Functions**

    ---

    Set operations, functions and images: union, intersection, complement, injectivity, surjectivity, and equipotence.

-   **Part V · Elementary Number Theory**

    ---

    Divisibility, congruences, primes, induction, and descent.

-   **Part VI · Discrete Mathematics**

    ---

    Counting, graphs and finite structures, trees and connectivity, recurrences.

-   **Part VII · Type Class Hierarchies**

    ---

    Inheritance between type classes, instance search, and the structural hierarchy of Mathlib.

-   **Part VIII · Abstract Algebra**

    ---

    Groups and rings: subgroups and cosets, homomorphisms and kernels, ideals and quotients, the first isomorphism theorem, then fields and extensions.

-   **Part IX · Linear Algebra**

    ---

    Vector spaces, linear maps, matrices and bases, then eigenvalues, diagonalization, and inner products.

-   **Part X · Topology**

    ---

    Metric spaces, open sets, continuous maps, and compactness.

-   **Part XI · Calculus**

    ---

    Derivatives and differentials, integrals and series.

-   **Part XII · Measure**

    ---

    Measure spaces, measurable functions, integration, and the three convergence theorems.

</div>

## How to read it

- **Read in order.** The two chapters of Part I are the ground under everything that follows; skip them and you will be stuck everywhere from Part II on.
- **Type the code.** Every code block can be copied as is. When you see `example`, rename it to `theorem` with a name and see whether it still passes.
- **Read the figure before the code.** Each chapter has one figure that captures its central mechanism; once the figure makes sense, the code is only the figure translated into syntax.
- **It is fine not to understand everything yet.** Paragraphs marked "you can understand this later" are deliberate and do not block the rest of your reading.

!!! note "About versions"

    This book uses Lean 4 (`leanprover/lean4:v2.36.0`) and the Mathlib release of the same version. Lean's syntax and library names change fairly quickly. If you hit `unknown identifier` on a newer version, suspect a renamed library constant before suspecting your proof.

## Conventions

| Notation | Meaning |
| --- | --- |
| `Nat` / `ℕ` | the natural number type; the two are equivalent |
| `Int` / `ℤ` | the integer type |
| `ℝ` | the real number type, from Mathlib |
| `Prop` | the type of propositions: a proposition is itself a value |
| `P → Q` | implication, which is also a function type |
| `∀ x, P x` | universal quantification, which is also a dependent function type |
| `∃ x, P x` | existential quantification, an inductive type |
| `by ...` | enter tactic mode |
| `sorry` | a placeholder: it compiles, with a warning |

## Where this book comes from

The chapter order, some examples, and some exercises are adapted from *Mathematics in Lean* by Jeremy Avigad and Patrick Massot, with reference to the Chinese translation from the Lean community. The original is released under the Apache-2.0 license; attribution and licensing for the adapted parts are given in [Acknowledgements and License](acknowledgements.md).

If you have read this book and want to go deeper, go straight to the English original of *Mathematics in Lean* and the Mathlib documentation; the job of this book is to flatten the steep stretch in front of them.
