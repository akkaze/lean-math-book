# Relearning Math with Lean

This is an introduction to Lean 4 written for readers who come from mathematics. It assumes no functional programming background, and it does not ask you to finish a textbook on type theory first; it starts from "writing one proposition correctly" and carries you all the way to "finishing an ε-N convergence proof."

## What this book tries to solve

The hardest part of learning Lean is usually not some tactic. It is sitting in front of an empty file with no idea what to write first. Most material out there assumes you already know a functional language, or opens with dependent types and universe levels. This book reverses that order:

1. First you get a real piece of mathematics into a file that passes the checker;
2. then it explains why Lean accepts or rejects that file;
3. only at the end do the underlying mechanisms appear — the ones you are allowed to understand later.

So every chapter is built around **one small goal you can verify immediately**. When you finish a section, you should be able to open your editor, type that section's code in verbatim, and watch it turn green.

## Who this book is for

- Undergraduates who have taken calculus and linear algebra and are now reading, or about to read, abstract algebra and real analysis;
- graduate students who want to machine-check their own papers or lecture notes;
- teachers who want to show students that a proof, too, can be checked by a machine.

You do not need Haskell, you do not need Git (we will mention it when it comes up), and you do not need proof experience — every proof in this book gives the intuition on paper first, and only then the Lean version.

## How the book is organized

The book has thirteen parts and twenty-three chapters, all with finished prose and figures.

<div class="grid cards" markdown>

-   **Part I · Lean Basics**

    ---

    Install the toolchain and understand expressions, types, definitions, and the skeleton of a proof, then work through structural recursion and induction. This part needs no math library.

-   **Part II · Introduction**

    ---

    Translating paper mathematics into Lean propositions: propositions as types, where `sorry` goes, and how to use Mathlib.

-   **Part III · Basics**

    ---

    Computation and simplification, rewriting and applying theorems, structures and type classes, and finally group theory to tie the three together. These are the moves you use most in everyday proofs.

-   **Part IV · Logic**

    ---

    Implication, universal quantification, existence, negation, connectives, and finally a complete proof that a sequence converges.

-   **Part V · Sets and Functions**

    ---

    Set operations, functions, and images: unions, intersections and complements, images and preimages, injectivity, surjectivity, and equinumerosity.

-   **Part VI · Elementary Number Theory**

    ---

    Divisibility, congruences, primes, and induction with descent.

-   **Part VII · Discrete Mathematics**

    ---

    Combinatorial counting, graph theory, and finite structures.

-   **Part VIII · Type Class Hierarchies**

    ---

    Inheritance between type classes, instance resolution, and Mathlib's structural hierarchies.

-   **Part IX · Abstract Algebra**

    ---

    Groups and rings. Start with a single operation: groups, subgroups and cosets, homomorphisms and kernels, up to the first isomorphism theorem; then add a second operation for rings, ideals and quotient rings, fields and field extensions.

-   **Part X · Linear Algebra**

    ---

    Vector spaces, linear maps, matrices, and bases. Linear structure is used again and again in geometry, analysis, and numerical work, so it gets a part of its own.

-   **Part XI · Topology**

    ---

    Metric spaces, open sets, continuous maps, and compactness. Abstracting the ε-N language of Chapter 4.4 into neighborhoods and open covers, so that one theorem covers numbers and functions at once.

-   **Part XII · Calculus**

    ---

    Derivatives and differentials, integration and the fundamental theorem, series and uniform convergence. This brings the limit language of Chapters 4.4 and 11.1 back to concrete functions: the limit of a difference quotient is a derivative, the limit of a partition sum is an integral, and the limit of partial sums is a series.

-   **Part XIII · Measure**

    ---

    Measure spaces, measurable functions, and integration. First fix which sets are allowed to be measured, then build the Lebesgue integral, and finish with the three convergence theorems.

</div>

## How to read it

- **Read in order.** The two chapters of Part I are the ground under everything that follows; skip them and you will be stuck everywhere from Part II on.
- **Type the code.** Every code block can be copied as is. When you see `example`, rename it to `theorem` with a name and see whether it still passes.
- **Read the figure before the code.** Each chapter has one figure that captures its central mechanism; once the figure makes sense, the code is only the figure translated into syntax.
- **It is fine not to understand everything yet.** Paragraphs marked "you can understand this later" are deliberate and do not block the rest of your reading.

!!! note "About versions"

    This book uses Lean 4 (`leanprover/lean4:v4.36.0`) and the Mathlib release of the same version. Lean's syntax and library names change fairly quickly. If you hit `unknown identifier` on a newer version, suspect a renamed library constant before suspecting your proof.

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
