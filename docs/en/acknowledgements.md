# Acknowledgements and License

<p class="lede">This book is not an original work built from nothing. Its chapter skeleton, and the order of a number of examples and exercises, come from existing public teaching material. The sources are listed item by item below, so that no reader mistakes these design choices for inventions of mine.</p>

## Where the content comes from

### Mathematics in Lean

- Authors: Jeremy Avigad, Patrick Massot, and others
- Repository: the `Mathematics_in_Lean` part of [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4), and [leanprover-community/mathematics_in_lean](https://github.com/leanprover-community/mathematics_in_lean)
- License: Apache License 2.0

The four-part structure of this book and its main examples (implication and universal quantification, existence and negation, conjunction and disjunction, convergence of sequences) are adapted from that book. Wherever a statement or a proof idea is taken over directly, the text says so as far as it can. This book makes three changes to the original: it drops the community entrance and chat-group material that has nothing to do with mathematics; it moves the Lean foundations — toolchain, expressions, types — to the front; and it folds algebraic structures such as groups into the chapter "Algebraic Structures and Generalization," keeping the mathematical argument while tightening the exposition.

### The Chinese translation from the Lean community

- Repository: [Lean-zh/math-in-lean-zh](https://github.com/Lean-zh/math-in-lean-zh)
- Use: a reference for terminology (`tactic` rendered as 策略, `goal` as 目标, `term` as 项)

The rule for technical terms in that translation is: give the English word at first occurrence, use Chinese only afterward, and avoid the disruption that mixed-script text causes on the page.

## Tools and assets

| Project | Purpose | License |
| --- | --- | --- |
| [Lean 4](https://github.com/leanprover/lean4) | the theorem prover itself | Apache-2.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | the mathematics library | Apache-2.0 |
| [Material for MkDocs](https://squidfunk.github.io/mkdocs-material/) | site theme | MIT |
| [mkdocs-static-i18n](https://github.com/ultrabug/mkdocs-static-i18n) | bilingual Chinese/English build | MIT |
| [Typst](https://typst.app) + [fletcher](https://github.com/Jollywatt/typst-fletcher) | all figures in the book | Apache-2.0 / MIT |
| [MathJax](https://www.mathjax.org) | formula rendering on the page | Apache-2.0 |

Every figure is generated from the Typst sources under `figures/` in the repository, so it can be reproduced and modified; the typefaces are Noto Serif CJK SC, Noto Sans CJK SC, and Libertinus Serif.

## License

- Parts adapted from *Mathematics in Lean*: under the **Apache License 2.0**, original copyright held by the original authors.
- New text and figures written for this book: released under **CC BY 4.0**; when you republish them, credit the source and link to it.
- The Lean code samples in the book: released under the **Apache License 2.0**, free to use in your own projects.

The full text of Apache-2.0 is at [apache.org/licenses/LICENSE-2.0](https://www.apache.org/licenses/LICENSE-2.0); the `NOTICE` file at the root of the repository records the adaptation notice.

## Errata

All code in the book has been checked against the corresponding versions of Lean and Mathlib. If you find a snippet that fails on a newer version, or on any version at all, open an issue on the repository and include your Lean version and the full error.
