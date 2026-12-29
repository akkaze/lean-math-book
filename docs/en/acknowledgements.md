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


## License

- Parts adapted from *Mathematics in Lean*: under the **Apache License 2.0**, original copyright held by the original authors.
- New text and figures written for this book: released under **CC BY 4.0**; when you republish them, credit the source and link to it.
- The Lean code samples in the book: released under the **Apache License 2.0**, free to use in your own projects.

The full text of Apache-2.0 is at [apache.org/licenses/LICENSE-2.0](https://www.apache.org/licenses/LICENSE-2.0); the `NOTICE` file at the root of the repository records the adaptation notice.
