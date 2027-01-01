# 1.5 Trust and Checking

Section 1.2.5 split "why a declaration is legitimate" into three layers: the rules the kernel checks, the metatheory of type theory, and the trustworthiness of the kernel implementation itself. This chapter opens up the last layer.

The question is concrete: the machine says "the check passed", and on what grounds do you believe that sentence? The answer has two halves — the mechanical check itself, and the list of axioms the check rests on.

The chapter needs one new tool: `#print axioms`. It lists every "assumption out of thin air" behind a proof, turning "trustworthy" from a feeling into a fact you can look up.

## 1.5.1 Why a Proof Can Be Trusted

A formal proof has three layers: a proposition is a type, a proof is a term of that type, and the kernel verifies that the term's type really is that proposition.

<figure markdown="span">
  <img src="../assets/figures/f36-trust-chain.svg" alt="Trust chain: a proposition and its proof term go to the kernel check, permitted axioms are extra assumptions, and the result is accepted only if the check passes">
  <figcaption>Figure 1.5-1　The trust chain: the proof term goes to the kernel, the axioms are permitted assumptions, and only a passing check is accepted</figcaption>
</figure>

Figure 1.5-1 is worth reading box by box:

- the left pair belongs together: the proposition is a type, `h : P` is a term of that type, and the proof is that term;
- the middle step is the whole mechanism: the kernel runs one `type check` and moves right when it matches;
- the right box has only two outcomes: accepted, or an error, and nothing else;
- the axioms are drawn below with an arrow into the kernel only: they take no part in the comparison and serve as permission when needed; the line at the bottom reminds you that the metatheory covers only the rules, while the kernel code itself stays in the trusted base.

Once these boxes are clear, the chapter follows. The proof term below deserves to be read word by word:

```lean
#check fun (P : Prop) (h : P) => h
-- fun P h => h : ∀ (P : Prop), P → P
```

- `fun (P : Prop) (h : P) => h` is an ordinary function term, with no tactic and no `by`;
- the kernel assigns it the type `∀ (P : Prop), P → P`, which is exactly the proposition "any proposition implies itself";
- so a "proof" in Lean is not an action but a value: it belongs to the same family as `2 + 2`, only its type lives in `Prop`.

The kernel's check of that value is mechanical: compare the shape of the type, layer by layer, and accept when they match. A proof may run for hundreds of lines; what the kernel finally receives is still just this term together with its type.

| Paper statement | Lean counterpart |
| --- | --- |
| the claim is "if $P$ then $P$" | the goal type `P → P` |
| assume $P$ holds, then use that assumption | introduce the parameter `fun h => h` |
| the proof is finished | the term's type matches the goal, the kernel accepts |

The first condition for "trustworthy" is therefore mechanical: the kernel really did perform this comparison. It knows nothing about mathematics, only about types.

The tactics inside `by` sit in this chain too, only earlier: they assemble the term, and once it is assembled they are discarded. The same proof can be written in term mode or as a run of `intro` and `exact`; the kernel receives the same term and the check comes out the same.

- so "the tactic script is elegant" and "the proof is correct" are two different things, and the kernel verifies only the second;
- errors therefore come in two kinds: the tactics produce no term at all, or a term appears but its type is wrong and the kernel rejects it.

The check is one-way: agree and it accepts, disagree and it rejects, with no "roughly right" setting. The value of "the machine checked it" is not that the machine is clever but that it does not let things slide.

One boundary is worth keeping in mind: the kernel only guarantees "the term's type = the proposition you wrote down", never "the proposition you wrote down = the proposition you meant".

- if the statement is too weak (say the hypothesis `q ≠ 0` is missing), the check still passes, but it is not the theorem you wanted;
- if the statement is too strong, the proof fails, and you blame your skill when the problem is in the first line.

That boundary can only be held by a person: comparing the statement against the paper proposition, word by word, is step zero before any mechanical check in this chapter.

## 1.5.2 Checking Dependencies with #print axioms

A passing check only says "the conclusion follows from the hypotheses"; it says nothing about what the hypotheses are. `#print axioms` is the tool for that:

```lean
theorem t1 (P : Prop) : P → P := fun h => h

#print axioms t1
-- 't1' does not depend on any axioms
```

- the proof of `t1` is the function term from the previous section, borrowing nothing from outside;
- the output is a full sentence, `does not depend on any axioms`, that is, an empty list;
- the command reads dependencies only and does not redo the proof; it runs anywhere in the file and changes nothing about the check.

For an axiom the list cannot be empty:

```lean
#print axioms propext
-- 'propext' depends on axioms: [propext]
```

- `propext` is an axiom, so it can only depend on itself, and the brackets hold exactly one name;
- the brackets hold **all** the dependencies, not some of them — one missing entry and the command would be pointless;
- the output lists axiom names only and judges nothing: the judgement is up to you, from how long the list is and which names are in it.

So "clean" becomes something you can check:

1. the list is empty, or holds only the three standard axioms of 1.5.4;
2. `sorryAx` does not appear — its presence means some step was faked;
3. no name you introduced yourself with `axiom` appears.

| Paper statement | Lean counterpart |
| --- | --- |
| this proof borrows nothing unproved | `does not depend on any axioms` |
| this proof borrows only the accepted base | the list holds only `propext`, `Quot.sound`, `Classical.choice` |
| somebody here assumed something in secret | an unfamiliar name in the list; follow it back |

A short list whose every name you recognize is what "trustworthy" means. You do not need to sweep the whole file; three places suffice:

- the main theorem — the one that must be cleanest, with no unfamiliar name at all;
- every shared lemma that is used again and again — a dirty upstream makes everything downstream dirty;
- anything imported from elsewhere — an imported theorem arrives with its own list attached.

The order of the list does not record the order of dependencies; read it as "which names are there" and do not infer reasoning steps from the sequence. Section 1.5.3 presents the two usual ways of making the list longer.

## 1.5.3 sorry and axiom

`sorry` is Lean's placeholder for "later". It compiles, but it leaves a warning behind:

```text
theorem bad (P : Prop) : P := by
  sorry
```

Compiling it prints:

```text
warning: declaration uses `sorry`
'bad' depends on axioms: [sorryAx]
```

- this is a `warning`, not an `error`: the file still "compiles", and `lake build` still finishes;
- in the kernel's eyes `sorry` is an application of `sorryAx`, whose type says "any proposition holds", so even `P` gets "proved";
- a theorem containing `sorry` therefore establishes nothing at all in logic; it merely hides the fact that the proof is unfinished.

Lean does not simply forbid it, and for a reason: a long proof is written in many sittings, and a `sorry` in the middle lets the file compile so that you can inspect later goals and try other branches. It is scaffolding — useful while building, and it must come down before handover.

- the rule is simple: not a single `sorry` may be left in what you hand over;
- the yellow message in the editor is exactly the reminder that this part is still propped up.

`axiom` is the other escape hatch, and the difference is that it is written in plain sight:

```text
axiom golden : 1 = 2

theorem bad2 : 2 = 1 := golden.symm
#print axioms bad2
-- 'bad2' depends on axioms: [golden]
```

- `axiom` simply declares "this proposition holds", with no proof, and the kernel accepts it all the same;
- in use it is indistinguishable from `theorem`, which is why it is so easily mistaken for a proved result;
- the good news is that it cannot hide: `#print axioms` lists `golden` verbatim.

One sentence for the pair: **`sorry` is an invisible assumption, `axiom` is an explicit one, and `#print axioms` makes the invisible ones show up too.**

| Paper statement | Lean counterpart |
| --- | --- |
| this step is unproved, leave it blank for now | `sorry`, a warning at compile time |
| this one I take as known and will not prove | `axiom`, visible in the list |
| nowhere in the file is anything faked | no `sorryAx` in the list, no self-made name either |

`sorry` has a subtler cost: it propagates along dependencies. If the main theorem uses a lemma that contains a `sorry`, the main theorem's own list will contain `sorryAx`, while the theorem's text looks perfectly normal.

- so start the check from the main theorem, but expect to walk back upstream to locate the problem;
- one `sorry` is enough to make a whole project "all passing, all worthless" — the build finishes and not one conclusion counts.

`axiom` is not absolutely forbidden: it is useful when setting up new foundations. But in code that claims to prove a theorem, it downgrades the conclusion to a hypothesis.

## 1.5.4 The Three Standard Axioms

Lean and its core library ship with three axioms. Nobody slipped them in; they are the base the whole ecosystem agrees on:

| Axiom | What it says in one line | What it buys |
| --- | --- | --- |
| `propext` | equivalent propositions are interchangeable | treating $P \leftrightarrow Q$ as $P$ and $Q$ being one proposition |
| `Quot.sound` | equivalent elements of a quotient are equal | defining quotient structures such as the integers and the rationals |
| `Classical.choice` | from "there exists" you may take a concrete value | the law of excluded middle and all classical reasoning |

Ask for their lists and each depends only on itself:

```lean
#print axioms Quot.sound
-- 'Quot.sound' depends on axioms: [Quot.sound]

#print axioms Classical.choice
-- 'Classical.choice' depends on axioms: [Classical.choice]
```

- `propext` appeared in 1.5.2 with exactly this shape: an axiom depends on itself;
- all three are **assumptions**, not theorems: Lean never proved them, it merely permits their use;
- the cost of that permission is paid by the metatheory: with these three added, no contradiction becomes derivable, and that is a provable statement.

In daily work the one you meet most often is `Classical.choice`: wherever the law of excluded middle, `by_contra` or `by_cases` is used, it shows up in the list. That is not a defect; it only says the reasoning in that block is not constructive.

So do not be alarmed by these three, and start asking questions at the fourth. The proofs later in this book use the core library only, and their lists are usually as short as these.

!!! note "Why these three are permitted"

    These three do not make the system inconsistent: in the metatheory of type theory one can prove that consistency survives adding them. Their job is to fill the gaps that constructive reasoning leaves — propositional extensionality, quotients, choice. The real risk is not in the three, but in "one more was added so that some proof would go through".

## 1.5.5 The Kernel and the Trusted Base

Section 1.2.5 said legitimacy has three layers; the last one can now be stated precisely:

- the rule layer is checked by the kernel, which is where strict positivity and universe constraints are stopped;
- the metatheory layer supplies the theorem that "this rule system derives no contradiction";
- the implementation layer is the kernel's few thousand lines of code themselves, which are **trusted**, not verified.

The first two layers are mathematics, the third is engineering. A metatheorem speaks about the properties of a rule system and cannot see whether a particular implementation has a bug. That implementation together with its dependencies is called the trusted base.

The trusted base is not only the kernel:

- the compiler enters through commands such as `native_decide`, which hand the decision to a compiled program, so "the compiler computed correctly" becomes an assumption;
- every library you import brings the axioms it uses along with it;
- so the size of the trusted base is countable: the kernel, plus the axioms you wrote, plus the axioms of everything you imported.

A shorter trusted base is better; this is the practical reason to prefer a handwritten proof over an automatic decision procedure, not a matter of taste.

Once you suppose the kernel is wrong, the damage is global: **every proof that went through it is void at the same moment, not just one of them**. No second referee will find the mistake for you.

Dependencies also accumulate: a theorem inherits all the assumptions upstream of it.

```lean
theorem t3 (P : Prop) : P ∨ ¬P := Classical.em P

#print axioms t3
-- 't3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `Classical.em` is the law of excluded middle; it depends on `Classical.choice`, which pulls in the other two;
- `t3` is a one-line proof and all three are in the list: a short proof does not mean fewer dependencies;
- this is why lemmas are checked one by one: if a lemma gains a name, every theorem using it carries that name too.

| Paper statement | Lean counterpart |
| --- | --- |
| the rules are sound, so the reasoning is reliable | the kernel's check plus the metatheoretic consistency theorem |
| one still has to trust that the checker is correct | the trusted base: the kernel implementation, trusted and not proved |
| if the kernel is wrong, everything starts over | no second referee; one kernel bug voids every conclusion |

This layer cannot be removed inside a book, only made explicit. Independent checkers exist in the community (such as `lean4checker`) that verify the compiled output again, which narrows "trust the kernel" to "trust two implementations"; this chapter does not go further.

## 1.5.6 Summary and Exercises

This chapter contains no mathematics; it offers one way of asking: when the machine says "passed", ask on what grounds it passed.

The answer is always two pieces of evidence — the type comparison the kernel performed, and the line of output from `#print axioms`. The first shows the reasoning holds, the second shows the assumptions are clean.

Three sentences close the chapter:

1. a proof is a term, the proposition is its type, and the kernel performs one mechanical type comparison;
2. `#print axioms` prints every dependency, and only an empty list or one holding the three standard axioms counts as clean;
3. both `sorry` and `axiom` lengthen the list: the first appears as `sorryAx`, the second under a name you chose yourself.

Exercises (all of them in an empty file; no Mathlib needed):

1. Prove `theorem t2 (P Q : Prop) : P → Q → P := fun hp _ => hp`, then inspect its list with `#print axioms t2`. Hint: the list should be empty.
2. Rewrite `t2` to go through an axiom: write `axiom helper : ∀ P Q : Prop, P → Q → P`, then prove `theorem t5 (P Q : Prop) : P → Q → P := helper P Q` and compare the two `#print axioms` outputs.
3. Look up a core lemma: `#print axioms Nat.add_comm`. It is a theorem and its list is empty too — "clean" is the norm, not a special case.
4. Use `sorry` to prove something plainly false (say `1 = 2`), confirm that it still compiles, reread the warning, and write down why that is dangerous.

By now `#print axioms` should feel as natural as `#check`: inspect the list after every theorem, and when it looks wrong, follow the names back.
