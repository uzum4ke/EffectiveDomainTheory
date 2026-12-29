# Verification audit

This audit checks the library and the [index](standalone-index.md) of *Synthetic Computability via Effective Domain Theory* as a whole against the manuscript (LaTeX source `569bcc22`), and records the results.

**Commit tested:** `602cb9a3c9fb881137e85590b019a4e512902255`, with Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` and EffectiveTopos at `b037068f0bdd7b4e9591458f12b909f8901ad632`. Every number below is for that commit.

**Summary.**
- The root build passes.
- No library source contains `sorry`, an axiom or an unchecked escape.
- Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
- All 269 numbered statements, Theorems A–C, the 76 displays and the 72 listed claims of the running text have a row in the index. All 488 rows name the declarations that prove them.
- The walk that checks the claims of "without external choice" finds no forbidden constant.
- Reading compared the Lean statements with the text. The [row review](#row-review) says what was read, and its limits.

## Build

`lake build` on the root module [`EffectiveDomainTheory.lean`](../EffectiveDomainTheory.lean) completes (5787 jobs) with no errors. What remains are linter warnings, mostly about style.

- The library has 519 modules. The root imports each of them directly.
- A scan of every library source for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe` and `partial def` finds none outside comments.

## The index audit

[`scripts/statement_map.py`](../scripts/statement_map.py) reads the labels and numbers from the LaTeX source into [`statement-map.tsv`](statement-map.tsv); with `--check` it confirms that the file matches the source. [`scripts/IndexAudit.lean`](../scripts/IndexAudit.lean) then checks the index against that file and against the compiled library.

| Check | Result |
| --- | --- |
| Labels of statements and displays with a row | 349 of 349 |
| Rows | 488: 340 statements, 76 displays, 72 claims of the running text |
| Rows that name no constant | 0 |
| Backticked names that are constants (matched as a suffix of the full name) | 3529 of 3556 |
| Backticked names that are neither constants nor modules | 27, all notation or file names: `K₁`, `Eff`, `TrAsm`, `I_α`, … |
| Constants attributed to a module, in parentheses, that does not declare them | 0 |
| Rows with model `Eff` | 36, each naming a constant stated about `Eff` |
| Statement rows naming a constant stated about `Eff` | 89 |

There are more statement rows than statements, because a statement whose clauses have different proofs has one row for each. A constant is stated about `Eff` when its type mentions `K₁` (`TuringMachine.nativeAlgebra`), directly or through the library's definitions.

**Instances in `Eff`.** The generic rows assume structure that has an instance in `Eff`. The script elaborates one `example` for each:

- `Regular`, `MonoidalClosed` and `HasPullbacks`, and enough regular projectives;
- the Rosolini dominance, identified with the native `Σ` of semidecidable truth values (`NativeComparison.sigmaTruth_native`), with its Rosolini numerals (`Relative.isRosolini`);
- overt numerals (`Relative.modelNumerals_overt`) and `⊥ ∈ Σ` (`Relative.bot_mem_sigma`);
- the register realization (`NativeComparison.registerRealization`);
- `Nontrivial ℕ`, the hypothesis `[Nontrivial A]` at `K₁`;
- `2 = 1 + 1` (`Relative.twoCoproduct`).

## Axioms

| Scope | Constants | Axioms used |
| --- | --- | --- |
| Every constant of the library (`collectAxioms`) | 33,665 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Every constant the index names (`collectAxioms`) | 3,530 | subsets of `propext`, `Classical.choice`, `Quot.sound` |
| Walk through the bodies of the whole library | 95,964 reachable | `propext`, `Classical.choice`, `Quot.sound` |

No other axiom occurs. In particular `sorryAx` does not occur. The body walk does not use the axiom data stored in the oleans: it follows the type and value of every constant.

## Claims of "without external choice"

The list of axioms cannot decide these claims, because Mathlib uses `Classical.choice` throughout. [`scripts/ChoiceWalk.lean`](../scripts/ChoiceWalk.lean) inspects the proofs instead, as the [choice-free audit](choice-free-audit.md) describes. At the commit tested:

- there are 277 roots, with a closure of 52,825 constants;
- no forbidden constant is reachable;
- the two frontier constants, which belong to upstream's exponentials of assemblies, are each reached by 32 roots;
- every root that reaches one of the four conditional substitutions assumes `Nontrivial` or is about `Eff`;
- there are 118 local uses of choice, each of a uniquely determined value or of one witness of one proposition.

## Row review

The checks above cannot tell whether a theorem says what the text says. That was reviewed by reading.

- **Every statement of an earlier draft.** Each was compared, clause by clause, with its Lean declarations.
- **Side by side.** For the present text, the LaTeX statement and the Lean statement were read next to each other again for 46 statements: those added or restated since that draft, and four whose Lean form had differed from the text. They are 3.5, 3.6, 4.1, 4.2, 4.8, 4.12, 8.10, 14.5, 15.4, 15.5, 19.13, 23.1, 25.7, 26.6, 29.1, 30.1, 34.7, 34.12, 34.14, 34.15, 34.17–34.25, 35.3, 35.4, 36.6–36.16, 38.5, 38.13, 38.20 and 40.7. Each part of Theorems A–C was read in the same way.
- **Running text.** A separate reading went through all the text outside numbered statements and listed the claims it makes. The claims that had no row now have one, and those that the library did not prove are now proved. Some passages have no row: motivation, previews of numbered statements, reports of the literature, and steps that serve only the proof of a numbered statement.
- **Paraphrase.** For the same 46 statements a second reader put the Lean statement into words without the manuscript, and the words were compared with the text. The reader worked from the Lean statements, but some search output also showed docstrings, so this reading was not fully blind.

Where the reading found a Lean statement weaker than the text, the library now proves the stronger form. The remaining differences are choices of presentation, which the index [lists](standalone-index.md#where-the-lean-form-differs-from-the-statement).

The readings for the present text were done by Claude, not by a person. The other statements were not read again for it. Reading can miss things, and the checks above cannot make up for that.

## Upstream dependencies

- **Upstream exponentials.** The universal property of the exponentials of assemblies selects a function by a projective lift (`Assembly.InternalEquivalence.uncurry_surjective`, `Assembly.InternalEquivalence.exists_functionFamily`). The choice-free walk does not enter these two constants. Section 2 of the manuscript takes cartesian closure as part of the structure of the topos, so they belong to the background, as the [choice-free audit](choice-free-audit.md#the-frontier) explains.
- **Upstream modules outside the root.** Two upstream modules that the index cites are not imported by the library: Topos.GlobalAdjunction and Topos.Sheafification, for the note on 15.6. The audit script imports them, so they must be built first, as shown below.

## Reproducing

```sh
lake build
lake build EffectiveTopos.Topos.GlobalAdjunction EffectiveTopos.Topos.Sheafification
python3 scripts/statement_map.py --check
lake env lean scripts/IndexAudit.lean
lake env lean scripts/ChoiceWalk.lean
```
