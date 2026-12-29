# EffectiveDomainTheory

A Lean 4 formalization of Conor Sheridan's *Synthetic Computability via Effective Domain Theory — Internal Ω-Enrichment in Hyland's Effective Topos*. It is built on [EffectiveTopos](https://github.com/uzum4ke/EffectiveTopos), a Lean formalization of Hyland's effective topos.

## Overview

The formalization is complete. The [index](docs/standalone-index.md) maps each of the manuscript's 269 numbered statements, its 76 displays and its main unnumbered claims to the Lean declarations that prove them.

Each of them is proved in `Eff`, or for a class of models that contains it. Theorems A–C are stated in `Eff`, part by part as in the introduction: `theoremA_eff`, `theoremB_eff` and `theoremC_eff`. In a few places the Lean form differs from the printed one, for example in how finite graphs are represented; the index [lists them](docs/standalone-index.md#where-the-lean-form-differs-from-the-statement).

The modules are in one folder for each part of the manuscript, and their docstrings use its numbers. Shared tools are in [`Foundations`](EffectiveDomainTheory/Foundations) and Theorems A–C in [`MainTheorems`](EffectiveDomainTheory/MainTheorems). Results that the manuscript does not state, such as those about oracles, are in [`Extensions`](EffectiveDomainTheory/Extensions), which no other folder imports.

## Documentation

| Document | Content |
| --- | --- |
| Manuscript | [PDF](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.pdf) and [LaTeX source](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.tex), with SHA-256 `569bcc22b87d8315d270a173226e85ba33842eb50ecde5d5af36ead6c100961f` |
| [Index](docs/standalone-index.md) | the Lean declarations for each statement of the manuscript |
| [Verification audit](docs/verification-audit.md) | the checks of the library and the index, with their results |
| [Choice-free audit](docs/choice-free-audit.md) | the claims of the manuscript that a construction uses no external choice |

Some modules in [`Extensions`](EffectiveDomainTheory/Extensions) use the numbering of an earlier manuscript, *Synthetic Algorithmic Information and Randomness* ([PDF](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/manuscript/Synthetic_Algorithmic_Probability_and_Randomness.pdf)), and their docstrings say so.

## Building

The project uses Lean `v4.37.0-rc1` and Mathlib at the same tag, with EffectiveTopos pinned in [`lakefile.toml`](lakefile.toml). With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The root module [`EffectiveDomainTheory.lean`](EffectiveDomainTheory.lean) imports every module of the library.

## Verification

After `lake build`, these scripts check the index against the manuscript, and the library against the index and the manuscript's constraints:

```sh
lake build EffectiveTopos.Topos.GlobalAdjunction EffectiveTopos.Topos.Sheafification
python3 scripts/statement_map.py --check # the list of labels and numbers matches the LaTeX source
lake env lean scripts/IndexAudit.lean   # labels and numbers, index names, rows, Eff statements, axioms, Eff instances
lake env lean scripts/ChoiceWalk.lean   # the claims of "without external choice"
```

`IndexAudit` fails when a statement or display of the manuscript has no row, or when a row names no declaration. The [verification audit](docs/verification-audit.md) records the results and the commit they were obtained at. Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
