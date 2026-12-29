# EffectiveDomainTheory

A Lean 4 formalization of Conor Sheridan's *Synthetic Computability via Effective Domain Theory — Internal Ω-Enrichment in Hyland's Effective Topos*. It is built on [EffectiveTopos](https://github.com/uzum4ke/EffectiveTopos), a Lean formalization of Hyland's effective topos.

## Status

The library follows the revised manuscript, LaTeX source `569bcc22`. The [index](docs/standalone-index.md) maps each of its 269 numbered statements, its 76 displays and its main unnumbered claims to the Lean declarations that prove them. For each open row it names the milestone of the [revision plan](docs/revision-plan.md) that closes it.

- **Proved.** Everything outside Sections 34 and 36, in `Eff` or for every model in the scope of the library. Theorems A–C are stated in `Eff` (`theoremA_eff`, `theoremB_eff`, `theoremC_eff`), still in the form of the previous draft.
- **Open.** 17 statements have at least one open clause. All are in Sections 34 and 36: the topos of trees, return tags, guarded histories, and Rice–Shapiro and Myhill–Shepherdson for causal maps. Some claims in the running text are open too, and Theorems A–C have to be restated.

The modules are in one folder for each part of the manuscript, and their docstrings use its numbers. Shared tools are in [`Foundations`](EffectiveDomainTheory/Foundations) and Theorems A–C in [`MainTheorems`](EffectiveDomainTheory/MainTheorems). Results that the manuscript does not state, such as those about oracles, are in [`Extensions`](EffectiveDomainTheory/Extensions), which no other folder imports.

## Sources

Every draft is dated 20 October 2026, so the source revisions below are what identify each one.

| Manuscript | Source revision | Lean map |
| --- | --- | --- |
| *Synthetic Computability via Effective Domain Theory* | LaTeX source with SHA-256 `569bcc22b87d8315d270a173226e85ba33842eb50ecde5d5af36ead6c100961f`: [PDF](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.pdf), [LaTeX](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.tex) | [index](docs/standalone-index.md), [revision plan](docs/revision-plan.md) |
| The previous draft | LaTeX source with SHA-256 `ad62fd3aa1fd7cec208146521e761fd6a016fe6d99c9da8b004d4513b011cf09`, at commit [`fb0b625`](https://github.com/uzum4ke/EffectiveDomainTheory/tree/fb0b625/docs/manuscript) | [index](https://github.com/uzum4ke/EffectiveDomainTheory/blob/fb0b625/docs/standalone-index.md), [formalization plan](docs/formalization-plan.md), [verification audit](docs/verification-audit.md), [choice-free audit](docs/choice-free-audit.md) |
| *Synthetic Algorithmic Information and Randomness*, Part I | The [PDF](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/manuscript/Synthetic_Algorithmic_Probability_and_Randomness.pdf) at commit `6c36b55` | [Part I ledger](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/part-i-formalization-plan.md) |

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
lake env lean scripts/ChoiceWalk.lean   # the choice-free proof paths of S4
```

`IndexAudit` fails when a statement or display of the manuscript has no row, or when a row is open without a milestone. The [verification audit](docs/verification-audit.md) records the output for the previous draft and the commit it was run at. Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
