# EffectiveDomainTheory

A Lean 4 formalization of Conor Sheridan's *Synthetic Computability via Effective Domain Theory — Internal Ω-Enrichment in Hyland's Effective Topos*. It is built on [EffectiveTopos](https://github.com/uzum4ke/EffectiveTopos), a Lean formalization of Hyland's effective topos.

## Status

The completed ledger covers Part I of *Synthetic Algorithmic Information and Randomness*. The standalone *Synthetic Computability via Effective Domain Theory* reorganizes that development and adds results in the effective topos. The [index](docs/standalone-index.md) maps each of its numbered statements and displays to the Lean declarations that prove it. Every row is complete. Theorems A–C are stated in `Eff` sentence by sentence (`theoremA_eff`, `theoremB_eff`, `theoremC_eff`). Theorem C is formalized on projective covers and, through covered spans, on arbitrary covers. Its fixed-carrier lifts into modest targets are constructed without external choice; the [choice-free audit](docs/choice-free-audit.md) checks this by a dependency walk. The [verification audit](docs/verification-audit.md) records the root build, the axiom audit, the index audit and a clause-by-clause review of every row, at the commit tested. The [formalization plan](docs/formalization-plan.md) records the milestones S0–S10. Module docstrings cite the standalone's numbering, except in the modules listed as Extensions in the index.

## Sources

Both manuscripts are dated 20 October 2026, so the source revisions below are what identify each draft.

| Manuscript | Source revision | Lean map |
| --- | --- | --- |
| *Synthetic Computability via Effective Domain Theory* (standalone) | LaTeX source with SHA-256 `ad62fd3aa1fd7cec208146521e761fd6a016fe6d99c9da8b004d4513b011cf09`: [PDF](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.pdf), [LaTeX](docs/manuscript/Synthetic_Computability_via_Effective_Domain_Theory.tex) | [index](docs/standalone-index.md), [formalization plan](docs/formalization-plan.md) |
| *Synthetic Algorithmic Information and Randomness*, Part I | The [PDF](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/manuscript/Synthetic_Algorithmic_Probability_and_Randomness.pdf) at commit `6c36b55` | [Part I ledger](https://github.com/uzum4ke/EffectiveDomainTheory/blob/6c36b558fadbc3654e580068719c29440028603d/docs/part-i-formalization-plan.md) |

## Building

The project uses Lean `v4.37.0-rc1` and Mathlib at the same tag, with EffectiveTopos pinned in [`lakefile.toml`](lakefile.toml). With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The root module [`EffectiveDomainTheory.lean`](EffectiveDomainTheory.lean) imports every module of the library.

## Verification

After `lake build`, two scripts check the library against the index and the manuscript's constraints:

```sh
lake build EffectiveTopos.Topos.GlobalAdjunction EffectiveTopos.Topos.Sheafification
lake env lean scripts/IndexAudit.lean   # index names, rows, Eff statements, axioms, Eff instances
lake env lean scripts/ChoiceWalk.lean   # the choice-free proof paths of S4
```

The [verification audit](docs/verification-audit.md) records their output and the commit it was run at. Every constant of the library depends only on `propext`, `Classical.choice` and `Quot.sound`.
