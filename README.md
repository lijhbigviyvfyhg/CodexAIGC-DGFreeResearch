# Mao–Lu DG Free Algebra Formalization

**English** | [简体中文](README.zh-CN.md)

**This is a Lean 4 formalization project for the paper _Derived equivalences of DG algebras are not governed by their cohomology rings_ by X.-F. Mao and R.-K. Lu.**

Paper: [arXiv:2508.17574v1](https://arxiv.org/abs/2508.17574v1). The repository brings together the source dependency closure from local phases 1–59 and the paper statement package in a project with pinned dependencies. It includes the concrete DG algebras, cohomology, semifree resolutions, Ext algebras, derived categories, and bimodule infrastructure.

**The paper’s main counterexample has been formally proved under its field hypotheses. Proofs of all numbered propositions are not yet complete.** The two DPic computations for the original DG algebras and the full proof of Proposition 4.1 still have outstanding obligations. A `def … : Prop` records a statement; typechecking that definition is not a proof of the proposition.

## Proof status

| Paper result | Current scope | Status |
|---|---|---|
| Proposition 2.1 | The graded cohomology algebra of A₁, including the generator correspondence | Proved |
| Proposition 2.2 | Koszul and zero-dimensional Calabi–Yau components proved; the DPic computation for the original algebra remains open | Partial |
| Proposition 3.1 | The graded cohomology algebra of A₂, including the generator correspondence | Proved |
| Proposition 3.2 | Koszul and zero-dimensional Calabi–Yau components proved; the DPic computation for the original algebra remains open | Partial |
| Proposition 4.1 | Nonisomorphism of the matrix-group models and their products with ℤ proved; the original DPic-group comparison remains open | Partial |
| Main counterexample in Section 4 | Identical underlying graded algebras, isomorphic graded cohomology algebras, and no additive derived equivalence compatible with integer shifts | Proved without assuming the outstanding DPic computations |
| Phases 51–58 | Individual results on concrete Ext–DPic kernels, bidual recovery, and injectivity | Historically verified within their stated scopes |
| Phase 59 | Latest work on explicit automorphism lifts and related constructions | Awaiting complete formal acceptance |

The main theorem is [`MaoLuDerivedObstruction.paper_counterexample`](formalization/MaoLuDerivedObstruction/PaperCounterexample.lean). Its proof does not assume the unfinished DPic computations. The paper’s field hypotheses still apply. The complete numbered statement interface is in [`MaoLuPaperStatements.lean`](formalization/MaoLuPaperStatements.lean).

## Build

The environment is pinned to **Lean 4.22.0** and Mathlib commit **`79e94a093aff4a60fb1b1f92d9681e407124c2ca`**.

```sh
git clone https://github.com/lijhbigviyvfyhg/CodexAIGC-DGFreeResearch.git
cd CodexAIGC-DGFreeResearch/formalization
lake exe cache get
lake build DGFreeFormalization
lake env lean --trust=0 Verification/Paper.lean
```

The default entry point imports the main counterexample and the paper statements. Use `lake build MaoLuKernelRecovery` for the accepted partial results through phase 58. `MaoLuExplicitLifts` is the separate phase 59 work target; its inclusion does not imply completed verification. The public dependency configuration does not require the original machine’s `package-overrides.json`. See the [build guide (Chinese)](docs/BUILD.md).

## Verification

During publication, five source modules covering the main counterexample and related entry points were recompiled, followed by a `--trust=0` audit of the principal conclusions and statement interfaces. Both principal conclusions depend only on `propext`, `Classical.choice`, and `Quot.sound`.

This targeted replay reused matching compiled dependencies; it was not a full clean rebuild. The commands, scope, and exit codes are recorded in the [publication replay report](evidence/publication-replay.json). Historical verification records are distinguished from these publication checks.

## Source layout and references

- [`formalization/`](formalization/): the Lean project, source modules, pinned dependencies, and verification entry point.
- [Stage guide (Chinese)](docs/STAGES.md) and [proof status notes (Chinese)](docs/PROOF_STATUS.md).
- [Source provenance and hashes](data/source-provenance.json) and [module import relations](data/import-relations.json).
- [Historical paper coverage](data/paper-coverage.json) and [evidence notes (Chinese)](evidence/README.md).
- [`archive/research-session-010/`](archive/research-session-010): the earlier research snapshot, excluded from the current paper project’s build.

Identical source files with the same module name were consolidated across stages while preserving module names and proof bodies. Build caches, duplicate copies, management receipts, and temporary packaging artifacts were removed from the active project layout. Earlier research materials were moved to the archive, and Git history was retained. Paper PDFs, TeX sources, Mathlib sources, and compiled caches are not redistributed with the current formalization project.

## License and attribution

Original formalization code and the publication materials are available under the [MIT License](LICENSE). Attribution and rights for the paper, third-party dependencies, and archived materials remain separate; see [NOTICE.md (Chinese)](NOTICE.md).
