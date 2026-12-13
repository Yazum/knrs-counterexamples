# Counterexamples to the KNRS Conjecture from Subdivisions of K₄

Lean proofs for the 13 December 2026 preprint by **Ruonan Li and Chuandong Xu**.

The graph in Theorem A is obtained by replacing the three pairs of opposite
edges of a tetrahedron by paths of lengths 3, 4 and 5. The formal statement
exhibits a single choice of density and deficit that works for arbitrarily
large finite hosts and at every local density scale. It also gives a regular
graphon witness. Start with [TheoremA.lean](Projects/HG/KNRS/TheoremA.lean)
and the [definitions of the finite conjectures](Projects/HG/KNRS/Statements.lean).

## Reproduction

Install [elan](https://lean-lang.org/install/) and Git. In the repository root, run:

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The first command fetches precompiled dependencies. The pinned versions are
Lean 4.30.0 and Mathlib v4.30.0. The dependency revisions are recorded in
`lake-manifest.json`. No additional project or data files are needed.

The [check file](Check.lean) prints theorem statements and their axiom
dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are used.
To use the proofs in a Lean file, import `Projects.HG.KNRS.Main`.

## Statement guide

All declarations below are relative to the namespace `HG.KNRS`.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem A | [Tetra.theoremA](Projects/HG/KNRS/TheoremA.lean) | Bipartite graph on 22 vertices with 24 edges, a graphon deficit, and finite witnesses satisfying the degree bound at every vertex |
| Both KNRS conjectures | [Tetra.refutes_KNRS_and_regular_KNRS](Projects/HG/KNRS/TheoremA.lean) | Negations of the two universal statements |
| Original labelled formulation | [Tetra.original_question](Projects/HG/KNRS/Labelled.lean) | Injective counts and the local bound using unordered vertex pairs |
| Theorem B | [Tetra.Family.theoremB](Projects/HG/KNRS/TheoremB.lean) | One sequence of completely positive Markov kernels satisfying all three limits |
| Centred moments | [Tetra.Family.joint_limits](Projects/HG/KNRS/MixedMoments.lean) | Zero limits on nonempty proper edge sets, a negative limit on the full edge set |
| Corollary 1.1 | [Tetra.Family.corollary_one](Projects/HG/KNRS/Examples.lean) | Failures for distinct lengths satisfying the strict triangle inequalities; the Sidorenko assertion uses the bipartite case |
| Subdivision examples | [Tetra.Family.ckll_negative](Projects/HG/KNRS/DoublePaths.lean), [Tetra.Family.ill_negative](Projects/HG/KNRS/ImLiLiu.lean) | Two descriptions of the same counterexample, including the required positive result for the base graph |
| Proposition 2.1 | [StrictKernel.strong_transfer](Projects/HG/KNRS/StrongTransfer.lean) | From a strict kernel deficit to arbitrarily large locally dense finite graphs |
| Lemma 4.3 and Section 5 | [Tetra.Four.four_point](Projects/HG/KNRS/FourPoint.lean) | The four-point estimate via direct matrix counting |
| Theorem C | [theoremC](Projects/HG/KNRS/TheoremC.lean) | The least cycle rank of a bipartite counterexample is three for each of the three properties |
| Theorem D | [theoremD](Projects/HG/KNRS/TheoremD.lean) | A single subdivision is chosen before the multiplier; the witnessing kernel may depend on the multiplier |
| Treewidth consequence | [necessary_treewidth](Projects/HG/KNRS/Treewidth.lean) | The required treewidth bound via exclusion of a tetrahedron minor |

## Scope and proof choices

The checked objects are the Lean statements and proofs. No additional
mathematical conjectures are assumed. This does not certify the prose line by
line or the general versions of the results cited for background.

Section 5 of the paper uses the direct matrix count developed during
formalization. Some arguments differ. For example, the finite transfer uses
sampling and vertex deletion, the mixing estimate averages the choices before
composing kernels, and the low-cycle-rank proof uses elimination. The
treewidth argument proves the direction of the excluded-minor criterion
needed here.

The [main module](Projects/HG/KNRS/Main.lean) collects the proofs. The
[finite counting and sampling lemmas](Support/Sampling) and
[kernel lemmas](Support/Kernels) are adapted from earlier formalizations
and are included here with their own local imports.

## Attribution and license

The constructions, results and text of the preprint were developed by
ChatGPT 6.3 Astra under the authors' guidance. The Lean formalization was
also AI-assisted. The construction draws on the rank, sign, activation
and scoring ideas of OpenAI's [*A counterexample to Sidorenko's conjecture*](https://github.com/openai/math/blob/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf).
See the paper for the mathematical references and the distinctions between
the constructions.

The code in this repository is licensed under the [Apache License 2.0](LICENSE).
This license does not cover the paper. External dependencies retain their
respective licenses.
