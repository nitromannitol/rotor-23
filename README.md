# Eulerian walkers on ℤ² have range exponent 2/3

[![CI](https://github.com/nitromannitol/rotor-23/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/rotor-23/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/rotor-23/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/rotor-23/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee and Yuval Peres,
> [*Eulerian walkers on `ℤ²` have range exponent `2/3`*](https://arxiv.org/abs/2608.23545),
> arXiv:2608.23545 (2026).

Every theorem, lemma and proposition of the paper is stated and proved in Lean, with no `sorry` and
only the standard axioms. The results from other works that the proofs use are proved in Lean as
well, including the six that the paper's introduction names as hypotheses of its formalization. The
main theorems therefore hold in Lean with no assumption beyond the setting of the paper.

## The paper

A *rotor walk* on a graph moves deterministically once its initial state is fixed. Each vertex `v`
carries a *rotor*, one of the directed edges out of `v`, and a *rotor mechanism* fixes a cyclic order
of these edges. At each step the walker turns the rotor at its position to the next edge in the
cyclic order and moves along it. On `ℤ²` the *clockwise* mechanism has the order `N, E, S, W`. Such
walks are also called Eulerian walkers.

Start the walk at a vertex `o`. The *range* `R_t = {X_0, …, X_t}` is the set of vertices visited by
time `t`. A *circuit* is `deg(o)` successive returns to `o`, `T(n)` is the time at which `n` circuits
are complete, and `A_n = R_{T(n)}`. The walk is *recurrent* if it visits every vertex infinitely
often. A *doubly periodic graph* is a locally finite graph in `ℝ²` on which a rank-two lattice acts
by translations that are automorphisms with finitely many orbits.

**Theorem 1.1.** Let `G` be `ℤ²` with the clockwise mechanism, or a doubly periodic graph of maximum
degree three with a doubly periodic mechanism. Let the initial rotors be independent and uniform.
Then almost surely:
(i) the walk is recurrent;
(ii) `n⁻¹ A_n → B` and `t^{−1/3} R_t → κ B` in Hausdorff distance, for a deterministic compact
convex set `B` with the origin in its interior and a deterministic `κ > 0`;
(iii) `|R_t| t^{−2/3}` converges to a deterministic constant in `(0, ∞)`.

For comparison, simple random walk on `ℤ²` visits of order `t / log t` sites by time `t`.

**Proposition 1.2.** On the same graphs there is `δ > 0` such that, if the initial rotors are
independent and the law at every vertex is within total variation `δ` of uniform, then (i) holds. If
in addition these laws are invariant under the translation lattice, then (ii) and (iii) hold.

**Proposition 1.3.** Let `G_M` be `ℤ²` with `M` leaves attached to every vertex, with the clockwise
order `N, E, S, W, L_1, …, L_M`. There is `M_0` such that for every `M ≥ M_0`, the rotor walk on
`G_M` with independent uniform initial rotors is transient.

For a finite set `S`, place one particle at the head of each directed edge leaving `S` and move the
particles by the rotor rule until each has entered `S`; `Φ(S)` is `S` together with the vertices
visited. Then `A_n = Φⁿ({o})`, and the passage time `τ(x, y) = min{n : y ∈ Φⁿ({x})}` has a
deterministic asymptotic shape. A path is *live* if, at each internal vertex `x_i`, the edge to
`x_{i+1}` comes before the edge to `x_{i−1}` in the cyclic order that starts after the initial
rotor. The proof reduces recurrence and the limit shape to bounds on long live paths (Sections 2
and 3). It proves these bounds on graphs of maximum degree three (Section 4) and on `ℤ²`, by
comparison with critical bond percolation (Section 5). Section 6 proves Proposition 1.3.

## The main theorems in Lean

The main theorems are in [`Rotor/MainTheoremsUnconditional.lean`](Rotor/MainTheoremsUnconditional.lean),
and Proposition 1.3 is in [`Rotor/MainTheorems.lean`](Rotor/MainTheorems.lean). Their only
hypotheses are those of the paper: the graph and its mechanism, the law of the initial rotors, and
for Proposition 1.3 the bound `M ≥ 50331645`.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.1, square lattice | `Rotor.main_square_unconditional` |
| Theorem 1.1, maximum degree three | `Rotor.main_degree_three_unconditional` |
| Proposition 1.2, square lattice | `Rotor.perturbations_square_unconditional` |
| Proposition 1.2, maximum degree three | `Rotor.perturbations_degree_three_unconditional` |
| Proposition 1.3 | `Rotor.pendant_counterexample` |

How to read the statements: a graph is a mathlib `SimpleGraph` that is locally finite, and a
mechanism is a family of cyclic permutations of the neighbour sets ([`Rotor/Model.lean`](Rotor/Model.lean)).
The square lattice is `ℤ × ℤ` with the mechanism `clockwise` and the embedding `squareEmb`
([`Rotor/Square.lean`](Rotor/Square.lean)). A doubly periodic graph is the data
`P : DoublyPeriodic G`: an injective embedding `P.emb` into `ℝ²`, a `ℤ²`-action by automorphisms and
orbit representatives ([`Rotor/Periodic.lean`](Rotor/Periodic.lean)); connectedness and
infiniteness are hypotheses of the statements. The law of the initial rotors
is `uniformLaw π` or `productLaw ν`, and `tvDist` is the total variation distance.

[`Rotor/MainTheorems.lean`](Rotor/MainTheorems.lean) also states Theorem 1.1 and Proposition 1.2
with the domination theorem of Liggett, Schonmann and Stacey as an explicit hypothesis (for example
`Rotor.main_square`). It is proved as `Rotor.External.lss_holds`, and the declarations above are
these statements with the hypothesis removed. The precise form of Proposition 1.2 on the square
lattice is as follows.

<!-- SQUARE-PERTURBATIONS-BEGIN (generated by tools/sync_docs.py) -->

Proposition 1.2 on the square lattice gives one `δ > 0` for all independent
rotor laws whose marginal at every vertex has total variation distance less
than `δ` from uniform. The walk is almost surely recurrent from each start.
For every finite-index translation sublattice `Λ ≤ ℤ²`, invariance of the
marginal laws under `Λ` also gives a deterministic compact convex body `B`
with the origin in its interior and positive constants `κ, c`. In coordinates
centered at the starting vertex,
`n^(-1) A_n → B`, `t^(-1/3) R_t → κ B`, and `|R_t| / t^(2/3) → c` almost surely.
The radius is independent of `Λ`. The frozen statement also includes finite
circuit times and the inner and outer lattice-point bounds.

See [`Rotor.Frozen.perturbations_square`](Rotor/Frozen/Main/PerturbSquare.lean); its cited inputs are listed below.

<!-- SQUARE-PERTURBATIONS-END -->

That registered statement carries the domination theorem as a hypothesis; its form without it is
`Rotor.Frozen.perturbations_square_unconditional`.

## All numbered results

The paper has 24 numbered theorems, lemmas and propositions; Theorem 1.1 and Proposition 1.2 have one
Lean declaration for each class of graphs. The table lists each with the Lean declaration that proves
it. Lemma 2.1 is quoted from Florescu, Levine and Peres, and Lemma 2.2 from Holroyd, Levine,
Mészáros, Peres, Propp and Wilson; both are proved here. No declaration in the table takes a result
from other works as a hypothesis.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1, square lattice | `Rotor.main_square_unconditional` | Recurrence, limit shape and range exponent `2/3` on `ℤ²`. |
| Theorem 1.1, maximum degree three | `Rotor.main_degree_three_unconditional` | The same on doubly periodic graphs of maximum degree three. |
| Proposition 1.2, square lattice | `Rotor.perturbations_square_unconditional` | The same for rotor laws close to uniform on `ℤ²`. |
| Proposition 1.2, maximum degree three | `Rotor.perturbations_degree_three_unconditional` | The same on graphs of maximum degree three. |
| Proposition 1.3 | `Rotor.pendant_counterexample` | The walk on `G_M` is transient for large `M`. |
| Lemma 2.1 | quoted; proved: `Rotor.Frozen.one_circuit` | Between `T(n)` and `T(n+1)` each directed edge is used at most once. |
| Lemma 2.2 | quoted; proved: `Rotor.Frozen.least_action` | The abelian property of legal routings. |
| Lemma 2.3 | `Rotor.Frozen.boundary_routing` | Boundary routings use each directed edge at most once and agree when complete. |
| Proposition 2.4 | `Rotor.Frozen.circuit_iterate` | `A_{n+1} = Φ(A_n)`. |
| Proposition 2.5 | `Rotor.Frozen.monotonicity` | `S ⊆ T` implies `Φ(S) ⊆ Φ(T)`. |
| Proposition 2.6 | `Rotor.Frozen.passage` | The passage time `τ` is a metric below `d_G`, and `A_n = {x : τ(o, x) ≤ n}`. |
| Lemma 2.7 | `Rotor.Frozen.decreasing_positions` | Extraction of live paths from boundary routings. |
| Proposition 2.8 | `Rotor.Frozen.live_recurrence` | With no infinite live path, every circuit completes and the walk is recurrent. |
| Proposition 3.1 | `Rotor.Frozen.path_reduction` | Recurrence, shape and range from a tail bound on long live paths. |
| Proposition 3.2 | `Rotor.Frozen.passage_limit` | `\|τ(o, x) − μ(x)\| / \|x\| → 0` as `\|x\| → ∞`, for a deterministic continuous subadditive homogeneous `μ`. |
| Proposition 3.3 | `Rotor.Frozen.circuit_shape` | `n⁻¹ A_n → B = {μ ≤ 1}` in Hausdorff distance. |
| Proposition 3.4 | `Rotor.Frozen.circuit_clock` | `T(n) ~ (β/3) n³` and `\|R_t\| t^{−2/3} → α (3/β)^{2/3}`. |
| Lemma 3.5 | `Rotor.Frozen.block_live_paths_unconditional` | A block estimate that gives the live-path hypothesis of Proposition 3.1. |
| Proposition 4.1 | `Rotor.Frozen.subcubic_recurrence` | On graphs of maximum degree three there is almost surely no infinite live path. |
| Proposition 4.2 | `Rotor.Frozen.degree_three_passage` | Exponential decay of long live paths on doubly periodic graphs of maximum degree three. |
| Proposition 5.1 | `Rotor.Frozen.square_passage` | Exponential decay of long live paths on `ℤ²`. |
| Lemma 5.2 | `Rotor.Frozen.square_dual_path` | A live path gives a directed path of open dual edges. |
| Lemma 5.3 | `Rotor.Frozen.square_constrained_bonds` | Critical bond percolation avoiding a pattern has exponentially small crossing probability. |
| Lemma 5.4 | `Rotor.Frozen.square_exploration` | Properties of the exploration of dual edges. |
| Lemma 5.5 | `Rotor.Frozen.square_active_list` | The active list of the exploration. |
| Lemma 5.6 | `Rotor.Frozen.square_forced_tests` | The number of forced tests has an exponential tail. |

The results from other works that the proofs use are proved as follows.

| Result | Lean proof |
| --- | --- |
| Domination of `2`-dependent fields, Liggett, Schonmann and Stacey, Theorem 0.0(ii) | `Rotor.External.lss_holds` |
| Subadditive ergodic theorem, Kingman, Theorems 3 and 5 | `Rotor.Bridge.kingman_holds` |
| Exponential decay for subcritical bond percolation on `ℤ²`: `p_c = 1/2` (Kesten) and Grimmett, Theorem 3.4 | `Rotor.Bridge.subcriticalDecay_holds` |
| Abelian property, Holroyd, Levine, Mészáros, Peres, Propp and Wilson, Lemma 3.9 | `Rotor.Bridge.abelian_holds` |
| One-circuit property, Florescu, Levine and Peres, Lemmas 2.1 and 2.4 | `Rotor.Bridge.oneCircuit_holds` |
| Holroyd and Propp, Lemma 6 | `Rotor.Bridge.visitsAllOfVisitsOne_holds` |
| Recurrence does not depend on the start, Angel and Holroyd, Theorem 1 | `Rotor.Bridge.recurrentOfRecurrent_holds` |

[`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps every result to its Lean declaration, node by node.

## Scope

- **Circuit times.** `T n` takes values in `ℕ∞`, with `⊤` when no such time exists. `A n` is defined
  through `(T n).toNat`, so every statement about `A n` carries `T n < ⊤` or almost-sure recurrence.
- **Limit shape.** `B`, `κ` and the limit constant are chosen before the almost-sure quantifier, so
  they are deterministic. Conclusion (ii) is stated both as Hausdorff convergence and as the bounds
  `((1 − ε) n) • B` and `((1 + ε) n) • B` on `A n`.
- **Laws.** The law of the initial rotors is a product law, mathlib's `Measure.infinitePi` over the
  neighbour sets. The total variation distance between two laws on a finite set is
  `sup_s |μ s − ν s|` over all subsets.
- **Proposition 1.3** is stated with the explicit `M_0 = 50331645 = 3 · 256³ − 3`, and asserts that
  almost surely the walk is not recurrent, from every start vertex.
- **Statements that are not literal.** A routing is its initial state and its list of actuated
  vertices. Proposition 2.6 is conjoined with `T(n) < ⊤`, and Proposition 2.8 is asserted for the
  fixed start `o`.
- **Not formalized.** The open questions of Section 7, the figures, the simulations, and the survey
  of related work in Section 1.3.

## Checking the proofs

<!-- STATUS-BEGIN (generated by tools/sync_docs.py) -->

Status: **38 registered statements: 1 `FROZEN`, 37 `PROVED`.**  The registered theorems have machine-checked proofs: no `sorry`, no axiom added by
this development, and every axiom closure is exactly Lean's three
standard axioms `propext`, `Classical.choice` and `Quot.sound`.  The
`FROZEN` nodes record cited propositions; proof witnesses are recorded
in the manifest and used by the unconditional results.  Run
`python3 tools/check_axioms.py` to confirm.  These counts are generated
from `ledger/manifest.yaml` by `python3 tools/sync_docs.py`.

<!-- STATUS-END -->

- **No `sorry`.** The library has none, which `tools/check_manifest.py` checks. Each of the 10
  comparator challenges under [`RotorAudit/`](RotorAudit/) contains one intentional `sorry` at the
  statement, which the matching solution proves.
- **Standard axioms only.** [`Rotor/Meta/AxiomsAudit.lean`](Rotor/Meta/AxiomsAudit.lean) prints the
  axioms of the main theorems: exactly `propext`, `Classical.choice` and `Quot.sound`.
  [`CERTIFICATE.md`](CERTIFICATE.md) records the axioms of every registered statement.
- **Pinned statements.** The statement of every registered result is pinned by the SHA-256 of its
  text in [`ledger/manifest.yaml`](ledger/manifest.yaml), and the paper source by the SHA-256 of
  [`paper/rotor.tex`](paper/rotor.tex).
- **Independent check of the statements.** Each main theorem has two comparator pairs in
  [`RotorAudit/`](RotorAudit/): `<Pair>Unconditional` restates it with no result from other works as
  a hypothesis, and `<Pair>` restates the form of `Rotor/MainTheorems.lean`. Each `Challenge.lean`
  rebuilds the model from mathlib alone and states the theorem; the `Solution.lean` proves it from
  the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two
  statements agree, that only the standard axioms are used, and replays the proof through an
  independent implementation of the Lean kernel. See [`RotorAudit/README.md`](RotorAudit/README.md).
- **Continuous integration.** The **CI** workflow builds the library with no warning, builds the
  axiom audit and checks the pinned statements. The **Comparator audit** workflow runs the
  comparator on the 10 pairs.

`Rotor.lean` and `Rotor/` contain 170 Lean files with 37,541 lines, built on mathlib and
Lattice-Probability.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain (Lean `v4.35.0-rc2`) is pinned in
[`lean-toolchain`](lean-toolchain).

```bash
./bootstrap.sh                      # fetch the Mathlib cache and build the project
lake build Rotor.Meta.AxiomsAudit   # print the axioms of the five main theorems
lake build RotorAudit               # the comparator challenges and solutions
```

`import Rotor.MainTheoremsUnconditional` loads the main theorems. The dependencies are public
repositories, pinned in [`lake-manifest.json`](lake-manifest.json):

- mathlib: `https://github.com/leanprover-community/mathlib4` at
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`;
- Lattice-Probability: `https://github.com/nitromannitol/Lattice-Probability` at
  `d36783565c4de41cce5cf079ddd5ace3efe6a8ff`. It contains the percolation results the development
  uses.

The checkers in `tools/` need Python 3 and PyYAML (`pip install pyyaml`); for example,
`python3 tools/check_manifest.py` checks the pinned statements and `python3 tools/check_axioms.py`
the axioms. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for further building notes.

## Running the comparators

Each pair has a configuration `RotorAudit/<Pair>/comparator.json`, for `<Pair>` one of `MainSquare`,
`MainDegreeThree`, `PerturbationsSquare`, `PerturbationsDegreeThree` and `PendantCounterexample`, or
one of these names followed by `Unconditional`. It permits exactly `propext`, `Classical.choice` and
`Quot.sound` and enables the nanoda kernel. Build `leanprover/comparator`, `lean4export`, `landrun`
and `nanoda_lib` at the revisions pinned in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml), then run from the repository
root

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator RotorAudit/<Pair>/comparator.json
```

A pair passes when the comparator prints `Your solution is okay!`.
[`RotorAudit/COMPARATOR_RUNS.md`](RotorAudit/COMPARATOR_RUNS.md) records the pins and the results.

## Repository layout

```text
Rotor.lean                       the root module
Rotor/
  MainTheoremsUnconditional.lean the main theorems
  MainTheorems.lean              the forms with the domination theorem as a hypothesis, and Proposition 1.3
  Frozen/                        the registered statements, one per file
  External/                      the results from other works, each a Prop; LSSProved.lean
  Bridge/                        the proofs of the other six results from other works
  Support/                       the lemmas the statements are proved from
  Meta/AxiomsAudit.lean          the axiom report
  Model.lean, Square.lean, Periodic.lean, Law.lean, Pendant.lean
                                 the model, the square lattice, doubly periodic graphs,
                                 the laws of the rotors and the graph G_M
RotorAudit/                      the 10 comparator pairs
ledger/manifest.yaml             one row per registered statement: hash, paper label, state
paper/rotor.tex                  the paper
tools/                           the checkers
ASSUMPTIONS.md                   the result from other works stated as a Prop, and its proof
CORRESPONDENCE.md                paper to Lean, node by node
CERTIFICATE.md                   the toolchain, the axioms and the hash of each registered statement
bootstrap.sh                     first-time setup
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and
DeepSeek, under the direction of the author. Every proof is checked by the Lean kernel. The
models, tooling, cost and review status are disclosed in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**.  The paper it formalizes,
arXiv:2608.23545, is joint work of Ahmed Bou-Rabee and Yuval Peres.  To cite the
formalization, use the metadata in [`CITATION.cff`](CITATION.cff).

This formalization is built on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4), and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability), which includes
the percolation results used by the development. The comparator challenges are in
[`RotorAudit/`](RotorAudit/).

## License

The Lean code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE)).  The paper source in `paper/` is included for
reference and is not covered by the Apache license.
