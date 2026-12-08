/-
Theorem 1.1 of rotor.tex, the degree-three case, frozen.  `rotor.tex:237-259`
(label `thm:main`); see `Rotor/Frozen/Main/Square.lean` for the statement
and the conventions.  Here `G` is a doubly periodic graph in the plane of
maximum degree three with a doubly periodic mechanism, drawn by `P.emb`
relative to `o`.  The external inputs are those of Sections 2, 3 and 4.
The `External.*` hypotheses are the cited results the paper's proof uses; each is
proved in this repository (`Rotor/Bridge/`, `Rotor/External/LSSProved.lean`), as
`ASSUMPTIONS.md` and `CORRESPONDENCE.md` record.
-/
module

public import Rotor.Events
public import Rotor.Percolation
public import Rotor.External.OneCircuit
public import Rotor.External.Abelian
public import Rotor.External.HolroydPropp
public import Rotor.External.Kingman
public import Rotor.External.LSS
public import Rotor.External.SubcriticalDecay
public import Rotor.Bridge.Kingman
public import Rotor.Bridge.Abelian
public import Rotor.Bridge.OneCircuit
public import Rotor.Bridge.HolroydPropp
public import Rotor.Support.MainDegreeThree

@[expose] public section

/-!
# Theorem 1.1: the degree-three case

Frozen statement of Theorem 1.1 of `rotor.tex` (`thm:main`) for a doubly periodic graph of
maximum degree three with a doubly periodic mechanism: recurrence, almost-sure finiteness of
every circuit-completion time, convergence of the rescaled range after `n` circuits to a compact
convex body `B` containing the origin in its interior, the two-sided containment for large `n`,
and the range exponent `2/3` for the range at time `t`. The proof is discharged by
`main_degree_three_proof`, drawing on the bridge lemmas for the external inputs of Sections 2-4.
-/

open Rotor MeasureTheory Filter Topology
open scoped Pointwise

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

-- FROZEN-STATEMENT-BEGIN
theorem Rotor.Frozen.main_degree_three
    (hLSS : External.LSS)
    (P : DoublyPeriodic G) (π : Mechanism G) [Infinite V] (hG : G.Connected)
    (hπ : P.Periodic π) (h3 : ∀ v : V, G.degree v ≤ 3) (o : V) :
    ∃ B : Set Plane, IsCompact B ∧ Convex ℝ B ∧ (0 : Plane) ∈ interior B ∧
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
      ∀ᵐ ρ ∂(uniformLaw π), Recurrent π ρ o ∧ (∀ n : ℕ, T π ρ o n < ⊤) ∧
        Tendsto (fun n : ℕ => Metric.hausdorffDist
          ((n : ℝ)⁻¹ • ((fun x => P.emb x - P.emb o) '' (A π ρ o n : Set V))) B) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in atTop,
          (∀ x : V, P.emb x - P.emb o ∈ ((1 - ε) * n) • B → x ∈ A π ρ o n) ∧
          (∀ x ∈ A π ρ o n, P.emb x - P.emb o ∈ ((1 + ε) * n) • B)) ∧
        Tendsto (fun t : ℕ => Metric.hausdorffDist
          (((t : ℝ) ^ (-(1 / 3 : ℝ))) • ((fun x => P.emb x - P.emb o) '' (R π ρ o t : Set V)))
          (κ • B)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ => ((R π ρ o t).card : ℝ) / (t : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c)
-- FROZEN-STATEMENT-END
:= main_degree_three_proof π P (Rotor.Bridge.oneCircuit_holds G) (Rotor.Bridge.abelian_holds G)
    (Rotor.Bridge.visitsAllOfVisitsOne_holds G) Rotor.Bridge.kingman_holds hLSS hG hπ h3 o
