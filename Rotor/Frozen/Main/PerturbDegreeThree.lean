/-
Proposition 1.2 of rotor.tex, the degree-three case, frozen.
`rotor.tex:272-280` (label `prop:small-perturbations`); see
`Rotor/Frozen/Main/PerturbSquare.lean`.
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
# Small perturbations of the rotor mechanism on degree-three graphs

Proves the degree-three case of Proposition 1.2: on a doubly periodic graph all of whose
vertices have degree at most three, every mechanism whose per-vertex rotor law is sufficiently
close in total variation to uniform is recurrent, and, when its marginals are also invariant
under the periodic action, the walk satisfies the scaling limit giving the range exponent `2/3`.
The proof assembles the abelian property, the one-circuit and Holroyd-Propp reductions, and
Kingman's subadditive theorem with the external `LSS` hypothesis, none of which are derived in
this repository.
-/

open Rotor MeasureTheory Filter Topology
open scoped Pointwise

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

-- FROZEN-STATEMENT-BEGIN
theorem Rotor.Frozen.perturbations_degree_three
    (hLSS : External.LSS) (P : DoublyPeriodic G) (π : Mechanism G)
    [Infinite V] (hG : G.Connected) (hπ : P.Periodic π) (h3 : ∀ v : V, G.degree v ≤ 3) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ν : ∀ v : V, Measure (G.neighborSet v)) [∀ v, IsProbabilityMeasure (ν v)],
        (∀ v, tvDist (ν v) (uniformAt π v) < δ) →
        (∀ o : V, ∀ᵐ ρ ∂(productLaw ν), Recurrent π ρ o) ∧
        (P.InvariantMarginals ν → ∀ o : V,
          ∃ B : Set Plane, IsCompact B ∧ Convex ℝ B ∧ (0 : Plane) ∈ interior B ∧
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
      ∀ᵐ ρ ∂(productLaw ν), (∀ n : ℕ, T π ρ o n < ⊤) ∧
        Tendsto (fun n : ℕ => Metric.hausdorffDist
          ((n : ℝ)⁻¹ • ((fun x => P.emb x - P.emb o) '' (A π ρ o n : Set V))) B) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in atTop,
          (∀ x : V, P.emb x - P.emb o ∈ ((1 - ε) * n) • B → x ∈ A π ρ o n) ∧
          (∀ x ∈ A π ρ o n, P.emb x - P.emb o ∈ ((1 + ε) * n) • B)) ∧
        Tendsto (fun t : ℕ => Metric.hausdorffDist
          (((t : ℝ) ^ (-(1 / 3 : ℝ))) • ((fun x => P.emb x - P.emb o) '' (R π ρ o t : Set V)))
          (κ • B)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℕ => ((R π ρ o t).card : ℝ) / (t : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c))
-- FROZEN-STATEMENT-END
:= perturbations_degree_three_proof π P (Rotor.Bridge.oneCircuit_holds G)
    (Rotor.Bridge.abelian_holds G)
    (Rotor.Bridge.visitsAllOfVisitsOne_holds G) Rotor.Bridge.kingman_holds hLSS hG hπ h3
