module

public import Rotor.Support.GuardedFastPassage

@[expose] public section

/-!
# Tail of the guarded passage event

The guarded least-index passage event agrees almost everywhere with the
passage-time event. Consequently the uniform tail bound in Proposition 3.1(ii)
holds for guarded circuit-map iterates.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The least guarded iterate containing `y` has index at most `a` times the
    distance from `x` to `y`. -/
def guardedPassageEvent (π : Mechanism G) (a : ℝ) (x y : V) : Set (Config G) :=
  {ρ | ∃ hall : AllTerminate π ρ, ∃ n : ℕ,
    IsLeast {k : ℕ | y ∈ circuitMapIterate π ρ
      ⟨{x}, Finset.singleton_nonempty x⟩
      ⟨k, iteratesDefined_of_allTerminate π ρ hall {x} (Finset.singleton_nonempty x) k⟩} n ∧
    (n : ℝ) ≤ a * G.dist x y}

/-- On the termination event, the guarded passage event is the passage-time event. -/
theorem mem_guardedPassageEvent_iff [G.LocallyFinite] [Infinite V]
    (π : Mechanism G) (hG : G.Connected) (ρ : Config G) (hall : AllTerminate π ρ)
    (a : ℝ) (x y : V) :
    ρ ∈ guardedPassageEvent π a x y ↔ (τ π ρ x y : ℝ) ≤ a * G.dist x y := by
  constructor
  · rintro ⟨h, n, hn, hbound⟩
    have heq : n = τ π ρ x y := hn.unique (isLeast_circuitMapIterate π ρ hG h x y)
    simpa only [heq] using hbound
  · intro hbound
    exact ⟨hall, τ π ρ x y, isLeast_circuitMapIterate π ρ hG hall x y, hbound⟩

/-- The uniform fast-passage tail bound for the guarded least index. -/
theorem guarded_passage_tail [G.LocallyFinite] (π : Mechanism G)
    (hFLP : External.OneCircuit G) (hAb : External.Abelian G)
    (hHP : External.VisitsAllOfVisitsOne G) [Infinite V]
    (hG : G.Connected) (hdeg : ∃ D : ℕ, ∀ v, G.degree v ≤ D) (μ : Measure (Config G))
    (η : ℝ) (hη : 0 < η) (hcrit : Criterion π μ η) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun R : ℕ => ⨆ (x : V) (y : V) (_ : R ≤ G.dist x y),
      μ (guardedPassageEvent π a x y)) atTop (𝓝 0) := by
  obtain ⟨a, ha, htail⟩ := path_reduction_ii π hFLP hAb hHP hG hdeg μ η hη hcrit
  refine ⟨a, ha, ?_⟩
  have hmeasure (x y : V) : μ (guardedPassageEvent π a x y) =
      μ {ρ | (τ π ρ x y : ℝ) ≤ a * G.dist x y} := by
    apply measure_congr
    filter_upwards [path_reduction_i π hFLP hAb hHP hG μ η hη hcrit] with ρ hρ
    exact propext (mem_guardedPassageEvent_iff π hG ρ hρ.1 a x y)
  convert htail using 1
  funext R
  simp only [hmeasure]

end Rotor
