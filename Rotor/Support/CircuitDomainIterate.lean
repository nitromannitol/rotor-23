module

public import Rotor.Frozen.Circuits.CircuitIterate
public import Rotor.Support.CircuitMapDomain
public import Rotor.Support.CircuitRangeDomain

@[expose] public section

/-!
# Circuit iteration on the source domains

At a finite completion time, the next circuit completes exactly when the boundary
routing of the current range terminates. Its range is the image of the current
range under the circuit map.
-/

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Proposition 2.4 using the circuit range at finite times and the circuit map
on nonempty finite sets with terminating boundary routing. -/
theorem circuitRange_succ_eq_circuitMap (π : Mechanism G) [Infinite V]
    (hG : G.Connected) (ρ : Config G) (o : V) (n : {n : ℕ // T π ρ o n < ⊤}) :
    let S := circuitRange π ρ o n
    (T π ρ o (n.1 + 1) < ⊤ ↔ Terminates π S ρ) ∧
      ∀ hnext : T π ρ o (n.1 + 1) < ⊤,
        ∃ hS : S.Nonempty ∧ Terminates π S ρ,
          circuitRange π ρ o ⟨n.1 + 1, hnext⟩ = circuitMap π ρ ⟨S, hS⟩ := by
  dsimp only
  have hIter := Frozen.circuit_iterate π hG ρ o n.1 n.2
  have hNonempty : (circuitRange π ρ o n).Nonempty := by
    rw [circuitRange_eq_A]
    exact ⟨o, o_mem_A π ρ o n.1⟩
  constructor
  · simpa only [circuitRange_eq_A] using hIter.1
  · intro hnext
    have hTerm : Terminates π (circuitRange π ρ o n) ρ := by
      simpa only [circuitRange_eq_A] using hIter.1.mp hnext
    refine ⟨⟨hNonempty, hTerm⟩, ?_⟩
    simpa only [circuitMap_eq_Φ, circuitRange_eq_A] using hIter.2 hnext

end Rotor
