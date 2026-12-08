module

public import Rotor.Support.WalkBasics

@[expose] public section

/-!
# Circuit ranges at finite completion times

The range after a circuit is defined on the indices whose completion time is finite.
The completion time is the least time satisfying the circuit condition.
-/

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable (π : Mechanism G) (ρ : Config G) (o : V)

/-- The range after `n` circuits, for an index with finite completion time. -/
noncomputable def circuitRange (n : {n : ℕ // T π ρ o n < ⊤}) : Finset V :=
  R π ρ o (T π ρ o n.1).toNat

/-- The finite-domain range agrees with the ordinary range API. -/
theorem circuitRange_eq_A (n : {n : ℕ // T π ρ o n < ⊤}) :
    circuitRange π ρ o n = A π ρ o n.1 := rfl

/-- A finite circuit completion time is a natural number, the least qualifying time,
and the circuit range is the range at that time. -/
theorem circuitRange_exists_least (n : {n : ℕ // T π ρ o n < ⊤}) :
    ∃ t : ℕ, T π ρ o n.1 = (t : ℕ∞) ∧
      IsLeast (circuitSet π ρ o n.1) t ∧ circuitRange π ρ o n = R π ρ o t := by
  refine ⟨(T π ρ o n.1).toNat, (ENat.natCast_toNat n.2.ne).symm, ?_, rfl⟩
  exact ⟨T_mem π ρ o n.1 n.2, fun _ ht => T_min π ρ o n.1 ht⟩

/-- The zeroth circuit has finite completion time. -/
theorem T_zero_lt_top : T π ρ o 0 < ⊤ := by
  have h : (0 : ℕ) ∈ circuitSet π ρ o 0 := ⟨rfl, by simp⟩
  exact lt_of_le_of_lt (T_le_of_mem π ρ o 0 h) (WithTop.coe_lt_top 0)

/-- The range after zero circuits consists of the starting vertex. -/
theorem circuitRange_zero (h : T π ρ o 0 < ⊤) :
    circuitRange π ρ o ⟨0, h⟩ = {o} := by
  have hmem : (0 : ℕ) ∈ circuitSet π ρ o 0 := ⟨rfl, by simp⟩
  have ht : (T π ρ o 0).toNat = 0 := Nat.eq_zero_of_le_zero (T_min π ρ o 0 hmem)
  simp [circuitRange, ht, R]

end Rotor
