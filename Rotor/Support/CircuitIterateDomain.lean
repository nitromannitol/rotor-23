module

public import Rotor.Support.CircuitDomainIterate
public import Rotor.Support.Passage

@[expose] public section

/-!
# Circuit-map iterates on their domain

Positive iterates require termination of every intervening boundary routing.
Finite circuit completion times provide these witnesses for a singleton start.
-/

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable (π : Mechanism G) (ρ : Config G)

/-- The iterate of the circuit map from a nonempty finite set, at an index for which
all intervening boundary routings terminate. -/
noncomputable def circuitMapIterate (S : {S : Finset V // S.Nonempty})
    (n : {n : ℕ // IteratesDefined π ρ S.1 n}) : Finset V :=
  (Φ π ρ)^[n.1] S.1

/-- The zeroth circuit-map iterate is the starting set. -/
theorem circuitMapIterate_zero (S : {S : Finset V // S.Nonempty})
    (h : IteratesDefined π ρ S.1 0) :
    circuitMapIterate π ρ S ⟨0, h⟩ = S.1 := rfl

/-- A successor iterate applies the circuit map to the preceding iterate, whose
boundary routing terminates by the guard. -/
theorem circuitMapIterate_succ (S : {S : Finset V // S.Nonempty}) (n : ℕ)
    (h : IteratesDefined π ρ S.1 (n + 1)) :
    circuitMapIterate π ρ S ⟨n + 1, h⟩ =
      circuitMap π ρ ⟨circuitMapIterate π ρ S ⟨n, fun i hi => h i (by omega)⟩,
        S.2.mono (subset_Φ_iterate π ρ S.1 n), h n (Nat.lt_succ_self n)⟩ := by
  rw [circuitMap_eq_Φ]
  exact Function.iterate_succ_apply' (Φ π ρ) n S.1

variable [G.LocallyFinite] [Infinite V]

/-- If the `n`th completion time is finite, the iterates from the starting
vertex are defined through `n` and give the corresponding circuit range. -/
theorem circuitRange_eq_circuitMapIterate (hG : G.Connected) (o : V) (n : ℕ)
    (hn : T π ρ o n < ⊤) :
    ∃ h : IteratesDefined π ρ {o} n,
      circuitRange π ρ o ⟨n, hn⟩ =
        circuitMapIterate π ρ ⟨{o}, Finset.singleton_nonempty o⟩ ⟨n, h⟩ := by
  induction n with
  | zero =>
    exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, circuitRange_zero π ρ o hn⟩
  | succ n ih =>
    have hn' : T π ρ o n < ⊤ := lt_of_le_of_lt (T_mono π ρ o n) hn
    obtain ⟨hprev, heq⟩ := ih hn'
    have hstep := circuitRange_succ_eq_circuitMap π hG ρ o ⟨n, hn'⟩
    have hterm : Terminates π ((Φ π ρ)^[n] {o}) ρ := by
      have ht := hstep.1.mp hn
      rw [heq] at ht
      exact ht
    have hdef : IteratesDefined π ρ {o} (n + 1) := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
      · exact hprev i hil
      · exact hterm
    refine ⟨hdef, ?_⟩
    obtain ⟨hS, hmap⟩ := hstep.2 hn
    rw [circuitMapIterate_succ]
    rw [hmap]
    apply congrArg (circuitMap π ρ)
    exact Subtype.ext heq

end Rotor
