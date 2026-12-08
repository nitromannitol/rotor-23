module

public import Rotor.Support.CircuitIterateDomain
public import Rotor.Frozen.Circuits.Passage
public import Rotor.Frozen.Circuits.DecreasingPositions

@[expose] public section

/-!
# Passage times and paths on circuit domains

Passage times are least indices of guarded circuit-map iterates. Circuit ranges at
finite completion times are passage balls, and guarded iterates contain paths with
controlled live failures.
-/

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable (π : Mechanism G) (ρ : Config G)

/-- Termination of all nonempty finite sets defines every iterate from such a set. -/
theorem iteratesDefined_of_allTerminate (hall : AllTerminate π ρ) (S : Finset V)
    (hS : S.Nonempty) (n : ℕ) : IteratesDefined π ρ S n :=
  fun i _ => hall _ (nonempty_Φ_iterate π ρ S hS i)

/-- The passage time is the least index at which the guarded iterate contains the target. -/
theorem isLeast_circuitMapIterate (hG : G.Connected) (hall : AllTerminate π ρ) (x y : V) :
    IsLeast {n : ℕ | y ∈ circuitMapIterate π ρ ⟨{x}, Finset.singleton_nonempty x⟩
      ⟨n, iteratesDefined_of_allTerminate π ρ hall {x} (Finset.singleton_nonempty x) n⟩}
      (τ π ρ x y) := by
  constructor
  · exact mem_iterate_τ π hG ρ hall x y
  · intro n hn
    rw [τ_of_allTerminate π ρ hall]
    exact Nat.sInf_le hn

variable [G.LocallyFinite] [Infinite V]

/-- Passage times obey the triangle and distance bounds, and their balls are the
circuit ranges at finite completion times. -/
theorem passage_circuitRange (hG : G.Connected) (o : V) :
    (∀ x y z : V, τ π ρ x z ≤ τ π ρ x y + τ π ρ y z) ∧
    (∀ x y : V, τ π ρ x y ≤ G.dist x y) ∧
    (AllTerminate π ρ → ∀ n : ℕ, ∃ hn : T π ρ o n < ⊤,
      ∀ x : V, x ∈ circuitRange π ρ o ⟨n, hn⟩ ↔ τ π ρ o x ≤ n) := by
  obtain ⟨htriangle, hdist, hballs⟩ := Frozen.passage π hG ρ o
  refine ⟨htriangle, hdist, fun hall n => ?_⟩
  obtain ⟨hn, hball⟩ := hballs hall n
  refine ⟨hn, fun x => ?_⟩
  rw [circuitRange_eq_A]
  exact hball x

/-- A guarded iterate contains a path with at most `n - 1` live failures. -/
theorem decreasing_positions_circuitMapIterate (hG : G.Connected) (x y : V) (n : ℕ)
    (hn : 1 ≤ n) (h : IteratesDefined π ρ {x} n)
    (hy : y ∈ circuitMapIterate π ρ ⟨{x}, Finset.singleton_nonempty x⟩ ⟨n, h⟩) :
    ∃ l : List V, IsPath G l ∧ l.head? = some x ∧ l.getLast? = some y ∧
      (∀ v ∈ l, v ∈ circuitMapIterate π ρ ⟨{x}, Finset.singleton_nonempty x⟩ ⟨n, h⟩) ∧
      (liveFailures π ρ l).card ≤ n - 1 := by
  exact (Frozen.decreasing_positions π hG ρ).2 x y n hn h hy

end Rotor
