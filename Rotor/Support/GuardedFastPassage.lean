module

public import Rotor.Support.PathReductionI
public import Rotor.Support.PassageDomain

@[expose] public section

/-!
# Fast passage on guarded circuit-map iterates

At the least passage index, the guarded circuit-map iterate contains a path
whose live failures witness the fast-passage inclusion.
-/

open Finset

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Fast passage yields an almost-live path inside the guarded iterate at the
least passage index. The guard follows from termination of all boundary routings. -/
theorem fast_passage_subset_circuitMapIterate [G.LocallyFinite] [Infinite V]
    (π : Mechanism G) (hG : G.Connected) (ρ : Config G) (hall : AllTerminate π ρ)
    (η a : ℝ) (ha : a ≤ η) (x y : V) (hxy : x ≠ y)
    (hτ : (τ π ρ x y : ℝ) ≤ a * G.dist x y) :
    let S : {S : Finset V // S.Nonempty} := ⟨{x}, Finset.singleton_nonempty x⟩
    let guard := iteratesDefined_of_allTerminate π ρ hall {x} (Finset.singleton_nonempty x)
    IsLeast {n : ℕ | y ∈ circuitMapIterate π ρ S ⟨n, guard n⟩} (τ π ρ x y) ∧
    (∃ l : List V, IsPath G l ∧ l.head? = some x ∧ l.getLast? = some y ∧
      (∀ v ∈ l, v ∈ circuitMapIterate π ρ S ⟨τ π ρ x y, guard (τ π ρ x y)⟩) ∧
      (liveFailures π ρ l).card ≤ τ π ρ x y - 1) ∧
    ρ ∈ ⋃ z ∈ G.neighborFinset x, almostLiveEvent π η x z (G.dist x y) := by
  dsimp only
  have hleast := isLeast_circuitMapIterate π ρ hG hall x y
  have hy := hleast.1
  have hn : 1 ≤ τ π ρ x y := by
    by_contra h
    have hz : τ π ρ x y = 0 := by omega
    rw [hz] at hy
    exact hxy (List.mem_singleton.mp hy).symm
  obtain ⟨l, hpath, hhead, hlast, hmem, hfail⟩ :=
    decreasing_positions_circuitMapIterate π ρ hG x y (τ π ρ x y) hn
      (iteratesDefined_of_allTerminate π ρ hall {x} (Finset.singleton_nonempty x) _) hy
  refine ⟨hleast, ⟨l, hpath, hhead, hlast, hmem, hfail⟩, ?_⟩
  obtain ⟨z, rest, hl⟩ : ∃ z rest, l = x :: z :: rest := by
    cases l with
    | nil => simp at hhead
    | cons v l' =>
      simp only [List.head?_cons, Option.some_inj] at hhead
      subst hhead
      cases l' with
      | nil => simp at hlast; exact absurd hlast hxy
      | cons z rest => exact ⟨z, rest, rfl⟩
  have hadj : G.Adj x z := by
    have hchain := hpath.2
    rw [hl, List.isChain_cons] at hchain
    exact hchain.1 z rfl
  rw [Set.mem_iUnion₂]
  refine ⟨z, (G.mem_neighborFinset x z).2 hadj, l, hpath, hhead, by rw [hl]; rfl,
    ⟨y, List.mem_of_mem_getLast? hlast, rfl⟩, ?_⟩
  have hd : (0 : ℝ) ≤ G.dist x y := by positivity
  have h1 : ((liveFailures π ρ l).card : ℝ) ≤ (τ π ρ x y : ℝ) := by
    exact_mod_cast (hfail.trans (Nat.sub_le _ _))
  calc ((liveFailures π ρ l).card : ℝ) ≤ τ π ρ x y := h1
    _ ≤ a * G.dist x y := hτ
    _ ≤ η * G.dist x y := mul_le_mul_of_nonneg_right ha hd

end Rotor
