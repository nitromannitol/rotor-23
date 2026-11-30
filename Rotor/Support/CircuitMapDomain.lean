import Rotor.Support.Measurability
import Rotor.Bridge.Abelian

/-!
# The circuit map on its domain

The circuit map assigns to a nonempty finite set with terminating boundary routing the union
of the set and the vertices actuated by a complete boundary routing.
-/

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable (π : Mechanism G) (ρ : Config G)

/-- The circuit map on nonempty finite sets whose boundary routing terminates. -/
noncomputable def circuitMap
    (S : {S : Finset V // S.Nonempty ∧ Terminates π S ρ}) : Finset V :=
  S.1 ∪ (Classical.choose S.2.2).toFinset

omit [G.LocallyFinite] in
/-- The domain-restricted circuit map agrees with the total circuit map. -/
theorem circuitMap_eq_Φ (S : {S : Finset V // S.Nonempty ∧ Terminates π S ρ}) :
    circuitMap π ρ S = Φ π ρ S :=
  (Φ_of_terminates π ρ S.1 S.2.2).symm

omit [G.LocallyFinite] in
/-- Every complete boundary routing gives the same circuit map. -/
theorem circuitMap_eq_union_toFinset [Infinite V] (hG : G.Connected)
    (S : {S : Finset V // S.Nonempty ∧ Terminates π S ρ}) (vs : List V)
    (hvs : IsComplete π S.1 (boundaryInit S.1 ρ) vs) :
    circuitMap π ρ S = S.1 ∪ vs.toFinset := by
  rw [circuitMap_eq_Φ]
  ext x
  simp only [Finset.mem_union, List.mem_toFinset]
  constructor
  · intro hx
    rcases mem_Φ_imp π ρ S.1 x hx with hxS | ⟨ws, hws, hxws⟩
    · exact Or.inl hxS
    · right
      have hcount := ((Bridge.abelian_holds G π inferInstance hG S.1 S.2.1
        (boundaryInit S.1 ρ) ws vs hws.1 hvs.1).2 hws.2 hvs.2).2.2 x
      rw [← List.count_pos_iff] at hxws ⊢
      rw [hcount]
      exact hxws
  · rintro (hxS | hxvs)
    · exact subset_Φ π ρ S.1 hxS
    · exact mem_Φ_of_mem_complete π (Bridge.abelian_holds G) hG S.1 S.2.1 ρ vs hvs x hxvs

omit [G.LocallyFinite] in
/-- A complete boundary routing remains complete when the rotors outside the sink agree. -/
theorem isComplete_of_eq_outside (ρ' : Config G) (S : Finset V) (vs : List V)
    (hρ : ∀ v, v ∉ S → ρ v = ρ' v)
    (hvs : IsComplete π S (boundaryInit S ρ) vs) :
    IsComplete π S (boundaryInit S ρ') vs := by
  apply (isComplete_congr π S ρ ρ' vs ?_).1 hvs
  intro v hv
  exact hρ v (IsLegal.not_mem_sink π S _ vs hvs.1 v hv)

omit [G.LocallyFinite] in
/-- Termination is unaffected by changes to the rotors inside the sink set. -/
theorem terminates_of_eq_outside (ρ' : Config G) (S : Finset V)
    (hρ : ∀ v, v ∉ S → ρ v = ρ' v) (hT : Terminates π S ρ) :
    Terminates π S ρ' := by
  obtain ⟨vs, hvs⟩ := hT
  exact ⟨vs, isComplete_of_eq_outside π ρ ρ' S vs hρ hvs⟩

omit [G.LocallyFinite] in
/-- The circuit map is unaffected by changing rotors inside the sink set. -/
theorem circuitMap_eq_of_eq_outside [Infinite V] (hG : G.Connected) (ρ' : Config G)
    (S : Finset V) (hS : S.Nonempty) (hT : Terminates π S ρ)
    (hT' : Terminates π S ρ') (hρ : ∀ v, v ∉ S → ρ v = ρ' v) :
    circuitMap π ρ ⟨S, hS, hT⟩ = circuitMap π ρ' ⟨S, hS, hT'⟩ := by
  let vs := Classical.choose hT
  have hvs : IsComplete π S (boundaryInit S ρ) vs := Classical.choose_spec hT
  have hvs' := isComplete_of_eq_outside π ρ ρ' S vs hρ hvs
  rw [circuitMap_eq_union_toFinset π ρ hG ⟨S, hS, hT⟩ vs hvs,
    circuitMap_eq_union_toFinset π ρ' hG ⟨S, hS, hT'⟩ vs hvs']

end Rotor
