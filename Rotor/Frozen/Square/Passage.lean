/-
Proposition 5.1 of rotor.tex, frozen.  `rotor.tex:1480-1490` (label `prop:square-passage`):

  "Let $G$ be the square lattice with the clockwise rotor mechanism and
   independent uniform initial rotors, and let $\P_0$ be their product law.
   There are constants $c,C>0$ such that, for every directed edge $u\to v$ and
   every integer $R\geq1$,
   $\P_0\{\text{a live path from $u\to v$ reaches graph distance $R$ from
   $u$}\}\leq Ce^{-cR}$."

The constants route through the subcritical percolation bound
(`External.SubcriticalDecay`), so they are existential.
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
public import Rotor.Bridge.SubcriticalDecay
public import Rotor.Support.PassageAssembly

@[expose] public section

/-!
# Exponential decay of long live paths on the square lattice

Proves the frozen statement `Rotor.Frozen.square_passage`, the paper's Proposition 5.1:
under the clockwise rotor mechanism with independent uniform initial rotors on the square
lattice, the probability that a live path out of a directed edge `u → v` reaches graph
distance `R` from `u` decays as `C * exp(-c * R)` for some constants `c, C > 0`. The
constants are existential, obtained from the subcritical percolation bound
`Rotor.External.SubcriticalDecay` via `Rotor.Bridge.SubcriticalDecay` and assembled in
`Rotor.Support.PassageAssembly`.
-/

open Rotor MeasureTheory Filter Topology
open scoped Pointwise

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

-- FROZEN-STATEMENT-BEGIN
theorem Rotor.Frozen.square_passage :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (u v : Site), squareGraph.Adj u v → ∀ R : ℕ, 1 ≤ R →
      uniformLaw clockwise (liveReachEvent clockwise u v R) ≤
        ENNReal.ofReal (C * Real.exp (-c * R))
-- FROZEN-STATEMENT-END
:= square_passage_proof
