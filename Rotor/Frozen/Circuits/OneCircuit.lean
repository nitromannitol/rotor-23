/-
Lemma 2.1 of rotor.tex, frozen.  `rotor.tex:710-716` (label `lem:one-circuit`):

  "For every integer $n\geq0$ such that $T(n)<\infty$, the walk traverses each
   directed edge at most once during the time interval $T(n)\leq t<T(n+1)$.
   If $T(n+1)<\infty$, then during this interval the walk departs from every
   vertex $x\in A_n$ exactly $\deg(x)$ times."

The paper cites FLP Lemmas 2.1 and 2.4 for this and gives no proof; the
external input `External.OneCircuit` is its hypothesis.  The
standing assumptions of Section 2 (`rotor.tex:678-680`) are the binders
`[Infinite V]` and `hG`.  "During `T(n) ≤ t < T(n+1)`" with `T(n+1) = ∞`
is the half-line, which the `ℕ∞` comparison expresses.
The `External.*` hypotheses are the cited results the paper's proof uses; each is
proved in this repository (`Rotor/Bridge/`, `Rotor/External/LSSProved.lean`), as
`ASSUMPTIONS.md` and `CORRESPONDENCE.md` record.
-/
module

public import Rotor.Traversal
public import Rotor.External.OneCircuit
public import Rotor.External.Abelian
public import Rotor.External.HolroydPropp
public import Rotor.Bridge.OneCircuit

@[expose] public section

/-!
# The one-circuit theorem

States the frozen certificate for Lemma 2.1 of `rotor.tex`: during the interval
`T(n) ≤ t < T(n+1)` the walk traverses each directed edge at most once, and if
`T(n+1) < ∞` then every vertex of `A_n` departs exactly `deg(x)` times during that
interval. The paper cites FLP Lemmas 2.1 and 2.4 without proof, so the statement is
discharged from the external hypothesis `External.OneCircuit` together with the
abelian property and the Holroyd-Propp results, via `Rotor.Bridge.oneCircuit_holds`.
-/

open Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

-- FROZEN-STATEMENT-BEGIN
theorem Rotor.Frozen.one_circuit (π : Mechanism G)
    [Infinite V] (hG : G.Connected) (ρ : Config G) (o : V) (n : ℕ) (hn : T π ρ o n < ⊤) :
    (∀ s t : ℕ, T π ρ o n ≤ (s : ℕ∞) → s < t → (t : ℕ∞) < T π ρ o (n + 1) →
        traversal π ρ o s ≠ traversal π ρ o t) ∧
    (T π ρ o (n + 1) < ⊤ → ∀ x ∈ A π ρ o n,
        departures π ρ o x (T π ρ o n).toNat (T π ρ o (n + 1)).toNat = G.degree x)
-- FROZEN-STATEMENT-END
:= Rotor.Bridge.oneCircuit_holds G π hG ρ o n hn
