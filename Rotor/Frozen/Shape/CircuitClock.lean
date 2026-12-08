/-
Proposition 3.4 of rotor.tex, frozen.  `rotor.tex:1167-1195` (label `prop:circuit-clock`):

  "Suppose $T(n)<\infty$ for every $n$ for a rotor walk on a connected locally
   finite graph.  Then, for every integer $n\geq0$,
   $\sum_{x\in A_n}\deg(x)\leq T(n+1)-T(n)\leq\sum_{x\in A_{n+1}}\deg(x)$.
   Suppose that, for some $\alpha,\beta>0$, $|A_n|=\alpha n^2+o(n^2)$ and
   $\sum_{x\in A_n}\deg(x)=\beta n^2+o(n^2)$.  Then
   $T(n)=\frac\beta3n^3+o(n^3)$ and $\lim_{t\to\infty}|R_t|/t^{2/3}
   =\alpha(3/\beta)^{2/3}$.  If $n^{-1}A_n\to B$ in Hausdorff distance for a
   compact set $B$, then $t^{-1/3}R_t\to(3/\beta)^{1/3}B$ in Hausdorff
   distance."

Deterministic; `emb` is any drawing of the vertices in the plane.  Three
sentences of conclusions, three conjuncts; the `o(·)` statements are limits
of ratios.  The graph is connected and locally finite, finite or infinite, as
the paper says.  The proof uses `lem:one-circuit`, hence the external input
`hFLP`.
The `External.*` hypotheses are the cited results the paper's proof uses; each is
proved in this repository (`Rotor/Bridge/`, `Rotor/External/LSSProved.lean`), as
`ASSUMPTIONS.md` and `CORRESPONDENCE.md` record.
-/
module

public import Rotor.Events
public import Rotor.External.OneCircuit
public import Rotor.External.Abelian
public import Rotor.External.HolroydPropp
public import Rotor.External.Kingman
public import Rotor.External.LSS
public import Rotor.Bridge.OneCircuit
public import Rotor.Support.CircuitClock

@[expose] public section

/-!
# The circuit-time growth rate and the shape of the range

This file states the frozen paper result `circuit_clock`, pinning the circuit times `T(n)`
between the total degree of two consecutive circuit sets and deriving, from a quadratic growth
hypothesis on those sets, the cubic growth rate of `T(n)`, the `2/3` growth exponent of the range
`R_t`, and the Hausdorff convergence of the rescaled range to a rescaling of the limit shape of
the circuit sets. The proof assembles this from `Rotor.Support.CircuitClock` together with the
externally cited result bridged through `Rotor.Bridge.OneCircuit`.
-/

open Rotor MeasureTheory Filter Topology
open scoped Pointwise

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

-- FROZEN-STATEMENT-BEGIN
theorem Rotor.Frozen.circuit_clock (π : Mechanism G)
    (hG : G.Connected) (ρ : Config G) (o : V) (hT : ∀ n : ℕ, T π ρ o n < ⊤) :
    (∀ n : ℕ, ∑ x ∈ A π ρ o n, G.degree x ≤ (T π ρ o (n + 1)).toNat - (T π ρ o n).toNat ∧
      (T π ρ o (n + 1)).toNat - (T π ρ o n).toNat ≤ ∑ x ∈ A π ρ o (n + 1), G.degree x) ∧
    (∀ α β : ℝ, 0 < α → 0 < β →
      Tendsto (fun n : ℕ => ((A π ρ o n).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 α) →
      Tendsto (fun n : ℕ => ((∑ x ∈ A π ρ o n, G.degree x : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) →
      Tendsto (fun n : ℕ => (((T π ρ o n).toNat : ℕ) : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 (β / 3)) ∧
      Tendsto (fun t : ℕ => ((R π ρ o t).card : ℝ) / (t : ℝ) ^ (2 / 3 : ℝ)) atTop
        (𝓝 (α * (3 / β) ^ (2 / 3 : ℝ)))) ∧
    (∀ α β : ℝ, 0 < α → 0 < β →
      Tendsto (fun n : ℕ => ((A π ρ o n).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 α) →
      Tendsto (fun n : ℕ => ((∑ x ∈ A π ρ o n, G.degree x : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) →
      ∀ (emb : V → Plane) (B : Set Plane), IsCompact B →
      Tendsto (fun n : ℕ => Metric.hausdorffDist ((n : ℝ)⁻¹ • (emb '' (A π ρ o n : Set V))) B)
        atTop (𝓝 0) →
      Tendsto (fun t : ℕ => Metric.hausdorffDist
        (((t : ℝ) ^ (-(1 / 3 : ℝ))) • (emb '' (R π ρ o t : Set V))) (((3 / β) ^ (1 / 3 : ℝ)) • B))
        atTop (𝓝 0))
-- FROZEN-STATEMENT-END
:= circuit_clock_proof π ρ o (Rotor.Bridge.oneCircuit_holds G) hG hT
