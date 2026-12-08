module

public import Rotor.Frozen.Unconditional.BlockLivePaths
public import Rotor.Frozen.Unconditional.MainSquareUnconditional
public import Rotor.Frozen.Unconditional.MainDegreeThreeUnconditional
public import Rotor.Frozen.Unconditional.PerturbationsSquareUnconditional
public import Rotor.Frozen.Unconditional.PerturbationsDegreeThreeUnconditional
public import Rotor.MainTheoremsUnconditional
public import Rotor.Support.CircuitDomainIterate
public import Rotor.Support.CircuitIterateDomain
public import Rotor.Support.PassageDomain

@[expose] public section

/-!
# Axioms audit

Building this module prints the axiom dependencies of the five main theorems
of `Rotor/MainTheorems.lean`.  Each must report exactly the three standard
foundational axioms of Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

The unconditional forms use the proved domination theorem. The audit also covers circuit
ranges at finite completion times, the circuit map on its terminating domain, and their
relation in Proposition 2.4, including the iterates from the starting vertex.

This file is not imported by the library root; the report runs when it is built
explicitly (`lake build Rotor.Meta.AxiomsAudit`), as continuous integration
does on every push.
-/

#print axioms Rotor.main_square
#print axioms Rotor.main_degree_three
#print axioms Rotor.perturbations_square
#print axioms Rotor.perturbations_degree_three
#print axioms Rotor.pendant_counterexample

#print axioms Rotor.External.lss_holds
#print axioms Rotor.main_square_unconditional
#print axioms Rotor.main_degree_three_unconditional
#print axioms Rotor.perturbations_square_unconditional
#print axioms Rotor.perturbations_degree_three_unconditional

#print axioms Rotor.Frozen.block_live_paths_unconditional
#print axioms Rotor.Frozen.main_square_unconditional
#print axioms Rotor.Frozen.main_degree_three_unconditional
#print axioms Rotor.Frozen.perturbations_square_unconditional
#print axioms Rotor.Frozen.perturbations_degree_three_unconditional

#print axioms Rotor.circuitMap
#print axioms Rotor.circuitMap_eq_Φ
#print axioms Rotor.circuitMap_eq_union_toFinset
#print axioms Rotor.isComplete_of_eq_outside
#print axioms Rotor.terminates_of_eq_outside
#print axioms Rotor.circuitMap_eq_of_eq_outside
#print axioms Rotor.circuitRange
#print axioms Rotor.circuitRange_eq_A
#print axioms Rotor.circuitRange_exists_least
#print axioms Rotor.T_zero_lt_top
#print axioms Rotor.circuitRange_zero
#print axioms Rotor.circuitRange_succ_eq_circuitMap
#print axioms Rotor.circuitMapIterate
#print axioms Rotor.circuitMapIterate_zero
#print axioms Rotor.circuitMapIterate_succ
#print axioms Rotor.circuitRange_eq_circuitMapIterate
#print axioms Rotor.iteratesDefined_of_allTerminate
#print axioms Rotor.isLeast_circuitMapIterate
#print axioms Rotor.passage_circuitRange
#print axioms Rotor.decreasing_positions_circuitMapIterate
