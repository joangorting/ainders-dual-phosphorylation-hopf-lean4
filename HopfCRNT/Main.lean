/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.CertG1
public import HopfCRNT.CertG2
public import HopfCRNT.HopfWitness

/-!
# Main Entrypoint Re-Exporting the Four Flagship Theorems

Aggregates the formally verified proofs of:
1. `g2_parameter_rich_no_hopf_and_hurwitz_proof` (`HopfCRNT.CertG2`)
2. `g1_parameter_rich_hurwitz_on_positive_det_proof` (`HopfCRNT.CertG1`)
3. `g1_mass_action_no_hopf_proof` (`HopfCRNT.CertG1`)
4. `g1_parameter_rich_hopf_bifurcation_and_gma_realization_proof` (`HopfCRNT.HopfWitness`)
-/
