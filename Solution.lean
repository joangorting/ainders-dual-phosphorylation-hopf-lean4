/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.Defs
import HopfCRNT.Main

@[expose] public section

namespace HopfCRNT

theorem g2_parameter_rich_no_hopf_and_hurwitz (p : ParamsG2) (hp : p.Pos) :
    0 < hurwitzD2 (reducedJacG2 p) ∧
    0 < hurwitzD3 (reducedJacG2 p) ∧
    0 < hurwitzD4 (reducedJacG2 p) ∧
    HasNoPureImagEigenvalue (reducedJacG2 p) ∧
    (0 < -(reducedJacG2 p).det → IsHurwitzStable (reducedJacG2 p)) :=
  g2_parameter_rich_no_hopf_and_hurwitz_proof p hp

theorem g1_parameter_rich_hurwitz_on_positive_det (p : ParamsG1) (hp : p.Pos)
    (hdet : 0 < -(reducedJacG1 p).det) :
    0 < hurwitzD2 (reducedJacG1 p) ∧
    0 < hurwitzD3 (reducedJacG1 p) ∧
    0 < hurwitzD4 (reducedJacG1 p) ∧
    IsHurwitzStable (reducedJacG1 p) :=
  g1_parameter_rich_hurwitz_on_positive_det_proof p hp hdet

theorem g1_mass_action_no_hopf (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ)
    (hκ : ∀ i, 0 < κ i) (hx : ∀ j, 0 < x j) (hss : massActionRHS_G1 κ x = 0) :
    let p := massActionParamsG1 κ x
    p.Pos ∧ 0 < hurwitzD3 (reducedJacG1 p) ∧ HasNoPureImagEigenvalue (reducedJacG1 p) :=
  g1_mass_action_no_hopf_proof κ x hκ hx hss

theorem g1_parameter_rich_hopf_bifurcation_and_gma_realization :
    (∀ s : ℝ, 0 < s → (g1HopfCurve s).Pos ∧ -(reducedJacG1 (g1HopfCurve s)).det < 0) ∧
    (∃! sStar : ℝ, 0 < sStar ∧ hurwitzD4 (reducedJacG1 (g1HopfCurve sStar)) = 0) ∧
    (∃ sStar : ℝ, 5000 < sStar ∧ sStar < 10000 ∧
      hurwitzD4 (reducedJacG1 (g1HopfCurve sStar)) = 0 ∧
      deriv (fun s => hurwitzD4 (reducedJacG1 (g1HopfCurve s))) sStar < 0 ∧
      ∃ ω : ℝ, 0 < ω ∧
        Polynomial.aeval ((ω : ℂ) * Complex.I) (reducedJacG1 (g1HopfCurve sStar)).charpoly = 0 ∧
        Polynomial.aeval (((-ω : ℝ) : ℂ) * Complex.I) (reducedJacG1 (g1HopfCurve sStar)).charpoly = 0) ∧
    (∀ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 1)).charpoly = 0 →
      z.im ≠ 0 → z.re < 0) ∧
    (∃ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 10000)).charpoly = 0 ∧
      0 < z.re ∧ z.im ≠ 0) ∧
    (∀ s : ℝ, gmaRHS_G1 s unitState = 0 ∧
      (∀ x : Fin 8 → ℝ, conservationMat.mulVec (gmaRHS_G1 s x) = 0) ∧
      (∀ i j : Fin 8, HasDerivAt (fun t : ℝ => gmaRHS_G1 s (Function.update unitState j t) i)
        ((stoichG1 * rateJacG1 (g1HopfCurve s)) i j) 1)) :=
  g1_parameter_rich_hopf_bifurcation_and_gma_realization_proof

end HopfCRNT
