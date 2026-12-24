/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.CharPoly
public import HopfCRNT.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4: Parameter-Rich Hopf Bifurcation & Explicit GMA Realization for `G1`

Certifies that along the explicit 1-parameter curve `g1HopfCurve s` (`s > 0`):
1. Every point is strictly positive and invertible with `-(reducedJacG1 (g1HopfCurve s)).det < 0`.
2. There is a unique `s* > 0` (with `5000 < s* < 10000`) where `Δ₄(s*) = 0`,
   strict transversality `deriv (fun s => hurwitzD4 (reducedJacG1 (g1HopfCurve s))) s* < 0`,
   and an explicit purely imaginary conjugate eigenvalue pair `±ω* i` (`ω* > 0`).
3. Strict spectral crossing across `s*`: at `s = 1`, all nonreal eigenvalues lie in the
   open left half-plane (`z.re < 0`); at `s = 10000`, there exists a nonreal eigenvalue
   in the open right half-plane (`z.re > 0 ∧ z.im ≠ 0`).
4. Explicit 8-species generalized mass-action (GMA) ODE realization `gmaRHS_G1 s`:
   vanishes at `unitState = (1, …, 1)`, preserves all three conservation laws
   `conservationMat.mulVec (gmaRHS_G1 s x) = 0`, and has exact partial-derivative Jacobian
   `stoichG1 * rateJacG1 (g1HopfCurve s)` at `unitState`.
-/

@[expose] public section

namespace HopfCRNT

open Complex Polynomial

/-! ## Closed-Form Hurwitz Polynomials Along `g1HopfCurve s` -/

lemma g1HopfCurve_pos {s : ℝ} (hs : 0 < s) : (g1HopfCurve s).Pos := by
  simp only [ParamsG1.Pos, g1HopfCurve]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hs, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma g1HopfCurve_coeffs (s : ℝ) :
    hurwitzC1 (reducedJacG1 (g1HopfCurve s)) = 49 ∧
    hurwitzC2 (reducedJacG1 (g1HopfCurve s)) = 808 ∧
    hurwitzC3 (reducedJacG1 (g1HopfCurve s)) = 5164 ∧
    hurwitzC4 (reducedJacG1 (g1HopfCurve s)) = 8982 - 100 * s ∧
    hurwitzC5 (reducedJacG1 (g1HopfCurve s)) = -11300 * s - 7860 ∧
    -(reducedJacG1 (g1HopfCurve s)).det = -11300 * s - 7860 := by
  have hc := reducedJacG1_coeffs (g1HopfCurve s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.1]; simp [g1C1, g1HopfCurve]; ring
  · rw [hc.2.1]; simp [g1C2, g1HopfCurve]; ring
  · rw [hc.2.2.1]; simp [g1C3, g1HopfCurve]; ring
  · rw [hc.2.2.2.1]; simp [g1C4, g1P4, g1N4, g1HopfCurve]; ring
  · rw [hc.2.2.2.2.1]; simp [g1C5, g1P5, g1N5, g1HopfCurve]; ring
  · rw [hc.2.2.2.2.2]; simp [g1C5, g1P5, g1N5, g1HopfCurve]; ring

lemma g1HopfCurve_D4 (s : ℝ) :
    hurwitzD4 (reducedJacG1 (g1HopfCurve s)) =
      -40960000 * s ^ 2 + 290828673600 * s + 1614839384700 := by
  have hc := g1HopfCurve_coeffs s
  simp only [hurwitzD4, hurwitzD3, hurwitzB1, hurwitzD2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.1]
  ring

lemma g1HopfCurve_aeval (s : ℝ) (z : ℂ) :
    Polynomial.aeval z (reducedJacG1 (g1HopfCurve s)).charpoly =
      z ^ 5 + (49 : ℂ) * z ^ 4 + (808 : ℂ) * z ^ 3 + (5164 : ℂ) * z ^ 2 +
      ((8982 - 100 * s : ℝ) : ℂ) * z + ((-11300 * s - 7860 : ℝ) : ℂ) := by
  have hc := reducedJacG1_coeffs (g1HopfCurve s)
  have hv := g1HopfCurve_coeffs s
  rw [reducedJacG1_aeval]
  have e1 : g1C1 (g1HopfCurve s) = 49 := by rw [← hc.1, hv.1]
  have e2 : g1C2 (g1HopfCurve s) = 808 := by rw [← hc.2.1, hv.2.1]
  have e3 : g1C3 (g1HopfCurve s) = 5164 := by rw [← hc.2.2.1, hv.2.2.1]
  have e4 : g1C4 (g1HopfCurve s) = 8982 - 100 * s := by rw [← hc.2.2.2.1, hv.2.2.2.1]
  have e5 : g1C5 (g1HopfCurve s) = -11300 * s - 7860 := by rw [← hc.2.2.2.2.1, hv.2.2.2.2.1]
  rw [e1, e2, e3, e4, e5]
  norm_num

/-! ## Unique Transverse Hopf Point `s* ∈ (5000, 10000)` and Purely Imaginary Eigenvalues -/

noncomputable def hopfDisc : ℝ := 84845892672724584960000

noncomputable def hopfSStar : ℝ := (290828673600 + Real.sqrt hopfDisc) / 81920000

lemma hopfSStar_bounds : 5000 < hopfSStar ∧ hopfSStar < 10000 := by
  have hlo : (118771326400 : ℝ) < Real.sqrt hopfDisc := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [hopfDisc]
  have hhi : Real.sqrt hopfDisc < (528371326400 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num [hopfDisc]
  constructor <;> dsimp only [hopfSStar] <;> linarith

lemma hopfSStar_D4_zero : hurwitzD4 (reducedJacG1 (g1HopfCurve hopfSStar)) = 0 := by
  rw [g1HopfCurve_D4]
  have hsq : (Real.sqrt hopfDisc) ^ 2 = hopfDisc := Real.sq_sqrt (by norm_num [hopfDisc])
  dsimp only [hopfSStar]
  have hD : hopfDisc = 84845892672724584960000 := rfl
  linear_combination -(1 / 163840000 : ℝ) * hsq - (1 / 163840000 : ℝ) * hD

lemma hopfSStar_unique {s : ℝ} (hs : 0 < s)
    (h0 : hurwitzD4 (reducedJacG1 (g1HopfCurve s)) = 0) : s = hopfSStar := by
  rw [g1HopfCurve_D4] at h0
  have hsq : (81920000 * s - 290828673600) ^ 2 = hopfDisc := by
    dsimp only [hopfDisc]; linear_combination -163840000 * h0
  have hsqrt_sq : (Real.sqrt hopfDisc) ^ 2 = hopfDisc := Real.sq_sqrt (by norm_num [hopfDisc])
  have hdiff : (81920000 * s - 290828673600 - Real.sqrt hopfDisc) *
      (81920000 * s - 290828673600 + Real.sqrt hopfDisc) = 0 := by
    linear_combination hsq - hsqrt_sq
  rcases mul_eq_zero.mp hdiff with hpos | hneg
  · dsimp only [hopfSStar]; linarith
  · exfalso
    have hgt : (290828673600 : ℝ) < Real.sqrt hopfDisc := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num [hopfDisc]
    linarith

lemma hopfSStar_transversal :
    deriv (fun s => hurwitzD4 (reducedJacG1 (g1HopfCurve s))) hopfSStar < 0 := by
  have hfun : (fun s => hurwitzD4 (reducedJacG1 (g1HopfCurve s))) =
      (fun s => -40960000 * s ^ 2 + 290828673600 * s + 1614839384700) := by
    ext s; exact g1HopfCurve_D4 s
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * hopfSStar) hopfSStar := by
    simpa using hasDerivAt_pow 2 hopfSStar
  have hd2 : HasDerivAt (fun s : ℝ => -40960000 * s ^ 2) (-40960000 * (2 * hopfSStar)) hopfSStar :=
    hd1.const_mul (-40960000)
  have hd3 : HasDerivAt (fun s : ℝ => 290828673600 * s) (290828673600 * 1) hopfSStar :=
    (hasDerivAt_id hopfSStar).const_mul 290828673600
  have hd : HasDerivAt (fun s : ℝ => -40960000 * s ^ 2 + 290828673600 * s + 1614839384700)
      (-40960000 * (2 * hopfSStar) + 290828673600 * 1 + 0) hopfSStar :=
    (hd2.add hd3).add (hasDerivAt_const hopfSStar 1614839384700)
  rw [hd.deriv]
  have hval : -40960000 * (2 * hopfSStar) + 290828673600 * 1 + 0 = -Real.sqrt hopfDisc := by
    dsimp only [hopfSStar]; ring
  rw [hval]
  have hpos : 0 < Real.sqrt hopfDisc := Real.sqrt_pos.mpr (by norm_num [hopfDisc])
  linarith

lemma hopfSStar_pure_imag_eigenvalues :
    ∃ ω : ℝ, 0 < ω ∧
      Polynomial.aeval ((ω : ℂ) * I) (reducedJacG1 (g1HopfCurve hopfSStar)).charpoly = 0 ∧
      Polynomial.aeval (((-ω : ℝ) : ℂ) * I) (reducedJacG1 (g1HopfCurve hopfSStar)).charpoly = 0 := by
  have hs_pos : 0 < hopfSStar := by linarith [hopfSStar_bounds.1]
  let w2 : ℝ := (6400 * hopfSStar + 447978) / 34428
  have hw2_pos : 0 < w2 := by dsimp only [w2]; linarith
  let ω : ℝ := Real.sqrt w2
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hw2_pos
  have hω_sq : ω ^ 2 = w2 := Real.sq_sqrt (le_of_lt hw2_pos)
  have hD4 := hopfSStar_D4_zero
  rw [g1HopfCurve_D4] at hD4
  have hre_id : 49 * w2 ^ 2 - 5164 * w2 + (-11300 * hopfSStar - 7860) = 0 := by
    dsimp only [w2]
    linear_combination -(49 / 1185287184 : ℝ) * hD4
  have him_id : w2 ^ 2 - 808 * w2 + (8982 - 100 * hopfSStar) = 0 := by
    dsimp only [w2]
    linear_combination -(1 / 1185287184 : ℝ) * hD4
  have heval_pm : ∀ (σ : ℝ), σ ^ 2 = w2 →
      Polynomial.aeval ((σ : ℂ) * I) (reducedJacG1 (g1HopfCurve hopfSStar)).charpoly = 0 := by
    intro σ hσ
    rw [g1HopfCurve_aeval]
    apply Complex.ext
    · simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      have h4 : σ ^ 4 = w2 ^ 2 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ]
      linear_combination hre_id + 49 * h4 - 5164 * hσ
    · simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      have h5 : σ ^ 5 = σ * w2 ^ 2 := by rw [show σ ^ 5 = σ * (σ ^ 2) ^ 2 by ring, hσ]
      have h3 : σ ^ 3 = σ * w2 := by rw [show σ ^ 3 = σ * σ ^ 2 by ring, hσ]
      linear_combination σ * him_id + h5 - 808 * h3
  exact ⟨ω, hω_pos, heval_pm ω hω_sq, heval_pm (-ω) (by ring_nf; exact hω_sq)⟩

/-! ## Strict Spectral Crossing Across `s*`: `s = 1` vs. `s = 10000` -/

/-- At `s = 1`, `reducedJacG1 (g1HopfCurve 1)` has one positive real eigenvalue `r₀ ∈ (1.18, 1.19)`
and all four remaining eigenvalues (in particular every nonreal eigenvalue) in `{z | z.re < 0}`. -/
theorem g1HopfCurve_s1_nonreal_lhp :
    ∀ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 1)).charpoly = 0 →
      z.im ≠ 0 → z.re < 0 := by
  let f : ℝ → ℝ := fun t => t ^ 5 + 49 * t ^ 4 + 808 * t ^ 3 + 5164 * t ^ 2 + 8882 * t - 19160
  have hcont : ContinuousOn f (Set.Icc (118 / 100 : ℝ) (119 / 100)) := by fun_prop
  have hf_lo : f (118 / 100) ≤ 0 := by dsimp only [f]; norm_num
  have hf_hi : 0 ≤ f (119 / 100) := by dsimp only [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (118 / 100)) (f (119 / 100)) := ⟨hf_lo, hf_hi⟩
  obtain ⟨r0, ⟨hr0_lo, hr0_hi⟩, hr0_zero⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  -- Deflate P1(z) = (z - r0) * (z^4 + q1*z^3 + q2*z^2 + q3*z + q4)
  set q1 : ℝ := 49 + r0
  set q2 : ℝ := 808 + q1 * r0
  set q3 : ℝ := 5164 + q2 * r0
  set q4 : ℝ := 8882 + q3 * r0
  have hq4_rem : q4 * r0 = 19160 := by
    simp only [q4, q3, q2, q1]
    dsimp only [f] at hr0_zero
    linarith
  have hq1_pos : 0 < q1 := by dsimp only [q1]; linarith
  have hq2_lo : 867 < q2 := by simp only [q2, q1]; nlinarith
  have hq2_hi : q2 < 868 := by simp only [q2, q1]; nlinarith
  have hq3_lo : 6187 < q3 := by simp only [q3]; nlinarith
  have hq3_hi : q3 < 6197 := by simp only [q3]; nlinarith
  have hq4_pos : 0 < q4 := by nlinarith
  have hq4_hi : q4 < 16260 := by simp only [q4]; nlinarith
  have hd2_lo : 37300 < q1 * q2 - q3 := by dsimp only [q1]; nlinarith
  have hd2_pos : 0 < q1 * q2 - q3 := by linarith
  have hq1_hi : q1 < 51 := by dsimp only [q1]; linarith
  have hd3_pos : 0 < q3 * (q1 * q2 - q3) - q1 ^ 2 * q4 := by
    have h1 : 6187 * 37300 < q3 * (q1 * q2 - q3) := by nlinarith
    have h2 : q1 ^ 2 * q4 < 51 ^ 2 * 16260 := by nlinarith
    linarith
  intro z hz hzim
  rw [g1HopfCurve_aeval] at hz
  have hfac : (z - (r0 : ℂ)) * (z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 +
      (q3 : ℂ) * z + (q4 : ℂ)) = 0 := by
    have hremC : (q4 : ℂ) * (r0 : ℂ) = (19160 : ℂ) := by exact_mod_cast hq4_rem
    have hq1C : (q1 : ℂ) = 49 + (r0 : ℂ) := by exact_mod_cast (rfl : q1 = 49 + r0)
    have hq2C : (q2 : ℂ) = 808 + (q1 : ℂ) * (r0 : ℂ) := by exact_mod_cast (rfl : q2 = 808 + q1 * r0)
    have hq3C : (q3 : ℂ) = 5164 + (q2 : ℂ) * (r0 : ℂ) := by exact_mod_cast (rfl : q3 = 5164 + q2 * r0)
    have hq4C : (q4 : ℂ) = 8882 + (q3 : ℂ) * (r0 : ℂ) := by exact_mod_cast (rfl : q4 = 8882 + q3 * r0)
    have hhz : z ^ 5 + 49 * z ^ 4 + 808 * z ^ 3 + 5164 * z ^ 2 + 8882 * z - 19160 = 0 := by
      have e4 : ((8982 - 100 * (1 : ℝ) : ℝ) : ℂ) = (8882 : ℂ) := by norm_num
      have e5 : ((-11300 * (1 : ℝ) - 7860 : ℝ) : ℂ) = (-19160 : ℂ) := by norm_num
      rw [e4, e5] at hz
      linear_combination hz
    linear_combination hhz + z ^ 4 * hq1C + z ^ 3 * hq2C + z ^ 2 * hq3C + z * hq4C - hremC
  have hne : z - (r0 : ℂ) ≠ 0 := by
    intro h0
    have hzeq : z = (r0 : ℂ) := sub_eq_zero.mp h0
    apply hzim
    rw [hzeq]; simp
  have hQ0 : z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hne
  exact degree4_routh_hurwitz q1 q2 q3 q4 hq1_pos hd2_pos hd3_pos hq4_pos z hQ0

/-- At `s = 10000`, `reducedJacG1 (g1HopfCurve 10000)` admits a nonreal eigenvalue
strictly in the open right half-plane (`z.re > 0 ∧ z.im ≠ 0`). -/
theorem g1HopfCurve_s10000_exists_rhp_nonreal :
    ∃ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 10000)).charpoly = 0 ∧
      0 < z.re ∧ z.im ≠ 0 := by
  let f : ℝ → ℝ := fun t => t ^ 5 + 49 * t ^ 4 + 808 * t ^ 3 + 5164 * t ^ 2 - 991018 * t - 113007860
  have hcont : ContinuousOn f (Set.Icc (338 / 10 : ℝ) (339 / 10)) := by fun_prop
  have hf_lo : f (338 / 10) ≤ 0 := by dsimp only [f]; norm_num
  have hf_hi : 0 ≤ f (339 / 10) := by dsimp only [f]; norm_num
  obtain ⟨r1, ⟨hr1_lo, hr1_hi⟩, hr1_zero⟩ :=
    intermediate_value_Icc (by norm_num) hcont ⟨hf_lo, hf_hi⟩
  set q1 : ℝ := 49 + r1
  set q2 : ℝ := 808 + q1 * r1
  set q3 : ℝ := 5164 + q2 * r1
  set q4 : ℝ := -991018 + q3 * r1
  have hq4_rem : q4 * r1 = 113007860 := by
    simp only [q4, q3, q2, q1]
    dsimp only [f] at hr1_zero
    linarith
  have hq1_lo : 828 / 10 ≤ q1 := by dsimp only [q1]; linarith
  have hq1_hi : q1 ≤ 829 / 10 := by dsimp only [q1]; linarith
  have hq2_lo : 3606 < q2 := by simp only [q2, q1]; nlinarith
  have hq2_hi : q2 < 3619 := by simp only [q2, q1]; nlinarith
  have hq3_lo : 127000 < q3 := by simp only [q3]; nlinarith
  have hq3_hi : q3 < 127900 := by simp only [q3]; nlinarith
  have hq4_lo : 3300000 < q4 := by nlinarith
  -- 1. Certify Q2(t) > 0 for all t ∈ ℝ using the 2-square decomposition (b = 0):
  --    Q2(t) = (t^2 + (q1/2)*t)^2 + A*(t + q3/(2*A))^2 + (4*A*q4 - q3^2)/(4*A)
  have hA_lo : (1880 : ℝ) < q2 - q1 ^ 2 / 4 := by nlinarith
  have hA_pos : 0 < q2 - q1 ^ 2 / 4 := by linarith
  have hdisc_pos : 0 < 4 * (q2 - q1 ^ 2 / 4) * q4 - q3 ^ 2 := by nlinarith
  have hnoreal : ∀ t : ℝ, 0 < t ^ 4 + q1 * t ^ 3 + q2 * t ^ 2 + q3 * t + q4 := by
    intro t
    set A : ℝ := q2 - q1 ^ 2 / 4
    have hA_ne : A ≠ 0 := ne_of_gt hA_pos
    have hid : t ^ 4 + q1 * t ^ 3 + q2 * t ^ 2 + q3 * t + q4 =
        (t ^ 2 + q1 / 2 * t) ^ 2 + A * (t + q3 / (2 * A)) ^ 2 + (4 * A * q4 - q3 ^ 2) / (4 * A) := by
      field_simp [hA_ne]
      simp only [A]
      ring
    rw [hid]
    have hs1 : 0 ≤ (t ^ 2 + q1 / 2 * t) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ A * (t + q3 / (2 * A)) ^ 2 := mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
    have hs3 : 0 < (4 * A * q4 - q3 ^ 2) / (4 * A) := div_pos hdisc_pos (by linarith)
    linarith
  -- 2. Certify negative degree-4 Hurwitz determinant d3 = q1*q2*q3 - q3^2 - q1^2*q4 < 0
  have hd3_neg : q1 * q2 * q3 - q3 ^ 2 - q1 ^ 2 * q4 < 0 := by
    have hq1q2_hi : q1 * q2 < 300020 := by nlinarith
    have hterm1 : q1 * q2 * q3 < 300020 * 127900 := by nlinarith
    have hterm2 : 127000 ^ 2 < q3 ^ 2 := by nlinarith
    have hterm3 : (828 / 10 : ℝ) ^ 2 * 3300000 < q1 ^ 2 * q4 := by nlinarith
    linarith
  obtain ⟨z, hzQ, hzre, hzim⟩ := degree4_no_real_roots_neg_d3_exists_rhp_nonreal q1 q2 q3 q4 hnoreal hd3_neg
  refine ⟨z, ?_, hzre, hzim⟩
  rw [g1HopfCurve_aeval]
  have hremC : (q4 : ℂ) * (r1 : ℂ) = (113007860 : ℂ) := by exact_mod_cast hq4_rem
  have hq1C : (q1 : ℂ) = 49 + (r1 : ℂ) := by exact_mod_cast (rfl : q1 = 49 + r1)
  have hq2C : (q2 : ℂ) = 808 + (q1 : ℂ) * (r1 : ℂ) := by exact_mod_cast (rfl : q2 = 808 + q1 * r1)
  have hq3C : (q3 : ℂ) = 5164 + (q2 : ℂ) * (r1 : ℂ) := by exact_mod_cast (rfl : q3 = 5164 + q2 * r1)
  have hq4C : (q4 : ℂ) = (-991018 : ℂ) + (q3 : ℂ) * (r1 : ℂ) := by
    have h : q4 = (-991018 : ℝ) + q3 * r1 := rfl
    simpa using congrArg (algebraMap ℝ ℂ) h
  have hfac : z ^ 5 + 49 * z ^ 4 + 808 * z ^ 3 + 5164 * z ^ 2 +
      ((8982 - 100 * (10000 : ℝ) : ℝ) : ℂ) * z + ((-11300 * (10000 : ℝ) - 7860 : ℝ) : ℂ) =
      (z - (r1 : ℂ)) * (z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ)) := by
    have c4e : ((8982 - 100 * (10000 : ℝ) : ℝ) : ℂ) = (-991018 : ℂ) := by norm_num
    have c5e : ((-11300 * (10000 : ℝ) - 7860 : ℝ) : ℂ) = (-113007860 : ℂ) := by norm_num
    rw [c4e, c5e]
    linear_combination -z ^ 4 * hq1C - z ^ 3 * hq2C - z ^ 2 * hq3C - z * hq4C + hremC
  rw [hfac, hzQ, mul_zero]

/-! ## Explicit 8-Species Generalized Mass-Action (GMA) ODE Realization -/

lemma gmaRHS_G1_steady_state (s : ℝ) : gmaRHS_G1 s unitState = 0 := by
  ext i
  fin_cases i <;>
    simp [gmaRHS_G1, stoichG1, gmaFluxG1, unitState, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

lemma gmaRHS_G1_conservation (s : ℝ) (x : Fin 8 → ℝ) :
    conservationMat.mulVec (gmaRHS_G1 s x) = 0 := by
  simp only [gmaRHS_G1, Matrix.mulVec_mulVec, conservation_stoichG1, Matrix.zero_mulVec]

private lemma hasDerivAt_rpow_at_one (α : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ α) α 1 := by
  have h := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α) (Or.inl one_ne_zero)
  simpa using h

private lemma hasDerivAt_mul_rpow_const (c α : ℝ) :
    HasDerivAt (fun t : ℝ => c * t ^ α) (c * α) 1 :=
  (hasDerivAt_rpow_at_one α).const_mul c

lemma gmaFluxG1_partial_deriv (s : ℝ) (r : Fin 10) (j : Fin 8) :
    HasDerivAt (fun t : ℝ => gmaFluxG1 s (Function.update unitState j t) r)
      (rateJacG1 (g1HopfCurve s) r j) 1 := by
  fin_cases r <;> fin_cases j <;>
    (dsimp [gmaFluxG1, rateJacG1, g1HopfCurve, unitState, Function.update]
     try simp only [Real.one_rpow, mul_one, one_mul])
  all_goals
    first
    | exact hasDerivAt_const 1 _
    | exact hasDerivAt_rpow_at_one _
    | (refine (hasDerivAt_mul_rpow_const 2 5).congr_deriv (by norm_num))
    | (refine (hasDerivAt_mul_rpow_const 2 ((1 : ℝ) / 2)).congr_deriv (by norm_num))

/-- Every partial derivative `∂(gmaRHS_G1 s)_i / ∂x_j` at `unitState = (1, …, 1)` equals
the `(i, j)` entry of the full `8 × 8` Jacobian `stoichG1 * rateJacG1 (g1HopfCurve s)`
(whose stoichiometric reduction is `reducedJacG1 (g1HopfCurve s)`). -/
theorem gmaRHS_G1_jacobian_at_unitState (s : ℝ) (i j : Fin 8) :
    HasDerivAt (fun t : ℝ => gmaRHS_G1 s (Function.update unitState j t) i)
      ((stoichG1 * rateJacG1 (g1HopfCurve s)) i j) 1 := by
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ r : Fin 10, stoichG1 i r * gmaFluxG1 s (Function.update unitState j t) r)
      (∑ r : Fin 10, stoichG1 i r * rateJacG1 (g1HopfCurve s) r j) 1 := by
    exact HasDerivAt.fun_sum fun r _ => (gmaFluxG1_partial_deriv s r j).const_mul (stoichG1 i r)
  simpa [gmaRHS_G1, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hsum

/-- **Complete proof of Flagship Theorem 4 (`G1` parameter-rich Hopf bifurcation and GMA realization).** -/
theorem g1_parameter_rich_hopf_bifurcation_and_gma_realization_proof :
    (∀ s : ℝ, 0 < s → (g1HopfCurve s).Pos ∧ -(reducedJacG1 (g1HopfCurve s)).det < 0) ∧
    (∃! sStar : ℝ, 0 < sStar ∧ hurwitzD4 (reducedJacG1 (g1HopfCurve sStar)) = 0) ∧
    (∃ sStar : ℝ, 5000 < sStar ∧ sStar < 10000 ∧
      hurwitzD4 (reducedJacG1 (g1HopfCurve sStar)) = 0 ∧
      deriv (fun s => hurwitzD4 (reducedJacG1 (g1HopfCurve s))) sStar < 0 ∧
      ∃ ω : ℝ, 0 < ω ∧
        Polynomial.aeval ((ω : ℂ) * I) (reducedJacG1 (g1HopfCurve sStar)).charpoly = 0 ∧
        Polynomial.aeval (((-ω : ℝ) : ℂ) * I) (reducedJacG1 (g1HopfCurve sStar)).charpoly = 0) ∧
    (∀ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 1)).charpoly = 0 →
      z.im ≠ 0 → z.re < 0) ∧
    (∃ z : ℂ, Polynomial.aeval z (reducedJacG1 (g1HopfCurve 10000)).charpoly = 0 ∧
      0 < z.re ∧ z.im ≠ 0) ∧
    (∀ s : ℝ, gmaRHS_G1 s unitState = 0 ∧
      (∀ x : Fin 8 → ℝ, conservationMat.mulVec (gmaRHS_G1 s x) = 0) ∧
      (∀ i j : Fin 8, HasDerivAt (fun t : ℝ => gmaRHS_G1 s (Function.update unitState j t) i)
        ((stoichG1 * rateJacG1 (g1HopfCurve s)) i j) 1)) := by
  refine ⟨?_, ?_, ?_, g1HopfCurve_s1_nonreal_lhp, g1HopfCurve_s10000_exists_rhp_nonreal, ?_⟩
  · intro s hs
    refine ⟨g1HopfCurve_pos hs, ?_⟩
    rw [(g1HopfCurve_coeffs s).2.2.2.2.2]
    linarith
  · refine ⟨hopfSStar, ⟨by linarith [hopfSStar_bounds.1], hopfSStar_D4_zero⟩, ?_⟩
    intro s ⟨hs, h0⟩
    exact hopfSStar_unique hs h0
  · exact ⟨hopfSStar, hopfSStar_bounds.1, hopfSStar_bounds.2, hopfSStar_D4_zero,
      hopfSStar_transversal, hopfSStar_pure_imag_eigenvalues⟩
  · intro s
    exact ⟨gmaRHS_G1_steady_state s, gmaRHS_G1_conservation s, gmaRHS_G1_jacobian_at_unitState s⟩

end HopfCRNT
