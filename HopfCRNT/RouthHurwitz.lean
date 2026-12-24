/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Routh–Hurwitz and Purely-Imaginary-Root Theorems (Degrees 4 and 5)

Self-contained algebraic proofs using Schwarz–Lyapunov diagonal Lyapunov matrices
and real-quadratic factorization:
1. `degree5_routh_hurwitz`: `c₁, Δ₂, Δ₃, Δ₄, c₅ > 0 →` every complex root has `re < 0`.
2. `degree4_routh_hurwitz`: `q₁, d₂, d₃, q₄ > 0 →` every complex root has `re < 0`.
3. `degree5_pure_imag_identities`: any nonzero purely imaginary root `iω` satisfies
   `Δ₄ = 0` and `Δ₃ * ω² = c₅ * Δ₂`.
4. `degree4_no_real_roots_neg_d3_exists_rhp_nonreal`: a monic real quartic with no real
   roots and `q₁ q₂ q₃ - q₃² - q₁² q₄ < 0` has a complex root with `z.re > 0` and `z.im ≠ 0`.
-/

@[expose] public section

namespace HopfCRNT

open Complex Polynomial

private lemma re_star_mul_eq (a b : ℂ) : (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := by
  simp [Complex.mul_re]
  ring

private lemma re_star_mul_z_mul (z a : ℂ) :
    (starRingEnd ℂ a * (z * a)).re = z.re * Complex.normSq a := by
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma re_star_mul_real_mul (r : ℝ) (a b : ℂ) :
    (starRingEnd ℂ a * ((r : ℂ) * b)).re = r * (starRingEnd ℂ a * b).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma re_star_mul_self (a : ℂ) :
    (starRingEnd ℂ a * a).re = Complex.normSq a := by
  simp [Complex.mul_re, Complex.normSq_apply]

/-- **Degree-5 Routh–Hurwitz sufficiency (Schwarz–Lyapunov proof).**
If `c₁, Δ₂, Δ₃, Δ₄, c₅` are all strictly positive, then every complex root `z` of
`z⁵ + c₁ z⁴ + c₂ z³ + c₃ z² + c₄ z + c₅ = 0` satisfies `z.re < 0`. -/
theorem degree5_routh_hurwitz (c1 c2 c3 c4 c5 : ℝ)
    (hc1 : 0 < c1)
    (hD2 : 0 < c1 * c2 - c3)
    (hD3 : 0 < c3 * (c1 * c2 - c3) - c1 ^ 2 * c4 + c1 * c5)
    (hD4 : 0 < c4 * (c3 * (c1 * c2 - c3) - c1 ^ 2 * c4 + c1 * c5) -
               c5 * (c2 * (c1 * c2 - c3) - c1 * c4 + c5))
    (hc5 : 0 < c5)
    (z : ℂ)
    (hz : z ^ 5 + (c1 : ℂ) * z ^ 4 + (c2 : ℂ) * z ^ 3 +
          (c3 : ℂ) * z ^ 2 + (c4 : ℂ) * z + (c5 : ℂ) = 0) :
    z.re < 0 := by
  set D2 : ℝ := c1 * c2 - c3
  set D3 : ℝ := c3 * D2 - c1 ^ 2 * c4 + c1 * c5
  set B1 : ℝ := c2 * D2 - c1 * c4 + c5
  set D4 : ℝ := c4 * D3 - c5 * B1
  set r1 : ℝ := c1
  set r2 : ℝ := D2 / c1
  set r3 : ℝ := D3 / (c1 * D2)
  set r4 : ℝ := c1 * D4 / (D2 * D3)
  set r5 : ℝ := c5 * D2 / D3
  have hc1_ne : c1 ≠ 0 := ne_of_gt hc1
  have hD2_ne : D2 ≠ 0 := ne_of_gt hD2
  have hD3_ne : D3 ≠ 0 := ne_of_gt hD3
  have hr1 : 0 < r1 := hc1
  have hr2 : 0 < r2 := by positivity
  have hr3 : 0 < r3 := by positivity
  have hr4 : 0 < r4 := by positivity
  have hr5 : 0 < r5 := by positivity
  have hc2_eq : r2 + r3 + r4 + r5 = c2 := by
    simp only [r2, r3, r4, r5]
    field_simp [hc1_ne, hD2_ne, hD3_ne]
    simp only [D4, B1, D3, D2]
    ring
  have hc3_eq : r1 * (r3 + r4 + r5) = c3 := by
    simp only [r1, r3, r4, r5]
    field_simp [hc1_ne, hD2_ne, hD3_ne]
    simp only [D4, B1, D3, D2]
    ring
  have hc4_eq : r2 * r4 + r2 * r5 + r3 * r5 = c4 := by
    simp only [r2, r3, r4, r5]
    field_simp [hc1_ne, hD2_ne, hD3_ne]
    simp only [D4, B1, D3, D2]
    ring
  have hc5_eq : r1 * r3 * r5 = c5 := by
    simp only [r1, r3, r5]
    field_simp [hc1_ne, hD2_ne, hD3_ne]
  set v1 : ℂ := 1
  set v2 : ℂ := z
  set v3 : ℂ := z ^ 2 + (r5 : ℂ)
  set v4 : ℂ := z * (z ^ 2 + (r5 : ℂ) + (r4 : ℂ))
  set v5 : ℂ := z ^ 4 + ((r5 : ℂ) + (r4 : ℂ) + (r3 : ℂ)) * z ^ 2 + (r5 : ℂ) * (r3 : ℂ)
  have he1 : v2 = z * v1 := by simp [v1, v2]
  have he2 : v3 - (r5 : ℂ) * v1 = z * v2 := by simp [v1, v2, v3]; ring
  have he3 : v4 - (r4 : ℂ) * v2 = z * v3 := by simp [v2, v3, v4]; ring
  have he4 : v5 - (r3 : ℂ) * v3 = z * v4 := by simp [v3, v4, v5]; ring
  have he5 : -(r2 : ℂ) * v4 - (r1 : ℂ) * v5 = z * v5 := by
    have hc2C : (r2 : ℂ) + (r3 : ℂ) + (r4 : ℂ) + (r5 : ℂ) = (c2 : ℂ) := by exact_mod_cast hc2_eq
    have hc3C : (r1 : ℂ) * ((r3 : ℂ) + (r4 : ℂ) + (r5 : ℂ)) = (c3 : ℂ) := by exact_mod_cast hc3_eq
    have hc4C : (r2 : ℂ) * (r4 : ℂ) + (r2 : ℂ) * (r5 : ℂ) + (r3 : ℂ) * (r5 : ℂ) = (c4 : ℂ) := by
      exact_mod_cast hc4_eq
    have hc5C : (r1 : ℂ) * (r3 : ℂ) * (r5 : ℂ) = (c5 : ℂ) := by exact_mod_cast hc5_eq
    have hpoly : z * v5 + (r1 : ℂ) * v5 + (r2 : ℂ) * v4 = 0 := by
      calc
        z * v5 + (r1 : ℂ) * v5 + (r2 : ℂ) * v4
            = z ^ 5 + (r1 : ℂ) * z ^ 4 +
              ((r2 : ℂ) + (r3 : ℂ) + (r4 : ℂ) + (r5 : ℂ)) * z ^ 3 +
              ((r1 : ℂ) * ((r3 : ℂ) + (r4 : ℂ) + (r5 : ℂ))) * z ^ 2 +
              ((r2 : ℂ) * (r4 : ℂ) + (r2 : ℂ) * (r5 : ℂ) + (r3 : ℂ) * (r5 : ℂ)) * z +
              (r1 : ℂ) * (r3 : ℂ) * (r5 : ℂ) := by simp only [v4, v5]; ring
        _ = z ^ 5 + (c1 : ℂ) * z ^ 4 + (c2 : ℂ) * z ^ 3 +
            (c3 : ℂ) * z ^ 2 + (c4 : ℂ) * z + (c5 : ℂ) := by
            rw [hc2C, hc3C, hc4C, hc5C]
        _ = 0 := hz
    linear_combination -hpoly
  set P1 : ℝ := r2 * r3 * r4 * r5
  set P2 : ℝ := r2 * r3 * r4
  set P3 : ℝ := r2 * r3
  set P4 : ℝ := r2
  have h1 : P1 * (starRingEnd ℂ v1 * v2).re = P1 * (z.re * Complex.normSq v1) := by
    rw [he1, re_star_mul_z_mul]
  have h2 : P2 * ((starRingEnd ℂ v2 * v3).re - r5 * (starRingEnd ℂ v2 * v1).re) =
      P2 * (z.re * Complex.normSq v2) := by
    have h := congrArg (fun w => P2 * (starRingEnd ℂ v2 * w).re) he2
    rw [mul_sub, Complex.sub_re, re_star_mul_real_mul, re_star_mul_z_mul] at h
    exact h
  have h3 : P3 * ((starRingEnd ℂ v3 * v4).re - r4 * (starRingEnd ℂ v3 * v2).re) =
      P3 * (z.re * Complex.normSq v3) := by
    have h := congrArg (fun w => P3 * (starRingEnd ℂ v3 * w).re) he3
    rw [mul_sub, Complex.sub_re, re_star_mul_real_mul, re_star_mul_z_mul] at h
    exact h
  have h4 : P4 * ((starRingEnd ℂ v4 * v5).re - r3 * (starRingEnd ℂ v4 * v3).re) =
      P4 * (z.re * Complex.normSq v4) := by
    have h := congrArg (fun w => P4 * (starRingEnd ℂ v4 * w).re) he4
    rw [mul_sub, Complex.sub_re, re_star_mul_real_mul, re_star_mul_z_mul] at h
    exact h
  have h5 : -(r2 * (starRingEnd ℂ v5 * v4).re) - r1 * Complex.normSq v5 =
      z.re * Complex.normSq v5 := by
    have h := congrArg (fun w => (starRingEnd ℂ v5 * w).re) he5
    rw [mul_sub, neg_mul, mul_neg, Complex.sub_re, Complex.neg_re,
      re_star_mul_real_mul, re_star_mul_real_mul, re_star_mul_self, re_star_mul_z_mul] at h
    exact h
  have hlyap :
      z.re * (P1 * Complex.normSq v1 + P2 * Complex.normSq v2 +
              P3 * Complex.normSq v3 + P4 * Complex.normSq v4 + Complex.normSq v5) =
      -(r1 * Complex.normSq v5) := by
    have s12 := re_star_mul_eq v1 v2
    have s23 := re_star_mul_eq v2 v3
    have s34 := re_star_mul_eq v3 v4
    have s45 := re_star_mul_eq v4 v5
    have hP1 : P1 = P2 * r5 := by simp [P1, P2]
    have hP2 : P2 = P3 * r4 := by simp [P2, P3]
    have hP3 : P3 = P4 * r3 := by simp [P3, P4]
    have hP4 : P4 = r2 := rfl
    linarith [h1, h2, h3, h4, h5,
      show P1 * (starRingEnd ℂ v1 * v2).re = P2 * r5 * (starRingEnd ℂ v2 * v1).re by rw [hP1, s12],
      show P2 * (starRingEnd ℂ v2 * v3).re = P3 * r4 * (starRingEnd ℂ v3 * v2).re by rw [hP2, s23],
      show P3 * (starRingEnd ℂ v3 * v4).re = P4 * r3 * (starRingEnd ℂ v4 * v3).re by rw [hP3, s34],
      show P4 * (starRingEnd ℂ v4 * v5).re = r2 * (starRingEnd ℂ v5 * v4).re by rw [hP4, s45]]
  have hQ_pos : 0 < P1 * Complex.normSq v1 + P2 * Complex.normSq v2 +
      P3 * Complex.normSq v3 + P4 * Complex.normSq v4 + Complex.normSq v5 := by
    have hv1 : Complex.normSq v1 = 1 := by simp [v1]
    rw [hv1, mul_one]
    have hP1p : 0 < P1 := by positivity
    have hP2p : 0 ≤ P2 * Complex.normSq v2 := mul_nonneg (by positivity) (Complex.normSq_nonneg v2)
    have hP3p : 0 ≤ P3 * Complex.normSq v3 := mul_nonneg (by positivity) (Complex.normSq_nonneg v3)
    have hP4p : 0 ≤ P4 * Complex.normSq v4 := mul_nonneg (by positivity) (Complex.normSq_nonneg v4)
    have hP5p : 0 ≤ Complex.normSq v5 := Complex.normSq_nonneg v5
    linarith
  have hre_nonpos : z.re ≤ 0 := by
    have hR : -(r1 * Complex.normSq v5) ≤ 0 := by
      have : 0 ≤ r1 * Complex.normSq v5 := mul_nonneg (le_of_lt hr1) (Complex.normSq_nonneg v5)
      linarith
    nlinarith
  by_contra hnot
  have hre0 : z.re = 0 := by linarith
  have hns5 : Complex.normSq v5 = 0 := by nlinarith
  have hv5 : v5 = 0 := Complex.normSq_eq_zero.mp hns5
  have hv4 : v4 = 0 := by
    have hmul : (r2 : ℂ) * v4 = 0 := by
      rw [hv5] at he5
      linear_combination -he5
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr2))
  have hv3 : v3 = 0 := by
    have hmul : (r3 : ℂ) * v3 = 0 := by
      rw [hv5, hv4] at he4
      linear_combination -he4
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr3))
  have hv2 : v2 = 0 := by
    have hmul : (r4 : ℂ) * v2 = 0 := by
      rw [hv4, hv3] at he3
      linear_combination -he3
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr4))
  have hv1 : v1 = 0 := by
    have hmul : (r5 : ℂ) * v1 = 0 := by
      rw [hv3, hv2] at he2
      linear_combination -he2
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr5))
  exact one_ne_zero hv1

/-- **Degree-4 Routh–Hurwitz sufficiency (Schwarz–Lyapunov proof).**
If `q₁, d₂ = q₁ q₂ - q₃, d₃ = q₃ d₂ - q₁² q₄, q₄` are all strictly positive, then every
complex root `z` of `z⁴ + q₁ z³ + q₂ z² + q₃ z + q₄ = 0` satisfies `z.re < 0`. -/
theorem degree4_routh_hurwitz (q1 q2 q3 q4 : ℝ)
    (hq1 : 0 < q1)
    (hd2 : 0 < q1 * q2 - q3)
    (hd3 : 0 < q3 * (q1 * q2 - q3) - q1 ^ 2 * q4)
    (hq4 : 0 < q4)
    (z : ℂ)
    (hz : z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ) = 0) :
    z.re < 0 := by
  set d2 : ℝ := q1 * q2 - q3
  set d3 : ℝ := q3 * d2 - q1 ^ 2 * q4
  set r1 : ℝ := q1
  set r2 : ℝ := d2 / q1
  set r3 : ℝ := d3 / (q1 * d2)
  set r4 : ℝ := q1 * q4 / d2
  have hq1_ne : q1 ≠ 0 := ne_of_gt hq1
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2
  have hr1 : 0 < r1 := hq1
  have hr2 : 0 < r2 := by positivity
  have hr3 : 0 < r3 := by positivity
  have hr4 : 0 < r4 := by positivity
  have hq2_eq : r2 + r3 + r4 = q2 := by
    simp only [r2, r3, r4]
    field_simp [hq1_ne, hd2_ne]
    simp only [d3, d2]
    ring
  have hq3_eq : r1 * (r3 + r4) = q3 := by
    simp only [r1, r3, r4]
    field_simp [hq1_ne, hd2_ne]
    simp only [d3, d2]
    ring
  have hq4_eq : r2 * r4 = q4 := by
    simp only [r2, r4]
    field_simp [hq1_ne, hd2_ne]
  set v1 : ℂ := 1
  set v2 : ℂ := z
  set v3 : ℂ := z ^ 2 + (r4 : ℂ)
  set v4 : ℂ := z * (z ^ 2 + (r4 : ℂ) + (r3 : ℂ))
  have he1 : v2 = z * v1 := by simp [v1, v2]
  have he2 : v3 - (r4 : ℂ) * v1 = z * v2 := by simp [v1, v2, v3]; ring
  have he3 : v4 - (r3 : ℂ) * v2 = z * v3 := by simp [v2, v3, v4]; ring
  have he4 : -(r2 : ℂ) * v3 - (r1 : ℂ) * v4 = z * v4 := by
    have hq2C : (r2 : ℂ) + (r3 : ℂ) + (r4 : ℂ) = (q2 : ℂ) := by exact_mod_cast hq2_eq
    have hq3C : (r1 : ℂ) * ((r3 : ℂ) + (r4 : ℂ)) = (q3 : ℂ) := by exact_mod_cast hq3_eq
    have hq4C : (r2 : ℂ) * (r4 : ℂ) = (q4 : ℂ) := by exact_mod_cast hq4_eq
    have hpoly : z * v4 + (r1 : ℂ) * v4 + (r2 : ℂ) * v3 = 0 := by
      calc
        z * v4 + (r1 : ℂ) * v4 + (r2 : ℂ) * v3
            = z ^ 4 + (r1 : ℂ) * z ^ 3 +
              ((r2 : ℂ) + (r3 : ℂ) + (r4 : ℂ)) * z ^ 2 +
              ((r1 : ℂ) * ((r3 : ℂ) + (r4 : ℂ))) * z +
              (r2 : ℂ) * (r4 : ℂ) := by simp only [v3, v4]; ring
        _ = z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ) := by
            rw [hq2C, hq3C, hq4C]
        _ = 0 := hz
    linear_combination -hpoly
  set P1 : ℝ := r2 * r3 * r4
  set P2 : ℝ := r2 * r3
  set P3 : ℝ := r2
  have h1 : P1 * (starRingEnd ℂ v1 * v2).re = P1 * (z.re * Complex.normSq v1) := by
    rw [he1, re_star_mul_z_mul]
  have h2 : P2 * ((starRingEnd ℂ v2 * v3).re - r4 * (starRingEnd ℂ v2 * v1).re) =
      P2 * (z.re * Complex.normSq v2) := by
    have h := congrArg (fun w => P2 * (starRingEnd ℂ v2 * w).re) he2
    rw [mul_sub, Complex.sub_re, re_star_mul_real_mul, re_star_mul_z_mul] at h
    exact h
  have h3 : P3 * ((starRingEnd ℂ v3 * v4).re - r3 * (starRingEnd ℂ v3 * v2).re) =
      P3 * (z.re * Complex.normSq v3) := by
    have h := congrArg (fun w => P3 * (starRingEnd ℂ v3 * w).re) he3
    rw [mul_sub, Complex.sub_re, re_star_mul_real_mul, re_star_mul_z_mul] at h
    exact h
  have h4 : -(r2 * (starRingEnd ℂ v4 * v3).re) - r1 * Complex.normSq v4 =
      z.re * Complex.normSq v4 := by
    have h := congrArg (fun w => (starRingEnd ℂ v4 * w).re) he4
    rw [mul_sub, neg_mul, mul_neg, Complex.sub_re, Complex.neg_re,
      re_star_mul_real_mul, re_star_mul_real_mul, re_star_mul_self, re_star_mul_z_mul] at h
    exact h
  have hlyap :
      z.re * (P1 * Complex.normSq v1 + P2 * Complex.normSq v2 +
              P3 * Complex.normSq v3 + Complex.normSq v4) =
      -(r1 * Complex.normSq v4) := by
    have s12 := re_star_mul_eq v1 v2
    have s23 := re_star_mul_eq v2 v3
    have s34 := re_star_mul_eq v3 v4
    have hP1 : P1 = P2 * r4 := by simp [P1, P2]
    have hP2 : P2 = P3 * r3 := by simp [P2, P3]
    have hP3 : P3 = r2 := rfl
    linarith [h1, h2, h3, h4,
      show P1 * (starRingEnd ℂ v1 * v2).re = P2 * r4 * (starRingEnd ℂ v2 * v1).re by rw [hP1, s12],
      show P2 * (starRingEnd ℂ v2 * v3).re = P3 * r3 * (starRingEnd ℂ v3 * v2).re by rw [hP2, s23],
      show P3 * (starRingEnd ℂ v3 * v4).re = r2 * (starRingEnd ℂ v4 * v3).re by rw [hP3, s34]]
  have hQ_pos : 0 < P1 * Complex.normSq v1 + P2 * Complex.normSq v2 +
      P3 * Complex.normSq v3 + Complex.normSq v4 := by
    have hv1 : Complex.normSq v1 = 1 := by simp [v1]
    rw [hv1, mul_one]
    have hP1p : 0 < P1 := by positivity
    have hP2p : 0 ≤ P2 * Complex.normSq v2 := mul_nonneg (by positivity) (Complex.normSq_nonneg v2)
    have hP3p : 0 ≤ P3 * Complex.normSq v3 := mul_nonneg (by positivity) (Complex.normSq_nonneg v3)
    have hP4p : 0 ≤ Complex.normSq v4 := Complex.normSq_nonneg v4
    linarith
  have hre_nonpos : z.re ≤ 0 := by
    have hR : -(r1 * Complex.normSq v4) ≤ 0 := by
      have : 0 ≤ r1 * Complex.normSq v4 := mul_nonneg (le_of_lt hr1) (Complex.normSq_nonneg v4)
      linarith
    nlinarith
  by_contra hnot
  have hre0 : z.re = 0 := by linarith
  have hns4 : Complex.normSq v4 = 0 := by nlinarith
  have hv4 : v4 = 0 := Complex.normSq_eq_zero.mp hns4
  have hv3 : v3 = 0 := by
    have hmul : (r2 : ℂ) * v3 = 0 := by rw [hv4] at he4; linear_combination -he4
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr2))
  have hv2 : v2 = 0 := by
    have hmul : (r3 : ℂ) * v2 = 0 := by rw [hv4, hv3] at he3; linear_combination -he3
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr3))
  have hv1 : v1 = 0 := by
    have hmul : (r4 : ℂ) * v1 = 0 := by rw [hv3, hv2] at he2; linear_combination -he2
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hr4))
  exact one_ne_zero hv1

/-- **Universal degree-5 purely-imaginary-root identities.**
If `z = ω * I` with `ω ≠ 0` is a root of `z⁵ + c₁ z⁴ + c₂ z³ + c₃ z² + c₄ z + c₅ = 0`, then
`Δ₄ = 0` and `Δ₃ * ω² = c₅ * Δ₂`. -/
theorem degree5_pure_imag_identities (c1 c2 c3 c4 c5 ω : ℝ) (hω : ω ≠ 0)
    (hz : ((ω : ℂ) * I) ^ 5 + (c1 : ℂ) * ((ω : ℂ) * I) ^ 4 + (c2 : ℂ) * ((ω : ℂ) * I) ^ 3 +
          (c3 : ℂ) * ((ω : ℂ) * I) ^ 2 + (c4 : ℂ) * ((ω : ℂ) * I) + (c5 : ℂ) = 0) :
    let D2 := c1 * c2 - c3
    let D3 := c3 * D2 - c1 ^ 2 * c4 + c1 * c5
    let B1 := c2 * D2 - c1 * c4 + c5
    let D4 := c4 * D3 - c5 * B1
    D4 = 0 ∧ D3 * ω ^ 2 = c5 * D2 := by
  have hre : c1 * ω ^ 4 - c3 * ω ^ 2 + c5 = 0 := by
    have := congrArg Complex.re hz
    simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at this
    linarith
  have him_raw : ω * (ω ^ 4 - c2 * ω ^ 2 + c4) = 0 := by
    have := congrArg Complex.im hz
    simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at this
    linarith
  have him : ω ^ 4 - c2 * ω ^ 2 + c4 = 0 := (mul_eq_zero.mp him_raw).resolve_left hω
  have hlin : (c1 * c2 - c3) * ω ^ 2 = c1 * c4 - c5 := by
    linear_combination -c1 * him + hre
  have hD3_fac : c3 * (c1 * c2 - c3) - c1 ^ 2 * c4 + c1 * c5 =
      (c1 * c2 - c3) * (c3 - c1 * ω ^ 2) := by
    linear_combination c1 * hlin
  have hB1_fac : c2 * (c1 * c2 - c3) - c1 * c4 + c5 =
      (c1 * c2 - c3) * (c2 - ω ^ 2) := by
    linear_combination hlin
  dsimp only
  constructor
  · linear_combination c4 * hD3_fac - c5 * hB1_fac +
      (c1 * c2 - c3) * ((c3 - c1 * ω ^ 2) * him - (c2 - ω ^ 2) * hre)
  · linear_combination ω ^ 2 * hD3_fac - (c1 * c2 - c3) * hre

/-- A monic real quartic with strictly positive values on `ℝ` and negative degree-4 Hurwitz
determinant `q₁ q₂ q₃ - q₃² - q₁² q₄ < 0` admits a nonreal root in the open right half-plane. -/
theorem degree4_no_real_roots_neg_d3_exists_rhp_nonreal (q1 q2 q3 q4 : ℝ)
    (hnoreal : ∀ t : ℝ, 0 < t ^ 4 + q1 * t ^ 3 + q2 * t ^ 2 + q3 * t + q4)
    (hd3 : q1 * q2 * q3 - q3 ^ 2 - q1 ^ 2 * q4 < 0) :
    ∃ z : ℂ, z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ) = 0 ∧
      0 < z.re ∧ z.im ≠ 0 := by
  have halg_inj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  let P : ℝ[X] := X ^ 4 + C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X + C q4
  let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hP_eval : ∀ t : ℝ, P.eval t = t ^ 4 + q1 * t ^ 3 + q2 * t ^ 2 + q3 * t + q4 := by
    intro t; simp [P]
  have hPC_eval : ∀ z : ℂ, PC.eval z =
      z ^ 4 + (q1 : ℂ) * z ^ 3 + (q2 : ℂ) * z ^ 2 + (q3 : ℂ) * z + (q4 : ℂ) := by
    intro z; simp [PC, P]
  have hP_tail_nd : (C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X + C q4 : ℝ[X]).natDegree ≤ 3 := by
    have d3 : (C q1 * X ^ 3 : ℝ[X]).natDegree ≤ 3 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have d2 : (C q2 * X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    have d1 : (C q3 * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have d0 : (C q4 : ℝ[X]).natDegree ≤ 0 := by simp
    have h1 := natDegree_add_le (C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X) (C q4)
    have h2 := natDegree_add_le (C q1 * X ^ 3 + C q2 * X ^ 2) (C q3 * X)
    have h3 := natDegree_add_le (C q1 * X ^ 3) (C q2 * X ^ 2)
    omega
  have hP_deg : P.natDegree = 4 := by
    have hadd : P = X ^ 4 + (C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X + C q4) := by
      simp only [P]; ring
    rw [hadd, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 4
    · rw [natDegree_X_pow]; omega
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    have hadd : P = X ^ 4 + (C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X + C q4) := by
      simp only [P]; ring
    rw [hadd, coeff_add, coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (C q1 * X ^ 3 + C q2 * X ^ 2 + C q3 * X + C q4 : ℝ[X]).natDegree < 4),
      add_zero]
  have hPC_deg : PC.natDegree = 4 :=
    (Polynomial.natDegree_map_eq_of_injective halg_inj P).trans hP_deg
  have hPC_monic : PC.Monic := hP_monic.map _
  have hPC_deg_pos : 0 < PC.degree := by
    rw [Polynomial.degree_eq_natDegree hPC_monic.ne_zero, hPC_deg]; norm_num
  obtain ⟨z1, hz1⟩ := IsAlgClosed.exists_root PC (ne_of_gt hPC_deg_pos)
  have hz1_im : z1.im ≠ 0 := by
    intro him
    have hz1r : z1 = (z1.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz1r] at hz1
    have hre0 : P.eval z1.re = 0 := by
      have hc : ((P.eval z1.re : ℝ) : ℂ) = 0 := by
        calc ((P.eval z1.re : ℝ) : ℂ) = PC.eval (z1.re : ℂ) := by
              simp [hP_eval, hPC_eval]
          _ = 0 := hz1
      exact Complex.ofReal_eq_zero.mp hc
    linarith [hnoreal z1.re, hP_eval z1.re]
  let a1 : ℝ := z1.re
  let r1 : ℝ := Complex.normSq z1
  have hr1_pos : 0 < r1 := Complex.normSq_pos.mpr (fun h => hz1_im (by simp [h]))
  let Q1 : ℝ[X] := X ^ 2 - C (2 * a1) * X + C r1
  have hQ1_tail_nd : (-C (2 * a1) * X + C r1 : ℝ[X]).natDegree ≤ 1 := by
    have d1 : (-C (2 * a1) * X : ℝ[X]).natDegree ≤ 1 := by
      rw [neg_mul, natDegree_neg]; exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have d0 : (C r1 : ℝ[X]).natDegree ≤ 0 := by simp
    have h1 := natDegree_add_le (-C (2 * a1) * X) (C r1)
    omega
  have hQ1_nd : Q1.natDegree = 2 := by
    have hadd : Q1 = X ^ 2 + (-C (2 * a1) * X + C r1) := by simp [Q1]; ring
    rw [hadd, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X_pow]; omega
  have hQ1_monic : Q1.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ1_nd]
    have hadd : Q1 = X ^ 2 + (-C (2 * a1) * X + C r1) := by simp [Q1]; ring
    rw [hadd, coeff_add, coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (-C (2 * a1) * X + C r1 : ℝ[X]).natDegree < 2),
      add_zero]
  have hQ1_deg : Q1.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hQ1_monic.ne_zero, hQ1_nd]; rfl
  have hQ1_map : Q1.map (algebraMap ℝ ℂ) = (X - C z1) * (X - C (starRingEnd ℂ z1)) := by
    apply Polynomial.funext; intro w
    have hsum : z1 + starRingEnd ℂ z1 = ((2 * a1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [a1]; ring
    have hprod : z1 * starRingEnd ℂ z1 = (r1 : ℂ) := by
      rw [Complex.mul_conj]
    simp only [Q1, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Complex.coe_algebraMap]
    rw [← hsum, ← hprod]
    ring
  let Q2 : ℝ[X] := P /ₘ Q1
  let Rem : ℝ[X] := P %ₘ Q1
  have hdiv : Rem + Q1 * Q2 = P := Polynomial.modByMonic_add_div P Q1
  have hRem_deg : Rem.degree < Q1.degree := Polynomial.degree_modByMonic_lt P hQ1_monic
  have hRem_zero : Rem = 0 := by
    have hRem_eval : (Rem.map (algebraMap ℝ ℂ)).eval z1 = 0 := by
      have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul, hQ1_map] at hmap
      have hev := congrArg (Polynomial.eval z1) hmap
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      exact hev.trans hz1
    have hnat : Rem.natDegree ≤ 1 := by
      by_cases h0 : Rem = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0, hQ1_deg] at hRem_deg
        have : Rem.natDegree < 2 := WithBot.coe_lt_coe.mp hRem_deg
        omega
    have hRem_eq : Rem = C (Rem.coeff 1) * X + C (Rem.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hnat
    have hev1 : (Rem.coeff 1 : ℂ) * z1 + (Rem.coeff 0 : ℂ) = 0 := by
      rw [hRem_eq] at hRem_eval
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using hRem_eval
    have hc1_0 : Rem.coeff 1 = 0 := by
      have := congrArg Complex.im hev1
      simp [Complex.mul_im] at this
      exact this.resolve_right hz1_im
    have hc0_0 : Rem.coeff 0 = 0 := by
      have := congrArg Complex.re hev1
      simp [hc1_0] at this
      exact this
    rw [hRem_eq, hc1_0, hc0_0]; simp
  have hP_fac : Q1 * Q2 = P := by rw [hRem_zero, zero_add] at hdiv; exact hdiv
  have hQ2_monic : Q2.Monic := hQ1_monic.of_mul_monic_left (hP_fac.symm ▸ hP_monic)
  have hQ2_natDeg : Q2.natDegree = 2 := by
    have hmul := Polynomial.natDegree_mul hQ1_monic.ne_zero hQ2_monic.ne_zero
    rw [hP_fac, hP_deg, hQ1_nd] at hmul
    omega
  let Q2C : ℂ[X] := Q2.map (algebraMap ℝ ℂ)
  have hQ2C_monic : Q2C.Monic := hQ2_monic.map _
  have hQ2C_deg_pos : 0 < Q2C.degree := by
    rw [Polynomial.degree_eq_natDegree hQ2C_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective halg_inj Q2, hQ2_natDeg]
    norm_num
  obtain ⟨z2, hz2_root⟩ := IsAlgClosed.exists_root Q2C (ne_of_gt hQ2C_deg_pos)
  have hz2_PC : PC.eval z2 = 0 := by
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hP_fac
    rw [Polynomial.map_mul] at hmap
    have hev := congrArg (Polynomial.eval z2) hmap
    rw [Polynomial.eval_mul] at hev
    change (Q1.map (algebraMap ℝ ℂ)).eval z2 * Q2C.eval z2 = PC.eval z2 at hev
    rw [hz2_root, mul_zero] at hev
    exact hev.symm
  have hz2_im : z2.im ≠ 0 := by
    intro him
    have hz2r : z2 = (z2.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz2r] at hz2_PC
    have hre0 : P.eval z2.re = 0 := by
      have hc : ((P.eval z2.re : ℝ) : ℂ) = 0 := by
        calc ((P.eval z2.re : ℝ) : ℂ) = PC.eval (z2.re : ℂ) := by
              simp [hP_eval, hPC_eval]
          _ = 0 := hz2_PC
      exact Complex.ofReal_eq_zero.mp hc
    linarith [hnoreal z2.re, hP_eval z2.re]
  let a2 : ℝ := z2.re
  let r2 : ℝ := Complex.normSq z2
  have hr2_pos : 0 < r2 := Complex.normSq_pos.mpr (fun h => hz2_im (by simp [h]))
  have hQ2_eq : Q2 = X ^ 2 - C (2 * a2) * X + C r2 := by
    let Q2b : ℝ[X] := X ^ 2 - C (2 * a2) * X + C r2
    have hQ2b_deg : Q2b.natDegree ≤ 2 := by
      have d2 : (X ^ 2 : ℝ[X]).natDegree = 2 := natDegree_X_pow 2
      have d1 : (C (2 * a2) * X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
      have d0 : (C r2 : ℝ[X]).natDegree ≤ 0 := by simp
      have hsub : (X ^ 2 - C (2 * a2) * X : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (le_of_eq d2) (d1.trans (by omega)))
      exact (natDegree_add_le _ _).trans (max_le hsub (d0.trans (by omega)))
    have hdiff_deg : (Q2 - Q2b).natDegree ≤ 1 := by
      have hc2_Q2 : Q2.coeff 2 = 1 := by
        have := hQ2_monic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hQ2_natDeg] at this
      have hc2_Q2b : Q2b.coeff 2 = 1 := by
        simp [Q2b, coeff_X_pow]
      have hle2 : (Q2 - Q2b).natDegree ≤ 2 :=
        (natDegree_sub_le Q2 Q2b).trans (max_le (le_of_eq hQ2_natDeg) hQ2b_deg)
      by_contra hgt
      have heq2 : (Q2 - Q2b).natDegree = 2 := by omega
      have hlc : (Q2 - Q2b).leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff, heq2, coeff_sub, hc2_Q2, hc2_Q2b, sub_self]
      have hzero : Q2 - Q2b = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
      rw [hzero] at heq2; simp at heq2
    have hdiff_eval : ((Q2 - Q2b).map (algebraMap ℝ ℂ)).eval z2 = 0 := by
      rw [Polynomial.map_sub, Polynomial.eval_sub]
      have hQ2b_eval : (Q2b.map (algebraMap ℝ ℂ)).eval z2 = 0 := by
        have hsum : z2 + starRingEnd ℂ z2 = ((2 * a2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [a2]; ring
        have hprod : z2 * starRingEnd ℂ z2 = (r2 : ℂ) := by rw [Complex.mul_conj]
        simp only [Q2b, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
          Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
          Complex.coe_algebraMap]
        rw [← hsum, ← hprod]
        ring
      change Q2C.eval z2 - (Q2b.map (algebraMap ℝ ℂ)).eval z2 = 0
      rw [hz2_root, hQ2b_eval, sub_self]
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdiff_deg
    have hev1 : ((Q2 - Q2b).coeff 1 : ℂ) * z2 + ((Q2 - Q2b).coeff 0 : ℂ) = 0 := by
      rw [hlin] at hdiff_eval
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using hdiff_eval
    have hc1_0 : (Q2 - Q2b).coeff 1 = 0 := by
      have := congrArg Complex.im hev1
      simp [Complex.mul_im] at this
      rw [coeff_sub]
      exact this.resolve_right hz2_im
    have hc0_0 : (Q2 - Q2b).coeff 0 = 0 := by
      have := congrArg Complex.re hev1
      rw [hc1_0] at this
      simp at this
      exact this
    have hsub0 : Q2 - Q2b = 0 := by rw [hlin, hc1_0, hc0_0]; simp
    exact sub_eq_zero.mp hsub0
  have hfac_eval : ∀ t : ℝ, (t ^ 2 - 2 * a1 * t + r1) * (t ^ 2 - 2 * a2 * t + r2) =
      t ^ 4 + q1 * t ^ 3 + q2 * t ^ 2 + q3 * t + q4 := by
    intro t
    have := congrArg (Polynomial.eval t) hP_fac
    rw [hQ2_eq] at this
    simpa [Q1, P] using this
  have hq4_eq : q4 = r1 * r2 := by linarith [hfac_eval 0]
  have hq1_eq : q1 = -(2 * a1 + 2 * a2) := by
    have e1 := hfac_eval 1
    have em1 := hfac_eval (-1)
    have e2 := hfac_eval 2
    have em2 := hfac_eval (-2)
    linarith
  have hq3_eq : q3 = -(2 * a1 * r2 + 2 * a2 * r1) := by
    have e1 := hfac_eval 1
    have em1 := hfac_eval (-1)
    have e2 := hfac_eval 2
    have em2 := hfac_eval (-2)
    linarith
  have hq2_eq : q2 = r1 + r2 + 4 * a1 * a2 := by
    have e1 := hfac_eval 1
    have em1 := hfac_eval (-1)
    linarith
  have hd3_id : q1 * q2 * q3 - q3 ^ 2 - q1 ^ 2 * q4 =
      4 * (-a1) * (-a2) * ((r1 - r2) ^ 2 + 4 * (-a1 + -a2) * ((-a1) * r2 + (-a2) * r1)) := by
    rw [hq1_eq, hq2_eq, hq3_eq, hq4_eq]; ring
  by_cases ha1 : 0 < a1
  · exact ⟨z1, by rwa [← hPC_eval], ha1, hz1_im⟩
  · by_cases ha2 : 0 < a2
    · exact ⟨z2, by rwa [← hPC_eval], ha2, hz2_im⟩
    · exfalso
      have hu : 0 ≤ -a1 := by linarith
      have hv : 0 ≤ -a2 := by linarith
      have hterm1 : 0 ≤ (r1 - r2) ^ 2 := sq_nonneg _
      have hterm2 : 0 ≤ 4 * (-a1 + -a2) * ((-a1) * r2 + (-a2) * r1) := by positivity
      have hnonneg : 0 ≤ 4 * (-a1) * (-a2) *
          ((r1 - r2) ^ 2 + 4 * (-a1 + -a2) * ((-a1) * r2 + (-a2) * r1)) := by positivity
      linarith

end HopfCRNT
