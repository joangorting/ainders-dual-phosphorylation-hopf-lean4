/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomials, Stoichiometric Similarity, and Mass-Action Flux Identity

1. Verifies exact conservation laws `conservationMat * stoichG1 = 0`,
   `conservationMat * stoichG2 = 0`, `conservationMat * stoichBasis = 0`,
   and `stoichProj * stoichBasis = 1`.
2. Proves unimodular similarity between `reducedJacG1 p` and `G1_mat p` (resp.
   `reducedJacG2 p` and `G2_mat p`), yielding equality of characteristic polynomials,
   determinants, and Hurwitz determinants.
3. Explicitly expands `(reducedJacG1 p).charpoly` and `(reducedJacG2 p).charpoly`
   into exact polynomial coefficients `g1C1..g1C5` and `g2C1..g2C5`.
4. Derives the exact mass-action steady-state flux identity for `G1` directly from
   `massActionRHS_G1 κ x = 0`.
-/

@[expose] public section

namespace HopfCRNT

open Matrix Polynomial

/-! ## Conservation Laws and Unimodular Vassena-Basis Similarity -/

theorem conservation_stoichG1 : conservationMat * stoichG1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conservationMat, stoichG1, Matrix.mul_apply, Fin.sum_univ_eight]

theorem conservation_stoichG2 : conservationMat * stoichG2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conservationMat, stoichG2, Matrix.mul_apply, Fin.sum_univ_eight]

theorem conservation_stoichBasis : conservationMat * stoichBasis = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conservationMat, stoichBasis, Matrix.mul_apply, Fin.sum_univ_eight]

theorem stoichProj_mul_stoichBasis : stoichProj * stoichBasis = (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stoichProj, stoichBasis, Matrix.mul_apply, Fin.sum_univ_eight]

/-- Vassena-basis reduced Jacobian of `G1` in coordinates `(S₀+KS₀, S₂+FS₂, KS₀, KS₁, FS₂)`. -/
def G1_mat (p : ParamsG1) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-p.b10, -p.b10, -p.u3, -p.b10, -p.f10;
      0,      0,      0,     p.v6,  -p.x9;
      p.a,    0,     -p.a - p.e1 - p.u2 - p.u3, -p.e1, 0;
     -p.b4,  -p.b4,  -p.e4, -p.b4 - p.e4 - p.v5 - p.v6, 0;
      0,      p.c,    0,     0,     -p.c - (p.f7 + p.x8) - p.x9]

/-- Vassena-basis reduced Jacobian of `G2` in coordinates `(S₀+KS₀, S₂, KS₀, KS₁, FS₁)`. -/
def G2_mat (p : ParamsG2) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 0,      0,     -p.u3,  0,      p.y12;
      0,     -p.c,    0,     p.v6,   p.f7;
      p.a,    0,     -p.a - p.e1 - p.u2 - p.u3, -p.e1, 0;
     -p.b4,  -p.b4,  -p.e4, -p.b4 - p.e4 - p.v5 - p.v6, -p.b4;
     -p.b10, -p.b10,  0,    -p.b10, -p.b10 - (p.f10 + p.y11) - p.y12]

def shearP1 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 1, 0, 0;
     0, 1, 0, 0, 1;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

def shearP1Inv : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, -1, 0, 0;
     0, 1,  0, 0, -1;
     0, 0,  1, 0, 0;
     0, 0,  0, 1, 0;
     0, 0,  0, 0, 1]

def shearP2 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 1, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

def shearP2Inv : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, -1, 0, 0;
     0, 1,  0, 0, 0;
     0, 0,  1, 0, 0;
     0, 0,  0, 1, 0;
     0, 0,  0, 0, 1]

private lemma shearP1_mul_inv : shearP1 * shearP1Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearP1, shearP1Inv, Matrix.mul_apply, Fin.sum_univ_five]

private lemma shearP1Inv_mul : shearP1Inv * shearP1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearP1, shearP1Inv, Matrix.mul_apply, Fin.sum_univ_five]

private lemma shearP2_mul_inv : shearP2 * shearP2Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearP2, shearP2Inv, Matrix.mul_apply, Fin.sum_univ_five]

private lemma shearP2Inv_mul : shearP2Inv * shearP2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearP2, shearP2Inv, Matrix.mul_apply, Fin.sum_univ_five]

private lemma stoichProj_stoichG1 :
    stoichProj * stoichG1 =
      !![-1,  1,  0,  0,  0,  0,  0,  0,  0,  1;
          0,  0,  0,  0,  0,  1, -1,  1,  0,  0;
          1, -1, -1,  0,  0,  0,  0,  0,  0,  0;
          0,  0,  0,  1, -1, -1,  0,  0,  0,  0;
          0,  0,  0,  0,  0,  0,  1, -1, -1,  0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stoichProj, stoichG1, Matrix.mul_apply, Fin.sum_univ_eight]

private lemma stoichProj_stoichG2 :
    stoichProj * stoichG2 =
      !![-1,  1,  0,  0,  0,  0,  0,  0,  0,  1;
          0,  0,  0,  0,  0,  1, -1,  0,  0,  0;
          1, -1, -1,  0,  0,  0,  0,  0,  0,  0;
          0,  0,  0,  1, -1, -1,  0,  0,  0,  0;
          0,  0,  0,  0,  0,  0,  0,  1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stoichProj, stoichG2, Matrix.mul_apply, Fin.sum_univ_eight]

private lemma stoich_rate_G1 (p : ParamsG1) :
    stoichProj * (stoichG1 * rateJacG1 p) =
      !![-p.a,  0,    p.u2,  0,    0,    p.b10, -p.e1, p.f10;
          0,   -p.c,  0,     p.v6, p.x8, 0,      0,   -p.f7;
          p.a,  0,   -p.u2 - p.u3, 0, 0, 0,      p.e1, 0;
          0,    0,    0,    -p.v5 - p.v6, 0, p.b4, p.e4, 0;
          0,    p.c,  0,     0,   -p.x8 - p.x9, 0, 0,  p.f7] := by
  rw [← Matrix.mul_assoc, stoichProj_stoichG1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rateJacG1, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private lemma stoich_rate_G2 (p : ParamsG2) :
    stoichProj * (stoichG2 * rateJacG2 p) =
      !![-p.a,  0,    p.u2,  0,    p.y12, 0,    -p.e1, 0;
          0,   -p.c,  0,     p.v6, 0,     0,     0,   -p.f7;
          p.a,  0,   -p.u2 - p.u3, 0, 0,  0,     p.e1, 0;
          0,    0,    0,    -p.v5 - p.v6, 0, p.b4, p.e4, 0;
          0,    0,    0,     0,   -p.y11 - p.y12, p.b10, 0, p.f10] := by
  rw [← Matrix.mul_assoc, stoichProj_stoichG2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rateJacG2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private lemma reducedJacG1_explicit (p : ParamsG1) :
    reducedJacG1 p =
      !![-p.a - p.b10, -p.b10, -p.b10 + p.e1 + p.u2, -p.b10 + p.e1, -p.b10 - p.f10;
          0,           -p.c,    0,                    p.v6,          p.f7 + p.x8;
          p.a,          0,     -p.e1 - p.u2 - p.u3,  -p.e1,          0;
         -p.b4,        -p.b4,  -p.b4 - p.e4,         -p.b4 - p.e4 - p.v5 - p.v6, -p.b4;
          0,            p.c,    0,                    0,            -p.f7 - p.x8 - p.x9] := by
  unfold reducedJacG1
  rw [stoich_rate_G1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stoichBasis, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

private lemma reducedJacG2_explicit (p : ParamsG2) :
    reducedJacG2 p =
      !![-p.a,  0,    p.e1 + p.u2,  p.e1,         p.y12;
          0,   -p.c,  0,            p.v6,         p.f7;
          p.a,  0,   -p.e1 - p.u2 - p.u3, -p.e1,  0;
         -p.b4,-p.b4,-p.b4 - p.e4, -p.b4 - p.e4 - p.v5 - p.v6, -p.b4;
         -p.b10,-p.b10,-p.b10,     -p.b10,       -p.b10 - p.f10 - p.y11 - p.y12] := by
  unfold reducedJacG2
  rw [stoich_rate_G2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stoichBasis, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

theorem shear_reducedJacG1 (p : ParamsG1) :
    shearP1 * reducedJacG1 p * shearP1Inv = G1_mat p := by
  rw [reducedJacG1_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearP1, shearP1Inv, G1_mat, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem shear_reducedJacG2 (p : ParamsG2) :
    shearP2 * reducedJacG2 p * shearP2Inv = G2_mat p := by
  rw [reducedJacG2_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearP2, shearP2Inv, G2_mat, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

theorem reducedJacG1_charpoly_eq (p : ParamsG1) :
    (reducedJacG1 p).charpoly = (G1_mat p).charpoly := by
  rw [← shear_reducedJacG1 p, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    shearP1Inv_mul, Matrix.one_mul]

theorem reducedJacG2_charpoly_eq (p : ParamsG2) :
    (reducedJacG2 p).charpoly = (G2_mat p).charpoly := by
  rw [← shear_reducedJacG2 p, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    shearP2Inv_mul, Matrix.one_mul]

/-! ## Explicit Characteristic Polynomial Coefficients of `G1` and `G2` -/

def g1C1 (p : ParamsG1) : ℝ := p.a + p.b10 + p.b4 + p.c + p.e1 + p.e4 + p.u2 + p.u3 + p.v5 + p.v6 + (p.f7 + p.x8) + p.x9
def g1C2 (p : ParamsG1) : ℝ := p.a*p.b10 + p.a*p.b4 + p.a*p.c + p.a*p.e4 + p.a*p.u3 + p.a*p.v5 + p.a*p.v6 + p.a*(p.f7 + p.x8) + p.a*p.x9 + p.b10*p.c + p.b10*p.e1 + p.b10*p.e4 + p.b10*p.u2 + p.b10*p.u3 + p.b10*p.v5 + p.b10*p.v6 + p.b10*(p.f7 + p.x8) + p.b10*p.x9 + p.b4*p.c + p.b4*p.e1 + p.b4*p.u2 + p.b4*p.u3 + p.b4*p.v6 + p.b4*(p.f7 + p.x8) + p.b4*p.x9 + p.c*p.e1 + p.c*p.e4 + p.c*p.u2 + p.c*p.u3 + p.c*p.v5 + p.c*p.v6 + p.c*p.x9 + p.e1*p.v5 + p.e1*p.v6 + p.e1*(p.f7 + p.x8) + p.e1*p.x9 + p.e4*p.u2 + p.e4*p.u3 + p.e4*(p.f7 + p.x8) + p.e4*p.x9 + p.u2*p.v5 + p.u2*p.v6 + p.u2*(p.f7 + p.x8) + p.u2*p.x9 + p.u3*p.v5 + p.u3*p.v6 + p.u3*(p.f7 + p.x8) + p.u3*p.x9 + p.v5*(p.f7 + p.x8) + p.v5*p.x9 + p.v6*(p.f7 + p.x8) + p.v6*p.x9
def g1C3 (p : ParamsG1) : ℝ := p.a*p.b10*p.c + p.a*p.b10*p.v5 + p.a*p.b10*p.v6 + p.a*p.b10*(p.f7 + p.x8) + p.a*p.b10*p.x9 + p.a*p.b4*p.c + p.a*p.b4*p.u3 + p.a*p.b4*p.v6 + p.a*p.b4*(p.f7 + p.x8) + p.a*p.b4*p.x9 + p.a*p.c*p.e4 + p.a*p.c*p.u3 + p.a*p.c*p.v5 + p.a*p.c*p.v6 + p.a*p.c*p.x9 + p.a*p.e4*p.u3 + p.a*p.e4*(p.f7 + p.x8) + p.a*p.e4*p.x9 + p.a*p.u3*p.v5 + p.a*p.u3*p.v6 + p.a*p.u3*(p.f7 + p.x8) + p.a*p.u3*p.x9 + p.a*p.v5*(p.f7 + p.x8) + p.a*p.v5*p.x9 + p.a*p.v6*(p.f7 + p.x8) + p.a*p.v6*p.x9 + p.b10*p.c*p.e1 + p.b10*p.c*p.e4 + p.b10*p.c*p.u2 + p.b10*p.c*p.u3 + p.b10*p.c*p.v5 + p.b10*p.c*p.v6 + p.b10*p.c*p.x9 + p.b10*p.e1*p.v5 + p.b10*p.e1*p.v6 + p.b10*p.e1*(p.f7 + p.x8) + p.b10*p.e1*p.x9 + p.b10*p.e4*p.u2 + p.b10*p.e4*p.u3 + p.b10*p.e4*(p.f7 + p.x8) + p.b10*p.e4*p.x9 + p.b10*p.u2*p.v5 + p.b10*p.u2*p.v6 + p.b10*p.u2*(p.f7 + p.x8) + p.b10*p.u2*p.x9 + p.b10*p.u3*p.v5 + p.b10*p.u3*p.v6 + p.b10*p.u3*(p.f7 + p.x8) + p.b10*p.u3*p.x9 + p.b10*p.v5*(p.f7 + p.x8) + p.b10*p.v5*p.x9 + p.b10*p.v6*(p.f7 + p.x8) + p.b10*p.v6*p.x9 + p.b4*p.c*p.e1 + p.b4*p.c*p.u2 + p.b4*p.c*p.u3 + p.b4*p.c*p.v6 + p.b4*p.c*p.x9 + p.b4*p.e1*p.u3 + p.b4*p.e1*p.v6 + p.b4*p.e1*(p.f7 + p.x8) + p.b4*p.e1*p.x9 + p.b4*p.u2*p.v6 + p.b4*p.u2*(p.f7 + p.x8) + p.b4*p.u2*p.x9 + p.b4*p.u3*p.v6 + p.b4*p.u3*(p.f7 + p.x8) + p.b4*p.u3*p.x9 + p.b4*p.v6*(p.f7 + p.x8) + p.b4*p.v6*p.x9 + p.c*p.e1*p.v5 + p.c*p.e1*p.v6 + p.c*p.e1*p.x9 + p.c*p.e4*p.u2 + p.c*p.e4*p.u3 + p.c*p.e4*p.x9 + p.c*p.u2*p.v5 + p.c*p.u2*p.v6 + p.c*p.u2*p.x9 + p.c*p.u3*p.v5 + p.c*p.u3*p.v6 + p.c*p.u3*p.x9 + p.c*p.v5*p.x9 + p.c*p.v6*p.x9 + p.e1*p.v5*(p.f7 + p.x8) + p.e1*p.v5*p.x9 + p.e1*p.v6*(p.f7 + p.x8) + p.e1*p.v6*p.x9 + p.e4*p.u2*(p.f7 + p.x8) + p.e4*p.u2*p.x9 + p.e4*p.u3*(p.f7 + p.x8) + p.e4*p.u3*p.x9 + p.u2*p.v5*(p.f7 + p.x8) + p.u2*p.v5*p.x9 + p.u2*p.v6*(p.f7 + p.x8) + p.u2*p.v6*p.x9 + p.u3*p.v5*(p.f7 + p.x8) + p.u3*p.v5*p.x9 + p.u3*p.v6*(p.f7 + p.x8) + p.u3*p.v6*p.x9
def g1P4 (p : ParamsG1) : ℝ := p.a*p.b10*p.c*p.v5 + p.a*p.b10*p.c*p.v6 + p.a*p.b10*p.c*p.x9 + p.a*p.b10*p.v5*(p.f7 + p.x8) + p.a*p.b10*p.v5*p.x9 + p.a*p.b10*p.v6*(p.f7 + p.x8) + p.a*p.b10*p.v6*p.x9 + p.a*p.b4*p.c*p.u3 + p.a*p.b4*p.c*p.v6 + p.a*p.b4*p.c*p.x9 + p.a*p.b4*p.u3*p.v6 + p.a*p.b4*p.u3*(p.f7 + p.x8) + p.a*p.b4*p.u3*p.x9 + p.a*p.b4*p.v6*(p.f7 + p.x8) + p.a*p.b4*p.v6*p.x9 + p.a*p.c*p.e4*p.u3 + p.a*p.c*p.e4*p.x9 + p.a*p.c*p.u3*p.v5 + p.a*p.c*p.u3*p.v6 + p.a*p.c*p.u3*p.x9 + p.a*p.c*p.v5*p.x9 + p.a*p.c*p.v6*p.x9 + p.a*p.e4*p.u3*(p.f7 + p.x8) + p.a*p.e4*p.u3*p.x9 + p.a*p.u3*p.v5*(p.f7 + p.x8) + p.a*p.u3*p.v5*p.x9 + p.a*p.u3*p.v6*(p.f7 + p.x8) + p.a*p.u3*p.v6*p.x9 + p.b10*p.c*p.e1*p.v5 + p.b10*p.c*p.e1*p.v6 + p.b10*p.c*p.e1*p.x9 + p.b10*p.c*p.e4*p.u2 + p.b10*p.c*p.e4*p.u3 + p.b10*p.c*p.e4*p.x9 + p.b10*p.c*p.u2*p.v5 + p.b10*p.c*p.u2*p.v6 + p.b10*p.c*p.u2*p.x9 + p.b10*p.c*p.u3*p.v5 + p.b10*p.c*p.u3*p.v6 + p.b10*p.c*p.u3*p.x9 + p.b10*p.c*p.v5*p.x9 + p.b10*p.c*p.v6*p.x9 + p.b10*p.e1*p.v5*(p.f7 + p.x8) + p.b10*p.e1*p.v5*p.x9 + p.b10*p.e1*p.v6*(p.f7 + p.x8) + p.b10*p.e1*p.v6*p.x9 + p.b10*p.e4*p.u2*(p.f7 + p.x8) + p.b10*p.e4*p.u2*p.x9 + p.b10*p.e4*p.u3*(p.f7 + p.x8) + p.b10*p.e4*p.u3*p.x9 + p.b10*p.u2*p.v5*(p.f7 + p.x8) + p.b10*p.u2*p.v5*p.x9 + p.b10*p.u2*p.v6*(p.f7 + p.x8) + p.b10*p.u2*p.v6*p.x9 + p.b10*p.u3*p.v5*(p.f7 + p.x8) + p.b10*p.u3*p.v5*p.x9 + p.b10*p.u3*p.v6*(p.f7 + p.x8) + p.b10*p.u3*p.v6*p.x9 + p.b4*p.c*p.e1*p.u3 + p.b4*p.c*p.e1*p.v6 + p.b4*p.c*p.e1*p.x9 + p.b4*p.c*p.u2*p.v6 + p.b4*p.c*p.u2*p.x9 + p.b4*p.c*p.u3*p.v6 + p.b4*p.c*p.u3*p.x9 + p.b4*p.e1*p.u3*(p.f7 + p.x8) + p.b4*p.e1*p.u3*p.x9 + p.b4*p.e1*p.v6*(p.f7 + p.x8) + p.b4*p.e1*p.v6*p.x9 + p.b4*p.u2*p.v6*(p.f7 + p.x8) + p.b4*p.u2*p.v6*p.x9 + p.b4*p.u3*p.v6*(p.f7 + p.x8) + p.b4*p.u3*p.v6*p.x9 + p.c*p.e1*p.v5*p.x9 + p.c*p.e1*p.v6*p.x9 + p.c*p.e4*p.u2*p.x9 + p.c*p.e4*p.u3*p.x9 + p.c*p.u2*p.v5*p.x9 + p.c*p.u2*p.v6*p.x9 + p.c*p.u3*p.v5*p.x9 + p.c*p.u3*p.v6*p.x9
def g1N4 (p : ParamsG1) : ℝ := p.a*p.b10*p.e4*p.v6 + p.b4*p.c*p.f10*p.v6
def g1C4 (p : ParamsG1) : ℝ := g1P4 p - g1N4 p
def g1P5 (p : ParamsG1) : ℝ := p.a*p.b10*p.c*p.v5*p.x9 + p.a*p.b10*p.c*p.v6*p.x9 + p.a*p.b4*p.c*p.u3*p.v6 + p.a*p.b4*p.c*p.u3*p.x9 + p.a*p.b4*p.u3*p.v6*(p.f7 + p.x8) + p.a*p.b4*p.u3*p.v6*p.x9 + p.a*p.c*p.e4*p.u3*p.x9 + p.a*p.c*p.u3*p.v5*p.x9 + p.a*p.c*p.u3*p.v6*p.x9 + p.b10*p.c*p.e1*p.v5*p.x9 + p.b10*p.c*p.e1*p.v6*p.x9 + p.b10*p.c*p.e4*p.u2*p.x9 + p.b10*p.c*p.e4*p.u3*p.x9 + p.b10*p.c*p.u2*p.v5*p.x9 + p.b10*p.c*p.u2*p.v6*p.x9 + p.b10*p.c*p.u3*p.v5*p.x9 + p.b10*p.c*p.u3*p.v6*p.x9 + p.b4*p.c*p.e1*p.u3*p.x9
def g1N5 (p : ParamsG1) : ℝ := p.a*p.b10*p.c*p.e4*p.v6 + p.a*p.b10*p.e4*p.v6*(p.f7 + p.x8) + p.a*p.b10*p.e4*p.v6*p.x9 + p.a*p.b4*p.c*p.f10*p.v6 + p.a*p.c*p.e4*p.f10*p.v6 + p.b4*p.c*p.e1*p.f10*p.v6 + p.b4*p.c*p.f10*p.u2*p.v6 + p.b4*p.c*p.f10*p.u3*p.v6
def g1C5 (p : ParamsG1) : ℝ := g1P5 p - g1N5 p
def g1Q11 (p : ParamsG1) : ℝ := p.a + p.b10 + p.c + p.e1 + p.e4 + p.u2 + p.u3 + p.v5 + p.v6 + (p.f7 + p.x8) + p.x9

def g2C1 (p : ParamsG2) : ℝ := p.a + p.b10 + p.b4 + p.c + p.e1 + p.e4 + p.u2 + p.u3 + p.v5 + p.v6 + (p.f10 + p.y11) + p.y12
def g2C2 (p : ParamsG2) : ℝ := p.a*p.b10 + p.a*p.b4 + p.a*p.c + p.a*p.e4 + p.a*p.u3 + p.a*p.v5 + p.a*p.v6 + p.a*(p.f10 + p.y11) + p.a*p.y12 + p.b10*p.c + p.b10*p.e1 + p.b10*p.e4 + p.b10*p.f7 + p.b10*p.u2 + p.b10*p.u3 + p.b10*p.v5 + p.b10*p.v6 + p.b10*p.y12 + p.b4*p.c + p.b4*p.e1 + p.b4*p.u2 + p.b4*p.u3 + p.b4*p.v6 + p.b4*(p.f10 + p.y11) + p.b4*p.y12 + p.c*p.e1 + p.c*p.e4 + p.c*p.u2 + p.c*p.u3 + p.c*p.v5 + p.c*p.v6 + p.c*(p.f10 + p.y11) + p.c*p.y12 + p.e1*p.v5 + p.e1*p.v6 + p.e1*(p.f10 + p.y11) + p.e1*p.y12 + p.e4*p.u2 + p.e4*p.u3 + p.e4*(p.f10 + p.y11) + p.e4*p.y12 + p.u2*p.v5 + p.u2*p.v6 + p.u2*(p.f10 + p.y11) + p.u2*p.y12 + p.u3*p.v5 + p.u3*p.v6 + p.u3*(p.f10 + p.y11) + p.u3*p.y12 + p.v5*(p.f10 + p.y11) + p.v5*p.y12 + p.v6*(p.f10 + p.y11) + p.v6*p.y12
def g2C3 (p : ParamsG2) : ℝ := p.a*p.b10*p.c + p.a*p.b10*p.e4 + p.a*p.b10*p.f7 + p.a*p.b10*p.u3 + p.a*p.b10*p.v5 + p.a*p.b10*p.v6 + p.a*p.b10*p.y12 + p.a*p.b4*p.c + p.a*p.b4*p.u3 + p.a*p.b4*p.v6 + p.a*p.b4*(p.f10 + p.y11) + p.a*p.b4*p.y12 + p.a*p.c*p.e4 + p.a*p.c*p.u3 + p.a*p.c*p.v5 + p.a*p.c*p.v6 + p.a*p.c*(p.f10 + p.y11) + p.a*p.c*p.y12 + p.a*p.e4*p.u3 + p.a*p.e4*(p.f10 + p.y11) + p.a*p.e4*p.y12 + p.a*p.u3*p.v5 + p.a*p.u3*p.v6 + p.a*p.u3*(p.f10 + p.y11) + p.a*p.u3*p.y12 + p.a*p.v5*(p.f10 + p.y11) + p.a*p.v5*p.y12 + p.a*p.v6*(p.f10 + p.y11) + p.a*p.v6*p.y12 + p.b10*p.c*p.e1 + p.b10*p.c*p.e4 + p.b10*p.c*p.u2 + p.b10*p.c*p.u3 + p.b10*p.c*p.v5 + p.b10*p.c*p.v6 + p.b10*p.c*p.y12 + p.b10*p.e1*p.f7 + p.b10*p.e1*p.v5 + p.b10*p.e1*p.v6 + p.b10*p.e1*p.y12 + p.b10*p.e4*p.f7 + p.b10*p.e4*p.u2 + p.b10*p.e4*p.u3 + p.b10*p.e4*p.y12 + p.b10*p.f7*p.u2 + p.b10*p.f7*p.u3 + p.b10*p.f7*p.v5 + p.b10*p.f7*p.v6 + p.b10*p.u2*p.v5 + p.b10*p.u2*p.v6 + p.b10*p.u2*p.y12 + p.b10*p.u3*p.v5 + p.b10*p.u3*p.v6 + p.b10*p.u3*p.y12 + p.b10*p.v5*p.y12 + p.b10*p.v6*p.y12 + p.b4*p.c*p.e1 + p.b4*p.c*p.u2 + p.b4*p.c*p.u3 + p.b4*p.c*(p.f10 + p.y11) + p.b4*p.c*p.y12 + p.b4*p.e1*p.u3 + p.b4*p.e1*p.v6 + p.b4*p.e1*(p.f10 + p.y11) + p.b4*p.e1*p.y12 + p.b4*p.u2*p.v6 + p.b4*p.u2*(p.f10 + p.y11) + p.b4*p.u2*p.y12 + p.b4*p.u3*p.v6 + p.b4*p.u3*(p.f10 + p.y11) + p.b4*p.u3*p.y12 + p.b4*p.v6*(p.f10 + p.y11) + p.b4*p.v6*p.y12 + p.c*p.e1*p.v5 + p.c*p.e1*p.v6 + p.c*p.e1*(p.f10 + p.y11) + p.c*p.e1*p.y12 + p.c*p.e4*p.u2 + p.c*p.e4*p.u3 + p.c*p.e4*(p.f10 + p.y11) + p.c*p.e4*p.y12 + p.c*p.u2*p.v5 + p.c*p.u2*p.v6 + p.c*p.u2*(p.f10 + p.y11) + p.c*p.u2*p.y12 + p.c*p.u3*p.v5 + p.c*p.u3*p.v6 + p.c*p.u3*(p.f10 + p.y11) + p.c*p.u3*p.y12 + p.c*p.v5*(p.f10 + p.y11) + p.c*p.v5*p.y12 + p.c*p.v6*(p.f10 + p.y11) + p.c*p.v6*p.y12 + p.e1*p.v5*(p.f10 + p.y11) + p.e1*p.v5*p.y12 + p.e1*p.v6*(p.f10 + p.y11) + p.e1*p.v6*p.y12 + p.e4*p.u2*(p.f10 + p.y11) + p.e4*p.u2*p.y12 + p.e4*p.u3*(p.f10 + p.y11) + p.e4*p.u3*p.y12 + p.u2*p.v5*(p.f10 + p.y11) + p.u2*p.v5*p.y12 + p.u2*p.v6*(p.f10 + p.y11) + p.u2*p.v6*p.y12 + p.u3*p.v5*(p.f10 + p.y11) + p.u3*p.v5*p.y12 + p.u3*p.v6*(p.f10 + p.y11) + p.u3*p.v6*p.y12
def g2C4 (p : ParamsG2) : ℝ := p.a*p.b10*p.c*p.e4 + p.a*p.b10*p.c*p.u3 + p.a*p.b10*p.c*p.v5 + p.a*p.b10*p.c*p.v6 + p.a*p.b10*p.c*p.y12 + p.a*p.b10*p.e4*p.f7 + p.a*p.b10*p.e4*p.u3 + p.a*p.b10*p.f7*p.u3 + p.a*p.b10*p.f7*p.v5 + p.a*p.b10*p.f7*p.v6 + p.a*p.b10*p.u3*p.v5 + p.a*p.b10*p.u3*p.v6 + p.a*p.b10*p.v5*p.y12 + p.a*p.b10*p.v6*p.y12 + p.a*p.b4*p.c*p.u3 + p.a*p.b4*p.c*(p.f10 + p.y11) + p.a*p.b4*p.c*p.y12 + p.a*p.b4*p.u3*p.v6 + p.a*p.b4*p.u3*(p.f10 + p.y11) + p.a*p.b4*p.u3*p.y12 + p.a*p.b4*p.v6*(p.f10 + p.y11) + p.a*p.b4*p.v6*p.y12 + p.a*p.c*p.e4*p.u3 + p.a*p.c*p.e4*(p.f10 + p.y11) + p.a*p.c*p.e4*p.y12 + p.a*p.c*p.u3*p.v5 + p.a*p.c*p.u3*p.v6 + p.a*p.c*p.u3*(p.f10 + p.y11) + p.a*p.c*p.u3*p.y12 + p.a*p.c*p.v5*(p.f10 + p.y11) + p.a*p.c*p.v5*p.y12 + p.a*p.c*p.v6*(p.f10 + p.y11) + p.a*p.c*p.v6*p.y12 + p.a*p.e4*p.u3*(p.f10 + p.y11) + p.a*p.e4*p.u3*p.y12 + p.a*p.u3*p.v5*(p.f10 + p.y11) + p.a*p.u3*p.v5*p.y12 + p.a*p.u3*p.v6*(p.f10 + p.y11) + p.a*p.u3*p.v6*p.y12 + p.b10*p.c*p.e1*p.v5 + p.b10*p.c*p.e1*p.v6 + p.b10*p.c*p.e1*p.y12 + p.b10*p.c*p.e4*p.u2 + p.b10*p.c*p.e4*p.u3 + p.b10*p.c*p.e4*p.y12 + p.b10*p.c*p.u2*p.v5 + p.b10*p.c*p.u2*p.v6 + p.b10*p.c*p.u2*p.y12 + p.b10*p.c*p.u3*p.v5 + p.b10*p.c*p.u3*p.v6 + p.b10*p.c*p.u3*p.y12 + p.b10*p.c*p.v5*p.y12 + p.b10*p.c*p.v6*p.y12 + p.b10*p.e1*p.f7*p.v5 + p.b10*p.e1*p.f7*p.v6 + p.b10*p.e1*p.v5*p.y12 + p.b10*p.e1*p.v6*p.y12 + p.b10*p.e4*p.f7*p.u2 + p.b10*p.e4*p.f7*p.u3 + p.b10*p.e4*p.u2*p.y12 + p.b10*p.e4*p.u3*p.y12 + p.b10*p.f7*p.u2*p.v5 + p.b10*p.f7*p.u2*p.v6 + p.b10*p.f7*p.u3*p.v5 + p.b10*p.f7*p.u3*p.v6 + p.b10*p.u2*p.v5*p.y12 + p.b10*p.u2*p.v6*p.y12 + p.b10*p.u3*p.v5*p.y12 + p.b10*p.u3*p.v6*p.y12 + p.b4*p.c*p.e1*p.u3 + p.b4*p.c*p.e1*(p.f10 + p.y11) + p.b4*p.c*p.e1*p.y12 + p.b4*p.c*p.u2*(p.f10 + p.y11) + p.b4*p.c*p.u2*p.y12 + p.b4*p.c*p.u3*(p.f10 + p.y11) + p.b4*p.c*p.u3*p.y12 + p.b4*p.e1*p.u3*(p.f10 + p.y11) + p.b4*p.e1*p.u3*p.y12 + p.b4*p.e1*p.v6*(p.f10 + p.y11) + p.b4*p.e1*p.v6*p.y12 + p.b4*p.u2*p.v6*(p.f10 + p.y11) + p.b4*p.u2*p.v6*p.y12 + p.b4*p.u3*p.v6*(p.f10 + p.y11) + p.b4*p.u3*p.v6*p.y12 + p.c*p.e1*p.v5*(p.f10 + p.y11) + p.c*p.e1*p.v5*p.y12 + p.c*p.e1*p.v6*(p.f10 + p.y11) + p.c*p.e1*p.v6*p.y12 + p.c*p.e4*p.u2*(p.f10 + p.y11) + p.c*p.e4*p.u2*p.y12 + p.c*p.e4*p.u3*(p.f10 + p.y11) + p.c*p.e4*p.u3*p.y12 + p.c*p.u2*p.v5*(p.f10 + p.y11) + p.c*p.u2*p.v5*p.y12 + p.c*p.u2*p.v6*(p.f10 + p.y11) + p.c*p.u2*p.v6*p.y12 + p.c*p.u3*p.v5*(p.f10 + p.y11) + p.c*p.u3*p.v5*p.y12 + p.c*p.u3*p.v6*(p.f10 + p.y11) + p.c*p.u3*p.v6*p.y12
def g2P5 (p : ParamsG2) : ℝ := p.a*p.b10*p.c*p.e4*p.u3 + p.a*p.b10*p.c*p.u3*p.v5 + p.a*p.b10*p.c*p.u3*p.v6 + p.a*p.b10*p.c*p.v5*p.y12 + p.a*p.b10*p.c*p.v6*p.y12 + p.a*p.b10*p.e4*p.f7*p.u3 + p.a*p.b10*p.f7*p.u3*p.v5 + p.a*p.b10*p.f7*p.u3*p.v6 + p.a*p.b4*p.c*p.u3*(p.f10 + p.y11) + p.a*p.b4*p.c*p.u3*p.y12 + p.a*p.b4*p.u3*p.v6*(p.f10 + p.y11) + p.a*p.b4*p.u3*p.v6*p.y12 + p.a*p.c*p.e4*p.u3*(p.f10 + p.y11) + p.a*p.c*p.e4*p.u3*p.y12 + p.a*p.c*p.u3*p.v5*(p.f10 + p.y11) + p.a*p.c*p.u3*p.v5*p.y12 + p.a*p.c*p.u3*p.v6*(p.f10 + p.y11) + p.a*p.c*p.u3*p.v6*p.y12 + p.b10*p.c*p.e1*p.v5*p.y12 + p.b10*p.c*p.e1*p.v6*p.y12 + p.b10*p.c*p.e4*p.u2*p.y12 + p.b10*p.c*p.e4*p.u3*p.y12 + p.b10*p.c*p.u2*p.v5*p.y12 + p.b10*p.c*p.u2*p.v6*p.y12 + p.b10*p.c*p.u3*p.v5*p.y12 + p.b10*p.c*p.u3*p.v6*p.y12 + p.b4*p.c*p.e1*p.u3*(p.f10 + p.y11) + p.b4*p.c*p.e1*p.u3*p.y12
def g2N5 (p : ParamsG2) : ℝ := p.a*p.b10*p.e4*p.v6*p.y12
def g2C5 (p : ParamsG2) : ℝ := g2P5 p - g2N5 p

private lemma det_fin5_explicit (A : Matrix (Fin 5) (Fin 5) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
      A 0 4 * (A.submatrix Fin.succ (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_five, Fin.succAbove_zero]
  ring

private lemma det_fin4_explicit (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
      A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det -
      A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove_zero]
  ring

private lemma det_fin3_explicit (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  rw [Matrix.det_fin_three]
  ring

lemma G1_mat_charpoly_eval (p : ParamsG1) (t : ℝ) :
    (G1_mat p).charpoly.eval t =
      t ^ 5 + g1C1 p * t ^ 4 + g1C2 p * t ^ 3 + g1C3 p * t ^ 2 + g1C4 p * t + g1C5 p := by
  rw [Matrix.eval_charpoly]
  rw [det_fin5_explicit]
  simp only [det_fin4_explicit, det_fin3_explicit, Matrix.submatrix_apply, Matrix.sub_apply,
    G1_mat,
    g1C1, g1C2, g1C3, g1C4, g1P4, g1N4, g1C5, g1P5, g1N5]
  norm_num [Fin.succ, Fin.succAbove]
  ring

lemma G2_mat_charpoly_eval (p : ParamsG2) (t : ℝ) :
    (G2_mat p).charpoly.eval t =
      t ^ 5 + g2C1 p * t ^ 4 + g2C2 p * t ^ 3 + g2C3 p * t ^ 2 + g2C4 p * t + g2C5 p := by
  rw [Matrix.eval_charpoly]
  rw [det_fin5_explicit]
  simp only [det_fin4_explicit, det_fin3_explicit, Matrix.submatrix_apply, Matrix.sub_apply,
    G2_mat,
    g2C1, g2C2, g2C3, g2C4, g2C5, g2P5, g2N5]
  norm_num [Fin.succ, Fin.succAbove]
  ring

theorem reducedJacG1_charpoly_formula (p : ParamsG1) :
    (reducedJacG1 p).charpoly =
      X ^ 5 + C (g1C1 p) * X ^ 4 + C (g1C2 p) * X ^ 3 +
      C (g1C3 p) * X ^ 2 + C (g1C4 p) * X + C (g1C5 p) := by
  rw [reducedJacG1_charpoly_eq]
  apply Polynomial.funext
  intro t
  rw [G1_mat_charpoly_eval]
  simp

theorem reducedJacG2_charpoly_formula (p : ParamsG2) :
    (reducedJacG2 p).charpoly =
      X ^ 5 + C (g2C1 p) * X ^ 4 + C (g2C2 p) * X ^ 3 +
      C (g2C3 p) * X ^ 2 + C (g2C4 p) * X + C (g2C5 p) := by
  rw [reducedJacG2_charpoly_eq]
  apply Polynomial.funext
  intro t
  rw [G2_mat_charpoly_eval]
  simp

lemma coeff_deg5_poly (c1 c2 c3 c4 c5 : ℝ) :
    let P : ℝ[X] := X ^ 5 + C c1 * X ^ 4 + C c2 * X ^ 3 + C c3 * X ^ 2 + C c4 * X + C c5
    P.coeff 4 = c1 ∧ P.coeff 3 = c2 ∧ P.coeff 2 = c3 ∧ P.coeff 1 = c4 ∧ P.coeff 0 = c5 := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [P, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

theorem reducedJacG1_coeffs (p : ParamsG1) :
    hurwitzC1 (reducedJacG1 p) = g1C1 p ∧
    hurwitzC2 (reducedJacG1 p) = g1C2 p ∧
    hurwitzC3 (reducedJacG1 p) = g1C3 p ∧
    hurwitzC4 (reducedJacG1 p) = g1C4 p ∧
    hurwitzC5 (reducedJacG1 p) = g1C5 p ∧
    -(reducedJacG1 p).det = g1C5 p := by
  have hf := reducedJacG1_charpoly_formula p
  have hc := coeff_deg5_poly (g1C1 p) (g1C2 p) (g1C3 p) (g1C4 p) (g1C5 p)
  have hdet : -(reducedJacG1 p).det = (reducedJacG1 p).charpoly.coeff 0 := by
    have hev : (reducedJacG1 p).charpoly.eval 0 = -(reducedJacG1 p).det := by
      rw [Matrix.eval_charpoly]
      simp [Matrix.det_neg]; ring
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    exact hev.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hurwitzC1, hf]
  · simp [hurwitzC2, hf]
  · simp [hurwitzC3, hf]
  · simp [hurwitzC4, hf]
  · simp [hurwitzC5, hf]
  · rw [hdet, hf]; exact hc.2.2.2.2

theorem reducedJacG2_coeffs (p : ParamsG2) :
    hurwitzC1 (reducedJacG2 p) = g2C1 p ∧
    hurwitzC2 (reducedJacG2 p) = g2C2 p ∧
    hurwitzC3 (reducedJacG2 p) = g2C3 p ∧
    hurwitzC4 (reducedJacG2 p) = g2C4 p ∧
    hurwitzC5 (reducedJacG2 p) = g2C5 p ∧
    -(reducedJacG2 p).det = g2C5 p := by
  have hf := reducedJacG2_charpoly_formula p
  have hc := coeff_deg5_poly (g2C1 p) (g2C2 p) (g2C3 p) (g2C4 p) (g2C5 p)
  have hdet : -(reducedJacG2 p).det = (reducedJacG2 p).charpoly.coeff 0 := by
    have hev : (reducedJacG2 p).charpoly.eval 0 = -(reducedJacG2 p).det := by
      rw [Matrix.eval_charpoly]
      simp [Matrix.det_neg]; ring
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    exact hev.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hurwitzC1, hf]
  · simp [hurwitzC2, hf]
  · simp [hurwitzC3, hf]
  · simp [hurwitzC4, hf]
  · simp [hurwitzC5, hf]
  · rw [hdet, hf]; exact hc.2.2.2.2

lemma reducedJacG1_aeval (p : ParamsG1) (z : ℂ) :
    Polynomial.aeval z (reducedJacG1 p).charpoly =
      z ^ 5 + (g1C1 p : ℂ) * z ^ 4 + (g1C2 p : ℂ) * z ^ 3 +
      (g1C3 p : ℂ) * z ^ 2 + (g1C4 p : ℂ) * z + (g1C5 p : ℂ) := by
  rw [reducedJacG1_charpoly_formula]
  simp

lemma reducedJacG2_aeval (p : ParamsG2) (z : ℂ) :
    Polynomial.aeval z (reducedJacG2 p).charpoly =
      z ^ 5 + (g2C1 p : ℂ) * z ^ 4 + (g2C2 p : ℂ) * z ^ 3 +
      (g2C3 p : ℂ) * z ^ 2 + (g2C4 p : ℂ) * z + (g2C5 p : ℂ) := by
  rw [reducedJacG2_charpoly_formula]
  simp

/-! ## Mass-Action Steady-State Constraint for `G1` -/

/-- Any positive mass-action steady state `(κ, x)` of `G1` induces strictly positive
partial derivatives satisfying the exact flux-balance identity
`e₄ f₁₀ v₆ (u₂ + u₃) (x₈ + x₉) = e₁ f₇ u₃ x₉ (v₅ + v₆)`. -/
theorem massAction_steadyState_G1 (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ)
    (hκ : ∀ i, 0 < κ i) (hx : ∀ i, 0 < x i) (hss : massActionRHS_G1 κ x = 0) :
    let p := massActionParamsG1 κ x
    p.Pos ∧
    p.e4 * p.f10 * p.v6 * (p.u2 + p.u3) * (p.x8 + p.x9) =
      p.e1 * p.f7 * p.u3 * p.x9 * (p.v5 + p.v6) := by
  have hpos : (massActionParamsG1 κ x).Pos := by
    refine ⟨mul_pos (hκ 0) (hx 6), mul_pos (hκ 3) (hx 6), mul_pos (hκ 9) (hx 7),
      mul_pos (hκ 6) (hx 7), mul_pos (hκ 0) (hx 0), mul_pos (hκ 3) (hx 5),
      mul_pos (hκ 6) (hx 1), mul_pos (hκ 9) (hx 5), hκ 1, hκ 2, hκ 4, hκ 5, hκ 7, hκ 8⟩
  have h0 : massActionRHS_G1 κ x 0 = 0 := congrFun hss 0
  have h1 : massActionRHS_G1 κ x 1 = 0 := congrFun hss 1
  have h2 : massActionRHS_G1 κ x 2 = 0 := congrFun hss 2
  have h3 : massActionRHS_G1 κ x 3 = 0 := congrFun hss 3
  have h4 : massActionRHS_G1 κ x 4 = 0 := congrFun hss 4
  simp only [massActionRHS_G1, stoichG1, massActionFluxG1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  -- From steady-state equations:
  --   e_KS0 (h2): κ0 x0 x6 = (κ1 + κ2) x2
  --   e_S0  (h0): κ0 x0 x6 = κ1 x2 + κ9 x5 x7  =>  κ2 x2 = κ9 x5 x7
  --   e_KS1 (h3): κ3 x5 x6 = (κ4 + κ5) x3
  --   e_FS2 (h4): κ6 x1 x7 = (κ7 + κ8) x4
  --   e_S2  (h1): κ5 x3 + κ7 x4 = κ6 x1 x7     =>  κ5 x3 = κ8 x4
  have hA : κ 0 * x 0 * x 6 = (κ 1 + κ 2) * x 2 := by linarith
  have hB : κ 2 * x 2 = κ 9 * x 5 * x 7 := by linarith
  have hC : κ 3 * x 5 * x 6 = (κ 4 + κ 5) * x 3 := by linarith
  have hD : κ 6 * x 1 * x 7 = (κ 7 + κ 8) * x 4 := by linarith
  have hE : κ 5 * x 3 = κ 8 * x 4 := by linarith
  -- Multiply (κ3 x5 * κ9 x5 * κ5 * (κ1+κ2) * (κ7+κ8)) * (x2 * x3 * x4 * x6 * x7)
  -- and cancel x2 * x3 * x4 * x6 * x7 > 0!
  have hprod :
      (κ 3 * x 5 * (κ 9 * x 5) * κ 5 * (κ 1 + κ 2) * (κ 7 + κ 8)) * (x 2 * x 3 * x 4 * x 6 * x 7) =
      (κ 0 * x 0 * (κ 6 * x 1) * κ 2 * κ 8 * (κ 4 + κ 5)) * (x 2 * x 3 * x 4 * x 6 * x 7) := by
    calc
      (κ 3 * x 5 * (κ 9 * x 5) * κ 5 * (κ 1 + κ 2) * (κ 7 + κ 8)) * (x 2 * x 3 * x 4 * x 6 * x 7)
          = (κ 3 * x 5 * x 6) * (κ 9 * x 5 * x 7) * (κ 5 * x 3) * ((κ 1 + κ 2) * x 2) * ((κ 7 + κ 8) * x 4) := by ring
      _ = ((κ 4 + κ 5) * x 3) * (κ 2 * x 2) * (κ 8 * x 4) * (κ 0 * x 0 * x 6) * (κ 6 * x 1 * x 7) := by
            rw [hC, ← hB, hE, ← hA, ← hD]
      _ = (κ 0 * x 0 * (κ 6 * x 1) * κ 2 * κ 8 * (κ 4 + κ 5)) * (x 2 * x 3 * x 4 * x 6 * x 7) := by ring
  have hne : x 2 * x 3 * x 4 * x 6 * x 7 ≠ 0 := by
    have : 0 < x 2 * x 3 * x 4 * x 6 * x 7 :=
      mul_pos (mul_pos (mul_pos (mul_pos (hx 2) (hx 3)) (hx 4)) (hx 6)) (hx 7)
    exact ne_of_gt this
  exact ⟨hpos, mul_right_cancel₀ hne hprod⟩

end HopfCRNT
