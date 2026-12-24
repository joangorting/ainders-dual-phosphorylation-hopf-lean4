/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Definitions for Three-Intermediate Dual-Phosphorylation Networks `G1` and `G2`

Pure mathematical definitions for the two three-intermediate sequential distributive
dual-phosphorylation networks `G1` (intermediates `KS0, KS1, FS2`) and `G2`
(intermediates `KS0, KS1, FS1`) of Feliu & Kaihnsa (arXiv:2405.16179, up to
species relabelling) in the parameter-rich kinetic notation of Vassena (arXiv:2608.27081), their 8-species stoichiometric matrices, conservation laws,
parameter-rich reduced `5 × 5` Jacobians, mass-action steady-state kinetics,
generalized mass-action (GMA) ODE realization, and Routh–Hurwitz determinants.
-/

@[expose] public section

namespace HopfCRNT

open Matrix Polynomial

/-! ## Degree-5 Characteristic Polynomial Coefficients and Hurwitz Determinants -/

/-- Coefficient `c₁` of `λ⁴` in the monic degree-5 characteristic polynomial `M.charpoly`. -/
noncomputable def hurwitzC1 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := M.charpoly.coeff 4

/-- Coefficient `c₂` of `λ³` in `M.charpoly`. -/
noncomputable def hurwitzC2 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := M.charpoly.coeff 3

/-- Coefficient `c₃` of `λ²` in `M.charpoly`. -/
noncomputable def hurwitzC3 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := M.charpoly.coeff 2

/-- Coefficient `c₄` of `λ¹` in `M.charpoly`. -/
noncomputable def hurwitzC4 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := M.charpoly.coeff 1

/-- Constant term `c₅ = -det(M)` of `M.charpoly`. -/
noncomputable def hurwitzC5 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ := M.charpoly.coeff 0

/-- Second Hurwitz determinant `Δ₂ = c₁ c₂ - c₃`. -/
noncomputable def hurwitzD2 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  hurwitzC1 M * hurwitzC2 M - hurwitzC3 M

/-- Third Hurwitz determinant `Δ₃ = c₃ Δ₂ - c₁² c₄ + c₁ c₅`. -/
noncomputable def hurwitzD3 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  hurwitzC3 M * hurwitzD2 M - hurwitzC1 M ^ 2 * hurwitzC4 M + hurwitzC1 M * hurwitzC5 M

/-- Auxiliary Hurwitz minor `B₁ = c₂ Δ₂ - c₁ c₄ + c₅`. -/
noncomputable def hurwitzB1 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  hurwitzC2 M * hurwitzD2 M - hurwitzC1 M * hurwitzC4 M + hurwitzC5 M

/-- Fourth Hurwitz determinant `Δ₄ = c₄ Δ₃ - c₅ B₁`. -/
noncomputable def hurwitzD4 (M : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  hurwitzC4 M * hurwitzD3 M - hurwitzC5 M * hurwitzB1 M

/-- A `5 × 5` real matrix is strictly Hurwitz-stable if every complex root of its
characteristic polynomial has strictly negative real part. -/
def IsHurwitzStable (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.re < 0

/-- A `5 × 5` real matrix has no nonzero purely imaginary eigenvalues. -/
def HasNoPureImagEigenvalue (M : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ ω : ℝ, ω ≠ 0 → Polynomial.aeval ((ω : ℂ) * Complex.I) M.charpoly ≠ 0

/-! ## Shared Stoichiometric Reduction Basis (8 Species, 3 Conservation Laws) -/

/-- Conservation law matrix `W` (`3 × 8`) for species ordered
`(S₀, S₂, KS₀, KS₁, FS*, S₁, K, F)`, encoding total substrate `S_tot`,
total kinase `K_tot`, and total phosphatase `F_tot`. -/
def conservationMat : Matrix (Fin 3) (Fin 8) ℝ :=
  !![1, 1, 1, 1, 1, 1, 0, 0;
     0, 0, 1, 1, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 0, 1]

/-- Stoichiometric subspace basis matrix `E` (`8 × 5`) with `conservationMat * E = 0`,
parameterizing tangent vectors by independent coordinates `(S₀, S₂, KS₀, KS₁, FS*)`. -/
def stoichBasis : Matrix (Fin 8) (Fin 5) ℝ :=
  !![ 1,  0,  0,  0,  0;
      0,  1,  0,  0,  0;
      0,  0,  1,  0,  0;
      0,  0,  0,  1,  0;
      0,  0,  0,  0,  1;
     -1, -1, -1, -1, -1;
      0,  0, -1, -1,  0;
      0,  0,  0,  0, -1]

/-- Coordinate projection `R` (`5 × 8`) satisfying `R * stoichBasis = 1`. -/
def stoichProj : Matrix (Fin 5) (Fin 8) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0]

/-! ## Network `G1` (`KS₀, KS₁, FS₂`): Stoichiometry, Reduced Jacobian, Mass Action, and GMA -/

/-- `8 × 10` stoichiometric matrix of network `G1` (`KS₀, KS₁, FS₂`):
species `(S₀, S₂, KS₀, KS₁, FS₂, S₁, K, F)` and reactions
`r₁: S₀+K→KS₀`, `r₂: KS₀→S₀+K`, `r₃: KS₀→S₁+K`, `r₄: S₁+K→KS₁`, `r₅: KS₁→S₁+K`,
`r₆: KS₁→S₂+K`, `r₇: S₂+F→FS₂`, `r₈: FS₂→S₂+F`, `r₉: FS₂→S₁+F`, `r₁₀: S₁+F→S₀+F`. -/
def stoichG1 : Matrix (Fin 8) (Fin 10) ℝ :=
  -- cols (0..9): r1  r2  r3  r4  r5  r6  r7  r8  r9  r10
  !![-1,  1,  0,  0,  0,  0,  0,  0,  0,  1; -- row 0 (S₀):  r1=-1, r2=+1, r10=+1
      0,  0,  0,  0,  0,  1, -1,  1,  0,  0; -- row 1 (S₂):  r6=+1, r7=-1, r8=+1
      1, -1, -1,  0,  0,  0,  0,  0,  0,  0; -- row 2 (KS₀): r1=+1, r2=-1, r3=-1
      0,  0,  0,  1, -1, -1,  0,  0,  0,  0; -- row 3 (KS₁): r4=+1, r5=-1, r6=-1
      0,  0,  0,  0,  0,  0,  1, -1, -1,  0; -- row 4 (FS₂): r7=+1, r8=-1, r9=-1
      0,  0,  1, -1,  1,  0,  0,  0,  1, -1; -- row 5 (S₁):  r3=+1, r4=-1, r5=+1, r9=+1, r10=-1
     -1,  1,  1, -1,  1,  1,  0,  0,  0,  0; -- row 6 (K):   r1=-1, r2=+1, r3=+1, r4=-1, r5=+1, r6=+1
      0,  0,  0,  0,  0,  0, -1,  1,  1,  0] -- row 7 (F):   r7=-1, r8=+1, r9=+1, r10=0

/-- The 14 positive partial derivatives of reaction rates with respect to reactant
concentrations for network `G1`. -/
structure ParamsG1 where
  a   : ℝ
  b4  : ℝ
  b10 : ℝ
  c   : ℝ
  e1  : ℝ
  e4  : ℝ
  f7  : ℝ
  f10 : ℝ
  u2  : ℝ
  u3  : ℝ
  v5  : ℝ
  v6  : ℝ
  x8  : ℝ
  x9  : ℝ

/-- Strict positivity of all 14 partial derivatives of `G1`. -/
def ParamsG1.Pos (p : ParamsG1) : Prop :=
  0 < p.a ∧ 0 < p.b4 ∧ 0 < p.b10 ∧ 0 < p.c ∧ 0 < p.e1 ∧ 0 < p.e4 ∧
  0 < p.f7 ∧ 0 < p.f10 ∧ 0 < p.u2 ∧ 0 < p.u3 ∧ 0 < p.v5 ∧ 0 < p.v6 ∧
  0 < p.x8 ∧ 0 < p.x9

/-- Reaction-rate Jacobian `V_G1(p)` (`10 × 8`) of network `G1` in parameter-rich kinetics. -/
def rateJacG1 (p : ParamsG1) : Matrix (Fin 10) (Fin 8) ℝ :=
  -- cols (0..7): S₀  S₂   KS₀   KS₁   FS₂   S₁     K     F
  !![p.a, 0,   0,    0,    0,    0,     p.e1, 0;     -- row 0 (r1:  S₀+K→KS₀):  col 0 (S₀)=a,   col 6 (K)=e1
     0,   0,   p.u2, 0,    0,    0,     0,    0;     -- row 1 (r2:  KS₀→S₀+K):  col 2 (KS₀)=u2
     0,   0,   p.u3, 0,    0,    0,     0,    0;     -- row 2 (r3:  KS₀→S₁+K):  col 2 (KS₀)=u3
     0,   0,   0,    0,    0,    p.b4,  p.e4, 0;     -- row 3 (r4:  S₁+K→KS₁):  col 5 (S₁)=b4,  col 6 (K)=e4
     0,   0,   0,    p.v5, 0,    0,     0,    0;     -- row 4 (r5:  KS₁→S₁+K):  col 3 (KS₁)=v5
     0,   0,   0,    p.v6, 0,    0,     0,    0;     -- row 5 (r6:  KS₁→S₂+K):  col 3 (KS₁)=v6
     0,   p.c, 0,    0,    0,    0,     0,    p.f7;  -- row 6 (r7:  S₂+F→FS₂):  col 1 (S₂)=c,   col 7 (F)=f7
     0,   0,   0,    0,    p.x8, 0,     0,    0;     -- row 7 (r8:  FS₂→S₂+F):  col 4 (FS₂)=x8
     0,   0,   0,    0,    p.x9, 0,     0,    0;     -- row 8 (r9:  FS₂→S₁+F):  col 4 (FS₂)=x9
     0,   0,   0,    0,    0,    p.b10, 0,    p.f10] -- row 9 (r10: S₁+F→S₀+F): col 5 (S₁)=b10, col 7 (F)=f10

/-- Reduced `5 × 5` Jacobian of `G1` on the stoichiometric compatibility class
`(S₀, S₂, KS₀, KS₁, FS₂)`. -/
def reducedJacG1 (p : ParamsG1) : Matrix (Fin 5) (Fin 5) ℝ :=
  stoichProj * (stoichG1 * rateJacG1 p) * stoichBasis

/-- Mass-action reaction flux vector `v_MA(κ, x)` (`Fin 10 → ℝ`) for `G1` at rate constants
`κ` and species concentrations `x = (S₀, S₂, KS₀, KS₁, FS₂, S₁, K, F)`. -/
def massActionFluxG1 (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ) : Fin 10 → ℝ :=
  ![κ 0 * x 0 * x 6,
    κ 1 * x 2,
    κ 2 * x 2,
    κ 3 * x 5 * x 6,
    κ 4 * x 3,
    κ 5 * x 3,
    κ 6 * x 1 * x 7,
    κ 7 * x 4,
    κ 8 * x 4,
    κ 9 * x 5 * x 7]

/-- Mass-action ODE right-hand side `N_G1 · v_MA(κ, x)` for network `G1`. -/
def massActionRHS_G1 (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  stoichG1.mulVec (massActionFluxG1 κ x)

/-- Exact partial derivatives induced by mass-action kinetics on `G1` at `(κ, x)`. -/
def massActionParamsG1 (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ) : ParamsG1 where
  a   := κ 0 * x 6
  b4  := κ 3 * x 6
  b10 := κ 9 * x 7
  c   := κ 6 * x 7
  e1  := κ 0 * x 0
  e4  := κ 3 * x 5
  f7  := κ 6 * x 1
  f10 := κ 9 * x 5
  u2  := κ 1
  u3  := κ 2
  v5  := κ 4
  v6  := κ 5
  x8  := κ 7
  x9  := κ 8

/-- Explicit 1-parameter Hopf bifurcation curve `g1HopfCurve s` (`s > 0`) for network `G1`:
`a = c = e₄ = v₆ = 10`, `f₁₀ = s`, and all remaining 9 partial derivatives equal to `1`. -/
def g1HopfCurve (s : ℝ) : ParamsG1 where
  a := 10; b4 := 1; b10 := 1; c := 10; e1 := 1; e4 := 10; f7 := 1; f10 := s
  u2 := 1; u3 := 1; v5 := 1; v6 := 10; x8 := 1; x9 := 1

/-- Explicit generalized mass-action (GMA) flux vector realizing `g1HopfCurve s` at the
positive steady state `x* = (1, 1, 1, 1, 1, 1, 1, 1)` with strictly positive rate constants
and strictly positive kinetic orders for every `s > 0`. -/
noncomputable def gmaFluxG1 (s : ℝ) (x : Fin 8 → ℝ) : Fin 10 → ℝ :=
  ![2 * (x 0) ^ (5 : ℝ) * (x 6) ^ ((1 : ℝ) / 2),
    (x 2) ^ (1 : ℝ),
    (x 2) ^ (1 : ℝ),
    2 * (x 5) ^ ((1 : ℝ) / 2) * (x 6) ^ (5 : ℝ),
    (x 3) ^ (1 : ℝ),
    (x 3) ^ (10 : ℝ),
    2 * (x 1) ^ (5 : ℝ) * (x 7) ^ ((1 : ℝ) / 2),
    (x 4) ^ (1 : ℝ),
    (x 4) ^ (1 : ℝ),
    (x 5) ^ (1 : ℝ) * (x 7) ^ s]

/-- Generalized mass-action ODE vector field `N_G1 · v_GMA(s, x)` for network `G1`. -/
noncomputable def gmaRHS_G1 (s : ℝ) (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  stoichG1.mulVec (gmaFluxG1 s x)

/-- Unit positive steady state `x* = (1, …, 1) ∈ ℝ_{>0}^8`. -/
def unitState : Fin 8 → ℝ := fun _ => 1

/-! ## Network `G2` (`KS₀, KS₁, FS₁`): Stoichiometry and Reduced Jacobian -/

/-- `8 × 10` stoichiometric matrix of network `G2` (`KS₀, KS₁, FS₁`):
species `(S₀, S₂, KS₀, KS₁, FS₁, S₁, K, F)` and reactions
`r₁..r₆` as in `G1`, plus `r₇: S₂+F→S₁+F`, `r₁₀: S₁+F→FS₁`, `r₁₁: FS₁→S₁+F`,
`r₁₂: FS₁→S₀+F`. -/
def stoichG2 : Matrix (Fin 8) (Fin 10) ℝ :=
  -- cols (0..9): r1  r2  r3  r4  r5  r6  r7  r10 r11 r12
  !![-1,  1,  0,  0,  0,  0,  0,  0,  0,  1; -- row 0 (S₀):  r1=-1, r2=+1, r12=+1
      0,  0,  0,  0,  0,  1, -1,  0,  0,  0; -- row 1 (S₂):  r6=+1, r7=-1
      1, -1, -1,  0,  0,  0,  0,  0,  0,  0; -- row 2 (KS₀): r1=+1, r2=-1, r3=-1
      0,  0,  0,  1, -1, -1,  0,  0,  0,  0; -- row 3 (KS₁): r4=+1, r5=-1, r6=-1
      0,  0,  0,  0,  0,  0,  0,  1, -1, -1; -- row 4 (FS₁): r7=0,  r10=+1, r11=-1, r12=-1
      0,  0,  1, -1,  1,  0,  1, -1,  1,  0; -- row 5 (S₁):  r3=+1, r4=-1, r5=+1, r7=+1, r10=-1, r11=+1
     -1,  1,  1, -1,  1,  1,  0,  0,  0,  0; -- row 6 (K):   r1=-1, r2=+1, r3=+1, r4=-1, r5=+1, r6=+1
      0,  0,  0,  0,  0,  0,  0, -1,  1,  1] -- row 7 (F):   r7=0 (col 6), r10=-1 (col 7), r11=+1 (col 8), r12=+1 (col 9)

/-- The 14 positive partial derivatives of reaction rates with respect to reactant
concentrations for network `G2`. -/
structure ParamsG2 where
  a   : ℝ
  b4  : ℝ
  b10 : ℝ
  c   : ℝ
  e1  : ℝ
  e4  : ℝ
  f7  : ℝ
  f10 : ℝ
  u2  : ℝ
  u3  : ℝ
  v5  : ℝ
  v6  : ℝ
  y11 : ℝ
  y12 : ℝ

/-- Strict positivity of all 14 partial derivatives of `G2`. -/
def ParamsG2.Pos (p : ParamsG2) : Prop :=
  0 < p.a ∧ 0 < p.b4 ∧ 0 < p.b10 ∧ 0 < p.c ∧ 0 < p.e1 ∧ 0 < p.e4 ∧
  0 < p.f7 ∧ 0 < p.f10 ∧ 0 < p.u2 ∧ 0 < p.u3 ∧ 0 < p.v5 ∧ 0 < p.v6 ∧
  0 < p.y11 ∧ 0 < p.y12

/-- Reaction-rate Jacobian `V_G2(p)` (`10 × 8`) of network `G2` in parameter-rich kinetics. -/
def rateJacG2 (p : ParamsG2) : Matrix (Fin 10) (Fin 8) ℝ :=
  -- cols (0..7): S₀  S₂   KS₀   KS₁   FS₁    S₁     K     F
  !![p.a, 0,   0,    0,     0,     0,     p.e1, 0;     -- row 0 (r1:  S₀+K→KS₀):  col 0 (S₀)=a,   col 6 (K)=e1
     0,   0,   p.u2, 0,     0,     0,     0,    0;     -- row 1 (r2:  KS₀→S₀+K):  col 2 (KS₀)=u2
     0,   0,   p.u3, 0,     0,     0,     0,    0;     -- row 2 (r3:  KS₀→S₁+K):  col 2 (KS₀)=u3
     0,   0,   0,    0,     0,     p.b4,  p.e4, 0;     -- row 3 (r4:  S₁+K→KS₁):  col 5 (S₁)=b4,  col 6 (K)=e4
     0,   0,   0,    p.v5,  0,     0,     0,    0;     -- row 4 (r5:  KS₁→S₁+K):  col 3 (KS₁)=v5
     0,   0,   0,    p.v6,  0,     0,     0,    0;     -- row 5 (r6:  KS₁→S₂+K):  col 3 (KS₁)=v6
     0,   p.c, 0,    0,     0,     0,     0,    p.f7;  -- row 6 (r7:  S₂+F→S₁+F): col 1 (S₂)=c,   col 7 (F)=f7
     0,   0,   0,    0,     0,     p.b10, 0,    p.f10; -- row 7 (r10: S₁+F→FS₁):  col 5 (S₁)=b10, col 7 (F)=f10
     0,   0,   0,    0,     p.y11, 0,     0,    0;     -- row 8 (r11: FS₁→S₁+F):  col 3 (KS₁)=0,  col 4 (FS₁)=y11
     0,   0,   0,    0,     p.y12, 0,     0,    0]     -- row 9 (r12: FS₁→S₀+F):  col 3 (KS₁)=0,  col 4 (FS₁)=y12

/-- Reduced `5 × 5` Jacobian of `G2` on the stoichiometric compatibility class
`(S₀, S₂, KS₀, KS₁, FS₁)`. -/
def reducedJacG2 (p : ParamsG2) : Matrix (Fin 5) (Fin 5) ℝ :=
  stoichProj * (stoichG2 * rateJacG2 p) * stoichBasis

/-! ## Flagship Theorems (Challenge Statements) -/

/-- **Theorem 1 (`G2` global no-Hopf and Hurwitz stability).**
For all strictly positive parameter-rich kinetics on the three-intermediate network `G2`
(`KS₀, KS₁, FS₁`), the Hurwitz determinants `Δ₂, Δ₃, Δ₄` are strictly positive globally
(regardless of the sign of `det(-G₂)`), ruling out all nonzero purely imaginary eigenvalues
and guaranteeing strict Hurwitz stability whenever `-det(G₂) > 0`. -/
theorem g2_parameter_rich_no_hopf_and_hurwitz (p : ParamsG2) (hp : p.Pos) :
    0 < hurwitzD2 (reducedJacG2 p) ∧
    0 < hurwitzD3 (reducedJacG2 p) ∧
    0 < hurwitzD4 (reducedJacG2 p) ∧
    HasNoPureImagEigenvalue (reducedJacG2 p) ∧
    (0 < -(reducedJacG2 p).det → IsHurwitzStable (reducedJacG2 p)) := by
  sorry

/-- **Theorem 2 (`G1` parameter-rich Hurwitz stability on `-det(G₁) > 0`).**
For all strictly positive parameter-rich kinetics on the three-intermediate network `G1`
(`KS₀, KS₁, FS₂`), positive reduced determinant `-det(G₁) > 0` implies `Δ₂, Δ₃, Δ₄ > 0`
and hence strict Hurwitz stability (resolving the 3-intermediate analogue of Vassena's
Conjecture 3.1). -/
theorem g1_parameter_rich_hurwitz_on_positive_det (p : ParamsG1) (hp : p.Pos)
    (hdet : 0 < -(reducedJacG1 p).det) :
    0 < hurwitzD2 (reducedJacG1 p) ∧
    0 < hurwitzD3 (reducedJacG1 p) ∧
    0 < hurwitzD4 (reducedJacG1 p) ∧
    IsHurwitzStable (reducedJacG1 p) := by
  sorry

/-- **Theorem 3 (`G1` mass-action no-Hopf theorem).**
At every positive mass-action steady state `(κ, x) ∈ ℝ_{>0}^{10} × ℝ_{>0}^8` of network `G1`
with strictly positive reversible rate constants (`massActionRHS_G1 κ x = 0`), the third
Hurwitz determinant `Δ₃` is strictly positive and the reduced Jacobian `G₁` admits no nonzero
purely imaginary eigenvalues. -/
theorem g1_mass_action_no_hopf (κ : Fin 10 → ℝ) (x : Fin 8 → ℝ)
    (hκ : ∀ i, 0 < κ i) (hx : ∀ j, 0 < x j) (hss : massActionRHS_G1 κ x = 0) :
    let p := massActionParamsG1 κ x
    p.Pos ∧ 0 < hurwitzD3 (reducedJacG1 p) ∧ HasNoPureImagEigenvalue (reducedJacG1 p) := by
  sorry

/-- **Theorem 4 (`G1` parameter-rich Hopf crossing and explicit GMA ODE realization).**
Along the 1-parameter positive curve `g1HopfCurve s` (`s > 0`) on `G1`, `-det(G₁) < 0`
everywhere, there is a unique positive root `s* ∈ (5000, 10000)` of `Δ₄(s) = 0` with
transverse Hurwitz crossing `Δ₄'(s*) < 0`, conjugate purely imaginary eigenvalues `±iω*`
(`ω* > 0`), strict endpoint spectral separation (`s = 1` has all nonreal eigenvalues in the
open LHP; `s = 10000` has a nonreal eigenvalue in the open RHP), and an explicit 8-species
generalized mass-action (GMA) ODE `gmaRHS_G1 s` vanishing at `unitState = (1, …, 1)`,
preserving all three conservation laws, whose entrywise partial derivatives at `unitState`
equal `stoichG1 * rateJacG1 (g1HopfCurve s)`. -/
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
        ((stoichG1 * rateJacG1 (g1HopfCurve s)) i j) 1)) := by
  sorry

end HopfCRNT
