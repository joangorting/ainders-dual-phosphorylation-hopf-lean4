/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import HopfCRNT.KPoly
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial Expression AST (`PExpr`) for Zero-Boilerplate `KPoly` Soundness

Compiles small positive-coefficient multivariate polynomial expressions into
both Kronecker-packed `KPoly` trees (`toP`) and scalar digit-sum trees (`toU`),
lifting box-fit and digit-sum `rfl` checks automatically into `TreeValid` and
exact `evalKPoly = PExpr.eval` identities over `ℝ`.
-/

@[expose] public section

namespace HopfCRNT

/-- Positive-coefficient polynomial AST over indexed variables `0, 1, …`. -/
inductive PExpr where
  | zero : PExpr
  | const : Nat → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def PExpr.toP (d : Nat) (varP : Nat → KPoly) : PExpr → KPoly
  | .zero => KPoly.zeroAt d
  | .const c => KPoly.constLeaf d c
  | .var i => varP i
  | .add e1 e2 => KPoly.add d (e1.toP d varP) (e2.toP d varP)
  | .mul e1 e2 => KPoly.mul d (e1.toP d varP) (e2.toP d varP)

def PExpr.toU (d : Nat) (varU : Nat → KPoly) : PExpr → KPoly
  | .zero => KPoly.zeroAt d
  | .const c => KPoly.constLeaf d c
  | .var i => varU i
  | .add e1 e2 => KPoly.add d (e1.toU d varU) (e2.toU d varU)
  | .mul e1 e2 => KPoly.mul d (e1.toU d varU) (e2.toU d varU)

def PExpr.box (R : List Nat) (varBox : Nat → List Nat) : PExpr → List Nat
  | .zero => zeroBox R
  | .const _ => zeroBox R
  | .var i => varBox i
  | .add e1 e2 => maxBox (e1.box R varBox) (e2.box R varBox)
  | .mul e1 e2 => addBox (e1.box R varBox) (e2.box R varBox)

def boxAddFitsB : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | b1 :: bs1, b2 :: bs2, r :: rs => Nat.blt (b1 + b2) r && boxAddFitsB bs1 bs2 rs
  | _, _, _ => false

lemma boxAddFitsB_sound : ∀ {b1 b2 R : List Nat}, boxAddFitsB b1 b2 R = true → boxAddFits b1 b2 R
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [boxAddFitsB, Bool.and_eq_true, Nat.blt_eq] at h
    exact ⟨h.1, boxAddFitsB_sound h.2⟩

def PExpr.boxValid (R : List Nat) (varBox : Nat → List Nat) : PExpr → Bool
  | .zero => true
  | .const _ => true
  | .var _ => true
  | .add e1 e2 => e1.boxValid R varBox && e2.boxValid R varBox
  | .mul e1 e2 =>
    e1.boxValid R varBox && e2.boxValid R varBox &&
    boxAddFitsB (e1.box R varBox) (e2.box R varBox) R

def PExpr.allLtOk (bound d : Nat) (varU : Nat → KPoly) : PExpr → Bool
  | .zero => true
  | .const c => Nat.blt c bound
  | .var _ => true
  | .add e1 e2 =>
    e1.allLtOk bound d varU && e2.allLtOk bound d varU &&
    KPoly.allLt bound d (KPoly.add d (e1.toU d varU) (e2.toU d varU))
  | .mul e1 e2 =>
    e1.allLtOk bound d varU && e2.allLtOk bound d varU &&
    KPoly.allLt bound d (KPoly.mul d (e1.toU d varU) (e2.toU d varU))

noncomputable def PExpr.eval (varVal : Nat → ℝ) : PExpr → ℝ
  | .zero => 0
  | .const c => (c : ℝ)
  | .var i => varVal i
  | .add e1 e2 => e1.eval varVal + e2.eval varVal
  | .mul e1 e2 => e1.eval varVal * e2.eval varVal

/-- Soundness of `PExpr` compilation into `(toP, toU, box)`. -/
theorem PExpr.sound (bits d : Nat) (hbits : 2 ≤ bits) (R : List Nat) (hR : ∀ r ∈ R, 0 < r)
    (varP varU : Nat → KPoly) (varBox : Nat → List Nat)
    (y xs : List ℝ) (hylen : y.length = R.length) (hxlen : xs.length = d)
    (varVal : Nat → ℝ)
    (hvar : ∀ i, boxFits (varBox i) R ∧
      TreeValid bits R (varBox i) d (varP i) (varU i) ∧
      evalKPoly bits R y xs (varP i) = varVal i) :
    ∀ e : PExpr,
      e.boxValid R varBox = true →
      e.allLtOk (2 ^ (bits - 1)) d varU = true →
      boxFits (e.box R varBox) R ∧
      TreeValid bits R (e.box R varBox) d (e.toP d varP) (e.toU d varU) ∧
      evalKPoly bits R y xs (e.toP d varP) = e.eval varVal
  | .zero, _, _ =>
    ⟨boxFits_zeroBox hR, TreeValid_zeroAt bits R (zeroBox R) d, evalKPoly_zeroAt bits R y d xs hxlen⟩
  | .const c, _, hlt => by
    simp only [PExpr.allLtOk, Nat.blt_eq] at hlt
    have hbf := boxFits_zeroBox hR
    have hleaf := LeafValid_const bits R (zeroBox R) hR hbf c hlt
    have ⟨htv, hev⟩ := TreeValid_constLeaf bits R (zeroBox R) hleaf d
    have hcB : c < 2 ^ bits := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le bits 1))
    refine ⟨hbf, htv, ?_⟩
    rw [PExpr.toP, hev y xs hxlen, evalLeaf_const bits R y hR c hcB]
    rfl
  | .var i, _, _ => hvar i
  | .add e1 e2, hbv, hlt => by
    simp only [PExpr.boxValid, PExpr.allLtOk, Bool.and_eq_true] at hbv hlt
    have ⟨hbf1, htv1, hev1⟩ := PExpr.sound bits d hbits R hR varP varU varBox y xs hylen hxlen varVal hvar e1 hbv.1 hlt.1.1
    have ⟨hbf2, htv2, hev2⟩ := PExpr.sound bits d hbits R hR varP varU varBox y xs hylen hxlen varVal hvar e2 hbv.2 hlt.1.2
    have ⟨htv, hev⟩ := TreeValid_add bits (by omega) R (e1.box R varBox) (e2.box R varBox) hbf1 hbf2 htv1 htv2 hlt.2
    refine ⟨boxFits_maxBox hbf1 hbf2, htv, ?_⟩
    rw [PExpr.toP, hev y xs hxlen, hev1, hev2]; rfl
  | .mul e1 e2, hbv, hlt => by
    simp only [PExpr.boxValid, PExpr.allLtOk, Bool.and_eq_true] at hbv hlt
    have ⟨_, htv1, hev1⟩ := PExpr.sound bits d hbits R hR varP varU varBox y xs hylen hxlen varVal hvar e1 hbv.1.1 hlt.1.1
    have ⟨_, htv2, hev2⟩ := PExpr.sound bits d hbits R hR varP varU varBox y xs hylen hxlen varVal hvar e2 hbv.1.2 hlt.1.2
    have hadd_f : boxAddFits (e1.box R varBox) (e2.box R varBox) R := boxAddFitsB_sound hbv.2
    have ⟨htv, hev⟩ := TreeValid_mul bits (by omega) R (e1.box R varBox) (e2.box R varBox) hadd_f htv1 htv2 hlt.2
    refine ⟨boxFits_addBox hadd_f, htv, ?_⟩
    rw [PExpr.toP, hev y xs hylen hxlen, hev1, hev2]; rfl

/-- Helper for inner-variable atoms: `1 <<< (bits * slot) = (2 ^ bits) ^ slot` without
triggering Lean's `exponentiation.threshold` warning on large powers. -/
lemma shiftLeft_one_eq_pow (bits slot : Nat) : (1 <<< (bits * slot)) = (2 ^ bits) ^ slot := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

/-- Atomic `TreeValid` + `evalKPoly` for an inner variable packed at slot `slot`. -/
lemma TreeValid_innerAtom (bits d : Nat) (hbits : 2 ≤ bits) (R box : List Nat)
    (hbf : boxFits box R) (slot : Nat) (hin : inBox box R slot) :
    TreeValid bits R box d (KPoly.constLeaf d (1 <<< (bits * slot))) (KPoly.constLeaf d 1) ∧
    ∀ (y xs : List ℝ), xs.length = d →
      evalKPoly bits R y xs (KPoly.constLeaf d (1 <<< (bits * slot))) = slotMonom R y slot := by
  rw [shiftLeft_one_eq_pow]
  have hleaf := LeafValid_singleSlot bits hbits R box hbf slot hin
  have ⟨htv, hev⟩ := TreeValid_constLeaf bits R box hleaf d
  refine ⟨htv, fun y xs hlen => ?_⟩
  rw [hev y xs hlen, evalLeaf_singleSlot bits hbits R y slot (inBox_lt_prod hbf hin)]


lemma evalLeaf_nonneg (bits : Nat) (R : List Nat) (y : List ℝ) (hy : ∀ v ∈ y, 0 ≤ v) (n : Nat) :
    0 ≤ evalLeaf bits R y n := by
  simp only [evalLeaf]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (slotMonom_nonneg R y s hy)

lemma evalKPoly_nonneg (bits : Nat) (R : List Nat) (y : List ℝ) (hy : ∀ v ∈ y, 0 ≤ v) :
    ∀ (xs : List ℝ) (p : KPoly), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ evalKPoly bits R y xs p
  | [], .c n, _ => evalLeaf_nonneg bits R y hy n
  | x :: xs, .p ls, hxs => by
    have hx : 0 ≤ x := hxs x (by simp)
    have hxs' : ∀ v ∈ xs, 0 ≤ v := fun v hv => hxs v (by simp [hv])
    induction ls with
    | nil => simp [evalKPoly, evalKPoly.evalKPolyList]
    | cons a as ih =>
      simp only [evalKPoly, evalKPoly.evalKPolyList] at ih ⊢
      exact add_nonneg (evalKPoly_nonneg bits R y hy xs a hxs') (mul_nonneg hx ih)
  | [], .p _, _ => le_refl 0
  | _ :: _, .c _, _ => le_refl 0

end HopfCRNT
