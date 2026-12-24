/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license.
Authors: Anders Houlberg
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker-Packed Pure-`Nat` Multivariate Polynomial Engine & Soundness Proof

A structurally recursive polynomial tree `KPoly` over `ℕ` whose leaves pack inner
multivariate polynomials in base `B = 2^bits` via mixed-radix Kronecker substitution,
paired with a bitwise `Nat.land` non-negativity checker (`KPoly.ge`) and complete
zero-`sorry` soundness proofs lifting `rfl` kernel checks to exact inequalities over `ℝ`.

Every computable function in the `rfl` path uses pure structural recursion on `ℕ` or
`List` (no `WellFounded.fix`, no `Float`, no `native_decide`), ensuring fast, bounded-RAM
reduction across all four proof checkers (`lean`, `leanchecker`, `nanoda_bin`, `con-ron`).
-/

@[expose] public section

namespace HopfCRNT

open scoped BigOperators

/-! ## Computable `KPoly` Ring & Bitwise Lane Comparison -/

/-- Nested univariate polynomial tree over `ℕ` whose depth-0 leaves store
Kronecker-packed base-`2^bits` inner polynomials. -/
inductive KPoly where
  | c : Nat → KPoly
  | p : List KPoly → KPoly

def KPoly.isZero : KPoly → Bool
  | .c 0 => true
  | .p [] => true
  | _ => false

def KPoly.zeroAt : Nat → KPoly
  | 0 => .c 0
  | _ + 1 => .p []

def KPoly.consList (a : KPoly) : List KPoly → List KPoly
  | [] => if a.isZero then [] else [a]
  | as => a :: as

def KPoly.addList (addChild : KPoly → KPoly → KPoly) : List KPoly → List KPoly → List KPoly
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => KPoly.consList (addChild a b) (KPoly.addList addChild as bs)

def KPoly.add : Nat → KPoly → KPoly → KPoly
  | 0, .c a, .c b => .c (a + b)
  | d + 1, .p as, .p bs => .p (KPoly.addList (KPoly.add d) as bs)
  | _, a, _ => a

def KPoly.subList (subChild : KPoly → KPoly → KPoly) : List KPoly → List KPoly → List KPoly
  | [], _ => []
  | as, [] => as
  | a :: as, b :: bs => KPoly.consList (subChild a b) (KPoly.subList subChild as bs)

def KPoly.sub : Nat → KPoly → KPoly → KPoly
  | 0, .c a, .c b => .c (a - b)
  | d + 1, .p as, .p bs => .p (KPoly.subList (KPoly.sub d) as bs)
  | _, a, _ => a

def KPoly.scaleNatList (scChild : KPoly → KPoly) : List KPoly → List KPoly
  | [] => []
  | a :: as => KPoly.consList (scChild a) (KPoly.scaleNatList scChild as)

def KPoly.scaleNat : Nat → Nat → KPoly → KPoly
  | 0, k, .c a => .c (k * a)
  | d + 1, k, .p as => .p (KPoly.scaleNatList (KPoly.scaleNat d k) as)
  | _, _, a => a

def KPoly.scaleList (mulChild : KPoly → KPoly → KPoly) (a : KPoly) : List KPoly → List KPoly
  | [] => []
  | b :: bs => KPoly.consList (mulChild a b) (KPoly.scaleList mulChild a bs)

def KPoly.mulList (d : Nat) (addChild mulChild : KPoly → KPoly → KPoly) :
    List KPoly → List KPoly → List KPoly
  | [], _ => []
  | _, [] => []
  | a :: as, bs =>
    let tail := KPoly.mulList d addChild mulChild as bs
    let shifted := match tail with | [] => [] | _ => KPoly.zeroAt d :: tail
    if a.isZero then shifted
    else KPoly.addList addChild (KPoly.scaleList mulChild a bs) shifted

def KPoly.mul : Nat → KPoly → KPoly → KPoly
  | 0, .c a, .c b => .c (a * b)
  | d + 1, .p as, .p bs => .p (KPoly.mulList d (KPoly.add d) (KPoly.mul d) as bs)
  | _, _, _ => .c 0

/-- Bitwise check that every base-`2^bits` lane of `l` is `≥` the corresponding lane of `r`
(when every lane of both `l` and `r` is `< 2^(bits - 1)` and `mask` has bit `bits * s + (bits - 1)`
set for every active lane `s`). -/
def laneGe (mask l r : Nat) : Bool :=
  Nat.ble r l && Nat.beq (Nat.land (l - r) mask) 0

def KPoly.allZeroOrGe (chk : KPoly → KPoly → Bool) (z : KPoly) : List KPoly → Bool
  | [] => true
  | b :: bs => chk z b && KPoly.allZeroOrGe chk z bs

def KPoly.geList (chk : KPoly → KPoly → Bool) (z : KPoly) : List KPoly → List KPoly → Bool
  | [], bs => KPoly.allZeroOrGe chk z bs
  | a :: as, [] => chk a z && KPoly.geList chk z as []
  | a :: as, b :: bs => chk a b && KPoly.geList chk z as bs

def KPoly.ge (mask : Nat) : Nat → KPoly → KPoly → Bool
  | 0, .c l, .c r => laneGe mask l r
  | d + 1, .p ls, .p rs => KPoly.geList (KPoly.ge mask d) (KPoly.zeroAt d) ls rs
  | _, _, _ => false

def KPoly.allLtList (chk : KPoly → Bool) : List KPoly → Bool
  | [] => true
  | a :: as => chk a && KPoly.allLtList chk as

/-- Check that every leaf of a depth-`d` `KPoly` is strictly less than `bound`. -/
def KPoly.allLt (bound : Nat) : Nat → KPoly → Bool
  | 0, .c n => Nat.blt n bound
  | d + 1, .p as => KPoly.allLtList (KPoly.allLt bound d) as
  | _, _ => false

/-- Build the `m`-lane top-bit mask for `bits`-bit lanes in `k` steps of binary doubling. -/
def mkLaneMaskAux (bits : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m =>
    let half := mkLaneMaskAux bits k (m / 2)
    let doubled := half ||| (half <<< (bits * (m / 2)))
    if m % 2 == 1 then
      doubled ||| ((1 <<< (bits - 1)) <<< (bits * (m - 1)))
    else
      doubled

/-- Constant leaf `n` embedded at outer depth `d`. -/
def KPoly.constLeaf : Nat → Nat → KPoly
  | 0, n => .c n
  | d + 1, n => if n == 0 then .p [] else .p [KPoly.constLeaf d n]

/-- Outer variable `i` (`0 ≤ i < d`) with leaf value `1` at depth `d`. -/
def KPoly.varOuter : Nat → Nat → KPoly
  | 0, _ => .c 1
  | d + 1, 0 => .p [KPoly.zeroAt d, KPoly.constLeaf d 1]
  | d + 1, i + 1 => .p [KPoly.varOuter d i]

/-! ## Mixed-Radix Inner Monomials and Real Evaluation -/

/-- Mixed-radix monomial associated with slot `s`, radices `R`, and inner real values `y`. -/
noncomputable def slotMonom : List Nat → List ℝ → Nat → ℝ
  | [], _, _ => 1
  | r :: rs, y :: ys, s => y ^ (s % r) * slotMonom rs ys (s / r)
  | _, [], _ => 1

/-- Base-`2^bits` digit `s` of `n`. -/
def digit (bits n s : Nat) : Nat := (n / (2 ^ bits) ^ s) % (2 ^ bits)

/-- Real evaluation of a packed leaf `n` over `R.prod` base-`2^bits` slots. -/
noncomputable def evalLeaf (bits : Nat) (R : List Nat) (y : List ℝ) (n : Nat) : ℝ :=
  ∑ s ∈ Finset.range R.prod, ((digit bits n s : Nat) : ℝ) * slotMonom R y s

/-- Horner real evaluation of a `KPoly` at outer variables `xs` and inner variables `y`. -/
noncomputable def evalKPoly (bits : Nat) (R : List Nat) (y : List ℝ) : List ℝ → KPoly → ℝ
  | [], .c n => evalLeaf bits R y n
  | x :: xs, .p ls => evalKPolyList bits R y x xs ls
  | _, _ => 0
where
  evalKPolyList (bits : Nat) (R : List Nat) (y : List ℝ) (x : ℝ) (xs : List ℝ) : List KPoly → ℝ
    | [] => 0
    | a :: as => evalKPoly bits R y xs a + x * evalKPolyList bits R y x xs as

/-! ## Mixed-Radix Box Arithmetic -/

def inBox : List Nat → List Nat → Nat → Prop
  | [], [], s => s = 0
  | b :: bs, r :: rs, s => s % r ≤ b ∧ inBox bs rs (s / r)
  | _, _, _ => False

def boxFits : List Nat → List Nat → Prop
  | [], [] => True
  | b :: bs, r :: rs => b < r ∧ boxFits bs rs
  | _, _ => False

def boxAddFits : List Nat → List Nat → List Nat → Prop
  | [], [], [] => True
  | b1 :: bs1, b2 :: bs2, r :: rs => b1 + b2 < r ∧ boxAddFits bs1 bs2 rs
  | _, _, _ => False

def maxBox : List Nat → List Nat → List Nat
  | b1 :: bs1, b2 :: bs2 => max b1 b2 :: maxBox bs1 bs2
  | _, _ => []

def addBox : List Nat → List Nat → List Nat
  | b1 :: bs1, b2 :: bs2 => (b1 + b2) :: addBox bs1 bs2
  | _, _ => []

def zeroBox : List Nat → List Nat
  | [] => []
  | _ :: rs => 0 :: zeroBox rs

lemma slotMonom_nonneg : ∀ (R : List Nat) (y : List ℝ) (s : Nat),
    (∀ v ∈ y, 0 ≤ v) → 0 ≤ slotMonom R y s
  | [], _, _, _ => by simp [slotMonom]
  | _ :: _, [], _, _ => by simp [slotMonom]
  | r :: rs, v :: ys, s, hy => by
    simp only [slotMonom]
    have hv : 0 ≤ v := hy v (by simp)
    have hys : ∀ u ∈ ys, 0 ≤ u := fun u hu => hy u (by simp [hu])
    exact mul_nonneg (pow_nonneg hv _) (slotMonom_nonneg rs ys (s / r) hys)

lemma inBox_lt_prod : ∀ {box R : List Nat} {s : Nat},
    boxFits box R → inBox box R s → s < R.prod
  | [], [], s, _, hs => by simp [inBox] at hs; simp [hs]
  | b :: bs, r :: rs, s, ⟨hbr, hbf⟩, ⟨hsr, hsb⟩ => by
    have hlt : s / r < rs.prod := inBox_lt_prod hbf hsb
    have hr : 0 < r := by omega
    have hdiv : s = r * (s / r) + s % r := (Nat.div_add_mod s r).symm
    have hmul : r * (s / r) + r ≤ r * rs.prod := by
      have : s / r + 1 ≤ rs.prod := hlt
      calc r * (s / r) + r = r * (s / r + 1) := by ring
        _ ≤ r * rs.prod := Nat.mul_le_mul_left r this
    have hmod : s % r < r := Nat.mod_lt s hr
    simp only [List.prod_cons]
    omega

lemma inBox_zero : ∀ {box R : List Nat}, boxFits box R → inBox box R 0
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, hbf⟩ => ⟨Nat.zero_le _, by simpa [Nat.zero_div] using inBox_zero hbf⟩

lemma inBox_mono_maxLeft : ∀ {b1 b2 R : List Nat} {s : Nat},
    boxFits b1 R → boxFits b2 R → inBox b1 R s → inBox (maxBox b1 b2) R s
  | [], [], [], _, _, _, hs => hs
  | b1 :: _, b2 :: _, _ :: _, _, ⟨_, hf1⟩, ⟨_, hf2⟩, ⟨hm, hrec⟩ =>
    ⟨le_trans hm (le_max_left b1 b2), inBox_mono_maxLeft hf1 hf2 hrec⟩
  | [], _ :: _, [], _, _, hf2, _ => False.elim hf2
  | _ :: _, [], [], _, hf1, _, _ => False.elim hf1
  | [], _, _ :: _, _, hf1, _, _ => False.elim hf1
  | _, [], _ :: _, _, _, hf2, _ => False.elim hf2

lemma inBox_mono_maxRight : ∀ {b1 b2 R : List Nat} {s : Nat},
    boxFits b1 R → boxFits b2 R → inBox b2 R s → inBox (maxBox b1 b2) R s
  | [], [], [], _, _, _, hs => hs
  | b1 :: _, b2 :: _, _ :: _, _, ⟨_, hf1⟩, ⟨_, hf2⟩, ⟨hm, hrec⟩ =>
    ⟨le_trans hm (le_max_right b1 b2), inBox_mono_maxRight hf1 hf2 hrec⟩
  | [], _ :: _, [], _, _, hf2, _ => False.elim hf2
  | _ :: _, [], [], _, hf1, _, _ => False.elim hf1
  | [], _, _ :: _, _, hf1, _, _ => False.elim hf1
  | _, [], _ :: _, _, _, hf2, _ => False.elim hf2

lemma boxFits_maxBox : ∀ {b1 b2 R : List Nat},
    boxFits b1 R → boxFits b2 R → boxFits (maxBox b1 b2) R
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, hf1⟩, ⟨h2, hf2⟩ => ⟨max_lt h1 h2, boxFits_maxBox hf1 hf2⟩
  | [], _ :: _, [], _, hf2 => False.elim hf2
  | _ :: _, [], [], hf1, _ => False.elim hf1
  | [], _, _ :: _, hf1, _ => False.elim hf1
  | _, [], _ :: _, _, hf2 => False.elim hf2

lemma boxFits_addBox : ∀ {b1 b2 R : List Nat},
    boxAddFits b1 b2 R → boxFits (addBox b1 b2) R
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, hf⟩ => ⟨h, boxFits_addBox hf⟩

lemma boxFits_zeroBox : ∀ {R : List Nat}, (∀ r ∈ R, 0 < r) → boxFits (zeroBox R) R
  | [], _ => trivial
  | r :: rs, h => ⟨h r (by simp), boxFits_zeroBox (fun x hx => h x (by simp [hx]))⟩

lemma maxBox_self : ∀ (b : List Nat), maxBox b b = b
  | [] => rfl
  | x :: xs => by simp [maxBox, maxBox_self xs]

lemma inBox_add : ∀ {b1 b2 R : List Nat} {s1 s2 : Nat},
    boxAddFits b1 b2 R → inBox b1 R s1 → inBox b2 R s2 → inBox (addBox b1 b2) R (s1 + s2)
  | [], [], [], s1, s2, _, h1, h2 => by
    simp only [inBox, addBox] at h1 h2 ⊢; omega
  | b1 :: bs1, b2 :: bs2, r :: rs, s1, s2, ⟨hsum, hbf⟩, ⟨hm1, hr1⟩, ⟨hm2, hr2⟩ => by
    have hr : 0 < r := by omega
    have hlt : s1 % r + s2 % r < r := by omega
    have h1eq : s1 = r * (s1 / r) + s1 % r := (Nat.div_add_mod s1 r).symm
    have h2eq : s2 = r * (s2 / r) + s2 % r := (Nat.div_add_mod s2 r).symm
    have hadd : s1 + s2 = (s1 % r + s2 % r) + r * (s1 / r + s2 / r) := by
      rw [Nat.mul_add]; omega
    have hmod : (s1 + s2) % r = s1 % r + s2 % r := by
      rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (s1 + s2) / r = s1 / r + s2 / r := by
      rw [hadd, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨by rw [hmod]; omega, by rw [hdiv]; exact inBox_add hbf hr1 hr2⟩

lemma slotMonom_add : ∀ {b1 b2 R : List Nat} {y : List ℝ} {s1 s2 : Nat},
    y.length = R.length → boxAddFits b1 b2 R → inBox b1 R s1 → inBox b2 R s2 →
    slotMonom R y (s1 + s2) = slotMonom R y s1 * slotMonom R y s2
  | [], [], [], [], _, _, _, _, _, _ => by simp [slotMonom]
  | b1 :: bs1, b2 :: bs2, r :: rs, v :: ys, s1, s2, hlen, ⟨hsum, hbf⟩, ⟨hm1, hr1⟩, ⟨hm2, hr2⟩ => by
    have hr : 0 < r := by omega
    have hlt : s1 % r + s2 % r < r := by omega
    have h1eq : s1 = r * (s1 / r) + s1 % r := (Nat.div_add_mod s1 r).symm
    have h2eq : s2 = r * (s2 / r) + s2 % r := (Nat.div_add_mod s2 r).symm
    have hadd : s1 + s2 = (s1 % r + s2 % r) + r * (s1 / r + s2 / r) := by
      rw [Nat.mul_add]; omega
    have hmod : (s1 + s2) % r = s1 % r + s2 % r := by
      rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (s1 + s2) / r = s1 / r + s2 / r := by
      rw [hadd, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hlen' : ys.length = rs.length := by simpa using hlen
    simp only [slotMonom, hmod, hdiv, pow_add]
    rw [slotMonom_add hlen' hbf hr1 hr2]
    ring

/-! ## Base-`2^bits` Arithmetic & Bitwise `laneGe` Soundness -/

lemma mkLaneMaskAux_testBit (bits : Nat) (hbits : 1 ≤ bits) :
    ∀ (k m s : Nat), m < 2 ^ k → s < m →
      (mkLaneMaskAux bits k m).testBit (bits * s + (bits - 1)) = true
  | 0, m, s, hm, hs => by simp at hm; omega
  | k + 1, m, s, hm, hs => by
    simp only [mkLaneMaskAux]
    have hm2 : m / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have ih : ∀ t < m / 2, (mkLaneMaskAux bits k (m / 2)).testBit (bits * t + (bits - 1)) = true :=
      fun t ht => mkLaneMaskAux_testBit bits hbits k (m / 2) t hm2 ht
    by_cases hodd : m % 2 = 1
    · have hbeq : (m % 2 == 1) = true := by simp [hodd]
      simp only [hbeq, ↓reduceIte, Nat.testBit_or]
      by_cases hlast : s = m - 1
      · subst hlast
        have hbit : ((1 <<< (bits - 1)) <<< (bits * (m - 1))).testBit (bits * (m - 1) + (bits - 1)) = true := by
          rw [Nat.testBit_shiftLeft]
          have hge : bits * (m - 1) ≤ bits * (m - 1) + (bits - 1) := Nat.le_add_right _ _
          have hsub : bits * (m - 1) + (bits - 1) - bits * (m - 1) = bits - 1 := Nat.add_sub_cancel_left _ _
          simp [hge, hsub, Nat.testBit_shiftLeft]
        simp [hbit]
      · by_cases hlo : s < m / 2
        · simp [ih s hlo]
        · have hhi : s - m / 2 < m / 2 := by omega
          have hsh : ((mkLaneMaskAux bits k (m / 2)) <<< (bits * (m / 2))).testBit (bits * s + (bits - 1)) = true := by
            rw [Nat.testBit_shiftLeft]
            have hge : bits * (m / 2) ≤ bits * s + (bits - 1) := by
              have : bits * (m / 2) ≤ bits * s := Nat.mul_le_mul_left bits (by omega)
              omega
            have hsub : bits * s + (bits - 1) - bits * (m / 2) = bits * (s - m / 2) + (bits - 1) := by
              have hle : m / 2 ≤ s := by omega
              have : bits * (s - m / 2) + bits * (m / 2) = bits * s := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hle]
              omega
            simp [hge, hsub, ih (s - m / 2) hhi]
          simp [hsh]
    · have hbeq : (m % 2 == 1) = false := by simp [hodd]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      by_cases hlo : s < m / 2
      · simp [ih s hlo]
      · have hhi : s - m / 2 < m / 2 := by omega
        have hsh : ((mkLaneMaskAux bits k (m / 2)) <<< (bits * (m / 2))).testBit (bits * s + (bits - 1)) = true := by
          rw [Nat.testBit_shiftLeft]
          have hge : bits * (m / 2) ≤ bits * s + (bits - 1) := by
            have : bits * (m / 2) ≤ bits * s := Nat.mul_le_mul_left bits (by omega)
            omega
          have hsub : bits * s + (bits - 1) - bits * (m / 2) = bits * (s - m / 2) + (bits - 1) := by
            have hle : m / 2 ≤ s := by omega
            have : bits * (s - m / 2) + bits * (m / 2) = bits * s := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hle]
            omega
          simp [hge, hsub, ih (s - m / 2) hhi]
        simp [hsh]

lemma baseB_expansion (B : Nat) (hB : 0 < B) :
    ∀ (M n : Nat), n < B ^ M →
      n = ∑ s ∈ Finset.range M, ((n / B ^ s) % B) * B ^ s
  | 0, n, hn => by simp at hn ⊢; exact hn
  | M + 1, n, hn => by
    have hdiv_lt : n / B < B ^ M := by
      rw [Nat.div_lt_iff_lt_mul hB]
      simpa [Nat.pow_succ] using hn
    have ih := baseB_expansion B hB M (n / B) hdiv_lt
    rw [Finset.sum_range_succ']
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one]
    have hshift : ∀ s : Nat, (n / B ^ (s + 1)) % B * B ^ (s + 1) =
        (((n / B) / B ^ s) % B * B ^ s) * B := by
      intro s
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      ring
    simp_rw [hshift, ← Finset.sum_mul, ← ih]
    rw [Nat.mul_comm (n / B) B, Nat.div_add_mod]

lemma baseB_sum_lt (B : Nat) (hB : 0 < B) (c : Nat → Nat) :
    ∀ M : Nat, (∀ s < M, c s < B) →
      (∑ s ∈ Finset.range M, c s * B ^ s) < B ^ M
  | 0, _ => by simp
  | M + 1, hc => by
    rw [Finset.sum_range_succ]
    have ih := baseB_sum_lt B hB c M (fun s hs => hc s (by omega))
    have hlast : c M + 1 ≤ B := hc M (by omega)
    calc (∑ s ∈ Finset.range M, c s * B ^ s) + c M * B ^ M
        < B ^ M + c M * B ^ M := Nat.add_lt_add_right ih _
      _ = (c M + 1) * B ^ M := by ring
      _ ≤ B * B ^ M := Nat.mul_le_mul_right _ hlast
      _ = B ^ (M + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

lemma baseB_digit_unique (B : Nat) (hB : 0 < B) (c : Nat → Nat) :
    ∀ M : Nat, (∀ s < M, c s < B) →
      ∀ s < M, ((∑ t ∈ Finset.range M, c t * B ^ t) / B ^ s) % B = c s
  | 0, _, s, hs => by omega
  | M + 1, hc, s, hs => by
    rw [Finset.sum_range_succ']
    simp only [Nat.pow_zero, Nat.mul_one]
    have hfactor : ∑ k ∈ Finset.range M, c (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range M, c (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.pow_succ']; ring
    rw [hfactor]
    cases s with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0 (by omega))]
    | succ s' =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv0 : (B * ∑ k ∈ Finset.range M, c (k + 1) * B ^ k + c 0) / B =
          ∑ k ∈ Finset.range M, c (k + 1) * B ^ k := by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0 (by omega)), Nat.zero_add]
      rw [hdiv0]
      exact baseB_digit_unique B hB (fun k => c (k + 1)) M (fun k hk => hc (k + 1) (by omega)) s' (by omega)

lemma digit_succ (bits n s : Nat) :
    digit bits n (s + 1) = digit bits (n / 2 ^ bits) s := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]

lemma testBit_low_borrow (bits d : Nat) (hbits : 1 ≤ bits)
    (hlo : 2 ^ (bits - 1) ≤ d) (hhi : d < 2 ^ bits) :
    d.testBit (bits - 1) = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    have : bits = (bits - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hq : d / 2 ^ (bits - 1) = 1 := by
    have hpos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have h1 : 1 ≤ d / 2 ^ (bits - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
    have h2 : d / 2 ^ (bits - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  simp [hq]

lemma laneGe_digits (bits : Nat) (hbits : 1 ≤ bits) :
    ∀ (M mask l r : Nat),
      (∀ s < M, mask.testBit (bits * s + (bits - 1)) = true) →
      l < (2 ^ bits) ^ M →
      r < (2 ^ bits) ^ M →
      (∀ s < M, digit bits l s < 2 ^ (bits - 1)) →
      (∀ s < M, digit bits r s < 2 ^ (bits - 1)) →
      laneGe mask l r = true →
      (∀ s < M, digit bits r s ≤ digit bits l s ∧
        digit bits (l - r) s = digit bits l s - digit bits r s) ∧
      l - r < (2 ^ bits) ^ M
  | 0, _, l, r, _, hl, hr, _, _, _ => by
    simp at hl hr
    subst hl; subst hr
    exact ⟨fun _ hs => by omega, by simp⟩
  | M + 1, mask, l, r, hmask, hl, hr, hdl, hdr, hge => by
    have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
    have hpow : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
      have : bits = (bits - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    simp only [laneGe, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hge
    rcases hge with ⟨hrl, hland⟩
    have hland_and : (l - r) &&& mask = 0 := hland
    have hl0 : l % 2 ^ bits < 2 ^ (bits - 1) := by simpa [digit] using hdl 0 (by omega)
    have hr0 : r % 2 ^ bits < 2 ^ (bits - 1) := by simpa [digit] using hdr 0 (by omega)
    have hge0 : r % 2 ^ bits ≤ l % 2 ^ bits := by
      by_contra hlt
      push Not at hlt
      have hdiv_lt : r / 2 ^ bits < l / 2 ^ bits := by
        have h1 := Nat.div_add_mod l (2 ^ bits)
        have h2 := Nat.div_add_mod r (2 ^ bits)
        by_contra hle
        push Not at hle
        have : 2 ^ bits * (l / 2 ^ bits) ≤ 2 ^ bits * (r / 2 ^ bits) := Nat.mul_le_mul_left _ hle
        omega
      have hsub_eq : l - r = (2 ^ bits) * (l / 2 ^ bits - r / 2 ^ bits - 1) +
          (2 ^ bits + l % 2 ^ bits - r % 2 ^ bits) := by
        have h1 := Nat.div_add_mod l (2 ^ bits)
        have h2 := Nat.div_add_mod r (2 ^ bits)
        have hmul : 2 ^ bits * (l / 2 ^ bits - r / 2 ^ bits - 1) + 2 ^ bits + 2 ^ bits * (r / 2 ^ bits) =
            2 ^ bits * (l / 2 ^ bits) := by
          have : (l / 2 ^ bits - r / 2 ^ bits - 1) + 1 + r / 2 ^ bits = l / 2 ^ bits := by omega
          calc 2 ^ bits * (l / 2 ^ bits - r / 2 ^ bits - 1) + 2 ^ bits + 2 ^ bits * (r / 2 ^ bits)
              = 2 ^ bits * ((l / 2 ^ bits - r / 2 ^ bits - 1) + 1 + r / 2 ^ bits) := by ring
            _ = 2 ^ bits * (l / 2 ^ bits) := by rw [this]
        omega
      have hd_lo : 2 ^ (bits - 1) ≤ 2 ^ bits + l % 2 ^ bits - r % 2 ^ bits := by omega
      have hd_hi : 2 ^ bits + l % 2 ^ bits - r % 2 ^ bits < 2 ^ bits := by omega
      have htb_sub : (l - r).testBit (bits - 1) = true := by
        have hmod_sub : (l - r) % 2 ^ bits = 2 ^ bits + l % 2 ^ bits - r % 2 ^ bits := by
          rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_hi]
        have hlt_bit : bits - 1 < bits := by omega
        have htb_mod : ((l - r) % 2 ^ bits).testBit (bits - 1) = (l - r).testBit (bits - 1) := by
          rw [Nat.testBit_mod_two_pow]; simp [hlt_bit]
        rw [← htb_mod, hmod_sub]
        exact testBit_low_borrow bits _ hbits hd_lo hd_hi
      have htb_mask : mask.testBit (bits - 1) = true := by
        simpa using hmask 0 (by omega)
      have htb_land : ((l - r) &&& mask).testBit (bits - 1) = true := by
        rw [Nat.testBit_and, htb_sub, htb_mask]; rfl
      rw [hland_and] at htb_land
      simp at htb_land
    have hdiv_le : r / 2 ^ bits ≤ l / 2 ^ bits := Nat.div_le_div_right hrl
    have hsub_split : l - r = (l % 2 ^ bits - r % 2 ^ bits) + 2 ^ bits * (l / 2 ^ bits - r / 2 ^ bits) := by
      have h1 := Nat.div_add_mod l (2 ^ bits)
      have h2 := Nat.div_add_mod r (2 ^ bits)
      have hmul : 2 ^ bits * (l / 2 ^ bits - r / 2 ^ bits) + 2 ^ bits * (r / 2 ^ bits) =
          2 ^ bits * (l / 2 ^ bits) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
      omega
    have hsub_div : (l - r) / 2 ^ bits = l / 2 ^ bits - r / 2 ^ bits := by
      rw [hsub_split, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hsub_mod : (l - r) % 2 ^ bits = l % 2 ^ bits - r % 2 ^ bits := by
      rw [hsub_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hland' : (l / 2 ^ bits - r / 2 ^ bits) &&& (mask / 2 ^ bits) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      rw [← hsub_div, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      have := congrArg (fun n => n.testBit (bits + i)) hland_and
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      exact this
    have hge' : laneGe (mask / 2 ^ bits) (l / 2 ^ bits) (r / 2 ^ bits) = true := by
      simp only [laneGe, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      exact ⟨hdiv_le, hland'⟩
    have hmask' : ∀ s < M, (mask / 2 ^ bits).testBit (bits * s + (bits - 1)) = true := by
      intro s hs
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      have heq : bits + (bits * s + (bits - 1)) = bits * (s + 1) + (bits - 1) := by ring
      rw [heq]
      exact hmask (s + 1) (by omega)
    have hl' : l / 2 ^ bits < (2 ^ bits) ^ M := by
      rw [Nat.div_lt_iff_lt_mul hBpos]
      simpa [Nat.pow_succ] using hl
    have hr' : r / 2 ^ bits < (2 ^ bits) ^ M := by
      rw [Nat.div_lt_iff_lt_mul hBpos]
      simpa [Nat.pow_succ] using hr
    have hdl' : ∀ s < M, digit bits (l / 2 ^ bits) s < 2 ^ (bits - 1) := fun s hs => by
      rw [← digit_succ]; exact hdl (s + 1) (by omega)
    have hdr' : ∀ s < M, digit bits (r / 2 ^ bits) s < 2 ^ (bits - 1) := fun s hs => by
      rw [← digit_succ]; exact hdr (s + 1) (by omega)
    obtain ⟨ih_d, _⟩ := laneGe_digits bits hbits M (mask / 2 ^ bits) (l / 2 ^ bits) (r / 2 ^ bits)
      hmask' hl' hr' hdl' hdr' hge'
    refine ⟨?_, ?_⟩
    · intro s hs
      cases s with
      | zero =>
        simp only [digit, Nat.pow_zero, Nat.div_one]
        exact ⟨hge0, hsub_mod⟩
      | succ s' =>
        rw [digit_succ, digit_succ, digit_succ, hsub_div]
        exact ih_d s' (by omega)
    · exact Nat.lt_of_le_of_lt (Nat.sub_le l r) hl

/-! ## Leaf Validity Invariants -/

/-- A packed leaf `n` is valid for `(bits, R, box)` with exact digit sum `s < 2^(bits - 1)`. -/
structure LeafValid (bits : Nat) (R box : List Nat) (n s : Nat) : Prop where
  lt_top : n < (2 ^ bits) ^ R.prod
  in_box : ∀ slot < R.prod, 0 < digit bits n slot → inBox box R slot
  sum_eq : (∑ slot ∈ Finset.range R.prod, digit bits n slot) = s
  sum_lt : s < 2 ^ (bits - 1)

lemma list_prod_pos : ∀ {R : List Nat}, (∀ r ∈ R, 0 < r) → 0 < R.prod
  | [], _ => by simp
  | r :: rs, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h r (by simp)) (list_prod_pos (fun x hx => h x (by simp [hx])))

lemma LeafValid.digit_lt {bits : Nat} {R box : List Nat} {n s : Nat}
    (hv : LeafValid bits R box n s) {slot : Nat} (hsl : slot < R.prod) :
    digit bits n slot < 2 ^ (bits - 1) := by
  have hle : digit bits n slot ≤ ∑ t ∈ Finset.range R.prod, digit bits n t :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hsl)
  have h1 := hv.sum_eq
  have h2 := hv.sum_lt
  omega

lemma LeafValid_zero (bits : Nat) (R box : List Nat) :
    LeafValid bits R box 0 0 where
  lt_top := Nat.pow_pos (Nat.two_pow_pos bits)
  in_box := by intro slot _ h; simp [digit] at h
  sum_eq := by simp [digit]
  sum_lt := Nat.two_pow_pos _

lemma LeafValid_const (bits : Nat) (R box : List Nat)
    (hR : ∀ r ∈ R, 0 < r) (hbf : boxFits box R) (c : Nat) (hc : c < 2 ^ (bits - 1)) :
    LeafValid bits R box c c := by
  have hRprod : 0 < R.prod := list_prod_pos hR
  have hpow : 2 ^ (bits - 1) ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le bits 1)
  have hcB : c < 2 ^ bits := lt_of_lt_of_le hc hpow
  have htop : c < (2 ^ bits) ^ R.prod := by
    calc c < 2 ^ bits := hcB
      _ = (2 ^ bits) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (2 ^ bits) ^ R.prod := Nat.pow_le_pow_right (Nat.two_pow_pos bits) hRprod
  have hdig : ∀ slot, digit bits c slot = if slot = 0 then c else 0 := by
    intro slot
    cases slot with
    | zero => simp [digit, Nat.mod_eq_of_lt hcB]
    | succ s' =>
      simp only [digit, Nat.succ_ne_zero, ↓reduceIte]
      have hge : 2 ^ bits ≤ (2 ^ bits) ^ (s' + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero s') _
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hcB hge), Nat.zero_mod]
  refine ⟨htop, ?_, ?_, hc⟩
  · intro slot _ hpos
    rw [hdig] at hpos
    split_ifs at hpos with h0
    · subst h0; exact inBox_zero hbf
    · omega
  · simp_rw [hdig]
    rw [Finset.sum_ite_eq' (Finset.range R.prod) 0]
    simp [hRprod]

lemma evalLeaf_const (bits : Nat) (R : List Nat) (y : List ℝ)
    (hR : ∀ r ∈ R, 0 < r) (c : Nat) (hc : c < 2 ^ bits) :
    evalLeaf bits R y c = (c : ℝ) := by
  have hRprod : 0 < R.prod := list_prod_pos hR
  have hdig : ∀ slot, digit bits c slot = if slot = 0 then c else 0 := by
    intro slot
    cases slot with
    | zero => simp [digit, Nat.mod_eq_of_lt hc]
    | succ s' =>
      simp only [digit, Nat.succ_ne_zero, ↓reduceIte]
      have hge : 2 ^ bits ≤ (2 ^ bits) ^ (s' + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero s') _
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hc hge), Nat.zero_mod]
  have hmon0 : ∀ (Rs : List Nat) (ys : List ℝ), slotMonom Rs ys 0 = 1 := by
    intro Rs
    induction Rs with
    | nil => intro ys; simp [slotMonom]
    | cons r rs ih =>
      intro ys; cases ys with
      | nil => simp [slotMonom]
      | cons v vs => simp [slotMonom, ih vs]
  simp only [evalLeaf]
  have hterm : ∀ s, ((digit bits c s : Nat) : ℝ) * slotMonom R y s =
      if s = 0 then (c : ℝ) else 0 := by
    intro s; rw [hdig s]; split_ifs with h0
    · subst h0; simp [hmon0 R y]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range R.prod) 0]
  simp [hRprod]

lemma LeafValid_singleSlot (bits : Nat) (hbits : 2 ≤ bits) (R box : List Nat)
    (hbf : boxFits box R) (slot : Nat) (hin : inBox box R slot) :
    LeafValid bits R box ((2 ^ bits) ^ slot) 1 := by
  have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hsl : slot < R.prod := inBox_lt_prod hbf hin
  have h1lt : 1 < 2 ^ bits := by
    have : 2 ≤ 2 ^ bits := Nat.le_self_pow (by omega) 2
    omega
  have hsum : (2 ^ bits) ^ slot = ∑ t ∈ Finset.range R.prod, (if t = slot then 1 else 0) * (2 ^ bits) ^ t := by
    simp [Finset.mem_range.mpr hsl]
  have hc_lt : ∀ t < R.prod, (if t = slot then 1 else 0) < 2 ^ bits := by
    intro t _; split_ifs <;> omega
  have hdig : ∀ t < R.prod, digit bits ((2 ^ bits) ^ slot) t = if t = slot then 1 else 0 := by
    intro t ht
    rw [digit, hsum]
    exact baseB_digit_unique (2 ^ bits) hBpos (fun u => if u = slot then 1 else 0) R.prod hc_lt t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum]
    exact baseB_sum_lt (2 ^ bits) hBpos _ R.prod hc_lt
  · intro t ht hpos
    rw [hdig t ht] at hpos
    split_ifs at hpos with h0
    · subst h0; exact hin
    · omega
  · calc ∑ t ∈ Finset.range R.prod, digit bits ((2 ^ bits) ^ slot) t
        = ∑ t ∈ Finset.range R.prod, (if t = slot then 1 else 0) :=
          Finset.sum_congr rfl fun t ht => hdig t (Finset.mem_range.mp ht)
      _ = 1 := by simp [Finset.mem_range.mpr hsl]
  · have : 2 ≤ 2 ^ (bits - 1) := Nat.le_self_pow (by omega) 2
    omega

lemma evalLeaf_singleSlot (bits : Nat) (hbits : 2 ≤ bits) (R : List Nat) (y : List ℝ)
    (slot : Nat) (hsl : slot < R.prod) :
    evalLeaf bits R y ((2 ^ bits) ^ slot) = slotMonom R y slot := by
  have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have h1lt : 1 < 2 ^ bits := by
    have : 2 ≤ 2 ^ bits := Nat.le_self_pow (by omega) 2
    omega
  have hsum : (2 ^ bits) ^ slot = ∑ t ∈ Finset.range R.prod, (if t = slot then 1 else 0) * (2 ^ bits) ^ t := by
    simp [Finset.mem_range.mpr hsl]
  have hc_lt : ∀ t < R.prod, (if t = slot then 1 else 0) < 2 ^ bits := by
    intro t _; split_ifs <;> omega
  have hdig : ∀ t < R.prod, digit bits ((2 ^ bits) ^ slot) t = if t = slot then 1 else 0 := by
    intro t ht
    rw [digit, hsum]
    exact baseB_digit_unique (2 ^ bits) hBpos (fun u => if u = slot then 1 else 0) R.prod hc_lt t ht
  simp only [evalLeaf]
  calc ∑ t ∈ Finset.range R.prod, ((digit bits ((2 ^ bits) ^ slot) t : Nat) : ℝ) * slotMonom R y t
      = ∑ t ∈ Finset.range R.prod, (if t = slot then slotMonom R y t else 0) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hdig t (Finset.mem_range.mp ht)]
        split_ifs <;> simp
    _ = slotMonom R y slot := by simp [Finset.mem_range.mpr hsl]

lemma LeafValid_add (bits : Nat) (hbits : 1 ≤ bits) (R b1 b2 : List Nat)
    (hf1 : boxFits b1 R) (hf2 : boxFits b2 R)
    {n1 n2 s1 s2 : Nat}
    (hv1 : LeafValid bits R b1 n1 s1) (hv2 : LeafValid bits R b2 n2 s2)
    (hsum_lt : s1 + s2 < 2 ^ (bits - 1)) :
    LeafValid bits R (maxBox b1 b2) (n1 + n2) (s1 + s2) ∧
    ∀ y : List ℝ, evalLeaf bits R y (n1 + n2) = evalLeaf bits R y n1 + evalLeaf bits R y n2 := by
  have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have h1 := baseB_expansion (2 ^ bits) hBpos R.prod n1 hv1.lt_top
  have h2 := baseB_expansion (2 ^ bits) hBpos R.prod n2 hv2.lt_top
  have hadd : n1 + n2 = ∑ t ∈ Finset.range R.prod,
      (digit bits n1 t + digit bits n2 t) * (2 ^ bits) ^ t := by
    conv_lhs => rw [h1, h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [digit]; ring
  have hc_lt : ∀ t < R.prod, digit bits n1 t + digit bits n2 t < 2 ^ bits := by
    intro t ht
    have d1 := hv1.digit_lt ht
    have d2 := hv2.digit_lt ht
    have : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
      have : bits = (bits - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hdig : ∀ t < R.prod, digit bits (n1 + n2) t = digit bits n1 t + digit bits n2 t := by
    intro t ht
    rw [digit, hadd]
    exact baseB_digit_unique (2 ^ bits) hBpos (fun u => digit bits n1 u + digit bits n2 u) R.prod hc_lt t ht
  refine ⟨⟨?_, ?_, ?_, hsum_lt⟩, ?_⟩
  · rw [hadd]; exact baseB_sum_lt (2 ^ bits) hBpos _ R.prod hc_lt
  · intro t ht hpos
    rw [hdig t ht] at hpos
    by_cases h1p : 0 < digit bits n1 t
    · exact inBox_mono_maxLeft hf1 hf2 (hv1.in_box t ht h1p)
    · exact inBox_mono_maxRight hf1 hf2 (hv2.in_box t ht (by omega))
  · calc ∑ t ∈ Finset.range R.prod, digit bits (n1 + n2) t
        = ∑ t ∈ Finset.range R.prod, (digit bits n1 t + digit bits n2 t) :=
          Finset.sum_congr rfl fun t ht => hdig t (Finset.mem_range.mp ht)
      _ = (∑ t ∈ Finset.range R.prod, digit bits n1 t) +
          (∑ t ∈ Finset.range R.prod, digit bits n2 t) := Finset.sum_add_distrib
      _ = s1 + s2 := by rw [hv1.sum_eq, hv2.sum_eq]
  · intro y
    simp only [evalLeaf]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hdig t (Finset.mem_range.mp ht)]
    push_cast; ring

lemma LeafValid_scaleNat (bits : Nat) (R box : List Nat)
    {n s : Nat} (k : Nat) (hv : LeafValid bits R box n s) (hsum_lt : k * s < 2 ^ (bits - 1)) :
    LeafValid bits R box (k * n) (k * s) ∧
    ∀ y : List ℝ, evalLeaf bits R y (k * n) = (k : ℝ) * evalLeaf bits R y n := by
  have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hpow : 2 ^ (bits - 1) ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le bits 1)
  have h1 := baseB_expansion (2 ^ bits) hBpos R.prod n hv.lt_top
  have hsc : k * n = ∑ t ∈ Finset.range R.prod, (k * digit bits n t) * (2 ^ bits) ^ t := by
    conv_lhs => rw [h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [digit]; ring
  have hc_lt : ∀ t < R.prod, k * digit bits n t < 2 ^ bits := by
    intro t ht
    have hle : digit bits n t ≤ s := by
      rw [← hv.sum_eq]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
    have : k * digit bits n t ≤ k * s := Nat.mul_le_mul_left k hle
    omega
  have hdig : ∀ t < R.prod, digit bits (k * n) t = k * digit bits n t := by
    intro t ht
    rw [digit, hsc]
    exact baseB_digit_unique (2 ^ bits) hBpos (fun u => k * digit bits n u) R.prod hc_lt t ht
  refine ⟨⟨?_, ?_, ?_, hsum_lt⟩, ?_⟩
  · rw [hsc]; exact baseB_sum_lt (2 ^ bits) hBpos _ R.prod hc_lt
  · intro t ht hpos
    rw [hdig t ht] at hpos
    exact hv.in_box t ht (Nat.pos_of_mul_pos_left hpos)
  · calc ∑ t ∈ Finset.range R.prod, digit bits (k * n) t
        = ∑ t ∈ Finset.range R.prod, k * digit bits n t :=
          Finset.sum_congr rfl fun t ht => hdig t (Finset.mem_range.mp ht)
      _ = k * ∑ t ∈ Finset.range R.prod, digit bits n t := (Finset.mul_sum ..).symm
      _ = k * s := by rw [hv.sum_eq]
  · intro y
    simp only [evalLeaf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hdig t (Finset.mem_range.mp ht)]
    push_cast; ring

lemma LeafValid_mul (bits : Nat) (R b1 b2 : List Nat)
    (hadd_fits : boxAddFits b1 b2 R)
    {n1 n2 s1 s2 : Nat}
    (hv1 : LeafValid bits R b1 n1 s1) (hv2 : LeafValid bits R b2 n2 s2)
    (hsum_lt : s1 * s2 < 2 ^ (bits - 1)) :
    LeafValid bits R (addBox b1 b2) (n1 * n2) (s1 * s2) ∧
    ∀ y : List ℝ, y.length = R.length →
      evalLeaf bits R y (n1 * n2) = evalLeaf bits R y n1 * evalLeaf bits R y n2 := by
  have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hpow : 2 ^ (bits - 1) ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le bits 1)
  have hbf_add : boxFits (addBox b1 b2) R := boxFits_addBox hadd_fits
  let c3 : Nat → Nat := fun u =>
    ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
      if s + t = u then digit bits n1 s * digit bits n2 t else 0
  have hpair_lt : ∀ s < R.prod, ∀ t < R.prod,
      0 < digit bits n1 s * digit bits n2 t → inBox (addBox b1 b2) R (s + t) ∧ s + t < R.prod := by
    intro s hs t ht hpos
    have h1 : 0 < digit bits n1 s := Nat.pos_of_mul_pos_right hpos
    have h2 : 0 < digit bits n2 t := Nat.pos_of_mul_pos_left hpos
    have hin : inBox (addBox b1 b2) R (s + t) := inBox_add hadd_fits (hv1.in_box s hs h1) (hv2.in_box t ht h2)
    exact ⟨hin, inBox_lt_prod hbf_add hin⟩
  have hsum_c3 : (∑ u ∈ Finset.range R.prod, c3 u) = s1 * s2 := by
    simp only [c3]
    rw [Finset.sum_comm]
    calc ∑ s ∈ Finset.range R.prod, ∑ u ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (if s + t = u then digit bits n1 s * digit bits n2 t else 0)
        = ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod, ∑ u ∈ Finset.range R.prod,
            (if s + t = u then digit bits n1 s * digit bits n2 t else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            digit bits n1 s * digit bits n2 t := by
          refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
          by_cases h0 : digit bits n1 s * digit bits n2 t = 0
          · simp [h0]
          · have hlt := (hpair_lt s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) (by omega)).2
            simp [Finset.mem_range.mpr hlt]
      _ = (∑ s ∈ Finset.range R.prod, digit bits n1 s) *
          (∑ t ∈ Finset.range R.prod, digit bits n2 t) := (Finset.sum_mul_sum ..).symm
      _ = s1 * s2 := by rw [hv1.sum_eq, hv2.sum_eq]
  have hc3_lt : ∀ u < R.prod, c3 u < 2 ^ bits := by
    intro u hu
    have hle : c3 u ≤ ∑ v ∈ Finset.range R.prod, c3 v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
    omega
  have hmul_eq : n1 * n2 = ∑ u ∈ Finset.range R.prod, c3 u * (2 ^ bits) ^ u := by
    have h1 := baseB_expansion (2 ^ bits) hBpos R.prod n1 hv1.lt_top
    have h2 := baseB_expansion (2 ^ bits) hBpos R.prod n2 hv2.lt_top
    conv_lhs => rw [h1, h2]
    rw [Finset.sum_mul_sum]
    calc ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (digit bits n1 s * (2 ^ bits) ^ s) * (digit bits n2 t * (2 ^ bits) ^ t)
        = ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            ∑ u ∈ Finset.range R.prod,
              (if s + t = u then digit bits n1 s * digit bits n2 t else 0) * (2 ^ bits) ^ u := by
          refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
          by_cases h0 : digit bits n1 s * digit bits n2 t = 0
          · simp only [h0, ite_self, zero_mul, Finset.sum_const_zero]
            rcases Nat.mul_eq_zero.mp h0 with h1z | h2z
            · simp [h1z]
            · simp [h2z]
          · have hlt := (hpair_lt s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) (by omega)).2
            have hite : ∀ u, (if s + t = u then digit bits n1 s * digit bits n2 t else 0) * (2 ^ bits) ^ u =
                if s + t = u then digit bits n1 s * digit bits n2 t * (2 ^ bits) ^ u else 0 := by
              intro u; split_ifs <;> simp
            simp only [hite, Finset.sum_ite_eq, Finset.mem_range.mpr hlt, ↓reduceIte, pow_add]
            simp only [digit]; ring
      _ = ∑ s ∈ Finset.range R.prod, ∑ u ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (if s + t = u then digit bits n1 s * digit bits n2 t else 0) * (2 ^ bits) ^ u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u ∈ Finset.range R.prod, ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (if s + t = u then digit bits n1 s * digit bits n2 t else 0) * (2 ^ bits) ^ u :=
          Finset.sum_comm
      _ = ∑ u ∈ Finset.range R.prod, c3 u * (2 ^ bits) ^ u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [c3, Finset.sum_mul]
  have hdig : ∀ u < R.prod, digit bits (n1 * n2) u = c3 u := by
    intro u hu
    rw [digit, hmul_eq]
    exact baseB_digit_unique (2 ^ bits) hBpos c3 R.prod hc3_lt u hu
  refine ⟨⟨?_, ?_, ?_, hsum_lt⟩, ?_⟩
  · rw [hmul_eq]; exact baseB_sum_lt (2 ^ bits) hBpos c3 R.prod hc3_lt
  · intro u hu hpos
    rw [hdig u hu] at hpos
    by_contra hnot
    have hc3_zero : c3 u = 0 := by
      simp only [c3]
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
      split_ifs with heq
      · by_contra hne
        have hin := (hpair_lt s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) (by omega)).1
        rw [heq] at hin
        exact hnot hin
      · rfl
    omega
  · calc ∑ u ∈ Finset.range R.prod, digit bits (n1 * n2) u
        = ∑ u ∈ Finset.range R.prod, c3 u :=
          Finset.sum_congr rfl fun u hu => hdig u (Finset.mem_range.mp hu)
      _ = s1 * s2 := hsum_c3
  · intro y hylen
    simp only [evalLeaf]
    calc ∑ u ∈ Finset.range R.prod, ((digit bits (n1 * n2) u : Nat) : ℝ) * slotMonom R y u
        = ∑ u ∈ Finset.range R.prod, ((c3 u : Nat) : ℝ) * slotMonom R y u := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hdig u (Finset.mem_range.mp hu)]
      _ = ∑ u ∈ Finset.range R.prod, ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (((if s + t = u then digit bits n1 s * digit bits n2 t else 0 : Nat) : ℝ) * slotMonom R y u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [c3, Nat.cast_sum, Finset.sum_mul]
      _ = ∑ s ∈ Finset.range R.prod, ∑ u ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (((if s + t = u then digit bits n1 s * digit bits n2 t else 0 : Nat) : ℝ) * slotMonom R y u) :=
          Finset.sum_comm
      _ = ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod, ∑ u ∈ Finset.range R.prod,
            (((if s + t = u then digit bits n1 s * digit bits n2 t else 0 : Nat) : ℝ) * slotMonom R y u) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.range R.prod, ∑ t ∈ Finset.range R.prod,
            (((digit bits n1 s : Nat) : ℝ) * slotMonom R y s) *
            (((digit bits n2 t : Nat) : ℝ) * slotMonom R y t) := by
          refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
          by_cases h0 : digit bits n1 s * digit bits n2 t = 0
          · have hzero : ∀ u, (((if s + t = u then digit bits n1 s * digit bits n2 t else 0 : Nat) : ℝ) *
                slotMonom R y u) = 0 := fun u => by simp [h0]
            simp_rw [hzero, Finset.sum_const_zero]
            rcases Nat.mul_eq_zero.mp h0 with h1z | h2z
            · simp [h1z]
            · simp [h2z]
          · have hpos : 0 < digit bits n1 s * digit bits n2 t := by omega
            have h1p : 0 < digit bits n1 s := Nat.pos_of_mul_pos_right hpos
            have h2p : 0 < digit bits n2 t := Nat.pos_of_mul_pos_left hpos
            have hin1 := hv1.in_box s (Finset.mem_range.mp hs) h1p
            have hin2 := hv2.in_box t (Finset.mem_range.mp ht) h2p
            have hlt := (hpair_lt s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) hpos).2
            have hite : ∀ u, (((if s + t = u then digit bits n1 s * digit bits n2 t else 0 : Nat) : ℝ) *
                slotMonom R y u) =
                if s + t = u then ((digit bits n1 s * digit bits n2 t : Nat) : ℝ) * slotMonom R y u else 0 := by
              intro u; split_ifs <;> simp
            simp only [hite, Finset.sum_ite_eq, Finset.mem_range.mpr hlt, ↓reduceIte]
            rw [slotMonom_add hylen hadd_fits hin1 hin2]
            push_cast; ring
      _ = (∑ s ∈ Finset.range R.prod, ((digit bits n1 s : Nat) : ℝ) * slotMonom R y s) *
          (∑ t ∈ Finset.range R.prod, ((digit bits n2 t : Nat) : ℝ) * slotMonom R y t) :=
          (Finset.sum_mul_sum ..).symm

lemma LeafValid_sub_and_ge (bits : Nat) (hbits : 1 ≤ bits) (R b1 b2 : List Nat)
    (mask : Nat) (hmask : ∀ s < R.prod, mask.testBit (bits * s + (bits - 1)) = true)
    {n1 n2 s1 s2 : Nat}
    (hv1 : LeafValid bits R b1 n1 s1) (hv2 : LeafValid bits R b2 n2 s2)
    (hge : laneGe mask n1 n2 = true) :
    LeafValid bits R b1 (n1 - n2) (s1 - s2) ∧
    (∀ y : List ℝ, evalLeaf bits R y (n1 - n2) + evalLeaf bits R y n2 = evalLeaf bits R y n1) ∧
    (∀ y : List ℝ, (∀ v ∈ y, 0 ≤ v) → evalLeaf bits R y n2 ≤ evalLeaf bits R y n1) := by
  obtain ⟨hd, hlt⟩ := laneGe_digits bits hbits R.prod mask n1 n2 hmask hv1.lt_top hv2.lt_top
    (fun s hs => hv1.digit_lt hs) (fun s hs => hv2.digit_lt hs) hge
  have hs_le : s2 ≤ s1 := by
    rw [← hv1.sum_eq, ← hv2.sum_eq]
    exact Finset.sum_le_sum fun s hs => (hd s (Finset.mem_range.mp hs)).1
  have hsum_sub : (∑ s ∈ Finset.range R.prod, digit bits (n1 - n2) s) = s1 - s2 := by
    have hadd : (∑ s ∈ Finset.range R.prod, digit bits (n1 - n2) s) +
        (∑ s ∈ Finset.range R.prod, digit bits n2 s) =
        ∑ s ∈ Finset.range R.prod, digit bits n1 s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have ⟨hle, hsub⟩ := hd s (Finset.mem_range.mp hs)
      omega
    rw [hv1.sum_eq, hv2.sum_eq] at hadd
    omega
  have hsub_valid : LeafValid bits R b1 (n1 - n2) (s1 - s2) :=
    ⟨hlt,
     fun s hs hpos => hv1.in_box s hs (by have := (hd s hs).2; omega),
     hsum_sub,
     lt_of_le_of_lt (Nat.sub_le s1 s2) hv1.sum_lt⟩
  have heval_add : ∀ y : List ℝ,
      evalLeaf bits R y (n1 - n2) + evalLeaf bits R y n2 = evalLeaf bits R y n1 := by
    intro y
    simp only [evalLeaf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have ⟨hle, hsub⟩ := hd s (Finset.mem_range.mp hs)
    have hcast : ((digit bits (n1 - n2) s : Nat) : ℝ) + ((digit bits n2 s : Nat) : ℝ) =
        ((digit bits n1 s : Nat) : ℝ) := by
      rw [hsub, Nat.cast_sub hle]; ring
    rw [← add_mul, hcast]
  have heval_le : ∀ y : List ℝ, (∀ v ∈ y, 0 ≤ v) →
      evalLeaf bits R y n2 ≤ evalLeaf bits R y n1 := by
    intro y hy
    simp only [evalLeaf]
    refine Finset.sum_le_sum fun s hs => ?_
    have hle : ((digit bits n2 s : Nat) : ℝ) ≤ ((digit bits n1 s : Nat) : ℝ) :=
      Nat.cast_le.mpr (hd s (Finset.mem_range.mp hs)).1
    exact mul_le_mul_of_nonneg_right hle (slotMonom_nonneg R y s hy)
  exact ⟨hsub_valid, heval_add, heval_le⟩

/-! ## Index-Based Tree Validity (`getD` Representation) -/

def WellFormed : Nat → KPoly → Prop
  | 0, .c _ => True
  | d + 1, .p as => ∀ k : Nat, WellFormed d (as.getD k (KPoly.zeroAt d))
  | _, _ => False

def TreeValid (bits : Nat) (R box : List Nat) : Nat → KPoly → KPoly → Prop
  | 0, .c n, .c s => LeafValid bits R box n s
  | d + 1, .p ps, .p us =>
      ∀ k : Nat, TreeValid bits R box d (ps.getD k (KPoly.zeroAt d)) (us.getD k (KPoly.zeroAt d))
  | _, _, _ => False

lemma list_getD_nil (z : KPoly) (k : Nat) : ([] : List KPoly).getD k z = z := by
  cases k <;> rfl

lemma list_getD_cons_zero (a : KPoly) (as : List KPoly) (z : KPoly) :
    (a :: as).getD 0 z = a := rfl

lemma list_getD_cons_succ (a : KPoly) (as : List KPoly) (z : KPoly) (k : Nat) :
    (a :: as).getD (k + 1) z = as.getD k z := rfl

lemma list_getD_of_le_len : ∀ (ls : List KPoly) (z : KPoly) (i : Nat), ls.length ≤ i → ls.getD i z = z
  | [], z, i, _ => list_getD_nil z i
  | _ :: _, _, 0, hi => by simp at hi
  | _ :: ls', z, i + 1, hi => list_getD_of_le_len ls' z i (by simpa using hi)

lemma WellFormed_zeroAt : ∀ d, WellFormed d (KPoly.zeroAt d)
  | 0 => trivial
  | d + 1 => fun k => by simp only [KPoly.zeroAt, list_getD_nil]; exact WellFormed_zeroAt d

lemma TreeValid_wellFormed : ∀ {bits R box d p u},
    TreeValid bits R box d p u → WellFormed d p ∧ WellFormed d u
  | _, _, _, 0, .c _, .c _, _ => ⟨trivial, trivial⟩
  | _, _, _, _ + 1, .p _, .p _, hv =>
    ⟨fun k => (TreeValid_wellFormed (hv k)).1, fun k => (TreeValid_wellFormed (hv k)).2⟩

lemma isZero_eq_zeroAt : ∀ {d : Nat} {a : KPoly}, WellFormed d a → a.isZero = true → a = KPoly.zeroAt d
  | 0, .c 0, _, _ => rfl
  | 0, .c (_ + 1), _, h => by simp [KPoly.isZero] at h
  | _ + 1, .p [], _, _ => rfl
  | _ + 1, .p (_ :: _), _, h => by simp [KPoly.isZero] at h

lemma consList_getD {d : Nat} {a : KPoly} (ha : WellFormed d a) (as : List KPoly) :
    ∀ k : Nat, (KPoly.consList a as).getD k (KPoly.zeroAt d) = (a :: as).getD k (KPoly.zeroAt d)
  | 0 => by
    cases as with
    | cons _ _ => rfl
    | nil =>
      simp only [KPoly.consList]
      split_ifs with hz
      · exact (isZero_eq_zeroAt ha hz).symm
      · rfl
  | k + 1 => by
    cases as with
    | cons _ _ => rfl
    | nil =>
      simp only [KPoly.consList]
      split_ifs <;> simp

lemma KPoly_add_zero_left : ∀ {d a}, WellFormed d a → KPoly.add d (KPoly.zeroAt d) a = a
  | 0, .c _, _ => by simp [KPoly.add, KPoly.zeroAt]
  | _ + 1, .p _, _ => by simp [KPoly.add, KPoly.zeroAt, KPoly.addList]

lemma KPoly_add_zero_right : ∀ {d a}, WellFormed d a → KPoly.add d a (KPoly.zeroAt d) = a
  | 0, .c _, _ => by simp [KPoly.add, KPoly.zeroAt]
  | _ + 1, .p as, _ => by cases as <;> simp [KPoly.add, KPoly.zeroAt, KPoly.addList]

lemma KPoly_sub_zero_left : ∀ {d a}, WellFormed d a → KPoly.sub d (KPoly.zeroAt d) a = KPoly.zeroAt d
  | 0, .c _, _ => by simp [KPoly.sub, KPoly.zeroAt]
  | _ + 1, .p _, _ => by simp [KPoly.sub, KPoly.zeroAt, KPoly.subList]

lemma KPoly_sub_zero_right : ∀ {d a}, WellFormed d a → KPoly.sub d a (KPoly.zeroAt d) = a
  | 0, .c _, _ => by simp [KPoly.sub, KPoly.zeroAt]
  | _ + 1, .p as, _ => by cases as <;> simp [KPoly.sub, KPoly.zeroAt, KPoly.subList]

lemma KPoly_scaleNat_zero (k : Nat) : ∀ d, KPoly.scaleNat d k (KPoly.zeroAt d) = KPoly.zeroAt d
  | 0 => by simp [KPoly.scaleNat, KPoly.zeroAt]
  | _ + 1 => by simp [KPoly.scaleNat, KPoly.zeroAt, KPoly.scaleNatList]

lemma KPoly_mul_zero_left : ∀ {d a}, WellFormed d a → KPoly.mul d (KPoly.zeroAt d) a = KPoly.zeroAt d
  | 0, .c _, _ => by simp [KPoly.mul, KPoly.zeroAt]
  | _ + 1, .p _, _ => by simp [KPoly.mul, KPoly.zeroAt, KPoly.mulList]

lemma KPoly_mul_zero_right : ∀ {d a}, WellFormed d a → KPoly.mul d a (KPoly.zeroAt d) = KPoly.zeroAt d
  | 0, .c _, _ => by simp [KPoly.mul, KPoly.zeroAt]
  | _ + 1, .p as, _ => by cases as <;> simp [KPoly.mul, KPoly.zeroAt, KPoly.mulList]

lemma WellFormed_add : ∀ {d a b}, WellFormed d a → WellFormed d b → WellFormed d (KPoly.add d a b)
  | 0, .c _, .c _, _, _ => trivial
  | d + 1, .p as, .p bs, ha, hb => by
    suffices h : ∀ (xs ys : List KPoly),
        (∀ k, WellFormed d (xs.getD k (KPoly.zeroAt d))) →
        (∀ k, WellFormed d (ys.getD k (KPoly.zeroAt d))) →
        ∀ k, WellFormed d ((KPoly.addList (KPoly.add d) xs ys).getD k (KPoly.zeroAt d)) from h as bs ha hb
    intro xs
    induction xs with
    | nil => intro ys _ hys k; exact hys k
    | cons x xs' ih =>
      intro ys hxs hys
      cases ys with
      | nil => exact hxs
      | cons y ys' =>
        intro k
        have hxy : WellFormed d (KPoly.add d x y) := WellFormed_add (hxs 0) (hys 0)
        simp only [KPoly.addList]
        rw [consList_getD hxy]
        cases k with
        | zero => exact hxy
        | succ k' => exact ih ys' (fun j => hxs (j + 1)) (fun j => hys (j + 1)) k'

lemma addList_getD {d : Nat} (as bs : List KPoly)
    (ha : ∀ k, WellFormed d (as.getD k (KPoly.zeroAt d)))
    (hb : ∀ k, WellFormed d (bs.getD k (KPoly.zeroAt d))) :
    ∀ k : Nat, (KPoly.addList (KPoly.add d) as bs).getD k (KPoly.zeroAt d) =
      KPoly.add d (as.getD k (KPoly.zeroAt d)) (bs.getD k (KPoly.zeroAt d)) := by
  induction as generalizing bs with
  | nil =>
    intro k
    simp only [KPoly.addList, list_getD_nil]
    exact (KPoly_add_zero_left (hb k)).symm
  | cons a as' ih =>
    cases bs with
    | nil =>
      intro k
      simp only [KPoly.addList, list_getD_nil]
      exact (KPoly_add_zero_right (ha k)).symm
    | cons b bs' =>
      intro k
      simp only [KPoly.addList]
      have ha0 : WellFormed d a := ha 0
      have hb0 : WellFormed d b := hb 0
      rw [consList_getD (WellFormed_add ha0 hb0)]
      cases k with
      | zero => rfl
      | succ k' => exact ih bs' (fun j => ha (j + 1)) (fun j => hb (j + 1)) k'

lemma WellFormed_sub : ∀ {d a b}, WellFormed d a → WellFormed d b → WellFormed d (KPoly.sub d a b)
  | 0, .c _, .c _, _, _ => trivial
  | d + 1, .p as, .p bs, ha, hb => by
    suffices h : ∀ (xs ys : List KPoly),
        (∀ k, WellFormed d (xs.getD k (KPoly.zeroAt d))) →
        (∀ k, WellFormed d (ys.getD k (KPoly.zeroAt d))) →
        ∀ k, WellFormed d ((KPoly.subList (KPoly.sub d) xs ys).getD k (KPoly.zeroAt d)) from h as bs ha hb
    intro xs
    induction xs with
    | nil => intro ys _ _ k; rw [KPoly.subList, list_getD_nil]; exact WellFormed_zeroAt d
    | cons x xs' ih =>
      intro ys hxs hys
      cases ys with
      | nil => exact hxs
      | cons y ys' =>
        intro k
        have hxy : WellFormed d (KPoly.sub d x y) := WellFormed_sub (hxs 0) (hys 0)
        simp only [KPoly.subList]
        rw [consList_getD hxy]
        cases k with
        | zero => exact hxy
        | succ k' => exact ih ys' (fun j => hxs (j + 1)) (fun j => hys (j + 1)) k'

lemma subList_getD {d : Nat} (as bs : List KPoly)
    (ha : ∀ k, WellFormed d (as.getD k (KPoly.zeroAt d)))
    (hb : ∀ k, WellFormed d (bs.getD k (KPoly.zeroAt d))) :
    ∀ k : Nat, (KPoly.subList (KPoly.sub d) as bs).getD k (KPoly.zeroAt d) =
      KPoly.sub d (as.getD k (KPoly.zeroAt d)) (bs.getD k (KPoly.zeroAt d)) := by
  induction as generalizing bs with
  | nil =>
    intro k
    simp only [KPoly.subList, list_getD_nil]
    exact (KPoly_sub_zero_left (hb k)).symm
  | cons a as' ih =>
    cases bs with
    | nil =>
      intro k
      simp only [KPoly.subList, list_getD_nil]
      exact (KPoly_sub_zero_right (ha k)).symm
    | cons b bs' =>
      intro k
      simp only [KPoly.subList]
      have ha0 : WellFormed d a := ha 0
      have hb0 : WellFormed d b := hb 0
      rw [consList_getD (WellFormed_sub ha0 hb0)]
      cases k with
      | zero => rfl
      | succ k' => exact ih bs' (fun j => ha (j + 1)) (fun j => hb (j + 1)) k'

lemma WellFormed_scaleNat (k : Nat) : ∀ {d a}, WellFormed d a → WellFormed d (KPoly.scaleNat d k a)
  | 0, .c _, _ => trivial
  | d + 1, .p as, ha => by
    suffices h : ∀ (xs : List KPoly),
        (∀ j, WellFormed d (xs.getD j (KPoly.zeroAt d))) →
        ∀ j, WellFormed d ((KPoly.scaleNatList (KPoly.scaleNat d k) xs).getD j (KPoly.zeroAt d)) from h as ha
    intro xs
    induction xs with
    | nil => intro _ j; rw [KPoly.scaleNatList, list_getD_nil]; exact WellFormed_zeroAt d
    | cons x xs' ih =>
      intro hxs j
      have hx0 : WellFormed d x := hxs 0
      have hx := WellFormed_scaleNat k hx0
      simp only [KPoly.scaleNatList]
      rw [consList_getD hx]
      cases j with
      | zero => exact hx
      | succ j' => exact ih (fun i => hxs (i + 1)) j'

lemma scaleNatList_getD {d : Nat} (k : Nat) (as : List KPoly)
    (ha : ∀ j, WellFormed d (as.getD j (KPoly.zeroAt d))) :
    ∀ j : Nat, (KPoly.scaleNatList (KPoly.scaleNat d k) as).getD j (KPoly.zeroAt d) =
      KPoly.scaleNat d k (as.getD j (KPoly.zeroAt d)) := by
  induction as with
  | nil => intro j; simp only [KPoly.scaleNatList, list_getD_nil]; exact (KPoly_scaleNat_zero k d).symm
  | cons a as' ih =>
    intro j
    simp only [KPoly.scaleNatList]
    have ha0 : WellFormed d a := ha 0
    rw [consList_getD (WellFormed_scaleNat k ha0)]
    cases j with
    | zero => rfl
    | succ j' => exact ih (fun i => ha (i + 1)) j'

lemma allLt_zeroAt (bound : Nat) (hb : 0 < bound) :
    ∀ d, KPoly.allLt bound d (KPoly.zeroAt d) = true
  | 0 => by simp [KPoly.allLt, KPoly.zeroAt, hb]
  | _ + 1 => by simp [KPoly.allLt, KPoly.zeroAt, KPoly.allLtList]

lemma allLtList_getD (bound : Nat) (hb : 0 < bound) (d : Nat) (as : List KPoly) :
    KPoly.allLtList (KPoly.allLt bound d) as = true →
    ∀ k : Nat, KPoly.allLt bound d (as.getD k (KPoly.zeroAt d)) = true := by
  induction as with
  | nil => intro _ k; rw [list_getD_nil]; exact allLt_zeroAt bound hb d
  | cons a as' ih =>
    intro h k
    simp only [KPoly.allLtList, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k' => exact ih h.2 k'

lemma allLtList_of_getD (bound : Nat) (d : Nat) (as : List KPoly) :
    (∀ k : Nat, KPoly.allLt bound d (as.getD k (KPoly.zeroAt d)) = true) →
    KPoly.allLtList (KPoly.allLt bound d) as = true := by
  induction as with
  | nil => intro _; rfl
  | cons a as' ih =>
    intro h
    simp only [KPoly.allLtList, Bool.and_eq_true]
    exact ⟨h 0, ih (fun k => h (k + 1))⟩

lemma allLt_add_split (bound : Nat) (hb : 0 < bound) :
    ∀ {d : Nat} {a b : KPoly}, WellFormed d a → WellFormed d b →
      KPoly.allLt bound d (KPoly.add d a b) = true →
      KPoly.allLt bound d a = true ∧ KPoly.allLt bound d b = true
  | 0, .c _, .c _, _, _, h => by simp only [KPoly.add, KPoly.allLt, Nat.blt_eq] at h ⊢; omega
  | d + 1, .p as, .p bs, ha, hb', h => by
    have hall := allLtList_getD bound hb d _ h
    refine ⟨allLtList_of_getD bound d as fun k => ?_, allLtList_of_getD bound d bs fun k => ?_⟩
    · have hk := hall k
      rw [addList_getD as bs ha hb' k] at hk
      exact (allLt_add_split bound hb (ha k) (hb' k) hk).1
    · have hk := hall k
      rw [addList_getD as bs ha hb' k] at hk
      exact (allLt_add_split bound hb (ha k) (hb' k) hk).2

lemma ge_zero_self (mask : Nat) : ∀ d, KPoly.ge mask d (KPoly.zeroAt d) (KPoly.zeroAt d) = true
  | 0 => by simp [KPoly.ge, KPoly.zeroAt, laneGe]
  | _ + 1 => by simp [KPoly.ge, KPoly.zeroAt, KPoly.geList, KPoly.allZeroOrGe]

lemma allZeroOrGe_getD (mask : Nat) (d : Nat) (bs : List KPoly) :
    KPoly.allZeroOrGe (KPoly.ge mask d) (KPoly.zeroAt d) bs = true →
    ∀ k : Nat, KPoly.ge mask d (KPoly.zeroAt d) (bs.getD k (KPoly.zeroAt d)) = true := by
  induction bs with
  | nil => intro _ k; rw [list_getD_nil]; exact ge_zero_self mask d
  | cons b bs' ih =>
    intro h k
    simp only [KPoly.allZeroOrGe, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k' => exact ih h.2 k'

lemma geList_getD (mask : Nat) (d : Nat) (ls rs : List KPoly) :
    KPoly.geList (KPoly.ge mask d) (KPoly.zeroAt d) ls rs = true →
    ∀ k : Nat, KPoly.ge mask d (ls.getD k (KPoly.zeroAt d)) (rs.getD k (KPoly.zeroAt d)) = true := by
  induction ls generalizing rs with
  | nil =>
    intro h k
    rw [list_getD_nil]
    exact allZeroOrGe_getD mask d rs h k
  | cons a as ih =>
    cases rs with
    | nil =>
      intro h k
      simp only [KPoly.geList, Bool.and_eq_true] at h
      cases k with
      | zero => exact h.1
      | succ k' => exact ih [] h.2 k'
    | cons b bs =>
      intro h k
      simp only [KPoly.geList, Bool.and_eq_true] at h
      cases k with
      | zero => exact h.1
      | succ k' => exact ih bs h.2 k'

lemma evalKPoly_zeroAt (bits : Nat) (R : List Nat) (y : List ℝ) :
    ∀ (d : Nat) (xs : List ℝ), xs.length = d → evalKPoly bits R y xs (KPoly.zeroAt d) = 0
  | 0, [], _ => by simp [evalKPoly, KPoly.zeroAt, evalLeaf, digit]
  | _ + 1, _ :: _, _ => by simp [evalKPoly, KPoly.zeroAt, evalKPoly.evalKPolyList]

lemma evalKPolyList_eq_sum (bits : Nat) (R : List Nat) (y : List ℝ) (x : ℝ) (xs : List ℝ)
    (d : Nat) (hxs : xs.length = d) :
    ∀ (as : List KPoly) (N : Nat), as.length ≤ N →
      evalKPoly.evalKPolyList bits R y x xs as =
      ∑ k ∈ Finset.range N, evalKPoly bits R y xs (as.getD k (KPoly.zeroAt d)) * x ^ k
  | [], N, _ => by
    simp only [evalKPoly.evalKPolyList]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [list_getD_nil, evalKPoly_zeroAt bits R y d xs hxs, zero_mul]
  | a :: as, 0, hlen => by simp at hlen
  | a :: as, N + 1, hlen => by
    simp only [evalKPoly.evalKPolyList]
    rw [Finset.sum_range_succ']
    simp only [list_getD_cons_zero, pow_zero, mul_one, list_getD_cons_succ]
    rw [evalKPolyList_eq_sum bits R y x xs d hxs as N (by simpa using hlen)]
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring

/-! ## Core Tree Soundness Theorems (`add`, `scaleNat`, `ge`/`sub`, `mul`) -/

lemma TreeValid_zeroAt (bits : Nat) (R box : List Nat) :
    ∀ d : Nat, TreeValid bits R box d (KPoly.zeroAt d) (KPoly.zeroAt d)
  | 0 => LeafValid_zero bits R box
  | d + 1 => fun k => by simp only [KPoly.zeroAt, list_getD_nil]; exact TreeValid_zeroAt bits R box d

lemma TreeValid_mono_maxLeft (bits : Nat) (R b1 b2 : List Nat)
    (hf1 : boxFits b1 R) (hf2 : boxFits b2 R) :
    ∀ {d p u}, TreeValid bits R b1 d p u → TreeValid bits R (maxBox b1 b2) d p u
  | 0, .c _, .c _, hv =>
    ⟨hv.lt_top, fun slot hs hp => inBox_mono_maxLeft hf1 hf2 (hv.in_box slot hs hp), hv.sum_eq, hv.sum_lt⟩
  | _ + 1, .p _, .p _, hv => fun k => TreeValid_mono_maxLeft bits R b1 b2 hf1 hf2 (hv k)

lemma TreeValid_mono_maxRight (bits : Nat) (R b1 b2 : List Nat)
    (hf1 : boxFits b1 R) (hf2 : boxFits b2 R) :
    ∀ {d p u}, TreeValid bits R b2 d p u → TreeValid bits R (maxBox b1 b2) d p u
  | 0, .c _, .c _, hv =>
    ⟨hv.lt_top, fun slot hs hp => inBox_mono_maxRight hf1 hf2 (hv.in_box slot hs hp), hv.sum_eq, hv.sum_lt⟩
  | _ + 1, .p _, .p _, hv => fun k => TreeValid_mono_maxRight bits R b1 b2 hf1 hf2 (hv k)

lemma TreeValid_add (bits : Nat) (hbits : 1 ≤ bits) (R b1 b2 : List Nat)
    (hf1 : boxFits b1 R) (hf2 : boxFits b2 R) :
    ∀ {d : Nat} {p1 u1 p2 u2 : KPoly},
      TreeValid bits R b1 d p1 u1 →
      TreeValid bits R b2 d p2 u2 →
      KPoly.allLt (2 ^ (bits - 1)) d (KPoly.add d u1 u2) = true →
      TreeValid bits R (maxBox b1 b2) d (KPoly.add d p1 p2) (KPoly.add d u1 u2) ∧
      ∀ (y xs : List ℝ), xs.length = d →
        evalKPoly bits R y xs (KPoly.add d p1 p2) =
        evalKPoly bits R y xs p1 + evalKPoly bits R y xs p2
  | 0, .c n1, .c s1, .c n2, .c s2, hv1, hv2, hlt => by
    simp only [KPoly.add, KPoly.allLt, Nat.blt_eq] at hlt
    have ⟨hv, hev⟩ := LeafValid_add bits hbits R b1 b2 hf1 hf2 hv1 hv2 hlt
    refine ⟨hv, fun y xs hlen => ?_⟩
    cases xs with
    | nil => exact hev y
    | cons _ _ => simp at hlen
  | d + 1, .p ps1, .p us1, .p ps2, .p us2, hv1, hv2, hlt => by
    have ⟨hwfp1, hwfu1⟩ := TreeValid_wellFormed (d := d + 1) hv1
    have ⟨hwfp2, hwfu2⟩ := TreeValid_wellFormed (d := d + 1) hv2
    have hpow_pos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hlt_k : ∀ k, KPoly.allLt (2 ^ (bits - 1)) d
        (KPoly.add d (us1.getD k (KPoly.zeroAt d)) (us2.getD k (KPoly.zeroAt d))) = true := by
      intro k
      rw [← addList_getD us1 us2 hwfu1 hwfu2 k]
      exact allLtList_getD (2 ^ (bits - 1)) hpow_pos d _ hlt k
    have hstep := fun k => TreeValid_add bits hbits R b1 b2 hf1 hf2 (hv1 k) (hv2 k) (hlt_k k)
    refine ⟨fun k => ?_, ?_⟩
    · rw [addList_getD ps1 ps2 hwfp1 hwfp2 k, addList_getD us1 us2 hwfu1 hwfu2 k]
      exact (hstep k).1
    · intro y xs hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        let N := max (KPoly.addList (KPoly.add d) ps1 ps2).length (max ps1.length ps2.length)
        simp only [KPoly.add, evalKPoly]
        rw [evalKPolyList_eq_sum bits R y x xs' d hxs' _ N (le_max_left _ _),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps1 N ((le_max_left _ _).trans (le_max_right _ _)),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps2 N ((le_max_right _ _).trans (le_max_right _ _)),
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [addList_getD ps1 ps2 hwfp1 hwfp2 k, (hstep k).2 y xs' hxs']
        ring

lemma TreeValid_scaleNat (bits : Nat) (R box : List Nat) (k : Nat) :
    ∀ {d : Nat} {p u : KPoly},
      TreeValid bits R box d p u →
      KPoly.allLt (2 ^ (bits - 1)) d (KPoly.scaleNat d k u) = true →
      TreeValid bits R box d (KPoly.scaleNat d k p) (KPoly.scaleNat d k u) ∧
      ∀ (y xs : List ℝ), xs.length = d →
        evalKPoly bits R y xs (KPoly.scaleNat d k p) = (k : ℝ) * evalKPoly bits R y xs p
  | 0, .c n, .c s, hv, hlt => by
    simp only [KPoly.scaleNat, KPoly.allLt, Nat.blt_eq] at hlt
    have ⟨hv', hev'⟩ := LeafValid_scaleNat bits R box k hv hlt
    refine ⟨hv', fun y xs hlen => ?_⟩
    cases xs with
    | nil => exact hev' y
    | cons _ _ => simp at hlen
  | d + 1, .p ps, .p us, hv, hlt => by
    have ⟨hwfp, hwfu⟩ := TreeValid_wellFormed (d := d + 1) hv
    have hpow_pos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hstep := fun j => TreeValid_scaleNat bits R box k (hv j) (by
      rw [← scaleNatList_getD k us hwfu j]
      exact allLtList_getD (2 ^ (bits - 1)) hpow_pos d _ hlt j)
    refine ⟨fun j => ?_, ?_⟩
    · rw [scaleNatList_getD k ps hwfp j, scaleNatList_getD k us hwfu j]
      exact (hstep j).1
    · intro y xs hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        let N := max (KPoly.scaleNatList (KPoly.scaleNat d k) ps).length ps.length
        simp only [KPoly.scaleNat, evalKPoly]
        rw [evalKPolyList_eq_sum bits R y x xs' d hxs' _ N (le_max_left _ _),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps N (le_max_right _ _),
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [scaleNatList_getD k ps hwfp j, (hstep j).2 y xs' hxs']
        ring

lemma KPoly_ge_and_sub (bits : Nat) (hbits : 1 ≤ bits) (R b1 b2 : List Nat)
    (mask : Nat) (hmask : ∀ s < R.prod, mask.testBit (bits * s + (bits - 1)) = true) :
    ∀ {d : Nat} {p1 u1 p2 u2 : KPoly},
      TreeValid bits R b1 d p1 u1 →
      TreeValid bits R b2 d p2 u2 →
      KPoly.ge mask d p1 p2 = true →
      TreeValid bits R b1 d (KPoly.sub d p1 p2) (KPoly.sub d u1 u2) ∧
      (∀ (y xs : List ℝ), xs.length = d →
        evalKPoly bits R y xs (KPoly.sub d p1 p2) + evalKPoly bits R y xs p2 =
        evalKPoly bits R y xs p1) ∧
      (∀ (y xs : List ℝ), xs.length = d → (∀ v ∈ y, 0 ≤ v) → (∀ x ∈ xs, 0 ≤ x) →
        evalKPoly bits R y xs p2 ≤ evalKPoly bits R y xs p1)
  | 0, .c n1, .c s1, .c n2, .c s2, hv1, hv2, hge => by
    simp only [KPoly.ge] at hge
    have ⟨hv', hadd, hle⟩ := LeafValid_sub_and_ge bits hbits R b1 b2 mask hmask hv1 hv2 hge
    refine ⟨hv', fun y xs hlen => ?_, fun y xs hlen hy _ => ?_⟩
    · cases xs with
      | nil => exact hadd y
      | cons _ _ => simp at hlen
    · cases xs with
      | nil => exact hle y hy
      | cons _ _ => simp at hlen
  | d + 1, .p ps1, .p us1, .p ps2, .p us2, hv1, hv2, hge => by
    have ⟨hwfp1, hwfu1⟩ := TreeValid_wellFormed (d := d + 1) hv1
    have ⟨hwfp2, hwfu2⟩ := TreeValid_wellFormed (d := d + 1) hv2
    have hstep := fun k => KPoly_ge_and_sub bits hbits R b1 b2 mask hmask (hv1 k) (hv2 k)
      (geList_getD mask d ps1 ps2 hge k)
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [subList_getD ps1 ps2 hwfp1 hwfp2 k, subList_getD us1 us2 hwfu1 hwfu2 k]
      exact (hstep k).1
    · intro y xs hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        let N := max (KPoly.subList (KPoly.sub d) ps1 ps2).length (max ps1.length ps2.length)
        simp only [KPoly.sub, evalKPoly]
        rw [evalKPolyList_eq_sum bits R y x xs' d hxs' _ N (le_max_left _ _),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps2 N ((le_max_right _ _).trans (le_max_right _ _)),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps1 N ((le_max_left _ _).trans (le_max_right _ _)),
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [subList_getD ps1 ps2 hwfp1 hwfp2 k, ← add_mul, (hstep k).2.1 y xs' hxs']
    · intro y xs hlen hy hxs
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        have hx0 : 0 ≤ x := hxs x (by simp)
        have hxs0 : ∀ v ∈ xs', 0 ≤ v := fun v hv => hxs v (by simp [hv])
        let N := max ps1.length ps2.length
        simp only [evalKPoly]
        rw [evalKPolyList_eq_sum bits R y x xs' d hxs' ps2 N (le_max_right _ _),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps1 N (le_max_left _ _)]
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right ((hstep k).2.2 y xs' hxs' hy hxs0) (pow_nonneg hx0 k)

/-! ## Multiplication Soundness via Cauchy Convolution (`cauchyStep`) -/

def cauchyStep (d : Nat) (f g : Nat → KPoly) : Nat → KPoly
  | 0 => KPoly.mul d (f 0) (g 0)
  | k + 1 => KPoly.add d (KPoly.mul d (f 0) (g (k + 1))) (cauchyStep d (fun i => f (i + 1)) g k)

lemma WellFormed_mul : ∀ {d a b}, WellFormed d a → WellFormed d b → WellFormed d (KPoly.mul d a b)
  | 0, .c _, .c _, _, _ => trivial
  | d + 1, .p as, .p bs, ha, hb => by
    have hwf_scale : ∀ (a : KPoly) (ys : List KPoly),
        WellFormed d a → (∀ k, WellFormed d (ys.getD k (KPoly.zeroAt d))) →
        ∀ k, WellFormed d ((KPoly.scaleList (KPoly.mul d) a ys).getD k (KPoly.zeroAt d)) := by
      intro a ys ha' hys
      induction ys with
      | nil => intro k; rw [KPoly.scaleList, list_getD_nil]; exact WellFormed_zeroAt d
      | cons y ys' ih =>
        intro k
        have hy0 : WellFormed d y := hys 0
        have hmul := WellFormed_mul ha' hy0
        simp only [KPoly.scaleList]
        rw [consList_getD hmul]
        cases k with
        | zero => exact hmul
        | succ k' => exact ih (fun j => hys (j + 1)) k'
    suffices h : ∀ (xs : List KPoly),
        (∀ k, WellFormed d (xs.getD k (KPoly.zeroAt d))) →
        ∀ k, WellFormed d ((KPoly.mulList d (KPoly.add d) (KPoly.mul d) xs bs).getD k (KPoly.zeroAt d)) from
      h as ha
    intro xs
    induction xs with
    | nil => intro _ k; rw [KPoly.mulList, list_getD_nil]; exact WellFormed_zeroAt d
    | cons x xs' ih =>
      intro hxs
      cases bs with
      | nil => intro k; simp only [KPoly.mulList, list_getD_nil]; exact WellFormed_zeroAt d
      | cons b bs' =>
        intro k
        let tail := KPoly.mulList d (KPoly.add d) (KPoly.mul d) xs' (b :: bs')
        let sh := match tail with | [] => [] | _ => KPoly.zeroAt d :: tail
        have htail := ih (fun j => hxs (j + 1))
        have hsh : ∀ j, WellFormed d (sh.getD j (KPoly.zeroAt d)) := by
          intro j
          cases ht : tail with
          | nil => simp only [sh, ht, list_getD_nil]; exact WellFormed_zeroAt d
          | cons t ts =>
            cases j with
            | zero => simp only [sh, ht]; exact WellFormed_zeroAt d
            | succ j' => simp only [sh, ht, list_getD_cons_succ]; have := htail j'; simpa [tail, ht] using this
        simp only [KPoly.mulList]
        change WellFormed d ((if x.isZero then sh
          else KPoly.addList (KPoly.add d) (KPoly.scaleList (KPoly.mul d) x (b :: bs')) sh).getD k (KPoly.zeroAt d))
        split_ifs
        · exact hsh k
        · exact WellFormed_add (d := d + 1) (a := .p _) (b := .p sh)
            (hwf_scale x (b :: bs') (hxs 0) hb) hsh k

lemma scaleList_getD {d : Nat} (a : KPoly) (bs : List KPoly)
    (ha : WellFormed d a) (hb : ∀ k, WellFormed d (bs.getD k (KPoly.zeroAt d))) :
    ∀ k : Nat, (KPoly.scaleList (KPoly.mul d) a bs).getD k (KPoly.zeroAt d) =
      KPoly.mul d a (bs.getD k (KPoly.zeroAt d)) := by
  induction bs with
  | nil => intro k; simp only [KPoly.scaleList, list_getD_nil]; exact (KPoly_mul_zero_right ha).symm
  | cons b bs' ih =>
    intro k
    simp only [KPoly.scaleList]
    have hb0 : WellFormed d b := hb 0
    rw [consList_getD (WellFormed_mul ha hb0)]
    cases k with
    | zero => rfl
    | succ k' => exact ih (fun j => hb (j + 1)) k'

lemma WellFormed_cauchyStep (d : Nat) :
    ∀ (k : Nat) (f g : Nat → KPoly),
      (∀ i, WellFormed d (f i)) → (∀ j, WellFormed d (g j)) →
      WellFormed d (cauchyStep d f g k)
  | 0, _, _, hf, hg => WellFormed_mul (hf 0) (hg 0)
  | k + 1, f, g, hf, hg =>
    WellFormed_add (WellFormed_mul (hf 0) (hg (k + 1)))
      (WellFormed_cauchyStep d k (fun i => f (i + 1)) g (fun i => hf (i + 1)) hg)

lemma cauchyStep_zero_left (d : Nat) :
    ∀ (k : Nat) (g : Nat → KPoly), (∀ j, WellFormed d (g j)) →
      cauchyStep d (fun _ => KPoly.zeroAt d) g k = KPoly.zeroAt d
  | 0, g, hg => KPoly_mul_zero_left (hg 0)
  | k + 1, g, hg => by
    simp only [cauchyStep, KPoly_mul_zero_left (hg (k + 1)), cauchyStep_zero_left d k g hg]
    exact KPoly_add_zero_left (WellFormed_zeroAt d)

lemma cauchyStep_zero_right (d : Nat) :
    ∀ (k : Nat) (f : Nat → KPoly), (∀ i, WellFormed d (f i)) →
      cauchyStep d f (fun _ => KPoly.zeroAt d) k = KPoly.zeroAt d
  | 0, f, hf => KPoly_mul_zero_right (hf 0)
  | k + 1, f, hf => by
    simp only [cauchyStep, KPoly_mul_zero_right (hf 0),
      cauchyStep_zero_right d k (fun i => f (i + 1)) (fun i => hf (i + 1))]
    exact KPoly_add_zero_left (WellFormed_zeroAt d)

lemma mulList_getD {d : Nat} (as bs : List KPoly)
    (ha : ∀ k, WellFormed d (as.getD k (KPoly.zeroAt d)))
    (hb : ∀ k, WellFormed d (bs.getD k (KPoly.zeroAt d))) :
    ∀ k : Nat, (KPoly.mulList d (KPoly.add d) (KPoly.mul d) as bs).getD k (KPoly.zeroAt d) =
      cauchyStep d (fun i => as.getD i (KPoly.zeroAt d)) (fun j => bs.getD j (KPoly.zeroAt d)) k := by
  induction as with
  | nil =>
    intro k
    simp only [KPoly.mulList, list_getD_nil]
    exact (cauchyStep_zero_left d k (fun j => bs.getD j (KPoly.zeroAt d)) hb).symm
  | cons a as' ih =>
    cases bs with
    | nil =>
      intro k
      simp only [KPoly.mulList, list_getD_nil]
      exact (cauchyStep_zero_right d k (fun i => (a :: as').getD i (KPoly.zeroAt d)) ha).symm
    | cons b bs' =>
      intro k
      have ha0 : WellFormed d a := ha 0
      have has' : ∀ j, WellFormed d (as'.getD j (KPoly.zeroAt d)) := fun j => ha (j + 1)
      have htail_wf : ∀ j, WellFormed d ((KPoly.mulList d (KPoly.add d) (KPoly.mul d) as' (b :: bs')).getD j (KPoly.zeroAt d)) :=
        WellFormed_mul (d := d + 1) (a := .p as') (b := .p (b :: bs')) has' hb
      let tail := KPoly.mulList d (KPoly.add d) (KPoly.mul d) as' (b :: bs')
      let shifted := match tail with | [] => [] | _ => KPoly.zeroAt d :: tail
      have hsh0 : shifted.getD 0 (KPoly.zeroAt d) = KPoly.zeroAt d := by
        cases h : tail <;> simp [shifted, h]
      have hshS : ∀ j, shifted.getD (j + 1) (KPoly.zeroAt d) = tail.getD j (KPoly.zeroAt d) := by
        intro j
        cases h : tail <;> simp [shifted, h]
      have hsh_wf : ∀ j, WellFormed d (shifted.getD j (KPoly.zeroAt d)) := by
        intro j
        cases j with
        | zero => rw [hsh0]; exact WellFormed_zeroAt d
        | succ j' => rw [hshS j']; exact htail_wf j'
      have hsc_wf : ∀ j, WellFormed d ((KPoly.scaleList (KPoly.mul d) a (b :: bs')).getD j (KPoly.zeroAt d)) := by
        intro j
        rw [scaleList_getD a (b :: bs') ha0 hb j]
        exact WellFormed_mul ha0 (hb j)
      simp only [KPoly.mulList]
      change (if a.isZero then shifted
        else KPoly.addList (KPoly.add d) (KPoly.scaleList (KPoly.mul d) a (b :: bs')) shifted).getD k (KPoly.zeroAt d) = _
      split_ifs with hza
      · have ha_eq : a = KPoly.zeroAt d := isZero_eq_zeroAt ha0 hza
        cases k with
        | zero =>
          rw [hsh0]
          simp only [cauchyStep, list_getD_cons_zero, ha_eq]
          exact (KPoly_mul_zero_left (hb 0)).symm
        | succ k' =>
          rw [hshS k']
          simp only [cauchyStep, list_getD_cons_zero, list_getD_cons_succ, ha_eq]
          have hbk : WellFormed d (bs'.getD k' (KPoly.zeroAt d)) := hb (k' + 1)
          rw [KPoly_mul_zero_left hbk,
            KPoly_add_zero_left (WellFormed_cauchyStep d k' (fun i => as'.getD i (KPoly.zeroAt d))
              (fun j => (b :: bs').getD j (KPoly.zeroAt d)) has' hb)]
          exact ih has' k'
      · rw [addList_getD _ _ hsc_wf hsh_wf k, scaleList_getD a (b :: bs') ha0 hb k]
        cases k with
        | zero =>
          rw [hsh0, KPoly_add_zero_right (WellFormed_mul ha0 (hb 0))]
          rfl
        | succ k' =>
          rw [hshS k', ih has' k']
          rfl

lemma mulList_len_le {d : Nat} (as bs : List KPoly) :
    (KPoly.mulList d (KPoly.add d) (KPoly.mul d) as bs).length ≤ as.length + bs.length := by
  have hcons_le : ∀ a (ls : List KPoly), (KPoly.consList a ls).length ≤ ls.length + 1 := by
    intro a ls; cases ls with
    | cons _ _ => simp [KPoly.consList]
    | nil => simp only [KPoly.consList]; split_ifs <;> simp
  have hadd_le : ∀ (xs ys : List KPoly), (KPoly.addList (KPoly.add d) xs ys).length ≤ max xs.length ys.length := by
    intro xs
    induction xs with
    | nil => intro ys; simp [KPoly.addList]
    | cons x xs' ih =>
      intro ys; cases ys with
      | nil => simp [KPoly.addList]
      | cons y ys' =>
        simp only [KPoly.addList]
        have := hcons_le (KPoly.add d x y) (KPoly.addList (KPoly.add d) xs' ys')
        have := ih ys'
        simp only [List.length_cons] at *
        omega
  have hsc_le : ∀ a (ys : List KPoly), (KPoly.scaleList (KPoly.mul d) a ys).length ≤ ys.length := by
    intro a ys
    induction ys with
    | nil => simp [KPoly.scaleList]
    | cons y ys' ih =>
      simp only [KPoly.scaleList]
      have := hcons_le (KPoly.mul d a y) (KPoly.scaleList (KPoly.mul d) a ys')
      simp only [List.length_cons] at *
      omega
  induction as with
  | nil => simp [KPoly.mulList]
  | cons a as' ih =>
    cases bs with
    | nil => simp [KPoly.mulList]
    | cons b bs' =>
      simp only [KPoly.mulList]
      let tail := KPoly.mulList d (KPoly.add d) (KPoly.mul d) as' (b :: bs')
      let sh := match tail with | [] => [] | _ => KPoly.zeroAt d :: tail
      have hsh_le : sh.length ≤ as'.length + (b :: bs').length + 1 := by
        cases ht : tail with
        | nil => simp [sh, ht]
        | cons t ts =>
          have ih' : (t :: ts).length ≤ as'.length + (b :: bs').length := by simpa [tail, ht] using ih
          simp only [sh, ht, List.length_cons] at ih' ⊢
          omega
      change (if a.isZero then sh else KPoly.addList (KPoly.add d) (KPoly.scaleList (KPoly.mul d) a (b :: bs')) sh).length ≤ _
      split_ifs
      · simp only [List.length_cons] at hsh_le ⊢; omega
      · have h1 := hadd_le (KPoly.scaleList (KPoly.mul d) a (b :: bs')) sh
        have h2 := hsc_le a (b :: bs')
        simp only [List.length_cons] at hsh_le h2 ⊢
        omega

lemma TreeValid_mul (bits : Nat) (hbits : 1 ≤ bits) (R b1 b2 : List Nat)
    (hadd_fits : boxAddFits b1 b2 R) :
    ∀ {d : Nat} {p1 u1 p2 u2 : KPoly},
      TreeValid bits R b1 d p1 u1 →
      TreeValid bits R b2 d p2 u2 →
      KPoly.allLt (2 ^ (bits - 1)) d (KPoly.mul d u1 u2) = true →
      TreeValid bits R (addBox b1 b2) d (KPoly.mul d p1 p2) (KPoly.mul d u1 u2) ∧
      ∀ (y xs : List ℝ), y.length = R.length → xs.length = d →
        evalKPoly bits R y xs (KPoly.mul d p1 p2) =
        evalKPoly bits R y xs p1 * evalKPoly bits R y xs p2
  | 0, .c n1, .c s1, .c n2, .c s2, hv1, hv2, hlt => by
    simp only [KPoly.mul, KPoly.allLt, Nat.blt_eq] at hlt
    have ⟨hv, hev⟩ := LeafValid_mul bits R b1 b2 hadd_fits hv1 hv2 hlt
    refine ⟨hv, fun y xs hylen hlen => ?_⟩
    cases xs with
    | nil => exact hev y hylen
    | cons _ _ => simp at hlen
  | d + 1, .p ps1, .p us1, .p ps2, .p us2, hv1, hv2, hlt => by
    have ⟨hwfp1, hwfu1⟩ := TreeValid_wellFormed (d := d + 1) hv1
    have ⟨hwfp2, hwfu2⟩ := TreeValid_wellFormed (d := d + 1) hv2
    have hpow_pos : 0 < 2 ^ (bits - 1) := Nat.two_pow_pos _
    have hbf_add : boxFits (addBox b1 b2) R := boxFits_addBox hadd_fits
    have hcauchy : ∀ (k : Nat) (fp1 fu1 fp2 fu2 : Nat → KPoly),
        (∀ i, TreeValid bits R b1 d (fp1 i) (fu1 i)) →
        (∀ j, TreeValid bits R b2 d (fp2 j) (fu2 j)) →
        KPoly.allLt (2 ^ (bits - 1)) d (cauchyStep d fu1 fu2 k) = true →
        TreeValid bits R (addBox b1 b2) d (cauchyStep d fp1 fp2 k) (cauchyStep d fu1 fu2 k) ∧
        ∀ (y xs : List ℝ), y.length = R.length → xs.length = d →
          evalKPoly bits R y xs (cauchyStep d fp1 fp2 k) =
          ∑ i ∈ Finset.range (k + 1), evalKPoly bits R y xs (fp1 i) * evalKPoly bits R y xs (fp2 (k - i)) := by
      intro k
      induction k with
      | zero =>
        intro fp1 fu1 fp2 fu2 h1 h2 hlt0
        have ⟨hv0, hev0⟩ := TreeValid_mul bits hbits R b1 b2 hadd_fits (h1 0) (h2 0) hlt0
        refine ⟨hv0, fun y xs hylen hlen => ?_⟩
        simp only [cauchyStep]
        rw [Finset.sum_range_one]
        exact hev0 y xs hylen hlen
      | succ k' ih =>
        intro fp1 fu1 fp2 fu2 h1 h2 hltS
        simp only [cauchyStep] at hltS ⊢
        have hwf_l : WellFormed d (KPoly.mul d (fu1 0) (fu2 (k' + 1))) :=
          WellFormed_mul (TreeValid_wellFormed (h1 0)).2 (TreeValid_wellFormed (h2 (k' + 1))).2
        have hwf_r : WellFormed d (cauchyStep d (fun i => fu1 (i + 1)) fu2 k') :=
          WellFormed_cauchyStep d k' (fun i => fu1 (i + 1)) fu2
            (fun i => (TreeValid_wellFormed (h1 (i + 1))).2) (fun j => (TreeValid_wellFormed (h2 j)).2)
        have ⟨hlt_l, hlt_r⟩ := allLt_add_split (2 ^ (bits - 1)) hpow_pos hwf_l hwf_r hltS
        have ⟨hvl, hevl⟩ := TreeValid_mul bits hbits R b1 b2 hadd_fits (h1 0) (h2 (k' + 1)) hlt_l
        have ⟨hvr, hevr⟩ := ih (fun i => fp1 (i + 1)) (fun i => fu1 (i + 1)) fp2 fu2
          (fun i => h1 (i + 1)) h2 hlt_r
        have ⟨hv_add, hev_add⟩ := TreeValid_add bits hbits R (addBox b1 b2) (addBox b1 b2)
          hbf_add hbf_add hvl hvr hltS
        rw [maxBox_self] at hv_add
        refine ⟨hv_add, fun y xs hylen hlen => ?_⟩
        rw [hev_add y xs hlen, hevl y xs hylen hlen, hevr y xs hylen hlen]
        symm
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring
    have hstep : ∀ k,
        TreeValid bits R (addBox b1 b2) d
          (cauchyStep d (fun i => ps1.getD i (KPoly.zeroAt d)) (fun j => ps2.getD j (KPoly.zeroAt d)) k)
          (cauchyStep d (fun i => us1.getD i (KPoly.zeroAt d)) (fun j => us2.getD j (KPoly.zeroAt d)) k) ∧
        ∀ (y xs : List ℝ), y.length = R.length → xs.length = d →
          evalKPoly bits R y xs (cauchyStep d (fun i => ps1.getD i (KPoly.zeroAt d)) (fun j => ps2.getD j (KPoly.zeroAt d)) k) =
          ∑ i ∈ Finset.range (k + 1),
            evalKPoly bits R y xs (ps1.getD i (KPoly.zeroAt d)) *
            evalKPoly bits R y xs (ps2.getD (k - i) (KPoly.zeroAt d)) := by
      intro k
      refine hcauchy k _ _ _ _ hv1 hv2 ?_
      rw [← mulList_getD us1 us2 hwfu1 hwfu2 k]
      exact allLtList_getD (2 ^ (bits - 1)) hpow_pos d _ hlt k
    refine ⟨fun k => ?_, ?_⟩
    · rw [mulList_getD ps1 ps2 hwfp1 hwfp2 k, mulList_getD us1 us2 hwfu1 hwfu2 k]
      exact (hstep k).1
    · intro y xs hylen hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        let M1 := ps1.length
        let M2 := ps2.length
        let N := M1 + M2
        simp only [KPoly.mul, evalKPoly]
        rw [evalKPolyList_eq_sum bits R y x xs' d hxs' _ N (mulList_len_le ps1 ps2),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps1 M1 (le_refl _),
            evalKPolyList_eq_sum bits R y x xs' d hxs' ps2 M2 (le_refl _)]
        have h_out : ∀ k ∈ Finset.range N,
            evalKPoly bits R y xs' ((KPoly.mulList d (KPoly.add d) (KPoly.mul d) ps1 ps2).getD k (KPoly.zeroAt d)) * x ^ k =
            ∑ i ∈ Finset.range (k + 1),
              (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
               evalKPoly bits R y xs' (ps2.getD (k - i) (KPoly.zeroAt d))) * x ^ k := by
          intro k _
          rw [mulList_getD ps1 ps2 hwfp1 hwfp2 k, (hstep k).2 y xs' hylen hxs', Finset.sum_mul]
        rw [Finset.sum_congr rfl h_out, Finset.sum_mul_sum]
        have hzero1 : ∀ i ≥ M1, evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) = 0 := by
          intro i hi
          rw [list_getD_of_le_len ps1 _ i hi, evalKPoly_zeroAt bits R y d xs' hxs']
        have hzero2 : ∀ j ≥ M2, evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d)) = 0 := by
          intro j hj
          rw [list_getD_of_le_len ps2 _ j hj, evalKPoly_zeroAt bits R y d xs' hxs']
        symm
        calc ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2,
                (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) * x ^ i) *
                (evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d)) * x ^ j)
            = ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2, ∑ k ∈ Finset.range N,
                if i + j = k then
                  (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                   evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                else 0 := by
              refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
              have hltN : i + j < N := by
                have := Finset.mem_range.mp hi
                have := Finset.mem_range.mp hj
                omega
              rw [Finset.sum_ite_eq]; simp [hltN, pow_add]
              ring
          _ = ∑ i ∈ Finset.range M1, ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range M2,
                if i + j = k then
                  (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                   evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range M1, ∑ j ∈ Finset.range M2,
                if i + j = k then
                  (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                   evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                else 0 := Finset.sum_comm
          _ = ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
                (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                 evalKPoly bits R y xs' (ps2.getD (k - i) (KPoly.zeroAt d))) * x ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hinner : ∀ i, (∑ j ∈ Finset.range M2,
                  if i + j = k then
                    (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                     evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                  else 0) =
                  if i ≤ k then
                    (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                     evalKPoly bits R y xs' (ps2.getD (k - i) (KPoly.zeroAt d))) * x ^ k
                  else 0 := by
                intro i
                by_cases hik : i ≤ k
                · simp only [hik, ↓reduceIte]
                  have heq_ite : ∀ j, (if i + j = k then
                      (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                       evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                    else 0) = if j = k - i then
                      (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                       evalKPoly bits R y xs' (ps2.getD j (KPoly.zeroAt d))) * x ^ k
                    else 0 := by
                    intro j
                    have hiff : (i + j = k) ↔ (j = k - i) := by omega
                    simp only [hiff]
                  simp_rw [heq_ite]
                  rw [Finset.sum_ite_eq']
                  split_ifs with hmem
                  · rfl
                  · have hge : k - i ≥ M2 := by simp at hmem; omega
                    rw [hzero2 (k - i) hge, mul_zero, zero_mul]
                · simp only [hik, ↓reduceIte]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  simp [show i + j ≠ k by omega]
              simp_rw [hinner]
              let f := fun i => (evalKPoly bits R y xs' (ps1.getD i (KPoly.zeroAt d)) *
                  evalKPoly bits R y xs' (ps2.getD (k - i) (KPoly.zeroAt d))) * x ^ k
              change (∑ i ∈ Finset.range M1, if i ≤ k then f i else 0) = ∑ i ∈ Finset.range (k + 1), f i
              calc (∑ i ∈ Finset.range M1, if i ≤ k then f i else 0)
                  = ∑ i ∈ Finset.range (max M1 (k + 1)), if i ≤ k then f i else 0 := by
                    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
                    intro i _ hi
                    have hge : i ≥ M1 := by simp at hi; omega
                    split_ifs
                    · dsimp only [f]; rw [hzero1 i hge, zero_mul, zero_mul]
                    · rfl
                _ = ∑ i ∈ Finset.range (k + 1), if i ≤ k then f i else 0 := by
                    symm
                    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
                    intro i _ hi
                    have hgt : ¬ (i ≤ k) := by simp at hi; omega
                    simp [hgt]
                _ = ∑ i ∈ Finset.range (k + 1), f i := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    simp [show i ≤ k by have := Finset.mem_range.mp hi; omega]

/-! ## Atomic Polynomial Constructors (`constLeaf`, `varOuter`) -/

lemma TreeValid_constLeaf (bits : Nat) (R box : List Nat) {n s : Nat}
    (hv : LeafValid bits R box n s) :
    ∀ d : Nat, TreeValid bits R box d (KPoly.constLeaf d n) (KPoly.constLeaf d s) ∧
      ∀ (y xs : List ℝ), xs.length = d →
        evalKPoly bits R y xs (KPoly.constLeaf d n) = evalLeaf bits R y n
  | 0 => ⟨hv, fun _ xs hlen => by cases xs with | nil => rfl | cons _ _ => simp at hlen⟩
  | d + 1 => by
    have ⟨ihv, ihev⟩ := TreeValid_constLeaf bits R box hv d
    have hzero_iff : n = 0 ↔ s = 0 := by
      constructor
      · intro hn; subst hn; have := hv.sum_eq; simp [digit] at this; exact this.symm
      · intro hs; subst hs
        have hBpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
        have hexp := baseB_expansion (2 ^ bits) hBpos R.prod n hv.lt_top
        have hdig0 : ∀ slot ∈ Finset.range R.prod, digit bits n slot = 0 :=
          Finset.sum_eq_zero_iff.mp hv.sum_eq
        rw [hexp]
        refine Finset.sum_eq_zero fun slot hslot => ?_
        have hd := hdig0 slot hslot
        simp only [digit] at hd
        rw [hd, Nat.zero_mul]
    by_cases hn0 : n = 0
    · have hs0 : s = 0 := hzero_iff.mp hn0
      subst hn0; subst hs0
      simp only [KPoly.constLeaf, beq_self_eq_true, ↓reduceIte]
      refine ⟨fun k => ?_, fun y xs hlen => ?_⟩
      · rw [list_getD_nil]; exact TreeValid_zeroAt bits R box d
      · cases xs with
        | nil => simp at hlen
        | cons _ _ => simp [evalKPoly, evalKPoly.evalKPolyList, evalLeaf, digit]
    · have hs0 : s ≠ 0 := fun h => hn0 (hzero_iff.mpr h)
      have hnb : (n == 0) = false := beq_false_of_ne hn0
      have hsb : (s == 0) = false := beq_false_of_ne hs0
      simp only [KPoly.constLeaf, hnb, hsb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun k => ?_, fun y xs hlen => ?_⟩
      · cases k with
        | zero => exact ihv
        | succ k' => rw [list_getD_cons_succ, list_getD_nil]; exact TreeValid_zeroAt bits R box d
      · cases xs with
        | nil => simp at hlen
        | cons _ xs' =>
          simp only [evalKPoly, evalKPoly.evalKPolyList, mul_zero, add_zero]
          exact ihev y xs' (by simpa using hlen)

lemma TreeValid_varOuter (bits : Nat) (hbits : 2 ≤ bits) (R : List Nat) (hR : ∀ r ∈ R, 0 < r) :
    ∀ (d i : Nat), i < d →
      TreeValid bits R (zeroBox R) d (KPoly.varOuter d i) (KPoly.varOuter d i) ∧
      ∀ (y xs : List ℝ), xs.length = d →
        evalKPoly bits R y xs (KPoly.varOuter d i) = xs.getD i 0
  | 0, _, hi => by omega
  | d + 1, 0, _ => by
    have h1lt : 1 < 2 ^ (bits - 1) := by
      have : 2 ≤ 2 ^ (bits - 1) := Nat.le_self_pow (by omega) 2
      omega
    have h1B : 1 < 2 ^ bits := by
      have : 2 ≤ 2 ^ bits := Nat.le_self_pow (by omega) 2
      omega
    have hleaf1 := LeafValid_const bits R (zeroBox R) hR (boxFits_zeroBox hR) 1 h1lt
    have ⟨hcv, hcev⟩ := TreeValid_constLeaf bits R (zeroBox R) hleaf1 d
    simp only [KPoly.varOuter]
    refine ⟨fun k => ?_, fun y xs hlen => ?_⟩
    · cases k with
      | zero => exact TreeValid_zeroAt bits R (zeroBox R) d
      | succ k' =>
        cases k' with
        | zero => exact hcv
        | succ k'' =>
          rw [list_getD_cons_succ, list_getD_cons_succ, list_getD_nil]
          exact TreeValid_zeroAt bits R (zeroBox R) d
    · cases xs with
      | nil => simp at hlen
      | cons x xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        simp only [evalKPoly, evalKPoly.evalKPolyList,
          evalKPoly_zeroAt bits R y d xs' hxs', hcev y xs' hxs',
          evalLeaf_const bits R y hR 1 h1B, Nat.cast_one, mul_zero, add_zero, zero_add, mul_one]
        rfl
  | d + 1, i + 1, hi => by
    have ⟨ihv, ihev⟩ := TreeValid_varOuter bits hbits R hR d i (by omega)
    simp only [KPoly.varOuter]
    refine ⟨fun k => ?_, fun y xs hlen => ?_⟩
    · cases k with
      | zero => exact ihv
      | succ k' => rw [list_getD_cons_succ, list_getD_nil]; exact TreeValid_zeroAt bits R (zeroBox R) d
    · cases xs with
      | nil => simp at hlen
      | cons _ xs' =>
        have hxs' : xs'.length = d := by simpa using hlen
        simp only [evalKPoly, evalKPoly.evalKPolyList, mul_zero, add_zero]
        exact ihev y xs' hxs'

end HopfCRNT
