import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 800000

/-!
# BSD Lean Formalization: Elliptic Curve 389a1 (`bsd-389a1-lean`)

Curve:
  y^2 + y = x^3 + x^2 - 2x

Separates:
- coprimality of hardcoded modular point counts (`TorsionAndRank389`);
- cubic multiplication algebra, polynomial roots, specialization homomorphism,
  and square-residue closure modulo 389 (`LocalKummer389`);
- mod-8 congruence and nonsquare checks (`Selmer2LocalChecks389`);
- 2-division polynomial & algebra identification (`TwoDivision389`) and curve
  point bridge (`Curve389Bridge`);
- explicit conditional Selmer, Mordell-Weil, analytic, and BSD obligations
  (`BSD389Obligations`).
-/

namespace TorsionAndRank389

/-- Hardcoded projected point counts for `p = 5` and `p = 11` (not yet a curve-point proof). -/
def projCount389 : ℕ → ℕ
  | 5 => 9
  | 11 => 16
  | _ => 0

lemma card_curve389_mod5 : projCount389 5 = 9 := rfl

lemma card_curve389_mod11 : projCount389 11 = 16 := rfl

lemma gcd_mod5_mod11 : Nat.gcd (projCount389 5) (projCount389 11) = 1 := by
  decide

theorem coprime_projCount389_5_11 :
    Nat.Coprime (projCount389 5) (projCount389 11) := by
  unfold Nat.Coprime
  exact gcd_mod5_mod11

theorem eq_one_of_dvd_mod5_and_mod11 {d : ℕ}
    (hd5 : d ∣ projCount389 5) (hd11 : d ∣ projCount389 11) : d = 1 :=
  Nat.dvd_one.mp (gcd_mod5_mod11 ▸ Nat.dvd_gcd hd5 hd11)

theorem no_common_prime_divisor_mod5_and_mod11 {q : ℕ} (hq : Nat.Prime q)
    (hd5 : q ∣ projCount389 5) (hd11 : q ∣ projCount389 11) : False :=
  hq.ne_one (eq_one_of_dvd_mod5_and_mod11 hd5 hd11)

end TorsionAndRank389

namespace LocalKummer389

structure CubicZ where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

def Congruent (m : Int) (x y : CubicZ) : Prop :=
  (x.c0 - y.c0) % m = 0 ∧ (x.c1 - y.c1) % m = 0 ∧ (x.c2 - y.c2) % m = 0

instance instDecidableCongruent (m : Int) (x y : CubicZ) : Decidable (Congruent m x y) := by
  unfold Congruent
  infer_instance

def add (x y : CubicZ) : CubicZ where
  c0 := x.c0 + y.c0
  c1 := x.c1 + y.c1
  c2 := x.c2 + y.c2

def zero : CubicZ := ⟨0, 0, 0⟩
def one : CubicZ := ⟨1, 0, 0⟩

/-- Multiplication induced by β³ = -11 + 9β + β². -/
def mul (x y : CubicZ) : CubicZ where
  c0 :=
    x.c0 * y.c0
      - 11 * (x.c1 * y.c2 + x.c2 * y.c1)
      - 11 * (x.c2 * y.c2)
  c1 :=
    (x.c0 * y.c1 + x.c1 * y.c0)
      + 9 * (x.c1 * y.c2 + x.c2 * y.c1)
      - 2 * (x.c2 * y.c2)
  c2 :=
    (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0)
      + (x.c1 * y.c2 + x.c2 * y.c1)
      + 10 * (x.c2 * y.c2)

def sq (x : CubicZ) : CubicZ := mul x x

def uP : CubicZ := ⟨1194, -552, -305⟩
def uQ : CubicZ := ⟨-125, 58, 32⟩

def definingPolynomial (k : Int) : Int :=
  k ^ 3 - k ^ 2 - 9 * k + 11

def residue (x : CubicZ) (k : Int) : Int :=
  x.c0 + k * x.c1 + k ^ 2 * x.c2

lemma residue_zero (k : Int) : residue zero k = 0 := by
  simp [residue, zero]

lemma residue_one (k : Int) : residue one k = 1 := by
  simp [residue, one]

lemma residue_add (x y : CubicZ) (k : Int) :
    residue (add x y) k = residue x k + residue y k := by
  simp [residue, add]
  ring

lemma root_neg30_mod389 : definingPolynomial (-30) % 389 = 0 := by
  decide

lemma root_210_mod389 : definingPolynomial 210 % 389 = 0 := by
  decide

lemma roots_distinct_mod389 : (210 - (-30)) % 389 ≠ 0 := by
  norm_num

lemma residue_mul_sub_mul_residue (x y : CubicZ) (k : Int) :
    residue (mul x y) k - residue x k * residue y k =
      -(definingPolynomial k *
        (x.c1 * y.c2 + x.c2 * y.c1 + (k + 1) * (x.c2 * y.c2))) := by
  unfold residue mul definingPolynomial
  ring

theorem residue_mul_modEq_389 (x y : CubicZ) {k : Int}
    (hroot : definingPolynomial k % 389 = 0) :
    residue (mul x y) k ≡ residue x k * residue y k [ZMOD 389] := by
  have hsub := residue_mul_sub_mul_residue x y k
  have ⟨c, hc⟩ :
      (389 : Int) ∣
        definingPolynomial k *
          (x.c1 * y.c2 + x.c2 * y.c1 + (k + 1) * (x.c2 * y.c2)) :=
    dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hroot) _
  have hdiff :
      (residue (mul x y) k - residue x k * residue y k) = 389 * (-c) := by
    rw [hsub, hc]
    ring
  unfold Int.ModEq
  omega

theorem residue_mul_modEq_389_neg30 (x y : CubicZ) :
    residue (mul x y) (-30) ≡ residue x (-30) * residue y (-30) [ZMOD 389] :=
  residue_mul_modEq_389 x y root_neg30_mod389

theorem residue_mul_modEq_389_210 (x y : CubicZ) :
    residue (mul x y) 210 ≡ residue x 210 * residue y 210 [ZMOD 389] :=
  residue_mul_modEq_389 x y root_210_mod389

def isSquareResidueMod389 (x : CubicZ) (k w : Int) : Prop :=
  (w ^ 2 - residue x k) % 389 = 0

instance instDecidableIsSquareResidueMod389 (x : CubicZ) (k w : Int) :
    Decidable (isSquareResidueMod389 x k w) := by
  unfold isSquareResidueMod389
  infer_instance

theorem isSquareResidueMod389_mul (x y : CubicZ) {k w₁ w₂ : Int}
    (hroot : definingPolynomial k % 389 = 0)
    (hx : isSquareResidueMod389 x k w₁) (hy : isSquareResidueMod389 y k w₂) :
    isSquareResidueMod389 (mul x y) k (w₁ * w₂) := by
  unfold isSquareResidueMod389 at hx hy ⊢
  have h1 : w₁ ^ 2 ≡ residue x k [ZMOD 389] := by
    unfold Int.ModEq
    omega
  have h2 : w₂ ^ 2 ≡ residue y k [ZMOD 389] := by
    unfold Int.ModEq
    omega
  have hsq : (w₁ * w₂) ^ 2 = w₁ ^ 2 * w₂ ^ 2 := by
    ring
  have hcong : (w₁ * w₂) ^ 2 ≡ residue (mul x y) k [ZMOD 389] := by
    rw [hsq]
    exact (h1.mul h2).trans (residue_mul_modEq_389 x y hroot).symm
  unfold Int.ModEq at hcong
  omega

lemma uQ_square_mod389_at_neg30 : isSquareResidueMod389 uQ (-30) 77 := by
  decide

lemma uQ_square_mod389_at_210 : isSquareResidueMod389 uQ 210 43 := by
  decide

lemma uQ_times_uP_has_square_mod8 :
    ∃ r : CubicZ, Congruent 8 (LocalKummer389.sq r) (mul uP uQ) :=
  ⟨⟨1, 3, 1⟩, by decide⟩

lemma uP_not_square_mod_eight (a b c : Fin 8) :
    ¬ Congruent 8 (LocalKummer389.sq ⟨(a.val : Int), (b.val : Int), (c.val : Int)⟩) uP := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end LocalKummer389

namespace Selmer2LocalChecks389

open LocalKummer389

def hasSquareMod8 (x : CubicZ) : Prop :=
  ∃ r : CubicZ, Congruent 8 (LocalKummer389.sq r) x

def mod8Fin (n : Int) : Fin 8 :=
  ⟨(n % 8).toNat, by
    have h0 : (0 : Int) ≤ n % 8 := Int.emod_nonneg n (by norm_num : (8 : Int) ≠ 0)
    have h8 : n % 8 < (8 : Int) := Int.emod_lt_of_pos n (by norm_num : (0 : Int) < 8)
    omega⟩

lemma mod8Fin_val (n : Int) : ((mod8Fin n).val : Int) = n % 8 := by
  unfold mod8Fin
  exact Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num : (8 : Int) ≠ 0))

lemma congruent_8_trans {x y z : CubicZ}
    (hxy : Congruent 8 x y) (hyz : Congruent 8 y z) : Congruent 8 x z := by
  rcases hxy with ⟨xa, xb, xc⟩
  rcases hyz with ⟨ya, yb, yc⟩
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma modEq_8_of_emod (a : Int) : a % 8 ≡ a [ZMOD 8] := by
  unfold Int.ModEq
  simp

lemma sq_mod8Fin_congruent (a b c : Int) :
    Congruent 8
      (LocalKummer389.sq ⟨((mod8Fin a).val : Int), ((mod8Fin b).val : Int), ((mod8Fin c).val : Int)⟩)
      (LocalKummer389.sq ⟨a, b, c⟩) := by
  rw [mod8Fin_val, mod8Fin_val, mod8Fin_val]
  unfold Congruent LocalKummer389.sq mul
  dsimp
  have ha := modEq_8_of_emod a
  have hb := modEq_8_of_emod b
  have hc := modEq_8_of_emod c
  have hbc : b * c ≡ (b % 8) * (c % 8) [ZMOD 8] := (hb.mul hc).symm
  have hcb : c * b ≡ (c % 8) * (b % 8) [ZMOD 8] := (hc.mul hb).symm
  have hcc : c * c ≡ (c % 8) * (c % 8) [ZMOD 8] := (hc.mul hc).symm
  have hmix_rev :
      (b % 8) * (c % 8) + (c % 8) * (b % 8) ≡ b * c + c * b [ZMOD 8] :=
    hbc.symm.add hcb.symm
  refine ⟨?_, ?_, ?_⟩
  · have h :
        (a % 8) * (a % 8) - 11 * ((b % 8) * (c % 8) + (c % 8) * (b % 8)) -
          11 * ((c % 8) * (c % 8)) ≡
          a * a - 11 * (b * c + c * b) - 11 * (c * c) [ZMOD 8] :=
      ((ha.mul ha).sub (hmix_rev.mul_left 11)).sub (hcc.symm.mul_left 11)
    unfold Int.ModEq at h
    omega
  · have hab :
        (a % 8) * (b % 8) + (b % 8) * (a % 8) ≡ a * b + b * a [ZMOD 8] :=
      (ha.mul hb).add (hb.mul ha)
    have h :
        ((a % 8) * (b % 8) + (b % 8) * (a % 8)) +
          9 * ((b % 8) * (c % 8) + (c % 8) * (b % 8)) - 2 * ((c % 8) * (c % 8)) ≡
          a * b + b * a + 9 * (b * c + c * b) - 2 * (c * c) [ZMOD 8] :=
      (hab.add (hmix_rev.mul_left 9)).sub (hcc.symm.mul_left 2)
    unfold Int.ModEq at h
    omega
  · have hac_bb :
        (a % 8) * (c % 8) + (b % 8) * (b % 8) + (c % 8) * (a % 8) ≡
          a * c + b * b + c * a [ZMOD 8] :=
      ((ha.mul hc).add (hb.mul hb)).add (hc.mul ha)
    have h :
        ((a % 8) * (c % 8) + (b % 8) * (b % 8) + (c % 8) * (a % 8)) +
          ((b % 8) * (c % 8) + (c % 8) * (b % 8)) + 10 * ((c % 8) * (c % 8)) ≡
          a * c + b * b + c * a + (b * c + c * b) + 10 * (c * c) [ZMOD 8] :=
      (hac_bb.add hmix_rev).add (hcc.symm.mul_left 10)
    unfold Int.ModEq at h
    omega

theorem uP_has_no_square_mod8 : ¬ hasSquareMod8 uP := by
  rintro ⟨⟨a, b, c⟩, hcong⟩
  exact uP_not_square_mod_eight (mod8Fin a) (mod8Fin b) (mod8Fin c)
    (congruent_8_trans (sq_mod8Fin_congruent a b c) hcong)

end Selmer2LocalChecks389

namespace TwoDivision389

def psi2Sq (x : ℚ) : ℚ :=
  4 * x ^ 3 + 4 * x ^ 2 - 8 * x + 1

lemma psi2Sq_eq_square_of_curve {x y : ℚ} (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) :
    psi2Sq x = (2 * y + 1) ^ 2 := by
  unfold psi2Sq
  linarith [h]

def scaledTwoDivisionCubic (u : ℚ) : ℚ :=
  16 * psi2Sq (u / 4)

lemma scaledTwoDivisionCubic_eq (u : ℚ) :
    scaledTwoDivisionCubic u = 16 * psi2Sq (u / 4) := rfl

def shiftedTwoDivisionCubic (t : ℚ) : ℚ :=
  scaledTwoDivisionCubic (t - 5)

lemma shiftedTwoDivisionCubic_eq (t : ℚ) :
    shiftedTwoDivisionCubic t = scaledTwoDivisionCubic (t - 5) := rfl

structure TwoDivisionAlgebraIdentification where
  algebraMap : ℚ → ℚ
  identifies_defining_poly :
    ∀ k : Int, (algebraMap (k : ℚ)) = (LocalKummer389.definingPolynomial k : ℚ)

theorem two_division_algebra_identified_with_cubicZ
    (idBridge : TwoDivisionAlgebraIdentification) (k : Int) :
    idBridge.algebraMap (k : ℚ) = (LocalKummer389.definingPolynomial k : ℚ) :=
  idBridge.identifies_defining_poly k

end TwoDivision389

namespace Curve389Bridge

inductive Curve389Pt where
  | inf : Curve389Pt
  | pt (x y : ℚ) (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x) : Curve389Pt

def P0 : Curve389Pt := .pt 0 0 (by norm_num)
def Q1 : Curve389Pt := .pt 1 0 (by norm_num)

structure CubicKummerBridge where
  toCubic : Curve389Pt → Option LocalKummer389.CubicZ
  maps_P0 : toCubic P0 = some LocalKummer389.uP
  maps_Q1 : toCubic Q1 = some LocalKummer389.uQ

end Curve389Bridge

namespace BSD389Obligations

structure Selmer2ExactSequence389 where
  dimF2Selmer2 : ℕ
  dimF2MWMod2 : ℕ
  dimF2Sha2 : ℕ
  kummer_exact_dim : dimF2Selmer2 = dimF2MWMod2 + dimF2Sha2
  selmer2_upper_bound : dimF2Selmer2 ≤ 2
  mw_mod2_lower_bound : 2 ≤ dimF2MWMod2

theorem mw_mod2_eq_two_and_sha2_trivial (h : Selmer2ExactSequence389) :
    h.dimF2MWMod2 = 2 ∧ h.dimF2Sha2 = 0 := by
  rcases h with ⟨_, dMW, dSha, hk, hup, hlo⟩
  dsimp
  omega

structure BSD389Bundle (Pt : Type*) [AddCommGroup Pt] where
  torsionOrder : ℕ
  divides_mod5 : torsionOrder ∣ TorsionAndRank389.projCount389 5
  divides_mod11 : torsionOrder ∣ TorsionAndRank389.projCount389 11
  mwRank : ℕ
  dimF2Torsion2 : ℕ
  dimF2MWMod2 : ℕ
  detH : ℝ
  detH_lower_bound : (15246 : ℝ) / 100000 < detH
  torsion2_trivial : dimF2Torsion2 = 0
  mod2_dimension_formula : dimF2MWMod2 = mwRank + dimF2Torsion2
  rank_ge_two_of_detH_pos : 0 < detH → 2 ≤ mwRank
  selmer2 : Selmer2ExactSequence389
  mod2_dim_aligned : selmer2.dimF2MWMod2 = dimF2MWMod2
  genP : Pt
  genQ : Pt
  subgroupIndex : ℕ
  index_eq_one : subgroupIndex = 1
  lAtOne : ℝ
  lDerivAtOne : ℝ
  secondDerivAtOne : ℝ
  omegaReal : ℝ
  regulator : ℝ
  shaOrder : ℝ
  tamagawaProd : ℝ
  vanishes_at_one : lAtOne = 0
  deriv_vanishes_at_one : lDerivAtOne = 0
  second_deriv_nonzero : secondDerivAtOne ≠ 0
  torsion_nonzero : torsionOrder ≠ 0
  leading_identity :
    secondDerivAtOne / 2 =
      (omegaReal * regulator * shaOrder * tamagawaProd) / ((torsionOrder : ℝ) ^ 2)

theorem bsd389_conditional_summary {Pt : Type*} [AddCommGroup Pt] (b : BSD389Bundle Pt) :
    b.torsionOrder = 1 ∧
    b.selmer2.dimF2MWMod2 = 2 ∧
    b.selmer2.dimF2Sha2 = 0 ∧
    0 < b.detH ∧
    b.secondDerivAtOne / 2 =
      (b.omegaReal * b.regulator * b.shaOrder * b.tamagawaProd) / ((b.torsionOrder : ℝ) ^ 2) := by
  have hdet : 0 < b.detH := lt_trans (by norm_num) b.detH_lower_bound
  have _hmw_lo : 2 ≤ b.selmer2.dimF2MWMod2 := by
    rw [b.mod2_dim_aligned, b.mod2_dimension_formula, b.torsion2_trivial]
    simpa using b.rank_ge_two_of_detH_pos hdet
  obtain ⟨hmw, hsha⟩ := mw_mod2_eq_two_and_sha2_trivial b.selmer2
  exact ⟨TorsionAndRank389.eq_one_of_dvd_mod5_and_mod11 b.divides_mod5 b.divides_mod11,
         hmw, hsha, hdet, b.leading_identity⟩

end BSD389Obligations

section CheckAxioms
#print axioms TorsionAndRank389.eq_one_of_dvd_mod5_and_mod11
#print axioms TorsionAndRank389.no_common_prime_divisor_mod5_and_mod11
#print axioms LocalKummer389.residue_mul_modEq_389
#print axioms LocalKummer389.isSquareResidueMod389_mul
#print axioms LocalKummer389.uQ_square_mod389_at_neg30
#print axioms LocalKummer389.uQ_square_mod389_at_210
#print axioms LocalKummer389.uQ_times_uP_has_square_mod8
#print axioms LocalKummer389.uP_not_square_mod_eight
#print axioms Selmer2LocalChecks389.uP_has_no_square_mod8
#print axioms TwoDivision389.two_division_algebra_identified_with_cubicZ
#print axioms BSD389Obligations.mw_mod2_eq_two_and_sha2_trivial
#print axioms BSD389Obligations.bsd389_conditional_summary
end CheckAxioms
