import BLN.ReferenceConnection
import BLN.OuterNormalization

/-!
# The actual reference with imbalance one

A direct polynomial primitive gives the odd-dimensional balanced reference.
All integrals in this file are the concrete moment integrals from `Problem`.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set
open BLN.MomentPolynomials BLN.Reference

theorem mean_one_eq {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    mean k 1 r = ((k : ℝ) - 1) / ((k : ℝ) - r) := by
  rw [show 1 = 0 + 1 from rfl, mean_eq_polynomialMean hk (by omega) hrlo hrhi]
  simp [polynomialMean, D]

def oneImbalancePrimitive (k : ℕ) (r x : ℝ) : ℝ :=
  (powerWeight (k - 1) ((k : ℝ) - 1 / 2) r x -
    (k : ℝ) / centeredScale k r * insidePrimitive k (projectiveMap r 1 x)) /
      ((k : ℝ) - r)

theorem oneImbalancePrimitive_hasDerivAt {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (oneImbalancePrimitive k r)
      ((mean k 1 r - x) * powerWeight (k - 2) ((k : ℝ) + 1 / 2) r x) x := by
  have hidx : k - 2 + 1 = k - 1 := by omega
  have hidx2 : k - 2 + 2 = k := by omega
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hs : centeredScale k r ≠ 0 := ne_of_gt (centeredScale_pos hrlo)
  have hkr : (k : ℝ) - r ≠ 0 := by
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hp := moment_primitive_hasDerivAt k (k - 2) hrlo hrhi x
  rw [hidx, hidx2, hcast] at hp
  have hc := (insidePrimitive_projective_hasDerivAt (by omega : 0 < k) hrlo hrhi x).const_mul
    ((k : ℝ) / centeredScale k r)
  convert (hp.sub hc).div_const ((k : ℝ) - r) using 1
  rw [mean_one_eq hk hrlo hrhi]
  unfold powerWeight
  rw [show k - 1 = (k - 2) + 1 by omega,
    show k = (k - 2) + 2 by omega, pow_add, pow_add]
  norm_num only [pow_one]
  field_simp
  ring

theorem oneImbalancePrimitive_zero {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    oneImbalancePrimitive k r 0 = 0 := by
  unfold oneImbalancePrimitive
  rw [projectiveMap_zero]
  simp [insidePrimitive, powerWeight, zero_pow (by omega : k - 1 ≠ 0)]

theorem innerMass_one_eq_primitive {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    innerMass k 1 r = oneImbalancePrimitive k r (mean k 1 r) := by
  have hc : Continuous (fun x : ℝ => (mean k 1 r - x) *
      powerWeight (k - 2) ((k : ℝ) + 1 / 2) r x) :=
    (continuous_const.sub continuous_id).mul
      (powerWeight_continuous _ _ hrlo hrhi)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => oneImbalancePrimitive_hasDerivAt hk hrlo hrhi x)
    (hc.intervalIntegrable 0 (mean k 1 r))
  rw [oneImbalancePrimitive_zero hk, sub_zero] at hf
  simpa only [innerMass, show k - 1 - 1 = k - 2 by omega] using hf

theorem obstruction_one_eq_primitive {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 1 r =
      centeredScale k r * powerWeight (k - 1) ((k : ℝ) - 1 / 2) r (mean k 1 r) /
        ((k : ℝ) * centeredBeta k) -
      insidePrimitive k (projectiveMap r 1 (mean k 1 r)) / centeredBeta k := by
  have hs : centeredScale k r ≠ 0 := ne_of_gt (centeredScale_pos hrlo)
  have hkr : (k : ℝ) - r ≠ 0 := by
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hb : centeredBeta k ≠ 0 := ne_of_gt (centeredBeta_pos k)
  unfold obstruction
  rw [innerMass_one_eq_primitive hk hrlo hrhi,
    outerMass_eq_closed hk (by omega : 1 ≤ k - 1) hrlo hrhi]
  simp only [oneImbalancePrimitive, D, risingProduct, ascendingProduct,
    Nat.cast_zero, zero_add, mul_one]
  field_simp
  ring

/-- A closed formula for the actual imbalance-one obstruction, valid for
every admissible real parameter. -/
theorem obstruction_one_eq_reference {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 1 r = (-1 : ℝ) ^ (k - 1) / 2 -
      referencePrimitive k (projectiveMap r 1 (mean k 1 r)) / (betaValue k : ℝ) +
      centeredScale k r * powerWeight (k - 1) ((k : ℝ) - 1 / 2) r (mean k 1 r) /
        ((k : ℝ) * (betaValue k : ℝ)) := by
  have hkpos : 0 < k := by omega
  have hb : (betaValue k : ℝ) ≠ 0 := by
    rw [← centeredBeta_eq_betaValue hkpos]
    exact ne_of_gt (centeredBeta_pos k)
  rw [obstruction_one_eq_primitive hk hrlo hrhi,
    insidePrimitive_eq_referencePrimitive hkpos, centeredBeta_eq_betaValue hkpos]
  simp only [referencePrimitive, one_pow, one_mul]
  rw [referenceP_one hkpos]
  field_simp
  ring

/-- The one-square-root radical numerator for imbalance one. -/
def oneReferenceC (k : ℕ) (r : ℝ) : ℝ :=
  let m := mean k 1 r
  let q := Q r m
  (1 + m) * referenceP k ((1 + m) ^ 2 / q) -
    centeredScale k r * m ^ (k - 1) / ((k : ℝ) * q ^ (k - 1))

theorem obstruction_one_eq_radical {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 1 r = (-1 : ℝ) ^ (k - 1) / 2 -
      oneReferenceC k r / ((betaValue k : ℝ) * Real.sqrt (Q r (mean k 1 r))) := by
  have hq : 0 < Q r (mean k 1 r) := Q_pos hrlo hrhi
  have hs : Real.sqrt (Q r (mean k 1 r)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hb : (betaValue k : ℝ) ≠ 0 := by
    rw [← centeredBeta_eq_betaValue (by omega : 0 < k)]
    exact ne_of_gt (centeredBeta_pos k)
  have hexp : (k : ℝ) - 1 / 2 = ((k - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
    ring
  rw [obstruction_one_eq_reference hk hrlo hrhi, hexp,
    powerWeight_half_integer _ _ hrlo hrhi]
  unfold referencePrimitive projectiveMap oneReferenceC
  rw [div_pow, Real.sq_sqrt hq.le]
  rw [show mean k 1 r + 1 = 1 + mean k 1 r by ring]
  field_simp
  ring

theorem obstruction_one_eq_odd_reference {k : ℕ} (hk : 2 ≤ k) (hodd : k % 2 = 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 1 r = (1 / 2 : ℝ) -
      oneReferenceC k r / ((betaValue k : ℝ) * Real.sqrt (Q r (mean k 1 r))) := by
  rw [obstruction_one_eq_radical hk hrlo hrhi]
  have hs : (-1 : ℝ) ^ (k - 1) = 1 :=
    (Nat.even_iff.mpr (by omega : (k - 1) % 2 = 0)).neg_one_pow
  rw [hs]

end

end BLN.Analytic
