import BLN.BalancedReference
import BLN.ReferencePrimitive

/-!
# The actual centered reference and its elementary polynomial formula

These identities evaluate the actual interval integrals using the
polynomial fundamental theorem of calculus.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BLN.Reference

/-- The explicit polynomial is the primitive of the actual inner integral. -/
theorem insidePrimitive_eq_referencePrimitive {k : ℕ} (hk : 0 < k) (z : ℝ) :
    insidePrimitive k z = referencePrimitive k z - referencePrimitive k 1 := by
  have hc : Continuous (fun t : ℝ => (t ^ 2 - 1) ^ (k - 1)) :=
    ((continuous_id.pow 2).sub continuous_const).pow (k - 1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_referencePrimitive hk t) (hc.intervalIntegrable 1 z)

theorem signed_referencePrimitive_hasDerivAt {k : ℕ} (hk : 0 < k) (z : ℝ) :
    HasDerivAt (fun t => (-1 : ℝ) ^ (k - 1) * referencePrimitive k t)
      ((1 - z ^ 2) ^ (k - 1)) z := by
  convert (hasDerivAt_referencePrimitive hk z).const_mul ((-1 : ℝ) ^ (k - 1)) using 1
  rw [← mul_pow]
  congr 1
  ring

theorem outsidePrimitive_eq_referencePrimitive {k : ℕ} (hk : 0 < k) (z : ℝ) :
    outsidePrimitive k z = (-1 : ℝ) ^ (k - 1) *
      (referencePrimitive k z - referencePrimitive k (-1)) := by
  have hc : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (k - 1)) :=
    (continuous_const.sub (continuous_id.pow 2)).pow (k - 1)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => signed_referencePrimitive_hasDerivAt hk t) (hc.intervalIntegrable (-1) z)
  unfold outsidePrimitive
  rw [hi]
  ring

/-- The elementary beta recurrence equals the actual normalizing integral. -/
theorem centeredBeta_eq_betaValue {k : ℕ} (hk : 0 < k) :
    centeredBeta k = (betaValue k : ℝ) := by
  unfold centeredBeta
  rw [outsidePrimitive_eq_referencePrimitive hk]
  have hp : referencePrimitive k (-1) = -referencePrimitive k 1 := by
    simp [referencePrimitive]
  have hs : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hp]
  simp only [referencePrimitive, one_pow, one_mul]
  rw [referenceP_one hk]
  calc
    _ = ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (k - 1)) * (betaValue k : ℝ) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The exact real expression used for the centered reference, at any
parameter in the admissible interval. -/
theorem centered_obstruction_eq_polynomial_reference {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 0 r =
      Real.sqrt (2 / (1 - r)) * referenceP k (2 / (1 - r)) / (betaValue k : ℝ) -
        (-1 : ℝ) ^ (k - 1) / 2 := by
  have hv : 0 < 1 - r := by linarith
  have hb : (betaValue k : ℝ) ≠ 0 := by
    rw [← centeredBeta_eq_betaValue hk]
    exact ne_of_gt (centeredBeta_pos k)
  rw [centered_obstruction_eq hk hrlo hrhi, insidePrimitive_eq_referencePrimitive hk,
    centeredBeta_eq_betaValue hk, centered_upper_eq_sqrt hrlo hrhi]
  simp only [referencePrimitive, one_pow, one_mul]
  rw [Real.sq_sqrt (div_nonneg (by norm_num) hv.le), referenceP_one hk]
  field_simp
  ring

end

end BLN.Analytic
