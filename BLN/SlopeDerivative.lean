import BLN.ObstructionDerivative
import BLN.SlopeAlgebra
import BLN.Calculus

/-!
# The actual derivative ratio

This module identifies the explicit positive slope with the ratio of the
derivatives of the actual obstruction integrals, and differentiates it.
-/

namespace BLN.Analytic

set_option maxHeartbeats 1500000

noncomputable section

open Set Filter
open scoped Topology
open BLN.MomentPolynomials

def slope (k h : ℕ) (r : ℝ) : ℝ :=
  D (k : ℝ) h r / risingProduct (k : ℝ) h *
    (mean k h r) ^ (k - h) *
    (2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) *
    (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2))

theorem slope_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < slope k h r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact mul_pos (mul_pos (mul_pos (div_pos (D_pos hk hh hrlo hrhi)
    (risingProduct_pos hkpos h)) (pow_pos (mean_pos (by omega) hrlo hrhi) _))
    (Real.rpow_pos_of_pos (by linarith) _))
    (Real.rpow_pos_of_pos (Q_pos hrlo hrhi) _)

theorem obstructionDerivative_eq_slope_mul_centered {k h : ℕ}
    (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstructionDerivative k h r = slope k h r * obstructionDerivative k 0 r := by
  have hm := centered_mean_eq_one (k := k) (by omega) hrlo hrhi
  have hQ : Q r 1 = 2 * (1 - r) := by unfold Q; ring
  have hx : 0 < 2 * (1 - r) := by linarith
  have hrpow : (2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) *
      (2 * (1 - r)) ^ (-((k : ℝ) - 1 / 2)) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  unfold obstructionDerivative slope normalizer
  simp only [hm, D, risingProduct, ascendingProduct, one_mul, one_pow, hQ]
  calc
    _ = (D (k : ℝ) h r * centeredScale k r /
        (ascendingProduct ((k : ℝ) - 1) h * centeredBeta k) *
        mean k h r ^ (k - h) * Q r (mean k h r) ^ (-((k : ℝ) - 1 / 2)) /
        (1 - r ^ 2)) *
        ((2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) *
          (2 * (1 - r)) ^ (-((k : ℝ) - 1 / 2))) := by rw [hrpow, mul_one]
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem obstruction_hasDerivAt_slope {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (obstruction k h) (slope k h r * obstructionDerivative k 0 r) r := by
  rw [← obstructionDerivative_eq_slope_mul_centered hk hh hrlo hrhi]
  exact obstruction_hasDerivAt hk hh hrlo hrhi

/-- The stated logarithmic-slope cancellation is the derivative of the
actual positive derivative ratio, with its Riccati equation already proved. -/
theorem slope_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (slope k h)
      (slope k h r * BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r)) r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmpos := mean_pos (k := k) (h := h) (by omega) hrlo hrhi
  have hmne := ne_of_gt hmpos
  have hcpos := BLN.slope_scalar_positive hrlo hrhi
  have hc := ne_of_gt hcpos
  have hv : 1 - r ≠ 0 := ne_of_gt (by linarith : 0 < 1 - r)
  have hx : 2 * (1 - r) ≠ 0 := mul_ne_zero (by norm_num) hv
  have hQ : Q r (mean k h r) ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  have hrise := ne_of_gt (risingProduct_pos hkpos h)
  have hn : k - h ≠ 0 := by omega
  have hncast : ((k - h : ℕ) : ℝ) = (k : ℝ) - (h : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  have hm : HasDerivAt (mean k h) (meanPrime k h r) r :=
    mean_hasDerivAt hk (by omega) hrlo hrhi
  have hbase : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) r := by
    convert ((hasDerivAt_id r).const_sub 1).const_mul 2 using 1 <;> ring
  have hd := ((((D_hasDerivAt (k : ℝ) h r).div_const (risingProduct (k : ℝ) h)).mul
    (hm.pow (k - h))).mul
      (hbase.rpow_const (p := (k : ℝ) - 1 / 2) (Or.inl hx))).mul
        ((Q_composed_hasDerivAt hm).rpow_const
          (p := -((k : ℝ) - 1 / 2)) (Or.inl hQ))
  apply hd.congr_deriv
  have hD : DPrime (k : ℝ) h r =
      BLN.slopeMomentQuotient (k : ℝ) (h : ℝ) r (mean k h r) * D (k : ℝ) h r := by
    have hp := DPrime_actual_mean hk (by omega : h ≤ k - 1) hrlo hrhi
    unfold BLN.slopeMomentQuotient
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hc).2
    convert hp using 1 <;> ring
  rw [hD, Real.rpow_sub_one hx, Real.rpow_sub_one hQ]
  have hpred : mean k h r ^ (k - h - 1) = mean k h r ^ (k - h) / mean k h r := by
    apply (eq_div_iff hmne).2
    exact pow_sub_one_mul hn _
  rw [hpred]
  unfold slope BLN.slopeLogExpression BLN.slopeMomentQuotient
    BLN.slopeRiccati meanPrime
  rw [show BLN.slopeQuadratic r (mean k h r) = Q r (mean k h r) from rfl]
  rw [hncast]
  field_simp [hmne, hc, hv, hx, hQ, hrise]
  ring

theorem log_slope_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (fun t => Real.log (slope k h t))
      (BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r)) r := by
  have hp := slope_pos hk (by omega : h ≤ k - 1) hrlo hrhi
  convert (slope_hasDerivAt hk hh hrlo hrhi).log hp.ne' using 1
  exact (mul_div_cancel_left₀ _ hp.ne').symm

end

end BLN.Analytic
