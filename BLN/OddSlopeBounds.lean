import BLN.OddReference
import BLN.SlopeMonotonicity
import BLN.LeftEndpoint
import BLN.CenteredEstimates
import BLN.SlopeComparison

/-!
# Quantitative bounds for the actual odd-reference slope

The safe-point estimate is obtained from the concrete mean and slope
formulas and elementary logarithm inequalities. The integral comparison
starts from the proved zero limit at the left endpoint.
-/

namespace BLN.Analytic

noncomputable section

open Set Filter
open scoped Topology
open BLN.MomentPolynomials

theorem log_one_add_lower_quadratic {e : ℝ} (he : 0 ≤ e) :
    e - e ^ 2 / 2 ≤ Real.log (1 + e) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (x ^ 2 / (1 + x)) x := by
    have hp : 1 + x ≠ 0 := by linarith
    apply ((((hasDerivAt_id x).const_add 1).log hp).sub
      (hasDerivAt_id x) |>.add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
    dsimp only [id_eq]
    field_simp
    ring
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      exact div_nonneg (sq_nonneg x) (by linarith)
  have h := hmono (by simp : (0 : ℝ) ∈ Ici 0) he he
  dsimp only [g] at h
  norm_num at h
  linarith

/-- The logarithm of the actual odd slope at `e=1/k`, reduced to three
elementary positive scalar arguments. -/
theorem log_slope_one_at_safe_formula {k : ℕ} (hk : 4 ≤ k) :
    Real.log (slope k 1 (1 / (k : ℝ))) =
      Real.log (1 - (1 / (k : ℝ)) ^ 2) + (1 / 2) * Real.log (1 + 1 / (k : ℝ)) +
        ((k : ℝ) - 1 / 2) *
          (Real.log (1 - (1 / (k : ℝ)) ^ 2) - Real.log (1 - (1 / (k : ℝ)) ^ 2 / 2)) := by
  let e : ℝ := 1 / (k : ℝ)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have he : 0 < e := one_div_pos.2 hkpos
  have heq : e ≤ 1 / 4 := (div_le_iff₀ hkpos).2 (by linarith)
  have he1 : e < 1 := by linarith
  have helo : -1 < e := by linarith
  have he2 : e ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr heq)]
  have hplus : 0 < 1 + e := by linarith
  have hminus : 0 < 1 - e ^ 2 := by linarith
  have hhalf : 0 < 1 - e ^ 2 / 2 := by linarith
  have hv : 0 < 2 * (1 - e) := by linarith
  have hm : mean k 1 e = 1 / (1 + e) := by
    rw [mean_one_eq (by omega : 2 ≤ k) helo he1]
    apply (div_eq_div_iff (by linarith : (k : ℝ) - e ≠ 0) hplus.ne').2
    dsimp [e]
    field_simp
    ring
  have hA : D (k : ℝ) 1 e / risingProduct (k : ℝ) 1 = 1 - e ^ 2 := by
    simp only [D, risingProduct, ascendingProduct, Nat.cast_zero, zero_add, mul_one]
    dsimp [e]
    field_simp
    ring
  have hQ : 0 < Q e (mean k 1 e) := Q_pos helo he1
  have hratio : 2 * (1 - e) / Q e (mean k 1 e) =
      (1 + e) * ((1 - e ^ 2) / (1 - e ^ 2 / 2)) := by
    have hQvalue : Q e (1 / (1 + e)) = (2 - e ^ 2) / (1 + e) ^ 2 := by
      unfold Q
      field_simp [hplus.ne']
      ring
    rw [hm, hQvalue, div_div_eq_mul_div,
      show 1 - e ^ 2 / 2 = (2 - e ^ 2) / 2 by ring, div_div_eq_mul_div]
    ring
  have hlogs := congrArg Real.log hratio
  rw [Real.log_div hv.ne' hQ.ne',
    Real.log_mul hplus.ne' (div_ne_zero hminus.ne' hhalf.ne'),
    Real.log_div hminus.ne' hhalf.ne'] at hlogs
  rw [hm] at hlogs
  have hμ := mean_pos (k := k) (h := 1) (by omega) helo he1
  have hnorm : 0 < D (k : ℝ) 1 e / risingProduct (k : ℝ) 1 := by rw [hA]; exact hminus
  change Real.log (slope k 1 e) = _
  unfold slope
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hQ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hv _).ne',
    Real.log_mul hnorm.ne' (pow_pos hμ _).ne', Real.log_pow,
    Real.log_rpow hv, Real.log_rpow hQ,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, hA, hm,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hplus.ne', Real.log_one]
  change _ = Real.log (1 - e ^ 2) + (1 / 2) * Real.log (1 + e) +
    ((k : ℝ) - 1 / 2) * (Real.log (1 - e ^ 2) - Real.log (1 - e ^ 2 / 2))
  linear_combination ((k : ℝ) - 1 / 2) * hlogs

theorem log_slope_one_at_safe_lower {k : ℕ} (hk : 4 ≤ k) :
    -2 / (k : ℝ) ^ 2 ≤ Real.log (slope k 1 (1 / (k : ℝ))) := by
  let e : ℝ := 1 / (k : ℝ)
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have he : 0 < e := one_div_pos.2 hkpos
  have hehalf : e ≤ 1 / 2 := (div_le_iff₀ hkpos).2 (by linarith)
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hehalf)]
  have hminus : 0 < 1 - e ^ 2 := by linarith
  have hhalf : 0 < 1 - e ^ 2 / 2 := by linarith
  have hlog0 : -e ^ 2 / (1 - e ^ 2) ≤ Real.log (1 - e ^ 2) := by
    have h := Real.one_sub_inv_le_log_of_pos hminus
    have heq : 1 - (1 - e ^ 2)⁻¹ = -e ^ 2 / (1 - e ^ 2) := by field_simp
    simpa only [heq] using h
  have hlogRatio : -e ^ 2 / (2 * (1 - e ^ 2)) ≤
      Real.log (1 - e ^ 2) - Real.log (1 - e ^ 2 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hminus hhalf)
    rw [Real.log_div hminus.ne' hhalf.ne'] at h
    have heq : 1 - ((1 - e ^ 2) / (1 - e ^ 2 / 2))⁻¹ =
        -e ^ 2 / (2 * (1 - e ^ 2)) := by field_simp; ring
    simpa only [heq] using h
  have hlogPlus := log_one_add_lower_quadratic he.le
  have hweighted := mul_le_mul_of_nonneg_left hlogRatio (show 0 ≤ (k : ℝ) - 1 / 2 by linarith)
  have hbound : -e ^ 2 / (1 - e ^ 2) + e / 2 - e ^ 2 / 4 -
      ((k : ℝ) - 1 / 2) * e ^ 2 / (2 * (1 - e ^ 2)) ≤
        Real.log (slope k 1 (1 / (k : ℝ))) := by
    rw [log_slope_one_at_safe_formula hk]
    change _ ≤ Real.log (1 - e ^ 2) + (1 / 2) * Real.log (1 + e) +
      ((k : ℝ) - 1 / 2) * (Real.log (1 - e ^ 2) - Real.log (1 - e ^ 2 / 2))
    linear_combination hlog0 + (1 / 2) * hlogPlus + hweighted
  have hke : (k : ℝ) * e = 1 := by dsimp [e]; field_simp
  have hke2 : (k : ℝ) * e ^ 2 = e := by
    calc
      _ = ((k : ℝ) * e) * e := by ring
      _ = e := by rw [hke, one_mul]
  have heq : -e ^ 2 / (1 - e ^ 2) + e / 2 - e ^ 2 / 4 -
      ((k : ℝ) - 1 / 2) * e ^ 2 / (2 * (1 - e ^ 2)) =
        -e ^ 2 * (1 + e / 2 - e ^ 2 / 4) / (1 - e ^ 2) := by
    have hterm : ((k : ℝ) - 1 / 2) * e ^ 2 = e - e ^ 2 / 2 := by nlinarith only [hke2]
    rw [hterm]
    field_simp [hminus.ne']
    ring
  rw [heq] at hbound
  have hco : 0 ≤ 1 - e / 2 - 7 * e ^ 2 / 4 := by nlinarith only [hehalf, he2]
  have hlower : -2 * e ^ 2 ≤ -e ^ 2 * (1 + e / 2 - e ^ 2 / 4) / (1 - e ^ 2) := by
    apply (le_div_iff₀ hminus).2
    nlinarith only [mul_nonneg (sq_nonneg e) hco]
  have hfinal := le_trans hlower hbound
  convert hfinal using 1
  dsimp [e]
  ring

/-- Actual odd-reference slope lower bound at the safe parameter. -/
theorem slope_one_at_safe_lower {k : ℕ} (hk : 4 ≤ k) :
    1 - 2 / (k : ℝ) ^ 2 ≤ slope k 1 (1 / (k : ℝ)) := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hr0 : 0 < 1 / (k : ℝ) := one_div_pos.2 hkpos
  have hr1 : 1 / (k : ℝ) < 1 := (div_lt_one hkpos).2 (by linarith)
  have hpos := slope_pos (k := k) (h := 1) (by omega) (by omega) (by linarith) hr1
  have hu := Real.log_le_sub_one_of_pos hpos
  have hl := log_slope_one_at_safe_lower hk
  rw [neg_div] at hl
  linarith

/-- Integrating the actual decreasing slope from the proved zero endpoint
gives the current-slope lower comparison at every interior parameter. -/
theorem obstruction_ge_current_slope_mul_centered {k h : ℕ}
    (hk : 4 ≤ k) (hh0 : 1 ≤ h) (hh : h ≤ k - 2) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    slope k h r * obstruction k 0 r ≤ obstruction k h r :=
  obstruction_ge_slope_mul_centered hk hh0 hh hrlo hrhi

/-- A global exact formula that isolates the deviation of the odd slope
from its limiting constant. Its logarithmic coefficient is `3/2`. -/
theorem log_slope_one_global_formula {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    Real.log (slope k 1 r) = Real.log (((k : ℝ) - 1) / (k : ℝ)) -
      (3 / 2) * Real.log (mean k 1 r) - ((k : ℝ) - 1 / 2) *
        Real.log (1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1))) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ) - 1 := by linarith
  have hkr : 0 < (k : ℝ) - r := by linarith
  have hm := mean_pos (k := k) (h := 1) (by omega) hrlo hrhi
  have hm1 := mean_le_one (k := k) (h := 1) (by omega) (by omega) hrlo hrhi
  have hT : 0 < 1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1)) := by
    have hp := div_nonneg (sub_nonneg.mpr hm1) (show 0 ≤ 2 * ((k : ℝ) - 1) by positivity)
    linarith
  have hv : 0 < 2 * (1 - r) := by linarith
  have hQ : 0 < Q r (mean k 1 r) := Q_pos hrlo hrhi
  have hn : 0 < D (k : ℝ) 1 r / risingProduct (k : ℝ) 1 :=
    div_pos (D_pos hk (by omega) hrlo hrhi) (risingProduct_pos hkpos 1)
  have hprod : (D (k : ℝ) 1 r / risingProduct (k : ℝ) 1) * mean k 1 r =
      ((k : ℝ) - 1) / (k : ℝ) := by
    rw [mean_one_eq hk hrlo hrhi]
    simp only [D, risingProduct, ascendingProduct, Nat.cast_zero, zero_add, mul_one]
    field_simp [hkr.ne']
    ring
  have hlogNorm := congrArg Real.log hprod
  rw [Real.log_mul hn.ne' hm.ne'] at hlogNorm
  have hfactor : Q r (mean k 1 r) = 2 * (1 - r) * mean k 1 r *
      (1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1))) := by
    rw [mean_one_eq hk hrlo hrhi]
    unfold Q
    field_simp [hkr.ne', hA.ne']
    ring
  have hlogQ : Real.log (Q r (mean k 1 r)) =
      Real.log (2 * (1 - r)) + Real.log (mean k 1 r) +
        Real.log (1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1))) := by
    rw [hfactor, Real.log_mul (mul_ne_zero hv.ne' hm.ne') hT.ne', Real.log_mul hv.ne' hm.ne']
  unfold slope
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hQ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hv _).ne',
    Real.log_mul hn.ne' (pow_pos hm _).ne', Real.log_pow,
    Real.log_rpow hv, Real.log_rpow hQ, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  linear_combination hlogNorm - ((k : ℝ) - 1 / 2) * hlogQ

/-- A direct logarithmic argument gives the global lower bound on the
actual odd slope, without an additional endpoint-limit theorem. -/
theorem slope_one_global_lower {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    ((k : ℝ) - 1) / (k : ℝ) ≤ slope k 1 r := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hA : 0 < (k : ℝ) - 1 := by linarith
  have hm := mean_pos (k := k) (h := 1) (by omega) hrlo hrhi
  have hm1 := mean_le_one (k := k) (h := 1) (by omega) (by omega) hrlo hrhi
  have ht : 0 ≤ (1 - mean k 1 r) / (2 * ((k : ℝ) - 1)) :=
    div_nonneg (sub_nonneg.mpr hm1) (by positivity)
  have hT : 0 < 1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1)) := by linarith
  have hlogm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hm)
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hlogT := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hT)
    (show 0 ≤ (k : ℝ) - 1 / 2 by linarith)
  have hcoef : ((k : ℝ) - 1 / 2) / (2 * ((k : ℝ) - 1)) ≤ 3 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((k : ℝ) - 1))).2
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hm1)
  have hweighted : (3 / 2) * Real.log (mean k 1 r) + ((k : ℝ) - 1 / 2) *
      Real.log (1 + (1 - mean k 1 r) / (2 * ((k : ℝ) - 1))) ≤ 0 := by
    linear_combination hlogm + hlogT + hscaled
  apply (Real.log_le_log_iff (div_pos hA hkpos)
    (slope_pos hk (by omega) hrlo hrhi)).1
  rw [log_slope_one_global_formula hk hrlo hrhi]
  linarith

/-- The actual odd obstruction dominates a fixed fraction of the actual
centered obstruction throughout the parameter interval. -/
theorem obstruction_one_ge_centered_fraction {k : ℕ} (hk : 4 ≤ k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (((k : ℝ) - 1) / (k : ℝ)) * obstruction k 0 r ≤ obstruction k 1 r := by
  calc
    _ ≤ slope k 1 r * obstruction k 0 r := mul_le_mul_of_nonneg_right
      (slope_one_global_lower (by omega) hrlo hrhi)
      (obstruction_pos (by omega) hrlo hrhi).le
    _ ≤ obstruction k 1 r := obstruction_ge_slope_mul_centered hk (by norm_num) (by omega) hrlo hrhi

end

end BLN.Analytic
