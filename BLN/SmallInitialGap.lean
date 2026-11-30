import BLN.LeftEndpoint
import BLN.SlopeGamma
import BLN.CenteredEstimates
import BLN.CenteredHazard

/-!
# Initial comparison at small imbalance

The calculus comparison starts at the proved zero limit of the actual
obstructions. All slope and mean estimates concern their concrete moment
integral definitions.
-/

namespace BLN

noncomputable section

open Set Filter
open scoped Topology

theorem initial_comparison_from_slope_bounds
    {F G rho Gprime rhoprime : ℝ → ℝ} {a loss : ℝ}
    (ha : 0 < a) (hloss : 0 ≤ loss)
    (hF : ∀ r ∈ Ioc (-1 : ℝ) 0, HasDerivAt F (rho r * Gprime r) r)
    (hG : ∀ r ∈ Ioc (-1 : ℝ) 0, HasDerivAt G (Gprime r) r)
    (hrho : ∀ r ∈ Ioc (-1 : ℝ) 0, HasDerivAt rho (rhoprime r) r)
    (hGpos : ∀ r ∈ Ioc (-1 : ℝ) 0, 0 ≤ G r)
    (hrhopos : ∀ r ∈ Ioc (-1 : ℝ) 0, 0 ≤ rho r)
    (hlower : ∀ r ∈ Ioc (-1 : ℝ) 0, -loss * rho r ≤ rhoprime r)
    (hhazard : ∀ r ∈ Ioc (-1 : ℝ) 0, a * G r ≤ Gprime r)
    (hFleft : Tendsto F (𝓝[>] (-1 : ℝ)) (𝓝 0))
    (hRGleft : Tendsto (fun r => rho r * G r) (𝓝[>] (-1 : ℝ)) (𝓝 0)) :
    (1 - loss / a) * F 0 ≤ rho 0 * G 0 := by
  let H := fun r : ℝ => rho r * G r - (1 - loss / a) * F r
  have hd : ∀ r ∈ Ioc (-1 : ℝ) 0,
      HasDerivAt H
        (rhoprime r * G r + rho r * Gprime r -
          (1 - loss / a) * (rho r * Gprime r)) r := by
    intro r hr
    exact ((hrho r hr).mul (hG r hr)).sub ((hF r hr).const_mul _)
  have hsign : ∀ r ∈ Ioc (-1 : ℝ) 0,
      0 ≤ rhoprime r * G r + rho r * Gprime r -
        (1 - loss / a) * (rho r * Gprime r) := by
    intro r hr
    have h1 : 0 ≤ (rhoprime r + loss * rho r) * G r :=
      mul_nonneg (by linarith [hlower r hr]) (hGpos r hr)
    have h2 : 0 ≤ (loss / a) * rho r * (Gprime r - a * G r) :=
      mul_nonneg (mul_nonneg (div_nonneg hloss ha.le) (hrhopos r hr))
        (sub_nonneg.mpr (hhazard r hr))
    have heq : rhoprime r * G r + rho r * Gprime r -
        (1 - loss / a) * (rho r * Gprime r) =
        (rhoprime r + loss * rho r) * G r +
          (loss / a) * rho r * (Gprime r - a * G r) := by
      field_simp [ha.ne']
      ring
    rw [heq]
    exact add_nonneg h1 h2
  have hmono : MonotoneOn H (Ioc (-1 : ℝ) 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc (-1 : ℝ) 0)
    · intro r hr
      exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hd r (interior_subset hr)).hasDerivWithinAt
    · intro r hr
      exact hsign r (interior_subset hr)
  have hleft : Tendsto H (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using hRGleft.sub (hFleft.const_mul (1 - loss / a))
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ), r < 0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hle : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ), H r ≤ H 0 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with r hrlo hrhi
    exact hmono ⟨hrlo, hrhi.le⟩ (by norm_num) hrhi.le
  have h := le_of_tendsto hleft hle
  dsimp only [H] at h
  linarith

end

end BLN

namespace BLN.Analytic

noncomputable section

open Set Filter
open scoped Topology

def smallSlopeLoss (k h : ℝ) : ℝ :=
  3 * (2 * k - 1 / 2) * h ^ 2 / (2 * (k - 1) ^ 2)

/-- A one-sided logarithmic-slope bound requiring only the proved mean
deficit estimate and the elementary lower bound on the mean. -/
theorem log_slope_lower_of_deficit {k h r m : ℝ}
    (hk : 2 ≤ k) (hh : 0 ≤ h) (hrlo : -1 < r) (hr0 : r ≤ 0)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hmthird : 1 / 3 ≤ m)
    (hdef : (1 - m) / (1 - r) ≤ h / (k - 1)) :
    -smallSlopeLoss k h ≤ BLN.slopeLogExpression k h r m := by
  have hrhi : r < 1 := by linarith
  have hv : 0 < 1 - r := by linarith
  have hc := BLN.slope_scalar_positive hrlo hrhi
  have hq : 0 < Q r m := Q_pos hrlo hrhi
  have hk1 : 0 < k - 1 := by linarith
  have hC : 0 < 2 * k - 1 / 2 := by linarith
  have hdsq : (1 - m) ^ 2 / (1 - r) ^ 2 ≤ h ^ 2 / (k - 1) ^ 2 := by
    simpa only [div_pow] using (sq_le_sq₀
      (div_nonneg (by linarith) hv.le) (div_nonneg hh hk1.le)).2 hdef
  have hQlower : (2 / 3) * (1 - r) ≤ Q r m := by
    have hid : Q r m = (1 - m) ^ 2 + 2 * (1 - r) * m := by unfold Q; ring
    rw [hid]
    nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hmthird), sq_nonneg (1 - m)]
  have hvq : (1 - r) / Q r m ≤ 3 / 2 := by
    apply (div_le_iff₀ hq).2
    linarith only [hQlower]
  have hprod := mul_le_mul hdsq hvq (div_nonneg hv.le hq.le)
    (div_nonneg (sq_nonneg h) (sq_nonneg (k - 1)))
  have hbound : (2 * k - 1 / 2) * (1 - m) ^ 2 / ((1 - r) * Q r m) ≤
      smallSlopeLoss k h := by
    have h := mul_le_mul_of_nonneg_left hprod hC.le
    unfold smallSlopeLoss
    convert h using 1 <;> field_simp [hv.ne', hq.ne', hk1.ne'] <;> ring
  have hid := BLN.slope_log_identity (k := k) (h := h) hc.ne' hv.ne' hm0.ne' hq.ne'
  change (1 - r ^ 2) * m * Q r m * BLN.slopeLogExpression k h r m = _ at hid
  have hscale : 0 < (1 - r ^ 2) * m * Q r m := mul_pos (mul_pos hc hm0) hq
  have hlow : -((2 * k - 1 / 2) * (1 - m) ^ 2 / ((1 - r) * Q r m)) ≤
      BLN.slopeLogExpression k h r m := by
    apply (mul_le_mul_left hscale).1
    have heq : (1 - r ^ 2) * m * Q r m *
        (-((2 * k - 1 / 2) * (1 - m) ^ 2 / ((1 - r) * Q r m))) =
        -(2 * k - 1 / 2) * (1 + r) * m * (1 - m) ^ 2 := by
      field_simp [hv.ne', hq.ne']
      ring
    rw [heq]
    nlinarith only [hid, sq_nonneg ((1 - r ^ 2) * BLN.slopeRiccati k h r m)]
  exact (neg_le_neg hbound).trans hlow

theorem mean_third_le_of_small_imbalance {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 1) (hsmall : (h : ℝ) / (k : ℝ) ≤ 1 / 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 1 / 3 ≤ mean k h r := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hhr : (h : ℝ) ≤ (k : ℝ) / 2 := by
    have h := (div_le_iff₀ hkpos).1 hsmall
    linarith only [h]
  have hden : 0 < (k : ℝ) + (h : ℝ) := by positivity
  have hfrac : 1 / 3 ≤ ((k : ℝ) - (h : ℝ)) / ((k : ℝ) + (h : ℝ)) := by
    apply (le_div_iff₀ hden).2
    linarith only [hhr]
  exact hfrac.trans (PositiveCoefficients.mean_lower_bound hk hh0 hh hrlo hrhi)

theorem small_log_slope_lower {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) (hsmall : (h : ℝ) / (k : ℝ) ≤ 1 / 2)
    {r : ℝ} (hrlo : -1 < r) (hr0 : r ≤ 0) :
    -smallSlopeLoss (k : ℝ) (h : ℝ) ≤
      BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) := by
  have hrhi : r < 1 := by linarith
  apply log_slope_lower_of_deficit
  · exact_mod_cast hk
  · exact Nat.cast_nonneg h
  · exact hrlo
  · exact hr0
  · exact mean_pos (by omega) hrlo hrhi
  · exact mean_le_one (by omega) (by omega) hrlo hrhi
  · exact mean_third_le_of_small_imbalance hk hh0 (by omega) hsmall hrlo hrhi
  · exact PositiveCoefficients.mean_deficit_upper hk hh0 (by omega) hrlo hrhi

theorem smallSlopeLoss_nonneg {k h : ℝ} (hk : 2 ≤ k) : 0 ≤ smallSlopeLoss k h := by
  have hC : 0 ≤ 2 * k - 1 / 2 := by linarith
  unfold smallSlopeLoss
  positivity

theorem smallSlopeLoss_ratio_le {k h : ℝ} (hk : 128 ≤ k) :
    smallSlopeLoss k h / (2 * k - 1) ≤ (8 / 5) * (h / k) ^ 2 := by
  have hkpos : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have hka : 0 < 2 * k - 1 := by linarith
  have hden : 0 < 2 * (k - 1) ^ 2 * (2 * k - 1) := by positivity
  have hconst : (3 * (2 * k - 1 / 2)) / (2 * (k - 1) ^ 2 * (2 * k - 1)) ≤
      (8 / 5) / k ^ 2 := by
    apply (div_le_div_iff₀ hden (sq_pos_of_pos hkpos)).2
    have hpoly : 0 ≤ k ^ 2 * (2 * k - 145 / 2) :=
      mul_nonneg (sq_nonneg k) (by linarith)
    nlinarith only [hpoly, hk]
  calc
    smallSlopeLoss k h / (2 * k - 1) =
        (3 * (2 * k - 1 / 2) / (2 * (k - 1) ^ 2 * (2 * k - 1))) * h ^ 2 := by
      simp only [smallSlopeLoss, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((8 / 5) / k ^ 2) * h ^ 2 :=
      mul_le_mul_of_nonneg_right hconst (sq_nonneg h)
    _ = (8 / 5) * (h / k) ^ 2 := by rw [div_pow]; ring

theorem initial_gap_algebra {F G rho d x : ℝ}
    (hG : 0 ≤ G) (hd : d ≤ (8 / 5) * x ^ 2) (hdmax : d ≤ 2 / 5)
    (hrho : rho ≤ 1 + x ^ 2 / 16)
    (hcompare : (1 - d) * F ≤ rho * G) :
    F - G ≤ (133 / 48) * G * x ^ 2 := by
  by_cases hgap : F - G ≤ 0
  · exact hgap.trans (by positivity)
  · have hgap0 : 0 ≤ F - G := le_of_lt (lt_of_not_ge hgap)
    have h1 := mul_le_mul_of_nonneg_right hrho hG
    have h2 := mul_le_mul_of_nonneg_right hd hG
    have h3 := mul_nonneg (show 0 ≤ 2 / 5 - d by linarith) hgap0
    nlinarith only [hcompare, h1, h2, h3]

theorem centered_at_zero_lt_sixteenth {k : ℕ} (hk : 128 ≤ k) :
    obstruction k 0 0 < 1 / 16 := by
  have hkreal : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : 8 < Real.sqrt (Real.pi * (k : ℝ)) := by
    apply Real.lt_sqrt_of_sq_lt
    have hpi := Real.pi_gt_three
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 3 by linarith)
      (show 0 ≤ (k : ℝ) by linarith)]
  apply lt_of_le_of_lt (centered_obstruction_at_zero_upper (by omega : 0 < k))
  apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt (Real.pi * (k : ℝ)))).2
  linarith only [hs]

theorem small_initial_comparison {k h : ℕ} (hk : 2 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) (hsmall : (h : ℝ) / (k : ℝ) ≤ 1 / 2) :
    (1 - smallSlopeLoss (k : ℝ) (h : ℝ) / (2 * (k : ℝ) - 1)) *
      obstruction k h 0 ≤ slope k h 0 * obstruction k 0 0 := by
  have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply BLN.initial_comparison_from_slope_bounds
    (F := obstruction k h) (G := obstruction k 0) (rho := slope k h)
    (Gprime := obstructionDerivative k 0)
    (rhoprime := fun r => slope k h r *
      BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r))
  · linarith
  · exact smallSlopeLoss_nonneg hkreal
  · intro r hr
    exact obstruction_hasDerivAt_slope hk hh hr.1 (by linarith [hr.2])
  · intro r hr
    exact obstruction_hasDerivAt hk (by omega) hr.1 (by linarith [hr.2])
  · intro r hr
    exact slope_hasDerivAt hk hh hr.1 (by linarith [hr.2])
  · intro r hr
    exact obstruction_nonneg hk (by omega) hr.1 (by linarith [hr.2])
  · intro r hr
    exact (slope_pos hk (by omega) hr.1 (by linarith [hr.2])).le
  · intro r hr
    have h := mul_le_mul_of_nonneg_right
      (small_log_slope_lower hk hh0 hh hsmall hr.1 hr.2)
      (slope_pos (h := h) hk (by omega) hr.1 (by linarith [hr.2])).le
    simpa only [mul_comm] using h
  · intro r hr
    exact centered_obstruction_le_derivative hk hr.1 hr.2
  · exact obstruction_tendsto_zero_at_left hk (by omega)
  · exact slope_mul_centered_tendsto_zero_at_left hk (by omega)

/-- The actual initial gap in the small-imbalance regime. There is no
parity assumption: the estimate holds for every admissible integral index. -/
theorem small_initial_gap {k h : ℕ} (hk : 128 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k - 2) (hsmall : (h : ℝ) / (k : ℝ) ≤ 1 / 2) :
    obstruction k h 0 - obstruction k 0 0 < ((h : ℝ) / (k : ℝ)) ^ 2 / 4 := by
  have hkreal : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hxpos : 0 < (h : ℝ) / (k : ℝ) := div_pos hhpos hkpos
  have hx2 : ((h : ℝ) / (k : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith only [hsmall, hxpos]
  have hd := smallSlopeLoss_ratio_le (h := (h : ℝ)) hkreal
  have hdmax : smallSlopeLoss (k : ℝ) (h : ℝ) / (2 * (k : ℝ) - 1) ≤ 2 / 5 := by
    nlinarith only [hd, hx2]
  have hgap := initial_gap_algebra
    (obstruction_nonneg (by omega : 2 ≤ k) (by omega) (r := 0) (by norm_num) (by norm_num))
    hd hdmax (slope_at_zero_bound (by omega) hh0 hh)
    (small_initial_comparison (by omega) hh0 hh hsmall)
  have hcenter := centered_at_zero_lt_sixteenth hk
  have hcoef : (133 / 48) * obstruction k 0 0 < 1 / 4 := by nlinarith only [hcenter]
  have hstrict := mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hxpos)
  apply lt_of_le_of_lt hgap
  nlinarith only [hstrict]

end

end BLN.Analytic
