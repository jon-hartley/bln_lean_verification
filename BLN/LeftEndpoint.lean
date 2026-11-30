import BLN.SlopeDerivative
import BLN.PositiveCoefficients

/-!
# The vanishing left endpoint of the actual obstruction

The inner integral is bounded directly on the negative parameter interval.
The proved outer normalization then gives the one-sided zero limit.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BLN.MomentPolynomials

theorem innerMass_nonneg {k h : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 ≤ innerMass k h r := by
  unfold innerMass
  apply intervalIntegral.integral_nonneg (mean_pos hk hrlo hrhi).le
  intro x hx
  exact mul_nonneg (sub_nonneg.mpr hx.2) (powerWeight_nonneg hrlo hrhi hx.1)

theorem powerWeight_le_one_of_nonpos_parameter {a : ℕ} {K r x : ℝ}
    (hK : 0 ≤ K) (hr : r ≤ 0) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    powerWeight a K r x ≤ 1 := by
  have hQ : 1 ≤ Q r x := by
    unfold Q
    nlinarith [mul_nonneg (neg_nonneg.mpr hr) hx0, sq_nonneg x]
  have hp := pow_le_one₀ hx0 hx1 (n := a)
  have hq := Real.rpow_le_one_of_one_le_of_nonpos hQ (neg_nonpos.mpr hK)
  calc
    powerWeight a K r x = x ^ a * (Q r x) ^ (-K) := rfl
    _ ≤ 1 * 1 := mul_le_mul hp hq (Real.rpow_nonneg (by linarith) _) (by norm_num)
    _ = 1 := by ring

theorem innerMass_le_one_of_nonpos_parameter {k h : ℕ} (hk : 0 < k)
    (hh : h ≤ k - 1) {r : ℝ} (hrlo : -1 < r) (hr0 : r ≤ 0) :
    innerMass k h r ≤ 1 := by
  have hrhi : r < 1 := by linarith
  have hm0 := mean_pos (k := k) (h := h) hk hrlo hrhi
  have hm1 := mean_le_one hk hh hrlo hrhi
  have hK : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
  have hc : Continuous (fun x : ℝ => (mean k h r - x) *
      powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x) :=
    (continuous_const.sub continuous_id).mul (powerWeight_continuous _ _ hrlo hrhi)
  have hint := intervalIntegral.integral_mono_on (μ := volume) hm0.le
    (hc.intervalIntegrable 0 (mean k h r))
    (continuous_const.intervalIntegrable 0 (mean k h r)) (g := fun _ : ℝ => (1 : ℝ)) (by
      intro x hx
      have hw := powerWeight_le_one_of_nonpos_parameter (a := k - 1 - h)
        hK hr0 hx.1 (hx.2.trans hm1)
      have hw0 := powerWeight_nonneg (a := k - 1 - h) (K := (k : ℝ) + 1 / 2)
        hrlo hrhi hx.1
      calc
        _ ≤ 1 * 1 := mul_le_mul (by linarith [hx.1]) hw hw0 (by norm_num)
        _ = 1 := by ring)
  have hle : innerMass k h r ≤ mean k h r := by
    simpa only [innerMass, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      using hint
  exact hle.trans hm1

theorem obstruction_nonneg {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 0 ≤ obstruction k h r := by
  rw [obstruction_eq_normalized_inner hk hh hrlo hrhi]
  exact mul_nonneg (normalizer_pos hk hh hrlo hrhi).le
    (innerMass_nonneg (by omega) hrlo hrhi)

theorem normalizer_continuousAt (k h : ℕ) (r : ℝ) :
    ContinuousAt (normalizer k h) r := by
  exact ((D_hasDerivAt (k : ℝ) h r).continuousAt.mul
    (centeredScale_hasDerivAt k r).continuousAt).div_const _

theorem normalizer_at_left {k h : ℕ} (hk : 0 < k) : normalizer k h (-1) = 0 := by
  simp [normalizer, centeredScale, zero_pow (Nat.ne_of_gt hk)]

theorem obstruction_tendsto_zero_at_left {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    Tendsto (obstruction k h) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (normalizer k h) (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    have hp : Tendsto (normalizer k h) (𝓝[>] (-1 : ℝ)) (𝓝 (normalizer k h (-1))) :=
      (normalizer_continuousAt k h (-1)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [normalizer_at_left (by omega : 0 < k)] using hp
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ), -1 < r ∧ r ≤ 0 := by
    have hnear : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ), r < 0 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [self_mem_nhdsWithin,
      hnear] with r hrlo hrhi
    exact ⟨hrlo, hrhi.le⟩
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [hev] with r hr
    exact obstruction_nonneg hk hh hr.1 (by linarith [hr.2])
  · filter_upwards [hev] with r hr
    have hrhi : r < 1 := by linarith [hr.2]
    rw [obstruction_eq_normalized_inner hk hh hr.1 hrhi]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (innerMass_le_one_of_nonpos_parameter (by omega : 0 < k) hh hr.1 hr.2)
      (normalizer_pos hk hh hr.1 hrhi).le

theorem slope_le_of_nonpos_parameter {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hr0 : r ≤ 0) :
    slope k h r ≤ D (k : ℝ) h r / risingProduct (k : ℝ) h *
      (4 : ℝ) ^ ((k : ℝ) - 1 / 2) := by
  have hrhi : r < 1 := by linarith
  have hkreal : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm0 := mean_pos (k := k) (h := h) (by omega) hrlo hrhi
  have hm1 := mean_le_one (by omega : 0 < k) hh hrlo hrhi
  have hA : 0 ≤ D (k : ℝ) h r / risingProduct (k : ℝ) h :=
    (div_pos (D_pos hk hh hrlo hrhi) (risingProduct_pos (by linarith) h)).le
  have hpow : (mean k h r) ^ (k - h) ≤ 1 := pow_le_one₀ hm0.le hm1
  have hB : (2 * (1 - r)) ^ ((k : ℝ) - 1 / 2) ≤ (4 : ℝ) ^ ((k : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hQ : 1 ≤ Q r (mean k h r) := by
    unfold Q
    nlinarith [mul_nonneg (neg_nonneg.mpr hr0) hm0.le, sq_nonneg (mean k h r)]
  have hC : (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith)
  have hfirst : D (k : ℝ) h r / risingProduct (k : ℝ) h *
      (mean k h r) ^ (k - h) ≤ D (k : ℝ) h r / risingProduct (k : ℝ) h := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hA
  have hsecond := mul_le_mul hfirst hB (Real.rpow_nonneg (by linarith) _) hA
  unfold slope
  calc
    _ ≤ (D (k : ℝ) h r / risingProduct (k : ℝ) h *
        (4 : ℝ) ^ ((k : ℝ) - 1 / 2)) * 1 :=
      mul_le_mul hsecond hC (Real.rpow_nonneg (Q_pos hrlo hrhi).le _)
        (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _))
    _ = _ := mul_one _

theorem slope_mul_centered_tendsto_zero_at_left {k h : ℕ}
    (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    Tendsto (fun r => slope k h r * obstruction k 0 r)
      (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
  have hD : Tendsto (fun r => D (k : ℝ) h r / risingProduct (k : ℝ) h *
      (4 : ℝ) ^ ((k : ℝ) - 1 / 2)) (𝓝[>] (-1 : ℝ))
      (𝓝 (D (k : ℝ) h (-1) / risingProduct (k : ℝ) h *
        (4 : ℝ) ^ ((k : ℝ) - 1 / 2))) :=
    (((D_hasDerivAt (k : ℝ) h (-1)).continuousAt.tendsto.div_const _).mul_const _).mono_left
      nhdsWithin_le_nhds
  have hG := obstruction_tendsto_zero_at_left (h := 0) hk (by omega)
  have hupper : Tendsto (fun r =>
      (D (k : ℝ) h r / risingProduct (k : ℝ) h *
        (4 : ℝ) ^ ((k : ℝ) - 1 / 2)) * obstruction k 0 r)
      (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hD.mul hG
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ), r < 0 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin, hnear] with r hrlo hr0
    exact mul_nonneg (slope_pos hk hh hrlo (by linarith)).le
      (obstruction_nonneg hk (by omega) hrlo (by linarith))
  · filter_upwards [self_mem_nhdsWithin, hnear] with r hrlo hr0
    exact mul_le_mul_of_nonneg_right (slope_le_of_nonpos_parameter hk hh hrlo hr0.le)
      (obstruction_nonneg hk (by omega) hrlo (by linarith))

end

end BLN.Analytic
