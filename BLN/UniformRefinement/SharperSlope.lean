import BLN.UniformSlope
import Mathlib.Tactic

/-!
# Sharper slope decay for the actual integrals
Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
The old deficit lemma already has the cancellation needed for the improved
constant. Do not discard the factor `1-r` when passing to the logarithmic
slope identity.
-/

namespace BLN.Analytic
noncomputable section
open Set

/-- The exact cancellation in the denominator of the earlier estimate. -/
theorem refined_deficit_lower {x r m : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hR : x * Q r m ≤ 1 - m ^ 2) :
    (1 - Real.sqrt (1 - x ^ 2)) / (1 + r) ≤
      (1 - m) ^ 2 / ((1 - r) * Q r m) := by
  have hv : 0 < 1 - r := by linarith
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < Q r m := Q_pos (by linarith) hr1
  have hd := deficit_lower_of_riccati hx0 hx1 hr0 hr1 hm0 hm1 hR
  apply (mul_le_mul_left hv).1
  convert hd using 1 <;> field_simp [hv.ne', hp.ne', hq.ne'] <;> ring

/-- If the reciprocal mean is bounded by a multiple of k, the slope
coefficient can be divided by 1+r before applying the uniform constants. -/
theorem refined_scalar_decay {k h r m c : ℝ}
    (hk : 0 < k) (hh0 : 0 ≤ h) (hhk : h ≤ k)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hδ : 0 ≤ BLN.slopeRiccati k h r m)
    (hbound : (1-r) * BLN.slopeRiccati k h r m ≤ 1-m)
    (hc : 0 ≤ c)
    (hcoef : c * k ≤ (2*k - 1/2) / (1+r) - 1/m) :
    c * k * (1 - Real.sqrt (1 - (h/k)^2)) ≤ -BLN.slopeLogExpression k h r m := by
  have hrlo : -1 < r := by linarith
  have hp : 0 < 1+r := by linarith
  have hx0 : 0 ≤ h/k := div_nonneg hh0 hk.le
  have hx1 : h/k ≤ 1 := (div_le_iff₀ hk).2 (by simpa using hhk)
  have hs : 0 ≤ 1 - Real.sqrt (1-(h/k)^2) :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (h/k)]))
  have hR : (h/k) * Q r m ≤ 1-m^2 := by
    have hn := (le_div_iff₀ (BLN.slope_scalar_positive hrlo hr1)).1 hδ
    change 0 * (1-r^2) ≤ (k-h)+2*h*r*m-(k+h)*m^2 at hn
    rw [riccati_deficit_identity] at hn
    calc
      _ = h * Q r m / k := by ring
      _ ≤ _ := (div_le_iff₀ hk).2 (by nlinarith only [hn])
  have hd := refined_deficit_lower hx0 hx1 hr0 hr1 hm0 hm1 hR
  have hc' : 0 ≤ 2*k-1/2-(1+r)/m := by
    have h := mul_le_mul_of_nonneg_right hcoef hp.le
    have he : ((2*k-1/2)/(1+r)-1/m)*(1+r) = 2*k-1/2-(1+r)/m := by
      field_simp [hp.ne', hm0.ne']; ring
    rw [he] at h
    exact (mul_nonneg (mul_nonneg hc hk.le) hp.le).trans h
  calc
    _ ≤ ((2*k-1/2)/(1+r)-1/m) * (1-Real.sqrt (1-(h/k)^2)) :=
      mul_le_mul_of_nonneg_right hcoef hs
    _ = (2*k-1/2-(1+r)/m) * ((1-Real.sqrt (1-(h/k)^2))/(1+r)) := by
      generalize (1 - Real.sqrt (1 - (h/k)^2)) = S
      have he : (2*k-1/2-(1+r)/m)/(1+r) = (2*k-1/2)/(1+r)-1/m := by
        rw [sub_div, div_div, mul_comm m (1+r), ← div_div, div_self hp.ne']
      rw [← he]
      ring
    _ ≤ (2*k-1/2-(1+r)/m) * ((1-m)^2/((1-r)*Q r m)) :=
      mul_le_mul_of_nonneg_left hd hc'
    _ ≤ _ := negative_log_slope_lower hrlo hr1 hm0 hm1 hδ hbound

/-- Reciprocal mean bound from the already formalized Gamma estimate. -/
theorem refined_inv_mean_le {k m b : ℝ} (hk : 1 < k) (hb : 0 < b)
    (hm : Real.sqrt (2/(3*(k-1))) ≤ m)
    (hsq : 3*(k-1) ≤ 2*(b*k)^2) : 1/m ≤ b*k := by
  have hk0 : 0 < k := by linarith
  have hb0 : 0 < b*k := mul_pos hb hk0
  have hden : 0 < 3*(k-1) := by linarith
  have hfrac : (1/(b*k))^2 ≤ 2/(3*(k-1)) := by
    rw [div_pow, one_pow]
    exact (div_le_div_iff₀ (pow_pos hb0 2) hden).2 (by simpa using hsq)
  have hlo := (Real.le_sqrt_of_sq_le hfrac).trans hm
  have hm0 : 0 < m := (one_div_pos.2 hb0).trans_le hlo
  exact (div_le_iff₀ hm0).2 (by
    have h := (div_le_iff₀ hb0).1 hlo
    nlinarith only [h])

theorem refined_mean_lower_positive {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.sqrt (2/(3*((k : ℝ)-1))) ≤ mean k h r := by
  exact (mean_at_zero_uniform_lower hk hh).trans
    ((BLN.PositiveCoefficients.mean_strictMonoOn (by omega : 2 ≤ k) hh0 (by omega : h ≤ k-1)).monotoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr1⟩ hr0)

/-- Coefficient constants for k≥6 and k≥14. The hypotheses are exactly the
actual parameter range and the existing mean lower bound. -/
theorem refined_coefficient_six {k r m : ℝ} (hk : 6 ≤ k) (hr0 : 0 ≤ r)
    (hr : r ≤ 1/k) (hm : Real.sqrt (2/(3*(k-1))) ≤ m) :
    (7/6)*k ≤ (2*k-1/2)/(1+r)-1/m := by
  have hk0 : 0 < k := by linarith
  have hp : 0 < 1+r := by linarith
  have hsq : 3*(k-1) ≤ 2*((11/24)*k)^2 := by
    nlinarith only [sq_nonneg (k-6), hk]
  have hinv := refined_inv_mean_le (show 1 < k by linarith) (by norm_num : 0 < (11/24 : ℝ)) hm hsq
  have hkr : k*r ≤ 1 := by
    have h := (le_div_iff₀ hk0).1 hr
    nlinarith only [h]
  have hc : (23/14)*k ≤ (2*k-1/2)/(1+r) := by
    apply (le_div_iff₀ hp).2
    nlinarith only [hkr, hk]
  linarith

theorem refined_coefficient_fourteen {k r m : ℝ} (hk : 14 ≤ k) (hr0 : 0 ≤ r)
    (hr : r ≤ 1/k) (hm : Real.sqrt (2/(3*(k-1))) ≤ m) :
    (3/2)*k ≤ (2*k-1/2)/(1+r)-1/m := by
  have hk0 : 0 < k := by linarith
  have hp : 0 < 1+r := by linarith
  have hsq : 3*(k-1) ≤ 2*((1/3)*k)^2 := by
    nlinarith only [sq_nonneg (k-14), hk]
  have hinv := refined_inv_mean_le (show 1 < k by linarith) (by norm_num : 0 < (1/3 : ℝ)) hm hsq
  have hkr : k*r ≤ 1 := by
    have h := (le_div_iff₀ hk0).1 hr
    nlinarith only [h]
  have hc : (11/6)*k ≤ (2*k-1/2)/(1+r) := by
    apply (le_div_iff₀ hp).2
    nlinarith only [hkr, hk]
  linarith

/-- Integrate a constant logarithmic slope-loss bound on [0,1/k].
This proof uses the same derivative API as UniformSlope. -/
theorem refined_integrate_log_decay {k h : ℕ} (hk : 4 ≤ k) (hh : h ≤ k-2)
    (C : ℝ)
    (hdecay : ∀ r ∈ Icc (0 : ℝ) (1/(k : ℝ)),
      C * (k : ℝ) ≤ -BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r)) :
    Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (slope k h 0) - C := by
  let t : ℝ := 1/(k : ℝ)
  let H : ℝ → ℝ := fun r => Real.log (slope k h r) + (C*(k : ℝ))*r
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < t := one_div_pos.2 hk0
  have ht1 : t < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show 1 < k by omega))
  have hmem : ∀ r ∈ Icc 0 t, r ∈ Ioo (-1 : ℝ) 1 := by
    intro r hr
    exact ⟨by linarith [hr.1], hr.2.trans_lt ht1⟩
  have hd : ∀ r ∈ Icc 0 t, HasDerivAt H
      (BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r)+C*(k : ℝ)) r := by
    intro r hr
    simpa only [mul_one, id_eq] using (log_slope_hasDerivAt (by omega) hh (hmem r hr).1 (hmem r hr).2).add
      ((hasDerivAt_id r).const_mul (C*(k : ℝ)))
  have hanti : AntitoneOn H (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro r hr
      exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hd r hr').deriv]
      have hb := hdecay r hr'
      linarith
  have hv := hanti ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
  change Real.log (slope k h t) + C*(k : ℝ)*t ≤ Real.log (slope k h 0) + C*(k : ℝ)*0 at hv
  have he : C*(k : ℝ)*t = C := by dsimp [t]; field_simp [hk0.ne']
  rw [he, mul_zero, add_zero] at hv
  exact (le_sub_iff_add_le).2 hv

/-- Sharp uniform logarithmic decay, for both constant regimes. -/
theorem refined_log_decay {k h : ℕ} (hk : 6 ≤ k) (hh0 : 1 ≤ h) (hh : h ≤ k-2)
    (c : ℝ) (hc : c = 7/6 ∨ (14 ≤ k ∧ c = 3/2)) :
    Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (slope k h 0) -
      c * (1-Real.sqrt (1-((h : ℝ)/(k : ℝ))^2)) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkc : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  apply refined_integrate_log_decay (by omega) hh
  intro r hr
  have hr1 : r < 1 := hr.2.trans_lt ((div_lt_one hk0).2 (by linarith))
  have hrlo : -1 < r := by linarith [hr.1]
  have hm := refined_mean_lower_positive (by omega : 4 ≤ k) hh0 hh hr.1 hr1
  have hc0 : 0 ≤ c := by rcases hc with hc|⟨_,hc⟩ <;> rw [hc] <;> norm_num
  have hcoef : c*(k : ℝ) ≤ (2*(k : ℝ)-1/2)/(1+r)-1/mean k h r := by
    rcases hc with hc|⟨hk14,hc⟩
    · rw [hc]; exact refined_coefficient_six hkc hr.1 hr.2 hm
    · rw [hc]; exact refined_coefficient_fourteen (by exact_mod_cast hk14) hr.1 hr.2 hm
  have hd := refined_scalar_decay hk0 (Nat.cast_nonneg h)
    (by exact_mod_cast (show h ≤ k by omega)) hr.1 hr1
    (mean_pos (by omega) hrlo hr1) (mean_le_one (by omega) (by omega) hrlo hr1)
    (meanPrime_pos (by omega) hh0 (by omega) hrlo hr1).le
    (meanPrime_deficit_bound (by omega) hh0 hh hrlo hr1) hc0 hcoef
  convert hd using 1 <;> ring

end
end BLN.Analytic
