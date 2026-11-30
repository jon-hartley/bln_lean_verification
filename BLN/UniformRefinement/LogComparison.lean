import BLN.UniformRefinement.SharperSlope
import Mathlib.Tactic

/-!
# Elementary logarithm barriers for the improved slope bounds
Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
The comparison is performed in the square-root variable z rather than u.
-/
namespace BLN.UniformRefinement
noncomputable section
open Set

def logGap (a b c z : ℝ) : ℝ :=
  Real.log (b*z^2+(1-b)) - a*(1-z^2) + c*(1-z)

theorem logGap_hasDerivAt (a b c z : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasDerivAt (logGap a b c)
      ((2*b*z+(2*a*z-c)*(b*z^2+(1-b)))/(b*z^2+(1-b))) z := by
  have hp : 0 < b*z^2+(1-b) := by nlinarith [mul_nonneg hb0 (sq_nonneg z)]
  have hlog := (((hasDerivAt_pow 2 z).const_mul b).add_const (1-b)).log hp.ne'
  have hquad := ((hasDerivAt_pow 2 z).const_sub 1).const_mul a
  have hlin := ((hasDerivAt_id z).const_sub 1).const_mul c
  convert (hlog.sub hquad).add hlin using 1
  simp only [pow_one, Nat.cast_ofNat, id_eq]
  field_simp [hp.ne']
  ring

/-- A negative cubic numerator implies the desired logarithmic bound. -/
theorem log_barrier {a b c z zmin : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hzlo : zmin ≤ z) (hzhi : z ≤ 1)
    (hpoly : ∀ w ∈ Icc zmin 1, 2*b*w+(2*a*w-c)*(b*w^2+(1-b)) ≤ 0) :
    a*(1-z^2)-c*(1-z) ≤ Real.log (b*z^2+(1-b)) := by
  have hanti : AntitoneOn (logGap a b c) (Icc zmin 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc zmin 1)
    · intro w hw; exact (logGap_hasDerivAt a b c w hb0 hb1).continuousAt.continuousWithinAt
    · intro w hw; exact (logGap_hasDerivAt a b c w hb0 hb1).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [(logGap_hasDerivAt a b c w hb0 hb1).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hpoly w (interior_subset hw))
        (by nlinarith [mul_nonneg hb0 (sq_nonneg w)])
  have h := hanti ⟨hzlo,hzhi⟩ ⟨hzlo.trans hzhi,le_rfl⟩ hzhi
  have h1 : logGap a b c 1 = 0 := by
    unfold logGap
    rw [one_pow, mul_one, show b+(1-b)=1 by ring, Real.log_one]
    ring
  rw [h1] at h
  unfold logGap at h
  linarith

theorem six_log_barrier {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u/32-(7/6)*(1-Real.sqrt (1-u)) ≤ Real.log (1-11*u/20) := by
  let z := Real.sqrt (1-u)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz1 : z ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hz2 : z^2 = 1-u := Real.sq_sqrt (by linarith)
  have h := log_barrier (a := 1/32) (b := 11/20) (c := 7/6)
    (zmin := 0) (z := z) (by norm_num) (by norm_num) hz0 hz1 (by
      intro w hw
      have hq : 0 < 504-1083*w+583*w^2 := by
        nlinarith only [sq_nonneg (1166*w-1083)]
      have h3 := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw.2)
      nlinarith only [hq,h3])
  rw [hz2] at h
  have ha : (11/20 : ℝ)*(1-u)+(1-11/20) = 1-11*u/20 := by ring
  rw [ha] at h
  linarith only [h]

theorem fourteen_log_barrier {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u/32-(3/2)*(1-Real.sqrt (1-u)) ≤ Real.log (1-2*u/3) := by
  let z := Real.sqrt (1-u)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz1 : z ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hz2 : z^2 = 1-u := Real.sq_sqrt (by linarith)
  have h := log_barrier (a := 1/32) (b := 2/3) (c := 3/2)
    (zmin := 0) (z := z) (by norm_num) (by norm_num) hz0 hz1 (by
      intro w hw
      have hq : 0 < 24-65*w+46*w^2 := by
        nlinarith only [sq_nonneg (92*w-65)]
      have h3 := mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw.2)
      nlinarith only [hq,h3])
  rw [hz2] at h
  have ha : (2/3 : ℝ)*(1-u)+(1-2/3) = 1-2*u/3 := by ring
  rw [ha] at h
  linarith only [h]

/-- Scalar logarithmic comparison for the moderate-imbalance bound at k≥4. -/
theorem moderate_log_barrier {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 1/4) :
    u/40-(31/24)*(1-Real.sqrt (1-15*u/16)) ≤ Real.log (1-4*u/7) := by
  let z := Real.sqrt (1-15*u/16)
  have hz0 : 7/8 ≤ z := Real.le_sqrt_of_sq_le (by nlinarith only [hu4])
  have hz1 : z ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hz2 : z^2 = 1-15*u/16 := Real.sq_sqrt (by linarith)
  have h := log_barrier (a := 2/75) (b := 64/105) (c := 31/24)
    (zmin := 7/8) (z := z) (by norm_num) (by norm_num) hz0 hz1 (by
      intro w hw
      -- P(w) = 30 + 3984*(w-7/8) + 44224*(w-7/8)^2 - 2048*(w-7/8)^3.
      -- Factor the last two terms; w-7/8 lies in [0,1/8].
      have hd : 0 ≤ w-7/8 := sub_nonneg.mpr hw.1
      have hf : 0 ≤ 44224-2048*(w-7/8) := by linarith [hw.2]
      have hp := mul_nonneg (sq_nonneg (w-7/8)) hf
      nlinarith only [hd,hp])
  rw [hz2] at h
  have ha : (64/105 : ℝ)*(1-15*u/16)+(1-64/105) = 1-4*u/7 := by ring
  rw [ha] at h
  linarith only [h]

end
end BLN.UniformRefinement

namespace BLN.Analytic
noncomputable section

/-- Proposed replacement of the old k≥128 slope bound for k≥6. -/
theorem refined_slope_at_safe_six {k h : ℕ} (hk : 6 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) :
    slope k h (1/(k : ℝ)) ≤ 1-11*((h : ℝ)/(k : ℝ))^2/20 := by
  let x := (h : ℝ)/(k : ℝ)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < 1/(k : ℝ) := one_div_pos.2 hk0
  have ht1 : 1/(k : ℝ) < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show 1 < k by omega))
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg h) hk0.le
  have hx1 : x < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show h < k by omega))
  have hx2 : x^2 < 1 := by nlinarith
  have hlog := refined_log_decay hk hh0 hh (7/6) (Or.inl rfl)
  have h0 := log_slope_at_zero_lt (by omega : 4 ≤ k) hh0 hh
  have hb := BLN.UniformRefinement.six_log_barrier (sq_nonneg x) hx2
  have hp : 0 < 1-11*x^2/20 := by linarith
  apply (Real.log_le_log_iff (slope_pos (by omega) (by omega) (by linarith : -1 < 1/(k : ℝ)) ht1) hp).1
  change Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (1-11*x^2/20)
  change Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (slope k h 0)-(7/6)*(1-Real.sqrt (1-x^2)) at hlog
  change Real.log (slope k h 0) < x^2/32 at h0
  linarith only [hlog,h0,hb]

theorem refined_slope_at_safe_fourteen {k h : ℕ} (hk : 14 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) :
    slope k h (1/(k : ℝ)) ≤ 1-2*((h : ℝ)/(k : ℝ))^2/3 := by
  let x := (h : ℝ)/(k : ℝ)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht0 : 0 < 1/(k : ℝ) := one_div_pos.2 hk0
  have ht1 : 1/(k : ℝ) < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show 1 < k by omega))
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg h) hk0.le
  have hx1 : x < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show h < k by omega))
  have hx2 : x^2 < 1 := by nlinarith
  have hlog := refined_log_decay (by omega : 6 ≤ k) hh0 hh (3/2) (Or.inr ⟨hk,rfl⟩)
  have h0 := log_slope_at_zero_lt (by omega : 4 ≤ k) hh0 hh
  have hb := BLN.UniformRefinement.fourteen_log_barrier (sq_nonneg x) hx2
  have hp : 0 < 1-2*x^2/3 := by linarith
  apply (Real.log_le_log_iff (slope_pos (by omega) (by omega) (by linarith : -1 < 1/(k : ℝ)) ht1) hp).1
  change Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (1-2*x^2/3)
  change Real.log (slope k h (1/(k : ℝ))) ≤ Real.log (slope k h 0)-(3/2)*(1-Real.sqrt (1-x^2)) at hlog
  change Real.log (slope k h 0) < x^2/32 at h0
  linarith only [hlog,h0,hb]

end
end BLN.Analytic
