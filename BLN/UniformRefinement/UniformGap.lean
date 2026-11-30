import BLN.UniformRefinement.CenteredBounds
import BLN.LargeInitialGap

/-!
# A uniform initial gap without a finite dimension table

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). Transport contraction and the centered estimates are
combined with a rational chord on [1/2, 3/4] and two elementary bounds on
[3/4, 1]. The constants and the chord factorization have an independent
exact scalar audit. No dimension-check theorem is used.
-/
namespace BLN.Analytic
noncomputable section

/-- Scale the right-angle contraction bound by the square root of the
original dimension. This is used only for physical endpoint indices. -/
theorem refined_right_angle_scaled {k h : ℕ} (hk : 2 ≤ k)
    (hh : h ≤ k-2) (hp : h%2 = k%2) {v : ℝ} (hv : 0 < v)
    (hscale : (k : ℝ) ≤ v^2*(18*((k-h : ℕ) : ℝ))) :
    obstruction k h 0*Real.sqrt (k : ℝ) < v := by
  let m : ℕ := k-h
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < Real.sqrt (18*(m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hH := (obstruction_at_zero_le_smaller_center hk hh hp).trans_lt (refined_a_upper hm)
  have hpH : obstruction k h 0*Real.sqrt (18*(m : ℝ)) < 1 :=
    (lt_div_iff₀ hs).1 hH
  have hr : Real.sqrt (k : ℝ) ≤ v*Real.sqrt (18*(m : ℝ)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hv.le hs.le)).1
    rw [Real.sq_sqrt (Nat.cast_nonneg k),mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 18*(m : ℝ))]
    exact hscale
  have hpos := (obstruction_pos (k := k) (h := h) (by omega) (r := 0)
    (by norm_num) (by norm_num)).le
  calc
    _ ≤ obstruction k h 0*(v*Real.sqrt (18*(m : ℝ))) := mul_le_mul_of_nonneg_left hr hpos
    _ = v*(obstruction k h 0*Real.sqrt (18*(m : ℝ))) := by ring
    _ < v*1 := mul_lt_mul_of_pos_left hpH hv
    _ = v := mul_one _

/-- The rational chord used in the intermediate-imbalance range. -/
theorem refinement_chord {x : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 3/4) :
    1 ≤ (1-x)*(7*x/3+1/4)^2 := by
  have hpoly : 0 ≤ 196*x^2-7*x-45 := by
    calc
      _ = 196*(x-1/2)^2+189*(x-1/2)+1/2 := by ring
      _ ≥ 0 := by nlinarith [sq_nonneg (x-1/2)]
  have hp := mul_nonneg (sub_nonneg.mpr hx') hpoly
  have he : (1-x)*(7*x/3+1/4)^2-1 =
      (3/4-x)*(196*x^2-7*x-45)/36 := by ring
  linarith only [he,div_nonneg hp (by norm_num : (0 : ℝ) ≤ 36)]

theorem refinement_chord_margin {x : ℝ} (hx : 1/2 ≤ x) :
    (17/72 : ℝ)*(7*x/3+1/4)-3/16 < (37/60)*x^2 := by
  have he : (37/60 : ℝ)*x^2-((17/72)*(7*x/3+1/4)-3/16) =
      (37/60)*(x-1/2)^2+(71/1080)*(x-1/2)+31/4320 := by ring
  have hp : 0 ≤ (71/1080 : ℝ)*(x-1/2) := mul_nonneg (by norm_num) (sub_nonneg.mpr hx)
  nlinarith only [he,hp,sq_nonneg (x-1/2)]

/-- Initial-gap estimate for every physical split in dimension k >= 14.
The proof is grouped by real imbalance, not by a finite list of splits. -/
theorem refined_large_initial_gap {k h : ℕ} (hk : 14 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hp : h%2 = k%2) :
    obstruction k h 0-obstruction k 0 0 < ((h : ℝ)/(k : ℝ))^2/6 := by
  let K : ℝ := k
  let x : ℝ := (h : ℝ)/K
  let a := obstruction k 0 0
  let H := obstruction k h 0
  let z := Real.sqrt K
  have hkR : 14 ≤ K := by simp only [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have hx0 : 0 < x := div_pos (by exact_mod_cast (show 0 < h by omega)) hk0
  have hz0 : 0 < z := Real.sqrt_pos.2 hk0
  have hzsq : z^2 = K := Real.sq_sqrt hk0.le
  have hxsq : 0 < x^2 := sq_pos_of_pos hx0
  have hH : H < 1/8 := obstruction_at_zero_lt_eighth (by omega) hh hp
  have ha0 : 0 < a := obstruction_pos (by omega) (by norm_num) (by norm_num)
  have ha : 3/16 < a*z := by
    have h := (div_lt_iff₀ (show 0 < 16*z by positivity)).1 (refined_a_lower (by omega : 4 ≤ k))
    linarith only [h]
  change H-a < x^2/6
  by_cases hm : 2*h ≤ k
  · have hgap := refined_moderate_initial_gap (by omega : 4 ≤ k) hh0 hh hm
    change H-a ≤ (3277/2280)*a*x^2 at hgap
    have haut := refined_a_four (by omega : 4 ≤ k)
    change a < 17/160 at haut
    have hmul := mul_lt_mul_of_pos_right haut hxsq
    linarith only [hgap,hmul,hxsq]
  have hx : 1/2 ≤ x := by
    apply (le_div_iff₀ hk0).2
    have h : K < 2*(h : ℝ) := by simp only [K]; exact_mod_cast (show k < 2*h by omega)
    linarith
  have hmR : ((k-h : ℕ) : ℝ) = K*(1-x) := by
    rw [Nat.cast_sub (by omega : h ≤ k)]
    dsimp [x,K]; field_simp [hk0.ne']
  by_cases hx' : x ≤ 3/4
  · let L : ℝ := 7*x/3+1/4
    let v : ℝ := (17/72)*L
    have hL : 0 < L := by dsimp [L]; linarith
    have hv : 0 < v := by dsimp [v]; positivity
    have hc : 1 ≤ (1-x)*L^2 := refinement_chord hx hx'
    have hscale : K ≤ v^2*(18*((k-h : ℕ) : ℝ)) := by
      have hp := mul_le_mul_of_nonneg_left hc (show 0 ≤ 18*(17/72 : ℝ)^2*K by positivity)
      rw [hmR]
      dsimp [v]
      nlinarith only [hp,hk0.le]
    have hupper := refined_right_angle_scaled (by omega : 2 ≤ k) hh hp hv hscale
    change H*z < v at hupper
    have hmargin : v-3/16 < (37/60)*x^2 := refinement_chord_margin hx
    have hz : (37/10 : ℝ) ≤ z := Real.le_sqrt_of_sq_le (by linarith : (37/10 : ℝ)^2 ≤ K)
    have hmul := mul_le_mul_of_nonneg_right hz hxsq.le
    apply (mul_lt_mul_right hz0).1
    nlinarith only [hupper,ha,hmargin,hmul]
  have hx3 : (3/4 : ℝ) ≤ x := le_of_lt (lt_of_not_ge hx')
  have hu3 : (9/16 : ℝ) ≤ x^2 := by
    have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3/4) hx0.le).2 hx3
    norm_num at h ⊢; exact h
  by_cases hx7 : x ≤ 7/8
  · by_cases hk36 : k ≤ 36
    · have hk36R : K ≤ 36 := by simp only [K]; exact_mod_cast hk36
      have hz : z ≤ 6 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith [hk36R]⟩
      have hm := mul_le_mul_of_nonneg_left hz ha0.le
      linarith only [ha,hm,hH,hu3]
    · have hk36R : (36 : ℝ) ≤ K := by simp only [K]; exact_mod_cast (show 36 ≤ k by omega)
      have hz : (6 : ℝ) ≤ z := Real.le_sqrt_of_sq_le (by linarith [hk36R])
      have hscale : K ≤ (2/3 : ℝ)^2*(18*((k-h : ℕ) : ℝ)) := by
        rw [hmR]
        have h := mul_nonneg hk0.le (show 0 ≤ 7-8*x by linarith)
        nlinarith only [h]
      have hupper := refined_right_angle_scaled (by omega : 2 ≤ k) hh hp (by norm_num : (0 : ℝ) < 2/3) hscale
      change H*z < 2/3 at hupper
      have hmul := mul_le_mul_of_nonneg_right hz hxsq.le
      apply (mul_lt_mul_right hz0).1
      nlinarith only [hupper,ha,hmul,hu3]
  · have hu7 : (49/64 : ℝ) ≤ x^2 := by
      have h := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 7/8) hx0.le).2 (le_of_lt (lt_of_not_ge hx7))
      norm_num at h ⊢; exact h
    linarith only [hH,ha0,hu7]

end
end BLN.Analytic
