import BLN.UniformRefinement.Algebra
import BLN.SmallInitialGap
import Mathlib.Tactic

/-!
# Improved initial-integral comparison
Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
The Riccati lower barrier itself is still a premise of the last theorem.
The probabilistic exponential-moment calculation in the paper can be replaced
by the project's already-proved `initial_comparison_from_slope_bounds`.
-/
namespace BLN.Analytic
noncomputable section
open Set Filter
open scoped Topology

/-- The sharp right-angle Gamma estimate at moderate imbalance. -/
theorem refined_moderate_log_zero {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : (h : ℝ)/(k : ℝ) ≤ 1/2) :
    Real.log (slope k h 0) ≤ (16/693)*((h : ℝ)/(k : ℝ))^2 := by
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hhR : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hhK : (h : ℝ) ≤ (k : ℝ)-2 := by
    have htmp : (h : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast (show h+2 ≤ k by omega)
    linarith
  have hhM : (h : ℝ) ≤ (k : ℝ)/2 := by
    have hv := (div_le_iff₀ hk0).1 hm
    linarith only [hv]
  have hb : 7*(k : ℝ)/8 ≤ (k : ℝ)-1/2 := by linarith
  have hb2 : 33*(k : ℝ)^2/64 ≤ ((k : ℝ)-1/2)^2-(h : ℝ)^2 := by
    have hs1 := (sq_le_sq₀ (by positivity : 0 ≤ 7*(k : ℝ)/8)
      (by linarith : 0 ≤ (k : ℝ)-1/2)).2 hb
    have hs2 := (sq_le_sq₀ hhR (by positivity : 0 ≤ (k : ℝ)/2)).2 hhM
    nlinarith only [hs1,hs2]
  have hd : 0 < 24*((k : ℝ)-1/2)*(((k : ℝ)-1/2)^2-(h : ℝ)^2) := by
    have hpos : 0 < ((k : ℝ)-1/2)^2-(h : ℝ)^2 := by nlinarith [sq_pos_of_pos hk0]
    have hk12 : 0 < (k : ℝ)-1/2 := by linarith
    exact mul_pos (mul_pos (by norm_num) hk12) hpos
  have hprod := mul_le_mul hb hb2 (by positivity : 0 ≤ 33*(k : ℝ)^2/64)
    (by linarith : 0 ≤ (k : ℝ)-1/2)
  have hden : 693*(k : ℝ)^2/16 ≤ 24*((k : ℝ)-1/2)*(((k : ℝ)-1/2)^2-(h : ℝ)^2) := by
    have h3 := mul_nonneg (sq_nonneg (k : ℝ)) (show 0 ≤ (k : ℝ)-4 by linarith)
    nlinarith only [hprod,h3]
  rw [log_slope_at_zero_eq_gamma (by omega : 2 ≤ k) (by omega : h ≤ k-1)]
  calc
    _ ≤ (h : ℝ)^2/(24*((k : ℝ)-1/2)*(((k : ℝ)-1/2)^2-(h : ℝ)^2)) :=
      BLN.rightAngleGammaLogSlope_bound hkR hhR hhK
    _ ≤ (h : ℝ)^2/(693*(k : ℝ)^2/16) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = _ := by rw [div_pow]; ring

theorem refined_moderate_slope_zero {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : (h : ℝ)/(k : ℝ) ≤ 1/2) :
    slope k h 0 ≤ 1+((h : ℝ)/(k : ℝ))^2/40 := by
  let u := ((h : ℝ)/(k : ℝ))^2
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu4 : u ≤ 1/4 := by
    have hx := (sq_le_sq₀ (div_nonneg (Nat.cast_nonneg h) hk0.le)
      (by norm_num : (0 : ℝ) ≤ 1/2)).2 hm
    calc u = ((h : ℝ)/(k : ℝ))^2 := rfl
      _ ≤ (1/2)^2 := hx
      _ = 1/4 := by norm_num
  have hp : 0 < 1+u/40 := by linarith
  have hl : (16/693)*u ≤ 1-(1+u/40)⁻¹ := by
    have he : 1-(1+u/40)⁻¹ = u/(40+u) := by field_simp [hp.ne']
    rw [he]
    apply (le_div_iff₀ (by linarith : 0 < 40+u)).2
    have hmul := mul_nonneg hu0 (show 0 ≤ 693-16*(40+u) by linarith)
    nlinarith only [hmul]
  apply (Real.log_le_log_iff (slope_pos (by omega) (by omega) (by norm_num) (by norm_num)) hp).1
  exact (refined_moderate_log_zero hk hh0 hh hm).trans
    (hl.trans (Real.one_sub_inv_le_log_of_pos hp))

/-- Improved scalar loss if the Riccati normalized-deficit estimate holds. -/
def refinedSlopeLoss (k h : ℝ) : ℝ :=
  (2*k-1/2)*h^2/(2*((k-1/2)^2-h^2))

theorem refined_log_loss_of_deficit {k h r m : ℝ}
    (hk : 4 ≤ k) (hh : 0 ≤ h) (hhk : h ≤ k-2)
    (hrlo : -1 < r) (hrhi : r < 1) (hm : 0 < m)
    (hdef : (1-m)^2/((1-r)^2*m) ≤ h^2/((k-1/2)^2-h^2)) :
    -refinedSlopeLoss k h ≤ BLN.slopeLogExpression k h r m := by
  have hv : 0 < 1-r := by linarith
  have hc := BLN.slope_scalar_positive hrlo hrhi
  have hq := Q_pos (x := m) hrlo hrhi
  have hC : 0 < 2*k-1/2 := by linarith
  have hden : 0 < (k-1/2)^2-h^2 := by
    have h := mul_pos (show 0 < k-1/2-h by linarith) (show 0 < k-1/2+h by linarith)
    nlinarith only [h]
  have hQlower : 2*(1-r)*m ≤ Q r m := by unfold Q; nlinarith [sq_nonneg (1-m)]
  have hb : (1-m)^2/((1-r)*Q r m) ≤ (1/2)*(h^2/((k-1/2)^2-h^2)) := by
    calc
      _ ≤ (1-m)^2/((1-r)*(2*(1-r)*m)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hQlower hv.le)
      _ = (1/2)*((1-m)^2/((1-r)^2*m)) := by
        rw [show (1-r)*(2*(1-r)*m) = 2*((1-r)^2*m) by ring]
        generalize (1-r)^2*m = B
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdef (by norm_num)
  have hid := BLN.slope_log_identity (k := k) (h := h) hc.ne' hv.ne' hm.ne' hq.ne'
  change (1-r^2)*m*Q r m*BLN.slopeLogExpression k h r m = _ at hid
  have hscale := mul_pos (mul_pos hc hm) hq
  have hlow : -((2*k-1/2)*(1-m)^2/((1-r)*Q r m)) ≤ BLN.slopeLogExpression k h r m := by
    apply (mul_le_mul_left hscale).1
    have he : (1-r^2)*m*Q r m*(-((2*k-1/2)*(1-m)^2/((1-r)*Q r m))) =
        -(2*k-1/2)*(1+r)*m*(1-m)^2 := by field_simp [hv.ne',hq.ne']; ring
    rw [he]
    nlinarith only [hid,sq_nonneg ((1-r^2)*BLN.slopeRiccati k h r m)]
  have hbound := mul_le_mul_of_nonneg_left hb hC.le
  unfold refinedSlopeLoss
  apply le_trans _ hlow
  have e1 : (2*k-1/2)*h^2/(2*((k-1/2)^2-h^2)) = (2*k-1/2)*(1/2*(h^2/((k-1/2)^2-h^2))) := by
    generalize (k-1/2)^2-h^2 = D
    ring
  have e2 : (2*k-1/2)*(1-m)^2/((1-r)*Q r m) = (2*k-1/2)*((1-m)^2/((1-r)*Q r m)) := by
    ring
  rw [e1, e2]
  linarith

/-- The already proved hazard comparison now reduces the entire initial-gap
step to the normalized-deficit bound and elementary scalar arithmetic. -/
theorem refined_initial_comparison_of_deficit {k h : ℕ} (hk : 4 ≤ k)
    (hh : h ≤ k-2)
    (hdef : ∀ r ∈ Ioc (-1 : ℝ) 0,
      (1-mean k h r)^2/((1-r)^2*mean k h r) ≤
      (h : ℝ)^2/(((k : ℝ)-1/2)^2-(h : ℝ)^2)) :
    (1-refinedSlopeLoss (k : ℝ) (h : ℝ)/(2*(k : ℝ)-1))*obstruction k h 0 ≤
      slope k h 0*obstruction k 0 0 := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hhR : (h : ℝ) ≤ (k : ℝ)-2 := by
    have ht : (h : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast (show h+2 ≤ k by omega)
    linarith
  apply BLN.initial_comparison_from_slope_bounds
    (F := obstruction k h) (G := obstruction k 0) (rho := slope k h)
    (Gprime := obstructionDerivative k 0)
    (rhoprime := fun r => slope k h r*BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r))
  · linarith
  · unfold refinedSlopeLoss
    have hp : 0 < ((k : ℝ)-1/2)^2-(h : ℝ)^2 := by
      nlinarith [mul_pos (show 0 < (k : ℝ)-1/2-(h : ℝ) by linarith)
        (show 0 < (k : ℝ)-1/2+(h : ℝ) by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  · intro r hr; exact obstruction_hasDerivAt_slope (by omega) hh hr.1 (by linarith [hr.2])
  · intro r hr; exact obstruction_hasDerivAt (by omega) (by omega) hr.1 (by linarith [hr.2])
  · intro r hr; exact slope_hasDerivAt (by omega) hh hr.1 (by linarith [hr.2])
  · intro r hr; exact obstruction_nonneg (by omega) (by omega) hr.1 (by linarith [hr.2])
  · intro r hr; exact (slope_pos (by omega) (by omega) hr.1 (by linarith [hr.2])).le
  · intro r hr
    have hl := refined_log_loss_of_deficit hkR (Nat.cast_nonneg h) hhR hr.1
      (by linarith [hr.2]) (mean_pos (by omega) hr.1 (by linarith [hr.2])) (hdef r hr)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hl
      (slope_pos (k := k) (h := h) (by omega) (by omega) hr.1 (by linarith [hr.2])).le
  · intro r hr; exact centered_obstruction_le_derivative (by omega) hr.1 hr.2
  · exact obstruction_tendsto_zero_at_left (by omega) (by omega)
  · exact slope_mul_centered_tendsto_zero_at_left (by omega) (by omega)

end
end BLN.Analytic
