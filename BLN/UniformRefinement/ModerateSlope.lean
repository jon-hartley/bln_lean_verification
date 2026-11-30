import BLN.UniformRefinement.RiccatiBarrier
import BLN.UniformRefinement.SharperSlope
import Mathlib.Tactic

/-!
# Moderate imbalance: an alternative shorter slope proof

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). At r=0, the polynomial barrier gives mean ≥ 1/2
throughout h ≤ k/2. Integrating the affine-in-r slope bound, instead of
freezing it at its worst endpoint, gives both moderate slope estimates.
No square-root or cubic-logarithm barrier is needed for this step.
-/
namespace BLN.UniformRefinement
noncomputable section
open Set

/-- Integrating the simple rational derivative of log(1-y) gives an
explicit second-order lower bound on the whole interval [0,1/6]. -/
theorem log_one_sub_lower {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1/6) :
    -y-3*y^2/5 ≤ Real.log (1-y) := by
  let G : ℝ → ℝ := fun t => Real.log (1-t)+t+3*t^2/5
  have hd : ∀ t ∈ Icc (0 : ℝ) (1/6), HasDerivAt G
      (-1/(1-t)+1+6*t/5) t := by
    intro t ht
    have hden : 0 < 1-t := by linarith [ht.2]
    have hlin : HasDerivAt (fun v : ℝ => 1-v) (-1) t := by
      convert (((hasDerivAt_id t).neg).const_add 1) using 1 <;> simp only [id_eq] <;> ring
    have hl := hlin.log hden.ne'
    have hp := ((hasDerivAt_pow 2 t).const_mul 3).div_const 5
    convert (hl.add (hasDerivAt_id t)).add hp using 1
    norm_num; ring
  have hmono : MonotoneOn G (Icc 0 (1/6)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/6 : ℝ))
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      have hden : 0 < 1-t := by linarith [ht'.2]
      apply (mul_le_mul_left hden).1
      have he : (1-t)*(-1/(1-t)+1+6*t/5) = t*(1-6*t)/5 := by
        field_simp [hden.ne']; ring
      rw [mul_zero,he]
      exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by norm_num)
  have h := hmono (show (0 : ℝ) ∈ Icc 0 (1/6) by norm_num) ⟨hy0,hy⟩ hy0
  have hz : G 0 = 0 := by norm_num [G]
  rw [hz] at h
  dsimp [G] at h
  linarith only [h]

/-- A purely algebraic lower bound on the squared deficit quotient. -/
theorem simple_deficit_lower {x r m : ℝ} (hx : 0 ≤ x)
    (hrlo : -1 < r) (hrhi : r < 1) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hR : x*BLN.Analytic.Q r m ≤ 1-m^2) :
    x^2/2 ≤ (1-m)^2/((1-r)*BLN.Analytic.Q r m) := by
  let Q := BLN.Analytic.Q r m
  have hq : 0 < Q := BLN.Analytic.Q_pos hrlo hrhi
  have hv : 0 < 1-r := by linarith
  have hs := (sq_le_sq₀ (mul_nonneg hx hq.le) (show 0 ≤ 1-m^2 by nlinarith)).2 hR
  change (x*Q)^2 ≤ (1-m^2)^2 at hs
  have hQgeom : (1-r)*(1+m)^2/2 ≤ Q := by
    have he : Q-(1-r)*(1+m)^2/2 = (1+r)*(1-m)^2/2 := by
      dsimp [Q]; unfold BLN.Analytic.Q; ring
    rw [← sub_nonneg,he]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hQgeom (sq_nonneg (1-m))
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1-r)/2 by positivity)
  have h3 : Q*((x^2/2)*((1-r)*Q)) ≤ Q*(1-m)^2 := by
    nlinarith only [h1,h2]
  apply (le_div_iff₀ (mul_pos hv hq)).2
  exact (mul_le_mul_left hq).1 h3

end
end BLN.UniformRefinement

namespace BLN.Analytic
noncomputable section
open Set BLN.UniformRefinement

/-- The negative-parameter barrier at zero is stronger than the Gamma
bound needed here; monotonicity extends it to nonnegative parameters. -/
theorem refined_moderate_mean_half {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : 2*h ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1/2 : ℝ) ≤ mean k h r := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hhR : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hmod : 2*(h : ℝ) ≤ k := by exact_mod_cast hm
  have hb := refined_mean_barrier (k := k) (h := h) (by omega) hh0 hh
    (r := 0) (by norm_num) (by norm_num)
  simp only [Q,zero_mul,mul_zero,sub_zero] at hb
  have hgap : 0 < (k : ℝ)-1/2+(h : ℝ) := by linarith
  have hs : (1/4 : ℝ) ≤ (mean k h 0)^2 := by
    have hsc : ((k : ℝ)-1/2+(h : ℝ))/4 ≤ (k : ℝ)-1/2-(h : ℝ) := by linarith
    apply (mul_le_mul_left hgap).1
    nlinarith only [hb,hsc]
  have hhalf : (1/2 : ℝ) ≤ mean k h 0 := by
    apply (sq_le_sq₀ (by norm_num) (mean_pos (by omega : 0 < k) (by norm_num) (by norm_num)).le).1
    norm_num; exact hs
  exact hhalf.trans ((BLN.PositiveCoefficients.mean_strictMonoOn (by omega : 2 ≤ k) hh0
    (by omega : h ≤ k-1)).monotoneOn ⟨by norm_num,by norm_num⟩ ⟨by linarith,hr1⟩ hr0)

/-- Actual slope loss using the simple deficit bound and the mean half-floor. -/
theorem refined_moderate_log_loss {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : 2*h ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((k : ℝ)-5/4-r)*((h : ℝ)/(k : ℝ))^2 ≤
      -BLN.slopeLogExpression (k : ℝ) (h : ℝ) r (mean k h r) := by
  let K : ℝ := k
  let H : ℝ := h
  let m : ℝ := mean k h r
  let x := H/K
  have hkR : 4 ≤ K := by simp only [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have hhR : 0 ≤ H := Nat.cast_nonneg h
  have hrlo : -1 < r := by linarith
  have hc := BLN.slope_scalar_positive hrlo hr1
  have hq : 0 < Q r m := Q_pos hrlo hr1
  have hm0 : 0 < m := mean_pos (by omega) hrlo hr1
  have hm1 : m ≤ 1 := mean_le_one (by omega) (by omega) hrlo hr1
  have hmhalf : (1/2 : ℝ) ≤ m := refined_moderate_mean_half hk hh0 hh hm hr0 hr1
  have hδ : 0 ≤ BLN.slopeRiccati K H r m := (meanPrime_pos (by omega) hh0 (by omega) hrlo hr1).le
  have hR : x*Q r m ≤ 1-m^2 := by
    have hn := (le_div_iff₀ hc).1 hδ
    change 0*(1-r^2) ≤ (K-H)+2*H*r*m-(K+H)*m^2 at hn
    rw [riccati_deficit_identity] at hn
    dsimp [x]
    calc
      _ = H*Q r m/K := by ring
      _ ≤ _ := (div_le_iff₀ hk0).2 (by nlinarith only [hn])
  have hdef := simple_deficit_lower (div_nonneg hhR hk0.le) hrlo hr1 hm0 hm1 hR
  have hinv : (1+r)/m ≤ 2*(1+r) := by
    apply (div_le_iff₀ hm0).2
    have h := mul_nonneg (show 0 ≤ 1+r by linarith) (show 0 ≤ 2*m-1 by linarith)
    nlinarith only [h]
  have hcoef : 2*(K-5/4-r) ≤ 2*K-1/2-(1+r)/m := by linarith
  have hcoef0 : 0 ≤ 2*(K-5/4-r) := by linarith
  have hbound : (1-r)*BLN.slopeRiccati K H r m ≤ 1-m :=
    meanPrime_deficit_bound (by omega) hh0 hh hrlo hr1
  calc
    _ = 2*(K-5/4-r)*(x^2/2) := by dsimp [K,x,H]; ring
    _ ≤ (2*K-1/2-(1+r)/m)*((1-m)^2/((1-r)*Q r m)) :=
      mul_le_mul hcoef hdef (by positivity) (hcoef0.trans hcoef)
    _ ≤ _ := negative_log_slope_lower hrlo hr1 hm0 hm1 hδ hbound

/-- Integrate the affine-in-r bound exactly; this saves enough margin in
small dimensions to avoid the earlier cubic logarithm comparison. -/
theorem refined_moderate_log_at_safe {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : 2*h ≤ k) :
    Real.log (slope k h (1/(k : ℝ))) ≤
      -((39/40 : ℝ)-5/(4*(k : ℝ))-1/(2*(k : ℝ)^2))*((h : ℝ)/(k : ℝ))^2 := by
  let K : ℝ := k
  let t := 1/K
  let u : ℝ := ((h : ℝ)/K)^2
  let G : ℝ → ℝ := fun r => Real.log (slope k h r)+u*((K-5/4)*r-r^2/2)
  have hkR : 4 ≤ K := by simp only [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have ht0 : 0 < t := one_div_pos.2 hk0
  have ht1 : t < 1 := (div_lt_one hk0).2 (by linarith)
  have hd : ∀ r ∈ Icc 0 t, HasDerivAt G
      (BLN.slopeLogExpression K (h : ℝ) r (mean k h r)+u*(K-5/4-r)) r := by
    intro r hr
    have hlog := log_slope_hasDerivAt (by omega : 2 ≤ k) hh (show -1 < r by linarith [hr.1])
      (hr.2.trans_lt ht1)
    have hpoly := ((((hasDerivAt_id r).const_mul (K-5/4)).sub
      ((hasDerivAt_pow 2 r).div_const 2))).const_mul u
    convert hlog.add hpoly using 1
    simp only [pow_one,Nat.cast_ofNat,id_eq]; ring
  have hanti : AntitoneOn G (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · intro r hr; exact (hd r hr).continuousAt.continuousWithinAt
    · intro r hr; exact (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hd r hr').deriv]
      have hs := refined_moderate_log_loss hk hh0 hh hm hr'.1 (hr'.2.trans_lt ht1)
      change (K-5/4-r)*u ≤ -BLN.slopeLogExpression K (h : ℝ) r (mean k h r) at hs
      linarith only [hs]
  have hval := hanti ⟨le_rfl,ht0.le⟩ ⟨ht0.le,le_rfl⟩ ht0.le
  change Real.log (slope k h t)+u*((K-5/4)*t-t^2/2) ≤
    Real.log (slope k h 0)+u*((K-5/4)*0-0^2/2) at hval
  have hmod : 2*(h : ℝ) ≤ K := by simp only [K]; exact_mod_cast hm
  have hm' : (h : ℝ)/K ≤ 1/2 := (div_le_iff₀ hk0).2 (by linarith)
  have h0 := refined_moderate_log_zero hk hh0 hh hm'
  change Real.log (slope k h 0) ≤ (16/693)*u at h0
  have he : (K-5/4)*t-t^2/2 = 1-5/(4*K)-1/(2*K^2) := by
    dsimp [t]; field_simp [hk0.ne']; ring
  rw [he] at hval
  have hu : 0 ≤ u := sq_nonneg _
  change Real.log (slope k h t) ≤ -(39/40-5/(4*K)-1/(2*K^2))*u
  nlinarith only [hval,h0,hu]

/-- Both needed moderate bounds follow from a single polynomial/log step. -/
theorem refined_moderate_slope_bounds {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h)
    (hh : h ≤ k-2) (hm : 2*h ≤ k) :
    slope k h (1/(k : ℝ)) ≤ 1-4*((h : ℝ)/(k : ℝ))^2/7 ∧
    (7 ≤ k → slope k h (1/(k : ℝ)) ≤ 1-11*((h : ℝ)/(k : ℝ))^2/18) := by
  let K : ℝ := k
  let e := 1/K
  let u := ((h : ℝ)/K)^2
  have hkR : 4 ≤ K := by simp only [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have he0 : 0 < e := one_div_pos.2 hk0
  have he4 : e ≤ 1/4 := (div_le_iff₀ hk0).2 (by linarith)
  have he2 : e^2 ≤ 1/16 := by nlinarith [mul_nonneg he0.le (sub_nonneg.mpr he4)]
  have hmR : 2*(h : ℝ) ≤ K := by simp only [K]; exact_mod_cast hm
  have hx : (h : ℝ)/K ≤ 1/2 := (div_le_iff₀ hk0).2 (by linarith)
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu4 : u ≤ 1/4 := by
    have hs := (sq_le_sq₀ (div_nonneg (Nat.cast_nonneg h) hk0.le)
      (by norm_num : (0 : ℝ) ≤ 1/2)).2 hx
    calc u = ((h : ℝ)/K)^2 := rfl
      _ ≤ (1/2)^2 := hs
      _ = 1/4 := by norm_num
  have hlog := refined_moderate_log_at_safe hk hh0 hh hm
  have heq : (39/40 : ℝ)-5/(4*K)-1/(2*K^2) = 39/40-5*e/4-e^2/2 := by
    dsimp [e]; field_simp [hk0.ne']; ring
  change Real.log (slope k h e) ≤ -(39/40-5/(4*K)-1/(2*K^2))*u at hlog
  rw [heq] at hlog
  have hpos := slope_pos (k := k) (h := h) (by omega) (by omega)
    (show -1 < e by linarith) (show e < 1 by linarith)
  constructor
  · change slope k h e ≤ 1-4*u/7
    have hl := log_one_sub_lower (y := 4*u/7) (by positivity) (by linarith)
    have hc : (101/160 : ℝ) ≤ 39/40-5*e/4-e^2/2 := by linarith
    have hp := mul_le_mul_of_nonneg_right hc hu0
    have hquad := mul_nonneg hu0 (show 0 ≤ 1/4-u by linarith)
    apply (Real.log_le_log_iff hpos (show 0 < 1-4*u/7 by linarith)).1
    nlinarith only [hp,hquad,hlog,hl,hu0]
  · intro hk7
    change slope k h e ≤ 1-11*u/18
    have hk7R : 7 ≤ K := by simp only [K]; exact_mod_cast hk7
    have he7 : e ≤ 1/7 := (div_le_iff₀ hk0).2 (by linarith)
    have he72 : e^2 ≤ 1/49 := by nlinarith [mul_nonneg he0.le (sub_nonneg.mpr he7)]
    have hc : (3/4 : ℝ) ≤ 39/40-5*e/4-e^2/2 := by linarith
    have hp := mul_le_mul_of_nonneg_right hc hu0
    have hl := log_one_sub_lower (y := 11*u/18) (by positivity) (by linarith)
    have hquad := mul_nonneg hu0 (show 0 ≤ 1/4-u by linarith)
    apply (Real.log_le_log_iff hpos (show 0 < 1-11*u/18 by linarith)).1
    nlinarith only [hp,hquad,hlog,hl,hu0]

end
end BLN.Analytic
