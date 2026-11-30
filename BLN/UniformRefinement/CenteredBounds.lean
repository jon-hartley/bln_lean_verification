import BLN.CenteredThird
import BLN.UniformRefinement.RiccatiBarrier
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Centered reference: elementary upper and lower bounds

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). The primitive comparison is proved by differentiation,
not a certificate for a dimension range. The only fixed-index evaluations
below are elementary centered base values at k=4,6,7.
-/
namespace BLN.Analytic
noncomputable section
open Set MeasureTheory

private def primitiveMajorant (k : ℕ) (z : ℝ) : ℝ :=
  (z^2-1)^k/(2*(k : ℝ)*z)

def primitiveD (k : ℕ) (z : ℝ) : ℝ := 1-(z^2-1)/(2*(k : ℝ)*z^2)

private theorem primitiveMajorant_hasDerivAt {k : ℕ} (hk : 0 < k) {z : ℝ}
    (hz : 0 < z) : HasDerivAt (primitiveMajorant k)
      ((z^2-1)^(k-1)*primitiveD k z) z := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := ((((hasDerivAt_pow 2 z).sub_const 1).pow k)).div
    ((hasDerivAt_id z).const_mul (2*(k : ℝ))) (by positivity : 2*(k : ℝ)*z ≠ 0)
  convert h using 1
  simp only [primitiveD,Nat.cast_ofNat,pow_one,id_eq]
  have hpow : (z^2-1)^k = (z^2-1)^(k-1)*(z^2-1) := by
    calc
      _ = (z^2-1)^((k-1)+1) := by rw [show k-1+1=k by omega]
      _ = _ := pow_succ _ _
  rw [hpow]
  field_simp [hk0.ne',hz.ne']
  ring

/-- The strengthened integration-by-parts bound from the written proof. -/
theorem insidePrimitive_refined_upper {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 1 ≤ z) :
    2*(k : ℝ)*z*primitiveD k z*insidePrimitive k z ≤ (z^2-1)^k := by
  let G : ℝ → ℝ := fun t => primitiveMajorant k t-primitiveD k z*insidePrimitive k t
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz0 : 0 < z := by linarith
  have hd : ∀ t ∈ Icc (1 : ℝ) z, HasDerivAt G
      ((t^2-1)^(k-1)*(primitiveD k t-primitiveD k z)) t := by
    intro t ht
    convert (primitiveMajorant_hasDerivAt hk (show 0 < t by linarith [ht.1])).sub
      ((insidePrimitive_hasDerivAt k t).const_mul (primitiveD k z)) using 1 <;> ring
  have hmono : MonotoneOn G (Icc 1 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 z)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hd t ht').deriv]
      apply mul_nonneg (pow_nonneg (by nlinarith [ht'.1]) _)
      apply sub_nonneg.mpr
      unfold primitiveD
      have ht0 : 0 < t := by linarith [ht'.1]
      have hs : t^2 ≤ z^2 := (sq_le_sq₀ ht0.le hz0.le).2 ht'.2
      have hfrac : (t^2-1)/(2*(k : ℝ)*t^2) ≤ (z^2-1)/(2*(k : ℝ)*z^2) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(k : ℝ) by positivity)
        nlinarith only [hmul]
      linarith
  have h := hmono ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  have hzero : G 1 = 0 := by
    simp [G,primitiveMajorant,insidePrimitive,zero_pow (Nat.ne_of_gt hk)]
  rw [hzero] at h
  change 0 ≤ (z^2-1)^k/(2*(k : ℝ)*z)-primitiveD k z*insidePrimitive k z at h
  have hh := (le_div_iff₀ (show 0 < 2*(k : ℝ)*z by positivity)).1 (sub_nonneg.mp h)
  nlinarith only [hh]

/-- Gamma lower normalization, restated without the private lemma in the
older CenteredEstimates module. -/
theorem refinement_centered_denominator {k : ℕ} (hk : 0 < k) :
    Real.sqrt (Real.pi*(k : ℝ)) ≤ (k : ℝ)*centeredBeta k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left (centeredBeta_lower hk) hk0.le
  have he : (k : ℝ)*Real.sqrt (Real.pi/(k : ℝ)) = Real.sqrt (Real.pi*(k : ℝ)) := by
    have hpos : 0 ≤ (k : ℝ)*Real.sqrt (Real.pi/(k : ℝ)) := by positivity
    have hsq : ((k : ℝ)*Real.sqrt (Real.pi/(k : ℝ)))^2 =
        (Real.sqrt (Real.pi*(k : ℝ)))^2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg Real.pi_pos.le hk0.le),
        Real.sq_sqrt (mul_nonneg Real.pi_pos.le hk0.le)]
      field_simp [hk0.ne']; ring
    exact le_antisymm
      ((sq_le_sq₀ hpos (Real.sqrt_nonneg _)).1 hsq.le)
      ((sq_le_sq₀ (Real.sqrt_nonneg _) hpos).1 hsq.ge)
  rw [he] at h
  exact h

private theorem primitiveD_pos {k : ℕ} (hk : 0 < k) {z : ℝ} (hz : 1 ≤ z) :
    0 < primitiveD k z := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz2 : 1 ≤ z^2 := by nlinarith
  unfold primitiveD
  apply sub_pos.mpr
  apply (div_lt_one (by positivity : 0 < 2*(k : ℝ)*z^2)).2
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ)-1 by linarith) (sq_nonneg z)]

/-- One bound on the actual reference integral, used for both r=0 and
r=1/k. All constants are positive. -/
theorem centered_refined_product {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    2*projectiveMap r 1 1*primitiveD k (projectiveMap r 1 1)*
      Real.sqrt (Real.pi*(k : ℝ))*obstruction k 0 r ≤ ((projectiveMap r 1 1)^2-1)^k := by
  let z := projectiveMap r 1 1
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz : 1 ≤ z := by
    dsimp [z]; rw [centered_upper_eq_sqrt hrlo hrhi]
    apply Real.le_sqrt_of_sq_le
    norm_num only [one_pow]
    apply (le_div_iff₀ (by linarith : 0 < 1-r)).2; linarith
  have hd := primitiveD_pos hk hz
  have h := insidePrimitive_refined_upper hk hz
  have hF := (obstruction_pos (k := k) (h := 0) hk hrlo hrhi).le
  have hz0 : 0 ≤ z := by linarith
  have hden := refinement_centered_denominator hk
  have hcomp := mul_le_mul_of_nonneg_left hden
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz0) hd.le) hF)
  have hJ : insidePrimitive k z = centeredBeta k*obstruction k 0 r := by
    rw [centered_obstruction_eq hk hrlo hrhi]
    dsimp [z]; field_simp [(centeredBeta_pos k).ne']
  rw [hJ] at h
  change 2*z*primitiveD k z*Real.sqrt (Real.pi*(k : ℝ))*obstruction k 0 r ≤ (z^2-1)^k
  nlinarith only [hcomp,h]

end
end BLN.Analytic

namespace BLN.Analytic
noncomputable section
open Set MeasureTheory

private theorem product_lt_of_bounds {F Z d L d0 P c : ℝ}
    (hF : 0 ≤ F) (hZ : L ≤ Z) (hd : d0 ≤ d)
    (hL : 0 < L) (hd0 : 0 < d0)
    (hprod : 2*Z*d*F ≤ P) (hc : P < 2*L*d0*c) : F < c := by
  have hZd := mul_le_mul hZ hd hd0.le (hL.le.trans hZ)
  have h := mul_le_mul_of_nonneg_right hZd hF
  apply (mul_lt_mul_left (show 0 < 2*L*d0 by positivity)).1
  nlinarith only [h,hprod,hc]

/-- log y ≤ (y - 1/y)/2 on y≥1, proved by a derivative sign. -/
private theorem log_le_half_difference {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ (y-y⁻¹)/2 := by
  let G : ℝ → ℝ := fun t => (t-t⁻¹)/2-Real.log t
  have hd : ∀ t ∈ Ici (1 : ℝ), HasDerivAt G ((t-1)^2/(2*t^2)) t := by
    intro t ht
    have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
    have hinv := (hasDerivAt_id t).inv ht0.ne'
    have hlog := (hasDerivAt_id t).log ht0.ne'
    convert (((hasDerivAt_id t).sub hinv).div_const 2).sub hlog using 1
    simp only [id_eq]
    field_simp [ht0.ne']
    ring
  have hm : MonotoneOn G (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t (interior_subset ht)).deriv]; positivity
  have h := hm (show (1 : ℝ) ∈ Ici 1 by simp) hy hy
  have hzero : G 1 = 0 := by norm_num [G]
  rw [hzero] at h
  dsimp [G] at h; linarith

private def safePowerLog (t : ℝ) : ℝ := t*Real.log ((t+1)/(t-1))

private theorem safePowerLog_hasDerivAt {t : ℝ} (ht : 1 < t) :
    HasDerivAt safePowerLog
      (Real.log ((t+1)/(t-1))-2*t/(t^2-1)) t := by
  have ht0 : 0 < t-1 := by linarith
  have hrat : 0 < (t+1)/(t-1) := div_pos (by linarith) ht0
  have h := (((hasDerivAt_id t).add_const 1).div ((hasDerivAt_id t).sub_const 1)
    (by simpa only [id_eq] using ht0.ne')).log (by simpa only [id_eq] using hrat.ne')
  convert (hasDerivAt_id t).mul h using 1
  simp only [id_eq,one_mul]
  have hp : t+1 ≠ 0 := by linarith
  have hq : t^2-1 ≠ 0 := by nlinarith
  field_simp [ht0.ne',hp,hq]
  ring

private theorem safePowerLog_antitone : AntitoneOn safePowerLog (Ioi 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · intro t ht; exact (safePowerLog_hasDerivAt ht).continuousAt.continuousWithinAt
  · intro t ht; exact (safePowerLog_hasDerivAt (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 1 < t := interior_subset ht
    rw [(safePowerLog_hasDerivAt ht').deriv]
    have ht0 : 0 < t-1 := by linarith
    have hrat : 1 ≤ (t+1)/(t-1) := (le_div_iff₀ ht0).2 (by linarith)
    have h := log_le_half_difference hrat
    have he : (((t+1)/(t-1))-((t+1)/(t-1))⁻¹)/2 = 2*t/(t^2-1) := by
      have hp : t+1 ≠ 0 := by linarith
      have hq : t^2-1 ≠ 0 := by nlinarith
      field_simp [ht0.ne',hp,hq]; ring
    rw [he] at h; linarith

def refinementR (k : ℕ) : ℝ := ((k : ℝ)+1)/((k : ℝ)-1)
def refinementZ (k : ℕ) : ℝ := Real.sqrt (2*(k : ℝ)/((k : ℝ)-1))
def refinementD (k : ℕ) : ℝ := 1-((k : ℝ)+1)/(4*(k : ℝ)^2)

theorem refinement_safe_power_le {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k) :
    refinementR k^k ≤ refinementR n^n := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have h := safePowerLog_antitone hnR hkR hnkR
  have hp : 0 < refinementR n := by unfold refinementR; exact div_pos (by linarith) (by linarith)
  have hq : 0 < refinementR k := by unfold refinementR; exact div_pos (by linarith) (by linarith)
  apply (Real.log_le_log_iff (pow_pos hq k) (pow_pos hp n)).1
  rw [Real.log_pow, Real.log_pow]
  exact h

theorem refinementD_mono {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k) :
    refinementD n ≤ refinementD k := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  unfold refinementD
  have hfrac : ((k : ℝ)+1)/(4*(k : ℝ)^2) ≤ ((n : ℝ)+1)/(4*(n : ℝ)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hp := mul_nonneg (sub_nonneg.mpr hnkR)
      (show 0 ≤ ((n : ℝ)+1)*(k : ℝ)+(n : ℝ) by positivity)
    nlinarith only [hp]
  linarith

/-- Uniform lower bound for the product of the two square roots in the
centered safe-point estimate. Only rational comparisons at the starting
cutoff are needed. -/
theorem safe_root_product_lower {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    {p L : ℝ} (hp : 0 ≤ p) (hpi : p ≤ Real.pi) (hL : 0 ≤ L)
    (hsq : L^2 ≤ 2*p*(n : ℝ)^2/((n : ℝ)-1)) :
    L ≤ refinementZ k*Real.sqrt (Real.pi*(k : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn0 : 0 < (n : ℝ)-1 := by linarith
  have hk0 : 0 < (k : ℝ)-1 := by linarith
  have hfrac : (n : ℝ)^2/((n : ℝ)-1) ≤ (k : ℝ)^2/((k : ℝ)-1) := by
    apply (div_le_div_iff₀ hn0 hk0).2
    have h1 : 0 ≤ ((n : ℝ)-1)*(k : ℝ)-(n : ℝ) := by
      have h := mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) (show 0 ≤ (k : ℝ) by linarith)
      nlinarith only [h,hnkR]
    have h := mul_nonneg (sub_nonneg.mpr hnkR) h1
    nlinarith only [h]
  apply (sq_le_sq₀ hL (by unfold refinementZ; positivity)).1
  rw [mul_pow]
  unfold refinementZ
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 2*p*(n : ℝ)^2/((n : ℝ)-1) := hsq
    _ ≤ 2*p*((k : ℝ)^2/((k : ℝ)-1)) := by
      have h := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2*p by positivity)
      convert h using 1 <;> ring
    _ ≤ 2*Real.pi*((k : ℝ)^2/((k : ℝ)-1)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem centered_safe_refined_product {k : ℕ} (hk : 2 ≤ k) :
    2*(refinementZ k*Real.sqrt (Real.pi*(k : ℝ)))*refinementD k*
      obstruction k 0 (1/(k : ℝ)) ≤ refinementR k^k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkm : 0 < (k : ℝ)-1 := by
    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    linarith
  have ht : 1/(k : ℝ) < 1 := (div_lt_one hk0).2 (by linarith)
  have h := centered_refined_product (by omega : 0 < k) (r := 1/(k : ℝ))
    (by linarith [one_div_pos.2 hk0] : -1 < 1/(k : ℝ)) ht
  have hz : projectiveMap (1/(k : ℝ)) 1 1 = refinementZ k := by
    rw [centered_upper_eq_sqrt (by linarith [one_div_pos.2 hk0] : -1 < 1/(k : ℝ)) ht]
    unfold refinementZ; congr 1; field_simp [hk0.ne',hkm.ne']
  have hz2 : refinementZ k^2 = 2*(k : ℝ)/((k : ℝ)-1) := by
    unfold refinementZ; exact Real.sq_sqrt (by positivity)
  rw [hz] at h
  have hD : primitiveD k (refinementZ k) = refinementD k := by
    unfold primitiveD refinementD
    rw [hz2]; field_simp [hk0.ne',hkm.ne']; ring
  have hR : refinementZ k^2-1 = refinementR k := by
    rw [hz2]; unfold refinementR; field_simp [hkm.ne']; ring
  rw [hD,hR] at h
  nlinarith only [h]

private theorem centered_safe_lt_of_constants {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    {p L d P c : ℝ} (hp : 0 ≤ p) (hpi : p ≤ Real.pi) (hL : 0 < L) (hd : 0 < d)
    (hsq : L^2 ≤ 2*p*(n : ℝ)^2/((n : ℝ)-1))
    (hdn : d ≤ refinementD n) (hP : refinementR n^n ≤ P) (hc : P < 2*L*d*c) :
    obstruction k 0 (1/(k : ℝ)) < c := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht : 1/(k : ℝ) < 1 := (div_lt_one hk0).2 (by exact_mod_cast (show 1 < k by omega))
  exact product_lt_of_bounds
    (obstruction_pos (by omega : 0 < k) (by linarith [one_div_pos.2 hk0] : -1 < 1/(k : ℝ)) ht).le
    (safe_root_product_lower hn hnk hp hpi hL.le hsq)
    (hdn.trans (refinementD_mono hn hnk)) hL hd
    ((centered_safe_refined_product (by omega : 2 ≤ k)).trans ((refinement_safe_power_le hn hnk).trans hP)) hc

theorem refined_f_five {k : ℕ} (hk : 5 ≤ k) : obstruction k 0 (1/(k : ℝ)) < 7/10 := by
  apply centered_safe_lt_of_constants (n := 5) (k := k) (p := 3) (L := 61/10)
    (d := 47/50) (P := 8) (by norm_num) hk (by norm_num) Real.pi_gt_three.le
    (by norm_num) (by norm_num) <;> norm_num [refinementD,refinementR]

theorem refined_f_seven {k : ℕ} (hk : 7 ≤ k) : obstruction k 0 (1/(k : ℝ)) < 11/20 := by
  have hpi : (25/8 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  apply centered_safe_lt_of_constants (n := 7) (k := k) (p := 25/8) (L := 57/8)
    (d := 47/49) (P := 15/2) (by norm_num) hk (by norm_num) hpi
    (by norm_num) (by norm_num) <;> norm_num [refinementD,refinementR]

theorem refined_f_fourteen {k : ℕ} (hk : 14 ≤ k) : obstruction k 0 (1/(k : ℝ)) < 15/32 := by
  apply centered_safe_lt_of_constants (n := 14) (k := k) (p := 3) (L := 9)
    (d := 31/32) (P := 8) (by norm_num) hk (by norm_num) Real.pi_gt_three.le
    (by norm_num) (by norm_num) <;> norm_num [refinementD,refinementR]

/-- The first centered base value is an explicit degree-seven primitive,
not a finite tangent certificate. -/
theorem refined_f_four {k : ℕ} (hk : 4 ≤ k) : obstruction k 0 (1/(k : ℝ)) < 7/10 := by
  by_cases h : 5 ≤ k
  · exact refined_f_five h
  have hk4 : k = 4 := by omega
  subst k
  have he : obstruction 4 0 (1/(4 : ℝ)) = 1/2+103*Real.sqrt (8/3)/864 := by
    rw [centered_obstruction_eq_polynomial_reference (by norm_num : 0 < 4) (by norm_num) (by norm_num)]
    norm_num [BLN.Reference.referenceP,BLN.Reference.betaValue,Finset.sum_range_succ,List.range_succ,List.foldl_append,Nat.choose]
    ring
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, he]
  have hs : Real.sqrt (8/3 : ℝ) < 5/3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem refined_f_six {k : ℕ} (hk : 6 ≤ k) : obstruction k 0 (1/(k : ℝ)) < 7/12 := by
  by_cases h : 7 ≤ k
  · exact (refined_f_seven h).trans (by norm_num)
  have hk6 : k = 6 := by omega
  subst k
  have hB : centeredBeta 6 = 512/693 := by
    rw [centeredBeta_eq_betaValue (by norm_num : 0 < 6)]
    norm_num [BLN.Reference.betaValue,List.range_succ,List.foldl_append]
  have hz : 1 ≤ Real.sqrt (12/5 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hu := insidePrimitive_refined_upper (k := 6) (by norm_num) hz
  have hZ : projectiveMap (1/(6 : ℝ)) 1 1 = Real.sqrt (12/5) := by
    rw [centered_upper_eq_sqrt (by norm_num) (by norm_num)]; norm_num
  have hP : insidePrimitive 6 (Real.sqrt (12/5)) = centeredBeta 6*obstruction 6 0 (1/(6 : ℝ)) := by
    rw [centered_obstruction_eq (by norm_num : 0 < 6) (by norm_num) (by norm_num),hZ,hB]
    ring
  rw [hP,hB] at hu
  unfold primitiveD at hu
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12/5)] at hu
  norm_num at hu
  have hs : (17/11 : ℝ) < Real.sqrt (12/5) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hf := (obstruction_pos (k := 6) (h := 0) (by norm_num) (r := 1/6) (by norm_num) (by norm_num)).le
  have hmul := mul_le_mul_of_nonneg_right hs.le hf
  rw [show ((6 : ℕ) : ℝ) = 6 by norm_num]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 12)] at hmul
  nlinarith only [hu,hmul]

/-- Refined bound at the right angle. -/
theorem centered_zero_refined_product {k : ℕ} (hk : 0 < k) :
    2*(Real.sqrt 2*Real.sqrt (Real.pi*(k : ℝ)))*(1-1/(4*(k : ℝ)))*obstruction k 0 0 ≤ 1 := by
  have h := centered_refined_product hk (r := 0) (by norm_num) (by norm_num)
  rw [centered_upper_eq_sqrt (by norm_num) (by norm_num)] at h
  norm_num at h
  unfold primitiveD at h
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num at h
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  convert h using 2
  field_simp
  ring

private theorem centered_zero_root_lower {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {L : ℝ} (hL : 0 ≤ L) (hsq : L^2 ≤ 6*(n : ℝ)) :
    L ≤ Real.sqrt 2*Real.sqrt (Real.pi*(k : ℝ)) := by
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  apply (sq_le_sq₀ hL (by positivity)).1
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sq_sqrt (by positivity)]
  have h := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg k)
  nlinarith only [hsq,h,hnkR]

private theorem centered_zero_lt_of_constants {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {L d c : ℝ} (hL : 0 < L) (hd : 0 < d) (hsq : L^2 ≤ 6*(n : ℝ))
    (hdn : d ≤ 1-1/(4*(n : ℝ))) (hc : 1 < 2*L*d*c) : obstruction k 0 0 < c := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnkR : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hinv : 1/(4*(k : ℝ)) ≤ 1/(4*(n : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  exact product_lt_of_bounds (obstruction_pos (by omega : 0 < k) (by norm_num) (by norm_num)).le
    (centered_zero_root_lower hn hnk hL.le hsq) (by linarith) hL hd
    (centered_zero_refined_product (by omega)) hc

theorem refined_a_four {k : ℕ} (hk : 4 ≤ k) : obstruction k 0 0 < 17/160 := by
  by_cases h : 5 ≤ k
  · exact centered_zero_lt_of_constants (n := 5) (L := 27/5) (d := 19/20)
      (by norm_num) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk4 : k = 4 := by omega
  subst k
  rw [centered_obstruction_four_at_zero]
  have hs : (7/5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem refined_a_six : obstruction 6 0 0 < 7/80 := by
  have he : obstruction 6 0 0 = 1/2-151*Real.sqrt 2/512 := by
    rw [centered_obstruction_eq_polynomial_reference (by norm_num : 0 < 6) (r := 0) (by norm_num) (by norm_num)]
    norm_num [BLN.Reference.referenceP,BLN.Reference.betaValue,Finset.sum_range_succ,List.range_succ,List.foldl_append,Nat.choose]
    ring
  rw [he]
  have hs : (7/5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem refined_a_seven {k : ℕ} (hk : 7 ≤ k) : obstruction k 0 0 < 5/64 := by
  by_cases h : 8 ≤ k
  · exact centered_zero_lt_of_constants (n := 8) (L := 69/10) (d := 31/32)
      (by norm_num) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk7 : k = 7 := by omega
  subst k
  have he : obstruction 7 0 0 = 835*Real.sqrt 2/2048-1/2 := by
    rw [centered_obstruction_eq_polynomial_reference (by norm_num : 0 < 7) (r := 0) (by norm_num) (by norm_num)]
    norm_num [BLN.Reference.referenceP,BLN.Reference.betaValue,Finset.sum_range_succ,List.range_succ,List.foldl_append,Nat.choose]
    ring
  rw [he]
  have hs : Real.sqrt (2 : ℝ) < 17/12 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-- Gamma upper bound on the centered denominator. -/
theorem refined_centeredBeta_upper {k : ℕ} (hk : 0 < k) :
    (k : ℝ)*centeredBeta k ≤ Real.sqrt Real.pi*Real.sqrt ((k : ℝ)+1/2) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < Real.sqrt ((k : ℝ)+1/2) := Real.sqrt_pos.2 (by positivity)
  have hg : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk0
  have hgh : 0 < Real.Gamma ((k : ℝ)+1/2) := Real.Gamma_pos_of_pos (by positivity)
  have h := BLN.gamma_half_step_lower hk0
  have hmul := (div_le_div_iff₀ hs hg).1 h
  rw [centeredBeta_eq_gamma hk]
  have hcomp := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg Real.pi)
  calc
    _ = ((k : ℝ)*Real.sqrt Real.pi*Real.Gamma (k : ℝ))/Real.Gamma ((k : ℝ)+1/2) := by ring
    _ ≤ _ := (div_le_iff₀ hgh).2 (by nlinarith only [hcomp])

/-- Lower product bound from the elementary primitive lower estimate. -/
theorem centered_zero_lower_product {k : ℕ} (hk : 0 < k) :
    1 ≤ 2*Real.sqrt (Real.pi*(2*(k : ℝ)+1))*obstruction k 0 0 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hz : 1 ≤ Real.sqrt (2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hlo := insidePrimitive_lower hk hz
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show (2:ℝ)-1 = 1 by norm_num, one_pow] at hlo
  have hJ : insidePrimitive k (Real.sqrt 2) = centeredBeta k*obstruction k 0 0 := by
    rw [centered_obstruction_eq hk (by norm_num) (by norm_num),centered_upper_eq_sqrt (by norm_num) (by norm_num)]
    norm_num; field_simp [(centeredBeta_pos k).ne']
  rw [hJ] at hlo
  have hprod := (div_le_iff₀ (show 0 < 2*(k : ℝ)*Real.sqrt 2 by positivity)).1 hlo
  have hb := refined_centeredBeta_upper hk
  have hF := (obstruction_pos (k := k) (h := 0) hk (r := 0) (by norm_num) (by norm_num)).le
  have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*Real.sqrt 2*obstruction k 0 0 by positivity)
  have hsq : (Real.sqrt 2*Real.sqrt Real.pi*Real.sqrt ((k : ℝ)+1/2))^2 =
      (Real.sqrt (Real.pi*(2*(k : ℝ)+1)))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have he : Real.sqrt 2*Real.sqrt Real.pi*Real.sqrt ((k : ℝ)+1/2) =
      Real.sqrt (Real.pi*(2*(k : ℝ)+1)) := le_antisymm
    ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 hsq.le)
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hsq.ge)
  rw [← he]
  nlinarith only [hprod,hmul]

theorem refined_a_small_lower {k : ℕ} (hk : 4 ≤ k) (hk12 : k ≤ 12) :
    1/18 < obstruction k 0 0 := by
  have h := centered_zero_lower_product (by omega : 0 < k)
  have hkR : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs : Real.sqrt (Real.pi*(2*(k : ℝ)+1)) < 9 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    have hp : Real.pi ≤ 22/7 := by linarith [Real.pi_lt_d4]
    have hmul := mul_le_mul hp (show 2*(k : ℝ)+1 ≤ 25 by linarith) (by positivity) (by norm_num)
    linarith only [hmul]
  have hF := obstruction_pos (k := k) (h := 0) (by omega) (r := 0) (by norm_num) (by norm_num)
  have hmul := mul_lt_mul_of_pos_right hs hF
  linarith only [h,hmul]

theorem refined_a_lower {k : ℕ} (hk : 4 ≤ k) :
    3/(16*Real.sqrt (k : ℝ)) < obstruction k 0 0 := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hk0
  have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]
  have hroot : 6*Real.sqrt (Real.pi*(2*(k : ℝ)+1)) < 16*Real.sqrt (k : ℝ) := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hk0.le]
    have h := mul_lt_mul_of_pos_right hp (show 0 < 2*(k : ℝ)+1 by positivity)
    nlinarith only [h,hkR]
  have h := centered_zero_lower_product (by omega : 0 < k)
  have hf := obstruction_pos (k := k) (h := 0) (by omega) (r := 0) (by norm_num) (by norm_num)
  have hm := mul_lt_mul_of_pos_right hroot hf
  apply (div_lt_iff₀ (show 0 < 16*Real.sqrt (k : ℝ) by positivity)).2
  nlinarith only [h,hm]

/-- A single upper bound sufficient for the large-imbalance comparison. -/
theorem refined_a_upper {k : ℕ} (hk : 2 ≤ k) :
    obstruction k 0 0 < 1/Real.sqrt (18*(k : ℝ)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hD : (7/8 : ℝ) ≤ 1-1/(4*(k : ℝ)) := by
    have h := (div_le_iff₀ (by positivity : 0 < 4*(k : ℝ))).2 (show 1 ≤ (1/8:ℝ)*(4*(k : ℝ)) by linarith)
    linarith
  have hroot : Real.sqrt (18*(k : ℝ)) < (7/4)*Real.sqrt 2*Real.sqrt (Real.pi*(k : ℝ)) := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity)]
    have h := mul_lt_mul_of_pos_right Real.pi_gt_three hk0
    nlinarith only [h,hkR]
  have h := centered_zero_refined_product (by omega : 0 < k)
  have hF := obstruction_pos (k := k) (h := 0) (by omega) (r := 0) (by norm_num) (by norm_num)
  have hprod := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ 2*Real.sqrt 2*Real.sqrt (Real.pi*(k : ℝ))*obstruction k 0 0 by positivity)
  have hlt := mul_lt_mul_of_pos_right hroot hF
  apply (lt_div_iff₀ (Real.sqrt_pos.2 (by positivity : 0 < 18*(k : ℝ)))).2
  nlinarith only [h,hprod,hlt]

end
end BLN.Analytic
