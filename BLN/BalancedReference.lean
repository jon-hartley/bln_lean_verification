import BLN.MomentIdentities
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact normalization of the centered reference

This file derives the centered formulas from the actual inner and outer
integrals. Its primitive functions are ordinary interval integrals of
polynomials. It does not assume the beta-integral normalization.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def projectiveMap (r d x : ℝ) : ℝ := (x + d) / Real.sqrt (Q r x)

theorem projectiveMap_hasDerivAt (r d x : ℝ) (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (projectiveMap r d)
      ((1 + d * r - (r + d) * x) / (Q r x * Real.sqrt (Q r x))) x := by
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  have hs : Real.sqrt (Q r x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hQ)
  have hd := ((hasDerivAt_id x).add_const d).div
    ((Q_hasDerivAt r x).sqrt hQ.ne') hs
  apply hd.congr_deriv
  dsimp only [id_eq]
  rw [Real.sq_sqrt hQ.le]
  field_simp [hs, hQ.ne']
  rw [show Real.sqrt (Q r x) * (2 * Real.sqrt (Q r x)) = 2 * Q r x by
    nlinarith [Real.sq_sqrt hQ.le]]
  unfold Q
  ring

theorem projectiveMap_inside_square {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    (projectiveMap r 1 x) ^ 2 - 1 = 2 * (1 + r) * x / Q r x := by
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  unfold projectiveMap
  rw [div_pow, Real.sq_sqrt hQ.le]
  field_simp
  unfold Q
  ring

theorem projectiveMap_outside_square {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    1 - (projectiveMap (-r) (-1) x) ^ 2 = 2 * (1 + r) * x / Q (-r) x := by
  have hQ : 0 < Q (-r) x := Q_pos (by linarith) (by linarith)
  unfold projectiveMap
  rw [div_pow, Real.sq_sqrt hQ.le]
  field_simp
  unfold Q
  ring

def insidePrimitive (k : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..z, (t ^ 2 - 1) ^ (k - 1)

def outsidePrimitive (k : ℕ) (z : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..z, (1 - t ^ 2) ^ (k - 1)

def centeredBeta (k : ℕ) : ℝ := outsidePrimitive k 1

def centeredScale (k : ℕ) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (k - 1) * (1 + r) ^ k

theorem insidePrimitive_hasDerivAt (k : ℕ) (z : ℝ) :
    HasDerivAt (insidePrimitive k) ((z ^ 2 - 1) ^ (k - 1)) z := by
  have hc : Continuous (fun t : ℝ => (t ^ 2 - 1) ^ (k - 1)) :=
    ((continuous_id.pow 2).sub continuous_const).pow (k - 1)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem outsidePrimitive_hasDerivAt (k : ℕ) (z : ℝ) :
    HasDerivAt (outsidePrimitive k) ((1 - z ^ 2) ^ (k - 1)) z := by
  have hc : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (k - 1)) :=
    (continuous_const.sub (continuous_id.pow 2)).pow (k - 1)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-1) z)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem insidePrimitive_projective_hasDerivAt {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (fun x => insidePrimitive k (projectiveMap r 1 x))
      (centeredScale k r *
        ((1 - x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x)) x := by
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  have hs : Real.sqrt (Q r x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hQ)
  have hd := (insidePrimitive_hasDerivAt k (projectiveMap r 1 x)).comp x
    (projectiveMap_hasDerivAt r 1 x hrlo hrhi)
  apply hd.congr_deriv
  rw [projectiveMap_inside_square hrlo hrhi, powerWeight_half_integer _ _ hrlo hrhi]
  simp only [centeredScale, div_pow, mul_pow, one_mul]
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, pow_add, pow_one, pow_add, pow_one]
  field_simp [hs, hQ.ne']
  ring

theorem outsidePrimitive_projective_hasDerivAt {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (fun x => outsidePrimitive k (projectiveMap (-r) (-1) x))
      (centeredScale k r *
        ((1 + x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) (-r) x)) x := by
  have hrlo' : -1 < -r := by linarith
  have hrhi' : -r < 1 := by linarith
  have hQ : 0 < Q (-r) x := Q_pos hrlo' hrhi'
  have hs : Real.sqrt (Q (-r) x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hQ)
  have hd := (outsidePrimitive_hasDerivAt k (projectiveMap (-r) (-1) x)).comp x
    (projectiveMap_hasDerivAt (-r) (-1) x hrlo' hrhi')
  apply hd.congr_deriv
  rw [projectiveMap_outside_square hrlo hrhi, powerWeight_half_integer _ _ hrlo' hrhi']
  simp only [centeredScale, div_pow, mul_pow, neg_mul, one_mul, neg_neg]
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, pow_add, pow_one, pow_add, pow_one]
  field_simp [hs, hQ.ne']
  ring

theorem projectiveMap_zero (r d : ℝ) : projectiveMap r d 0 = d := by
  simp [projectiveMap, Q]

theorem projectiveMap_tendsto_one (r d : ℝ) (hrlo : -1 < r) (hrhi : r < 1) :
    Tendsto (projectiveMap r d) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hQ : Tendsto (fun x : ℝ => Q r x⁻¹) atTop (𝓝 1) := by
    simpa only [Q, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
      zero_add] using (Q_continuous r).continuousAt.tendsto.comp hinv
  have hnum : Tendsto (fun x : ℝ => 1 + d * x⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (hinv.const_mul d))
  have hden : Tendsto (fun x : ℝ => Real.sqrt (Q r x⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hQ.sqrt
  have hfrac : Tendsto (fun x : ℝ => (1 + d * x⁻¹) / Real.sqrt (Q r x⁻¹))
      atTop (𝓝 1) := by
    simpa only [div_one] using hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun x : ℝ => (1 + d * x⁻¹) / Real.sqrt (Q r x⁻¹)) =ᶠ[atTop]
      projectiveMap r d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Q_inv r hx.ne', Real.sqrt_div (Q_pos hrlo hrhi).le, Real.sqrt_sq hx.le]
    unfold projectiveMap
    field_simp
  exact hfrac.congr' heq

theorem centeredScale_pos {k : ℕ} {r : ℝ} (hrlo : -1 < r) :
    0 < centeredScale k r := by
  exact mul_pos (pow_pos (by norm_num) _) (pow_pos (by linarith) _)

/-- Actual inner integral, with the centered mean already identified as one. -/
theorem centered_inner_normalization {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    centeredScale k r * innerMass k 0 r =
      insidePrimitive k (projectiveMap r 1 1) := by
  have hc : Continuous (fun x : ℝ => (1 - x) *
      powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x) :=
    (continuous_const.sub continuous_id).mul
      (powerWeight_continuous (k - 1) _ hrlo hrhi)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun x _ => insidePrimitive_projective_hasDerivAt hk hrlo hrhi x)
    ((continuous_const.mul hc).intervalIntegrable 0 1)
  have hmass : innerMass k 0 r = ∫ x in (0 : ℝ)..1,
      (1 - x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) r x := by
    simp only [innerMass, centered_mean_eq_one hk hrlo hrhi, Nat.sub_zero]
  have hz : insidePrimitive k (projectiveMap r 1 0) = 0 := by
    rw [projectiveMap_zero]
    exact intervalIntegral.integral_same
  rw [intervalIntegral.integral_const_mul, ← hmass, hz, sub_zero] at hint
  exact hint

/-- Actual outer normalization, obtained from the improper FTC. -/
theorem centered_outer_normalization {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    centeredScale k r * outerMass k 0 r = centeredBeta k := by
  have hrlo' : -1 < -r := by linarith
  have hrhi' : -r < 1 := by linarith
  have hdeg : ((k - 1 : ℕ) : ℝ) + 2 < 2 * ((k : ℝ) + 1 / 2) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [hcast]
    linarith
  have hint0 := (powerWeight_linear_integrable (k - 1) (-1)
    hrlo' hrhi' hdeg).neg
  have hint1 : Integrable (fun x : ℝ => (1 + x) *
      powerWeight (k - 1) ((k : ℝ) + 1 / 2) (-r) x) := by
    convert hint0 using 1
    funext x
    dsimp only [Pi.neg_apply]
    ring
  have ht := (outsidePrimitive_hasDerivAt k 1).continuousAt.tendsto.comp
    (projectiveMap_tendsto_one (-r) (-1) hrlo' hrhi')
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ))
    (fun x _ => outsidePrimitive_projective_hasDerivAt hk hrlo hrhi x)
    (hint1.const_mul (centeredScale k r)).integrableOn ht
  have hmass : outerMass k 0 r = ∫ x in Ioi (0 : ℝ),
      (1 + x) * powerWeight (k - 1) ((k : ℝ) + 1 / 2) (-r) x := by
    simp only [outerMass, centered_mean_eq_one hk hrlo hrhi, Nat.sub_zero]
  have hz : outsidePrimitive k (projectiveMap (-r) (-1) 0) = 0 := by
    rw [projectiveMap_zero]
    exact intervalIntegral.integral_same
  rw [integral_const_mul, ← hmass, hz, sub_zero] at hint
  exact hint

/-- Centered obstruction formula, proved for the concrete moment-integral
definition without assuming its geometric interpretation. -/
theorem centered_obstruction_eq {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k 0 r = insidePrimitive k (projectiveMap r 1 1) / centeredBeta k := by
  have hm := centered_inner_normalization hk hrlo hrhi
  have hn := centered_outer_normalization hk hrlo hrhi
  rw [← hm, ← hn]
  exact (mul_div_mul_left (innerMass k 0 r) (outerMass k 0 r)
    (ne_of_gt (centeredScale_pos hrlo))).symm

theorem centeredBeta_pos (k : ℕ) : 0 < centeredBeta k := by
  have hc : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (k - 1)) :=
    (continuous_const.sub (continuous_id.pow 2)).pow (k - 1)
  apply intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hc.continuousOn
  · intro x hx
    apply pow_nonneg
    nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith [hx.2])
      (show 0 ≤ 1 + x by linarith [hx.1])]
  · refine ⟨0, by norm_num, ?_⟩
    norm_num

theorem centered_upper_eq_sqrt {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    projectiveMap r 1 1 = Real.sqrt (2 / (1 - r)) := by
  have hv : 0 < 1 - r := by linarith
  have hQ : 0 < Q r 1 := Q_pos hrlo hrhi
  have hnonneg : 0 ≤ projectiveMap r 1 1 :=
    div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  symm
  apply (Real.sqrt_eq_iff_eq_sq (div_nonneg (by norm_num) hv.le) hnonneg).2
  unfold projectiveMap
  rw [div_pow, Real.sq_sqrt hQ.le]
  field_simp [hQ.ne', hv.ne']
  unfold Q
  ring

def centeredDerivative (k : ℕ) (r : ℝ) : ℝ :=
  (((1 + r) / (1 - r)) ^ (k - 1)) /
    ((1 - r) * Real.sqrt (2 * (1 - r)) * centeredBeta k)

theorem centered_upper_hasDerivAt {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (fun r => projectiveMap r 1 1)
      (1 / ((1 - r) * Real.sqrt (2 * (1 - r)))) r := by
  have hQ : 0 < Q r 1 := Q_pos hrlo hrhi
  have hs : Real.sqrt (Q r 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hQ)
  have hq : HasDerivAt (fun t : ℝ => Q t 1) (-2) r := by
    convert ((hasDerivAt_id r).const_mul (-2)).add_const 2 using 1
    · funext t
      simp only [id_eq]
      unfold Q
      ring
    · norm_num
  have hd := (hasDerivAt_const r (2 : ℝ)).div (hq.sqrt hQ.ne') hs
  convert hd using 1
  · funext t
    simp only [projectiveMap, one_add_one_eq_two]
  · have heq : Q r 1 = 2 * (1 - r) := by unfold Q; ring
    rw [Real.sq_sqrt hQ.le, heq]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem centered_obstruction_hasDerivAt {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (obstruction k 0) (centeredDerivative k r) r := by
  have hd := ((insidePrimitive_hasDerivAt k (projectiveMap r 1 1)).comp r
    (centered_upper_hasDerivAt hrlo hrhi)).div_const (centeredBeta k)
  have heq : obstruction k 0 =ᶠ[𝓝 r]
      (fun t => insidePrimitive k (projectiveMap t 1 1) / centeredBeta k) := by
    filter_upwards [Ioo_mem_nhds hrlo hrhi] with t ht
    exact centered_obstruction_eq hk ht.1 ht.2
  have hvalue : (projectiveMap r 1 1) ^ 2 - 1 = (1 + r) / (1 - r) := by
    rw [projectiveMap_inside_square hrlo hrhi]
    have hQ : Q r 1 ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
    have hv : 1 - r ≠ 0 := by linarith
    field_simp [hQ, hv]
    unfold Q
    ring
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  rw [hvalue]
  unfold centeredDerivative
  rw [mul_one_div, div_div]

theorem centeredDerivative_pos {k : ℕ} {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    0 < centeredDerivative k r := by
  have hv : 0 < 1 - r := by linarith
  have hw : 0 < 1 + r := by linarith
  exact div_pos (pow_pos (div_pos hw hv) _)
    (mul_pos (mul_pos hv (Real.sqrt_pos.2 (mul_pos (by norm_num) hv))) (centeredBeta_pos k))

theorem centered_obstruction_strictMono {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (obstruction k 0) (Ioo (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
  · intro r hr
    exact (centered_obstruction_hasDerivAt hk hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := interior_subset hr
    rw [(centered_obstruction_hasDerivAt hk hr'.1 hr'.2).deriv]
    exact centeredDerivative_pos hr'.1 hr'.2

end

end BLN.Analytic
