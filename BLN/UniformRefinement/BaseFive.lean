import BLN.UniformRefinement.SmallOdd
import BLN.ParityRadical

/-!
# The elementary odd base k=5

Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30). The inner mass is bounded by an integrated quadratic,
the derivative ratio by its general closed analytic formula, and the
centered reference by the existing primitive inequality. This is a single
analytical base case, not a call to a dimension-certificate evaluator.
-/
namespace BLN.Analytic
noncomputable section
open Set MeasureTheory BLN.MomentPolynomials

private theorem refinement_five_mean : mean 5 3 (1/5) = 44/83 := by
  show mean 5 (2+1) (1/5) = 44/83
  rw [mean_eq_polynomialMean (k := 5) (h := 2)
    (by norm_num) (by norm_num) (r := 1/5) (by norm_num) (by norm_num)]
  norm_num [polynomialMean,D]

private theorem refinement_five_beta : centeredBeta 5 = 256/315 := by
  rw [centeredBeta_eq_betaValue (by norm_num : 0 < 5)]
  norm_num [BLN.Reference.betaValue,List.range_succ,List.foldl_append]

private theorem refinement_five_outer : outerMass 5 3 (1/5) = 78125/1452168 := by
  rw [outerMass_eq_closed (by norm_num : 2 ≤ 5) (by norm_num : 3 ≤ 5-1)
    (r := 1/5) (by norm_num) (by norm_num), refinement_five_beta]
  norm_num [D,risingProduct,ascendingProduct,centeredScale]

private theorem refinement_five_weight_bound {x : ℝ} (hx : 0 ≤ x) :
    powerWeight 1 ((5 : ℝ)+1/2) (1/5) x ≤ (32/25)*x := by
  have hq : (24/25 : ℝ) ≤ Q (1/5) x := by
    unfold Q; nlinarith [sq_nonneg (x-1/5)]
  have hq0 : 0 < Q (1/5) x := by linarith
  have hsq : (24/25 : ℝ) ≤ Real.sqrt (Q (1/5) x) :=
    Real.le_sqrt_of_sq_le (by linarith : (24/25 : ℝ)^2 ≤ Q (1/5) x)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24/25) hq 5
  have hprod := mul_le_mul hp hsq (by norm_num : (0 : ℝ) ≤ 24/25) (by positivity : 0 ≤ Q (1/5) x ^ 5)
  have hd : (25/32 : ℝ) < (Q (1/5) x)^5*Real.sqrt (Q (1/5) x) := by
    exact lt_of_lt_of_le (by norm_num : (25/32 : ℝ) < (24/25)^5*(24/25)) hprod
  rw [show ((5 : ℝ)+1/2) = ((5 : ℕ) : ℝ)+1/2 by norm_num,
    powerWeight_half_integer 1 5 (r := 1/5) (x := x) (by norm_num) (by norm_num)]
  simp only [pow_one]
  apply (div_le_iff₀ (mul_pos (pow_pos hq0 _) (Real.sqrt_pos.2 hq0))).2
  have hm := mul_le_mul_of_nonneg_right hd.le hx
  nlinarith only [hm]

private theorem refinement_five_obstruction_lt : obstruction 5 3 (1/5) < 3/5 := by
  let μ : ℝ := 44/83
  let f : ℝ → ℝ := fun x => (μ-x)*powerWeight 1 ((5 : ℝ)+1/2) (1/5) x
  let g : ℝ → ℝ := fun x => (μ-x)*((32/25)*x)
  have hμ : 0 < μ := by norm_num [μ]
  have hf : Continuous f := (continuous_const.sub continuous_id).mul
    (powerWeight_continuous _ _ (by norm_num) (by norm_num))
  have hg : Continuous g := (continuous_const.sub continuous_id).mul
    (continuous_const.mul continuous_id)
  have hI := intervalIntegral.integral_mono_on (μ := volume) hμ.le
    (hf.intervalIntegrable 0 μ) (hg.intervalIntegrable 0 μ) (fun x hx =>
      mul_le_mul_of_nonneg_left (refinement_five_weight_bound hx.1) (sub_nonneg.mpr hx.2))
  let P : ℝ → ℝ := fun x => (32/25)*(μ*x^2/2-x^3/3)
  have hP (x : ℝ) : HasDerivAt P (g x) x := by
    convert ((((hasDerivAt_pow 2 x).const_mul μ).div_const 2).sub
      ((hasDerivAt_pow 3 x).div_const 3)).const_mul (32/25) using 1
    dsimp [g]
    norm_num
    try ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc (0 : ℝ) μ) => hP x) (hg.intervalIntegrable 0 μ)
  rw [hftc] at hI
  have hinner : innerMass 5 3 (1/5) ≤ (32/25)*μ^3/6 := by
    unfold innerMass
    rw [refinement_five_mean]
    change (∫ x in (0 : ℝ)..μ, f x) ≤ _
    calc
      _ ≤ P μ-P 0 := hI
      _ = _ := by dsimp [P]; ring
  unfold obstruction
  rw [refinement_five_outer]
  apply (div_lt_iff₀ (by norm_num)).2
  exact hinner.trans_lt (by norm_num [μ])

private theorem refinement_five_slope_lt : slope 5 3 (1/5) < 7/10 := by
  have hq : Q (1/5) (mean 5 3 (1/5)) = 36821/34445 := by
    rw [refinement_five_mean]; norm_num [Q]
  have hq0 : 0 < Q (1/5) (mean 5 3 (1/5)) := Q_pos (by norm_num) (by norm_num)
  have hqS : 0 < Real.sqrt (Q (1/5) (mean 5 3 (1/5))) := Real.sqrt_pos.2 hq0
  have hs : Real.sqrt (2*(1-(1/5 : ℝ))) ≤
      (5/4)*Real.sqrt (Q (1/5) (mean 5 3 (1/5))) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by norm_num : 0 ≤ 2*(1-(1/5 : ℝ))),mul_pow,Real.sq_sqrt hq0.le,hq]
    norm_num
  have hB : radicalB 5 3 (1/5) < 14/25 := by
    unfold radicalB
    rw [refinement_five_mean]
    norm_num [Q,D,risingProduct,ascendingProduct]
  have hB0 : 0 < radicalB 5 3 (1/5) := radicalB_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [slope_eq_radical (by norm_num : 2 ≤ 5) (by norm_num : 3 ≤ 5-1)
    (r := 1/5) (by norm_num) (by norm_num)]
  apply (div_lt_iff₀ hqS).2
  have hprod := mul_le_mul_of_nonneg_left hs hB0.le
  have hprod' := mul_lt_mul_of_pos_right hB (show 0 < (5/4)*Real.sqrt (Q (1/5) (mean 5 3 (1/5))) by positivity)
  nlinarith only [hprod,hprod']

private theorem refinement_five_centered_gt : 4/7 < obstruction 5 0 (1/5) := by
  let z := Real.sqrt (5/2 : ℝ)
  have hz : 1 ≤ z := Real.le_sqrt_of_sq_le (by norm_num)
  have hz0 : 0 < z := Real.sqrt_pos.2 (by norm_num)
  have hzup : z < 8/5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hlow := insidePrimitive_lower (k := 5) (by norm_num) hz
  have he : z^2 = 5/2 := Real.sq_sqrt (by norm_num)
  rw [he] at hlow
  have hp : insidePrimitive 5 z = centeredBeta 5*obstruction 5 0 (1/5) := by
    rw [centered_obstruction_eq (by norm_num : 0 < 5) (by norm_num) (by norm_num),
      centered_upper_eq_sqrt (by norm_num) (by norm_num),refinement_five_beta]
    have hz' : Real.sqrt (2/(1-(1/5 : ℝ))) = z := by dsimp [z]; congr 1; norm_num
    rw [hz']
    ring
  rw [hp,refinement_five_beta] at hlow
  have hm := (div_le_iff₀ (show 0 < 2*(5 : ℝ)*z by positivity)).1 hlow
  have hf : 0 < obstruction 5 0 (1/5) := obstruction_pos (by norm_num) (by norm_num) (by norm_num)
  have hprod := mul_lt_mul_of_pos_right hzup hf
  nlinarith only [hm,hprod]

/-- The actual first odd tangent, by positive integrals and elementary bounds. -/
theorem refined_odd_base : oddTangent 5 3 (1/5) < 1 := by
  have h1 := refined_slope_one_at_safe_lower (by norm_num : 5 ≤ 5)
  norm_num at h1
  have h1gt : 23/25 < slope 5 1 (1/5) := by linarith
  have h1pos : 0 < slope 5 1 (1/5) := by linarith
  have h3 := refinement_five_slope_lt
  have hrel : relativeSlope 5 3 (1/5) < 4/5 := by
    unfold relativeSlope
    apply (div_lt_iff₀ h1pos).2
    linarith
  have hrel0 := (relativeSlope_pos (k := 5) (h := 3) (by norm_num) (by norm_num)
    (r := 1/5) (by norm_num) (by norm_num)).le
  have hF1 := obstruction_ge_slope_mul_centered (k := 5) (h := 1) (by norm_num) (by norm_num)
    (by norm_num) (r := 1/5) (by norm_num) (by norm_num)
  have hprod := mul_lt_mul_of_pos_left refinement_five_centered_gt h1pos
  have hf : (1/2 : ℝ) < obstruction 5 1 (1/5) := by linarith only [hF1,hprod,h1gt]
  have htail := mul_le_mul_of_nonneg_left (show 1-obstruction 5 1 (1/5) ≤ 1/2 by linarith) hrel0
  unfold oddTangent
  linarith only [htail,hrel,refinement_five_obstruction_lt]

end
end BLN.Analytic
