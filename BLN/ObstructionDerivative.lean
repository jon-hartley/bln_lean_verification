import BLN.OuterNormalization
import BLN.ParameterIntegral
import BLN.ObstructionAlgebra
import Mathlib.Tactic.FunProp

/-!
# Differentiation of the actual normalized obstruction

The normalization factor is derived from the actual outer integral.
The inner integral is written on the fixed interval `[0,1]` using `x=μt`.
This permits differentiation by a proved compact-rectangle domination lemma.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open BLN.MomentPolynomials

def normalizer (k h : ℕ) (r : ℝ) : ℝ :=
  D (k : ℝ) h r * centeredScale k r / (risingProduct (k : ℝ) h * centeredBeta k)

def normalizerRate (k h : ℕ) (r : ℝ) : ℝ :=
  ((k : ℝ) + (h : ℝ)) * (mean k h r - r) / (1 - r ^ 2)

def meanPrime (k h : ℕ) (r : ℝ) : ℝ :=
  (((k : ℝ) - (h : ℝ)) + 2 * (h : ℝ) * r * mean k h r -
    ((k : ℝ) + (h : ℝ)) * (mean k h r) ^ 2) / (1 - r ^ 2)

theorem normalizer_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < normalizer k h r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact div_pos (mul_pos (D_pos hk hh hrlo hrhi) (centeredScale_pos hrlo))
    (mul_pos (risingProduct_pos hkpos h) (centeredBeta_pos k))

theorem centeredScale_hasDerivAt (k : ℕ) (r : ℝ) :
    HasDerivAt (centeredScale k)
      ((2 : ℝ) ^ (k - 1) * (k : ℝ) * (1 + r) ^ (k - 1)) r := by
  have hd := (((hasDerivAt_id r).const_add 1).pow k).const_mul ((2 : ℝ) ^ (k - 1))
  convert hd using 1
  dsimp [centeredScale]
  ring

theorem normalizer_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (normalizer k h) (normalizerRate k h r * normalizer k h r) r := by
  have hd := ((D_hasDerivAt (k : ℝ) h r).mul
    (centeredScale_hasDerivAt k r)).div_const
      (risingProduct (k : ℝ) h * centeredBeta k)
  have hp := DPrime_actual_mean hk hh hrlo hrhi
  have hc : 1 - r ^ 2 ≠ 0 := by
    have hpos := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
    apply ne_of_gt
    nlinarith only [hpos]
  have hdp : DPrime (k : ℝ) h r =
      ((((k : ℝ) + (h : ℝ)) * mean k h r - (k : ℝ) - (h : ℝ) * r) *
        D (k : ℝ) h r) / (1 - r ^ 2) := by
    apply (eq_div_iff hc).2
    simpa only [mul_comm] using hp
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hden : risingProduct (k : ℝ) h * centeredBeta k ≠ 0 :=
    ne_of_gt (mul_pos (risingProduct_pos hkpos h) (centeredBeta_pos k))
  have hpow : (1 + r) ^ k = (1 + r) ^ (k - 1) * (1 + r) := by
    rw [← pow_succ]
    congr 1
    omega
  apply hd.congr_deriv
  rw [hdp]
  unfold normalizer normalizerRate centeredScale
  rw [hpow]
  field_simp [hc, hden]
  ring

theorem normalizer_continuousOn {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    ContinuousOn (normalizer k h) (Ioo (-1) 1) := by
  intro r hr
  exact (normalizer_hasDerivAt hk hh hr.1 hr.2).continuousAt.continuousWithinAt

theorem mean_continuousOn {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1) :
    ContinuousOn (mean k h) (Ioo (-1) 1) := by
  intro r hr
  exact (mean_hasDerivAt hk hh hr.1 hr.2).continuousAt.continuousWithinAt

theorem obstruction_eq_normalized_inner {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k h r = normalizer k h r * innerMass k h r := by
  unfold obstruction
  rw [outerMass_eq_closed hk hh hrlo hrhi]
  unfold normalizer
  rw [div_div_eq_mul_div]
  ring

def transformedKernel (k h : ℕ) (r t : ℝ) : ℝ :=
  (mean k h r) ^ 2 * (1 - t) *
    powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r (mean k h r * t) * normalizer k h r

/-- Actual fixed-interval representation of the normalized moving integral. -/
theorem obstruction_eq_fixed_integral {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 1)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    obstruction k h r = ∫ t in (0 : ℝ)..1, transformedKernel k h r t := by
  rw [obstruction_eq_normalized_inner hk hh hrlo hrhi]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1)
    (fun x => (mean k h r - x) * powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r x)
    (mean k h r)
  simp only [smul_eq_mul, mul_zero, mul_one] at hsub
  unfold innerMass
  rw [← hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold transformedKernel
  ring

/-- The quadratic differentiated simultaneously in its parameter and argument. -/
theorem Q_composed_hasDerivAt {u : ℝ → ℝ} {r δ : ℝ}
    (hu : HasDerivAt u δ r) :
    HasDerivAt (fun t => Q t (u t)) (2 * (u r - r) * δ - 2 * u r) r := by
  have hd := ((hu.pow 2).sub (((hasDerivAt_id r).const_mul 2).mul hu)).add_const 1
  convert hd using 1
  dsimp only [id_eq]
  ring

/-- The concrete weight differentiated along a parameter-dependent argument.
The factored form is valid at zero because the numerator exponent is positive. -/
theorem powerWeight_composed_hasDerivAt {u : ℝ → ℝ} {r δ K : ℝ} {a : ℕ}
    (ha : 0 < a) (hrlo : -1 < r) (hrhi : r < 1) (hu : HasDerivAt u δ r) :
    HasDerivAt (fun t => powerWeight a K t (u t))
      ((u r) ^ (a - 1) * (Q r (u r)) ^ (-K) *
        ((a : ℝ) * δ + (u r) * (-K) / Q r (u r) *
          (2 * (u r - r) * δ - 2 * u r))) r := by
  have hQ : Q r (u r) ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  have hd := (hu.pow a).mul
    ((Q_composed_hasDerivAt hu).rpow_const (p := -K) (Or.inl hQ))
  apply hd.congr_deriv
  rw [Real.rpow_sub_one hQ, ← pow_sub_one_mul (Nat.ne_of_gt ha) (u r)]
  ring

theorem transformedKernel_continuous (k h : ℕ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : Continuous (transformedKernel k h r) := by
  have hw : Continuous (fun t : ℝ =>
      powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r (mean k h r * t)) :=
    (powerWeight_continuous (k - 1 - h) ((k : ℝ) + 1 / 2) hrlo hrhi).comp
      (continuous_const.mul continuous_id)
  exact (((continuous_const.mul (continuous_const.sub continuous_id)).mul hw).mul continuous_const)

def kernelParameterBracket (k h : ℕ) (r t : ℝ) : ℝ :=
  let m := mean k h r
  let δ := meanPrime k h r
  let x := m * t
  let K := (k : ℝ) + 1 / 2
  2 * m * δ * (1 - t) * x + m ^ 2 * (1 - t) *
    (((k : ℝ) - (h : ℝ) - 1) * δ * t + x * (-K) / Q r x *
      (2 * (x - r) * δ * t - 2 * x)) +
    m ^ 2 * (1 - t) * x * normalizerRate k h r

def transformedKernelDerivative (k h : ℕ) (r t : ℝ) : ℝ :=
  normalizer k h r *
    powerWeight (k - 1 - h - 1) ((k : ℝ) + 1 / 2) r (mean k h r * t) *
      kernelParameterBracket k h r t

theorem transformedKernel_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (t : ℝ) :
    HasDerivAt (fun r => transformedKernel k h r t) (transformedKernelDerivative k h r t) r := by
  have hm : HasDerivAt (mean k h) (meanPrime k h r) r :=
    mean_hasDerivAt hk (by omega) hrlo hrhi
  have ha : 0 < k - 1 - h := by omega
  have hcast : ((k - 1 - h : ℕ) : ℝ) = (k : ℝ) - (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have hw := powerWeight_composed_hasDerivAt (K := (k : ℝ) + 1 / 2) ha hrlo hrhi (hm.mul_const t)
  have hn := normalizer_hasDerivAt hk (by omega : h ≤ k - 1) hrlo hrhi
  have hd := (((hm.pow 2).mul_const (1 - t)).mul hw).mul hn
  apply hd.congr_deriv
  unfold transformedKernelDerivative kernelParameterBracket powerWeight
  simp only [hcast, ← pow_sub_one_mul (Nat.ne_of_gt ha) (mean k h r * t)]
  ring

theorem transformedKernelDerivative_continuousOn {k h : ℕ}
    (hk : 2 ≤ k) (hh : h ≤ k - 2) :
    ContinuousOn (fun p : ℝ × ℝ => transformedKernelDerivative k h p.1 p.2)
      ((Ioo (-1) 1) ×ˢ univ) := by
  intro p hp
  have hrlo : -1 < p.1 := hp.1.1
  have hrhi : p.1 < 1 := hp.1.2
  have hm : ContinuousAt (fun z : ℝ × ℝ => mean k h z.1) p :=
    (mean_hasDerivAt (k := k) (h := h) hk (by omega) hrlo hrhi).continuousAt.comp continuousAt_fst
  have hn : ContinuousAt (fun z : ℝ × ℝ => normalizer k h z.1) p :=
    (normalizer_hasDerivAt (k := k) (h := h) hk (by omega) hrlo hrhi).continuousAt.comp continuousAt_fst
  have hx : ContinuousAt (fun z : ℝ × ℝ => mean k h z.1 * z.2) p := hm.mul continuousAt_snd
  have hq : ContinuousAt (fun z : ℝ × ℝ => Q z.1 (mean k h z.1 * z.2)) p := by
    unfold Q
    fun_prop
  have hqne : Q p.1 (mean k h p.1 * p.2) ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  have hcne : 1 - p.1 ^ 2 ≠ 0 := by
    have hp := mul_pos (show 0 < 1 - p.1 by linarith) (show 0 < 1 + p.1 by linarith)
    apply ne_of_gt
    nlinarith only [hp]
  have hδ : ContinuousAt (fun z : ℝ × ℝ => meanPrime k h z.1) p := by
    unfold meanPrime
    fun_prop (disch := assumption)
  have hω : ContinuousAt (fun z : ℝ × ℝ => normalizerRate k h z.1) p := by
    unfold normalizerRate
    fun_prop (disch := assumption)
  have hw : ContinuousAt (fun z : ℝ × ℝ =>
      powerWeight (k - 1 - h - 1) ((k : ℝ) + 1 / 2) z.1 (mean k h z.1 * z.2)) p := by
    exact (hx.pow _).mul (hq.rpow_const (Or.inl hqne))
  have hb : ContinuousAt (fun z : ℝ × ℝ => kernelParameterBracket k h z.1 z.2) p := by
    unfold kernelParameterBracket
    dsimp only
    fun_prop (disch := assumption)
  exact ((hn.mul hw).mul hb).continuousWithinAt

/-- Differentiation of the actual obstruction has now been reduced to a
finite integral of its explicitly proved parameter derivative. -/
theorem obstruction_hasDerivAt_integral {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (obstruction k h)
      (∫ t in (0 : ℝ)..1, transformedKernelDerivative k h r t) r := by
  have hd := BLN.parameter_integral_hasDerivAt (a := (0 : ℝ)) (b := 1) hrlo hrhi
    (fun t ht => transformedKernel_continuous k h ht.1 ht.2)
    (transformedKernelDerivative_continuousOn hk hh)
    (fun t ht x => transformedKernel_hasDerivAt hk hh ht.1 ht.2 x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hrlo hrhi] with t ht
  exact obstruction_eq_fixed_integral hk (by omega) ht.1 ht.2

def derivativePrimitive (k h : ℕ) (r t : ℝ) : ℝ :=
  normalizer k h r *
    powerWeight (k - 1 - h) ((k : ℝ) + 1 / 2) r (mean k h r * t) *
      BLN.ObstructionAlgebra.T k h r (mean k h r) t

/-- The cancellation of the differentiated kernel is the derivative of an
explicit polynomial times the actual weight, including at both endpoints. -/
theorem derivativePrimitive_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (t : ℝ) :
    HasDerivAt (derivativePrimitive k h r) (transformedKernelDerivative k h r t) t := by
  have ha : 0 < k - 1 - h := by omega
  have hcast : ((k - 1 - h : ℕ) : ℝ) = (k : ℝ) - (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
    ring
  have hQ : Q r (mean k h r * t) ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  have hc : 1 - r ^ 2 ≠ 0 := by
    have hp := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
    exact ne_of_gt (by nlinarith only [hp])
  have hw := (powerWeight_hasDerivAt_raw (k - 1 - h) ((k : ℝ) + 1 / 2)
    hrlo hrhi (mean k h r * t)).comp t ((hasDerivAt_id t).const_mul (mean k h r))
  have ht := BLN.ObstructionAlgebra.T_hasDerivAt k h r (mean k h r) t
  have hd := (hw.const_mul (normalizer k h r)).mul ht
  apply hd.congr_deriv
  have hb : kernelParameterBracket k h r t =
      BLN.ObstructionAlgebra.spatialBracket k h r (mean k h r) t :=
    BLN.ObstructionAlgebra.brackets_equal k h r (mean k h r) t hc hQ
  unfold transformedKernelDerivative
  rw [hb]
  simp only [Function.comp_apply]
  unfold BLN.ObstructionAlgebra.spatialBracket powerWeight
  dsimp only
  rw [Real.rpow_sub_one hQ]
  simp only [hcast, ← pow_sub_one_mul (Nat.ne_of_gt ha) (mean k h r * t)]
  ring

/-- The positive derivative expression for the actual obstruction. -/
def obstructionDerivative (k h : ℕ) (r : ℝ) : ℝ :=
  normalizer k h r * (mean k h r) ^ (k - h) *
    (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2)) / (1 - r ^ 2)

theorem derivativePrimitive_zero {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    (r : ℝ) : derivativePrimitive k h r 0 = 0 := by
  simp [derivativePrimitive, powerWeight, Nat.ne_of_gt (show 0 < k - 1 - h by omega)]

theorem derivativePrimitive_one {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    derivativePrimitive k h r 1 = obstructionDerivative k h r := by
  have hq := Q_pos (x := mean k h r) hrlo hrhi
  have hpow : (mean k h r) ^ (k - h) =
      (mean k h r) ^ (k - 1 - h) * mean k h r := by
    rw [← pow_succ]
    congr 1
    omega
  have hrpow : (Q r (mean k h r)) ^ (-((k : ℝ) - 1 / 2)) =
      (Q r (mean k h r)) ^ (-((k : ℝ) + 1 / 2)) * Q r (mean k h r) := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  unfold derivativePrimitive obstructionDerivative BLN.ObstructionAlgebra.T powerWeight
  simp only [mul_one, sub_self, mul_zero, add_zero, hpow, hrpow]
  unfold Q
  ring

/-- Closed derivative formula for the actual moment-integral obstruction.
All differentiation-under-the-integral and boundary terms are proved. -/
theorem obstruction_hasDerivAt {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) :
    HasDerivAt (obstruction k h) (obstructionDerivative k h r) r := by
  apply (obstruction_hasDerivAt_integral hk hh hrlo hrhi).congr_deriv
  have hcont : Continuous (transformedKernelDerivative k h r) := by
    apply continuous_iff_continuousOn_univ.2
    exact (transformedKernelDerivative_continuousOn hk hh).comp
      (continuous_const.prodMk continuous_id).continuousOn (by
        intro t _
        exact ⟨⟨hrlo, hrhi⟩, mem_univ t⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => derivativePrimitive_hasDerivAt hk hh hrlo hrhi t)
    (hcont.intervalIntegrable 0 1)
  simpa only [derivativePrimitive_zero hk hh r,
    derivativePrimitive_one hk hh hrlo hrhi, sub_zero] using hftc

theorem obstructionDerivative_pos {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2)
    {r : ℝ} (hrlo : -1 < r) (hrhi : r < 1) : 0 < obstructionDerivative k h r := by
  have hc : 0 < 1 - r ^ 2 := by
    have hp := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
    nlinarith only [hp]
  exact div_pos (mul_pos (mul_pos (normalizer_pos hk (by omega) hrlo hrhi)
    (pow_pos (mean_pos (by omega) hrlo hrhi) _))
    (Real.rpow_pos_of_pos (Q_pos hrlo hrhi) _)) hc

theorem obstruction_strictMono {k h : ℕ} (hk : 2 ≤ k) (hh : h ≤ k - 2) :
    StrictMonoOn (obstruction k h) (Ioo (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
  · intro r hr
    exact (obstruction_hasDerivAt hk hh hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(obstruction_hasDerivAt hk hh hr.1 hr.2).deriv]
    exact obstructionDerivative_pos hk hh hr.1 hr.2

end

end BLN.Analytic
