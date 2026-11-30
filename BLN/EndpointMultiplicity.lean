import BLN.EndpointPolynomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Exact orders of the endpoint zeros

Multiplicity is the standard `AnalyticAt.order` in `ℕ∞`. The proof
computes the order of the actual derivative sine product and transfers
it to its primitive, then to the normalized endpoint polynomial.
-/

namespace BLN.Trigonometric

noncomputable section

open Real Set Filter
open scoped Topology BigOperators

theorem real_sin_analyticAt (x : ℝ) : AnalyticAt ℝ sin x := by
  simpa only [Complex.sin_ofReal_re] using
    (Complex.differentiable_sin.analyticAt (x : ℂ)).re_ofReal

theorem real_cos_analyticAt (x : ℝ) : AnalyticAt ℝ cos x := by
  simpa only [Complex.cos_ofReal_re] using
    (Complex.differentiable_cos.analyticAt (x : ℂ)).re_ofReal

private theorem order_one_of_simple_zero {f : ℝ → ℝ} {z : ℝ}
    (hf : AnalyticAt ℝ f z) (hz : f z = 0) (hd : deriv f z ≠ 0) :
    hf.order = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, hf.order_eq_nat_iff]
  refine ⟨dslope f z, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hf
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · simpa only [dslope_same] using hd
  · exact Eventually.of_forall fun t => by
      simpa only [pow_one, hz, sub_zero] using (sub_smul_dslope f z t).symm

private theorem order_deriv_of_order_pos {f : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f z) (hn : 0 < n) (horder : hf.order = n) :
    hf.deriv.order = (n - 1 : ℕ) := by
  obtain ⟨g, hg, hgz, hfg⟩ := hf.order_eq_nat_iff.mp horder
  let H : ℝ → ℝ := fun t => (n : ℝ) * g t + (t - z) * deriv g t
  have hH : AnalyticAt ℝ H z :=
    (analyticAt_const.mul hg).add ((analyticAt_id.sub analyticAt_const).mul hg.deriv)
  have hHz : H z ≠ 0 := by
    dsimp [H]
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hgz
  apply hf.deriv.order_eq_nat_iff.mpr
  refine ⟨H, hH, hHz, ?_⟩
  have hgd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ g t :=
    hg.eventually_analyticAt.mono fun _ ht => ht.differentiableAt
  have heq : f =ᶠ[𝓝 z] fun t => (t - z) ^ n * g t := by
    simpa only [smul_eq_mul] using hfg
  filter_upwards [heq.deriv, hgd] with t ht hgt
  rw [ht]
  have hprod := ((((hasDerivAt_id t).sub_const z).pow n).mul hgt.hasDerivAt).deriv
  simp only [id_eq, mul_one, smul_eq_mul] at hprod ⊢
  rw [hprod]
  have hpow : (t - z) ^ n = (t - z) ^ (n - 1) * (t - z) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]
  dsimp [H]
  ring

private theorem order_of_deriv_order {f : ℝ → ℝ} {z : ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f z) (hz : f z = 0) (hderiv : hf.deriv.order = n) :
    hf.order = (n + 1 : ℕ) := by
  classical
  have hfinite : hf.order ≠ ⊤ := by
    intro htop
    have heq : f =ᶠ[𝓝 z] fun _ => 0 := hf.order_eq_top_iff.mp htop
    have hdz : ∀ᶠ t in 𝓝 z, deriv f t = 0 := by
      simpa only [deriv_const'] using heq.deriv
    have hh := hf.deriv.order_eq_top_iff.mpr hdz
    rw [hderiv] at hh
    exact ENat.coe_ne_top n hh
  let m := hf.order.toNat
  have hm : hf.order = (m : ℕ∞) := (ENat.coe_toNat hfinite).symm
  have hmpos : 0 < m := by
    by_contra hmnot
    have hmzero : m = 0 := by omega
    rw [hmzero] at hm
    exact (hf.order_eq_zero_iff.mp hm) hz
  have hd := order_deriv_of_order_pos hf hmpos hm
  rw [hderiv] at hd
  have hnm : n = m - 1 := by exact_mod_cast hd
  have he : m = n + 1 := by omega
  rw [hm, he]

theorem trigDerivative_analyticAt (p q : ℕ) (L s t : ℝ) :
    AnalyticAt ℝ (trigDerivative p q L s) t := by
  have hL : AnalyticAt ℝ (fun u : ℝ => u - L) t := analyticAt_id.sub analyticAt_const
  have hs : AnalyticAt ℝ (fun u : ℝ => u - s) t := analyticAt_id.sub analyticAt_const
  exact (((real_sin_analyticAt t).pow _).mul
    (((real_sin_analyticAt (t - L)).comp' (f := fun u : ℝ => u - L) hL).pow _)).mul
      ((real_sin_analyticAt (t - s)).comp' (f := fun u : ℝ => u - s) hs)

theorem rakedPolynomial_analyticAt {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) (t : ℝ) :
    AnalyticAt ℝ (Geometry.rakedPolynomial c a b) t := by
  apply analyticAt_const.add
  apply Finset.analyticAt_sum
  intro j hj
  exact
    (analyticAt_const.mul
      ((real_cos_analyticAt _).comp (analyticAt_const.mul analyticAt_id))).add
    (analyticAt_const.mul
      ((real_sin_analyticAt _).comp (analyticAt_const.mul analyticAt_id)))

theorem trigPrimitive_analyticAt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) : AnalyticAt ℝ (trigPrimitive p q L s) t := by
  obtain ⟨c, a, b, hab⟩ := trigPrimitive_raked_representation hp hq L s
  have heq : trigPrimitive p q L s = Geometry.rakedPolynomial c a b := funext hab
  rw [heq]
  exact rakedPolynomial_analyticAt c a b t

theorem endpointPolynomial_analyticAt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (L s t : ℝ) : AnalyticAt ℝ (endpointPolynomial p q L s) t := by
  have h := (analyticAt_const (v := (2 : ℝ))).mul (trigPrimitive_analyticAt hp hq L s t)
  simpa only [endpointPolynomial, div_eq_mul_inv] using
    h.mul (analyticAt_const (v := (trigOuter p q L s)⁻¹))

theorem shifted_sin_analyticAt (c t : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => sin (u - c)) t := by
  exact (real_sin_analyticAt (t - c)).comp' (f := fun u : ℝ => u - c)
    (analyticAt_id.sub analyticAt_const)

theorem shifted_sin_order_center (c : ℝ) :
    (shifted_sin_analyticAt c c).order = 1 := by
  apply order_one_of_simple_zero
  · simp
  · have hd := (((hasDerivAt_id c).sub_const c).sin).deriv
    simp [hd]

theorem trigDerivative_order_zero (p q : ℕ) {L s : ℝ}
    (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (trigDerivative_analyticAt p q L s 0).order = (2 * p - 1 : ℕ) := by
  have hsin : (real_sin_analyticAt 0).order = 1 := by
    apply order_one_of_simple_zero
    · exact sin_zero
    · simp [Real.deriv_sin]
  have hL : (shifted_sin_analyticAt L 0).order = 0 := by
    apply (shifted_sin_analyticAt L 0).order_eq_zero_iff.mpr
    simpa only [zero_sub, sin_neg, neg_ne_zero] using (sin_length_pos hL0 hLpi).ne'
  have hs' : (shifted_sin_analyticAt s 0).order = 0 := by
    apply (shifted_sin_analyticAt s 0).order_eq_zero_iff.mpr
    simpa only [zero_sub, sin_neg, neg_ne_zero] using
      (sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans hLpi)).ne'
  change ((((real_sin_analyticAt 0).pow (2 * p - 1)).mul
    ((shifted_sin_analyticAt L 0).pow (2 * q - 1))).mul
      (shifted_sin_analyticAt s 0)).order = _
  rw [AnalyticAt.order_mul, AnalyticAt.order_mul, AnalyticAt.order_pow,
    AnalyticAt.order_pow, hsin, hL, hs']
  simp

theorem trigDerivative_order_length (p q : ℕ) {L s : ℝ}
    (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (trigDerivative_analyticAt p q L s L).order = (2 * q - 1 : ℕ) := by
  have hsin : (real_sin_analyticAt L).order = 0 :=
    (real_sin_analyticAt L).order_eq_zero_iff.mpr (sin_length_pos hL0 hLpi).ne'
  have hs' : (shifted_sin_analyticAt s L).order = 0 :=
    (shifted_sin_analyticAt s L).order_eq_zero_iff.mpr (sin_inner_difference_pos hLpi hs).ne'
  change ((((real_sin_analyticAt L).pow (2 * p - 1)).mul
    ((shifted_sin_analyticAt L L).pow (2 * q - 1))).mul
      (shifted_sin_analyticAt s L)).order = _
  rw [AnalyticAt.order_mul, AnalyticAt.order_mul, AnalyticAt.order_pow,
    AnalyticAt.order_pow, hsin, shifted_sin_order_center, hs']
  simp

theorem trigPrimitive_order_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (trigPrimitive_analyticAt hp hq L s 0).order = (2 * p : ℕ) := by
  have hderiv : deriv (trigPrimitive p q L s) = trigDerivative p q L s :=
    funext fun t => (hasDerivAt_trigPrimitive p q L s t).deriv
  have hd : (trigPrimitive_analyticAt hp hq L s 0).deriv.order = (2 * p - 1 : ℕ) := by
    simpa only [hderiv] using trigDerivative_order_zero p q hL0 hLpi hs
  have h := order_of_deriv_order (trigPrimitive_analyticAt hp hq L s 0)
    (trigPrimitive_zero p q L s) hd
  simpa only [show 2 * p - 1 + 1 = 2 * p by omega] using h

theorem trigPrimitive_order_length {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    (trigPrimitive_analyticAt hp hq L s L).order = (2 * q : ℕ) := by
  have hderiv : deriv (trigPrimitive p q L s) = trigDerivative p q L s :=
    funext fun t => (hasDerivAt_trigPrimitive p q L s t).deriv
  have hd : (trigPrimitive_analyticAt hp hq L s L).deriv.order = (2 * q - 1 : ℕ) := by
    simpa only [hderiv] using trigDerivative_order_length p q hL0 hLpi hs
  have hz : trigPrimitive p q L s L = 0 := by
    rw [trigPrimitive_length hq, hphase]
  have h := order_of_deriv_order (trigPrimitive_analyticAt hp hq L s L) hz hd
  simpa only [show 2 * q - 1 + 1 = 2 * q by omega] using h

private theorem endpointPolynomial_order_eq_primitive {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L s t : ℝ}
    (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (endpointPolynomial_analyticAt hp hq L s t).order =
      (trigPrimitive_analyticAt hp hq L s t).order := by
  have ho := (trigOuter_pos (p := p) (q := q) hL0 hLpi hs).ne'
  have htwo : (analyticAt_const (𝕜 := ℝ) (x := t) (v := (2 : ℝ))).order = 0 := by
    rw [AnalyticAt.order_eq_zero_iff]
    norm_num
  have hinv : (analyticAt_const (𝕜 := ℝ) (x := t)
      (v := (trigOuter p q L s)⁻¹)).order = 0 := by
    rw [AnalyticAt.order_eq_zero_iff]
    exact inv_ne_zero ho
  change (((analyticAt_const (v := (2 : ℝ))).mul
    (trigPrimitive_analyticAt hp hq L s t)).mul
      (analyticAt_const (v := (trigOuter p q L s)⁻¹))).order = _
  rw [AnalyticAt.order_mul, AnalyticAt.order_mul, htwo, hinv, zero_add, add_zero]

/-- The normalized endpoint polynomial has exact zero multiplicity `2p` at zero. -/
theorem endpointPolynomial_order_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (endpointPolynomial_analyticAt hp hq L s 0).order = (2 * p : ℕ) := by
  rw [endpointPolynomial_order_eq_primitive hp hq hL0 hLpi hs]
  exact trigPrimitive_order_zero hp hq hL0 hLpi hs

/-- At the actual phase the second endpoint has exact zero multiplicity `2q`. -/
theorem endpointPolynomial_order_length {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0) :
    (endpointPolynomial_analyticAt hp hq L s L).order = (2 * q : ℕ) := by
  rw [endpointPolynomial_order_eq_primitive hp hq hL0 hLpi hs]
  exact trigPrimitive_order_length hp hq hL0 hLpi hs hphase

theorem trigDerivative_order_opposite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L) :
    (trigDerivative_analyticAt p q L s (s + π)).order = 1 := by
  apply order_one_of_simple_zero
  · exact trigDerivative_opposite_phase p q L s
  · rw [(hasDerivAt_trigDerivative_opposite hp hq L s).deriv]
    exact (trigWeight_pos hL0 hLpi hs).ne'

theorem trigPrimitive_order_opposite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0)
    (heq : trigInner p q L s = trigOuter p q L s) :
    (trigPrimitive_analyticAt hp hq L s (s + π)).order = 2 := by
  have hd : (trigPrimitive_analyticAt hp hq L s (s + π)).deriv.order = (1 : ℕ) := by
    simpa only [deriv_trigPrimitive] using trigDerivative_order_opposite hp hq hL0 hLpi hs
  exact order_of_deriv_order (trigPrimitive_analyticAt hp hq L s (s + π))
    ((trigPrimitive_opposite_zero_iff hp hq hphase).mpr heq) hd

/-- The additional zero at the opposite phase has exact multiplicity two. -/
theorem endpointPolynomial_order_opposite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {L s : ℝ} (hL0 : 0 < L) (hLpi : L < π) (hs : s ∈ Ioo 0 L)
    (hphase : phaseIntegral p q L s = 0)
    (heq : trigInner p q L s = trigOuter p q L s) :
    (endpointPolynomial_analyticAt hp hq L s (s + π)).order = 2 := by
  rw [endpointPolynomial_order_eq_primitive hp hq hL0 hLpi hs]
  exact trigPrimitive_order_opposite hp hq hL0 hLpi hs hphase heq

/-- Actual geometric criticality supplies the phase and exact extra double zero. -/
theorem endpointCritical_opposite_order {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L : ℝ} (hcrit : EndpointCritical p q L) :
    (endpointPolynomial_analyticAt hp (hp.trans hpq) L (endpointPhase p q L)
      (endpointPhase p q L + π)).order = 2 := by
  have hF := (endpointCritical_iff_obstruction hp hpq).mp hcrit
  have hs := endpointPhase_spec p q hF.1 hF.2.1
  apply endpointPolynomial_order_opposite hp (hp.trans hpq) hF.1 hF.2.1 hs.1 hs.2
  exact (trigInner_eq_trigOuter_iff hp hpq hF.1 hF.2.1 hs.1 hs.2).mpr hF.2.2

end

end BLN.Trigonometric
