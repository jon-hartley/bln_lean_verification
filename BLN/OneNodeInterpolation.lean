import BLN.RakedInterpolation
import BLN.NeighborlinessFaces

/-!
# The single-node normalized interpolant

The primitive of `sin(t)^(2k-1)` is an actual raked polynomial. After
normalization it is globally nonnegative, has a zero of order at least
`2k` at the origin, and has no other zero curve point. Translation gives
the same conclusion at an arbitrary real parameter.
-/

namespace BLN.Geometry

noncomputable section

open Set Real Filter MeasureTheory Trigonometric AnalyticJets
open scoped BigOperators Topology

def oneNodePrimitive (k : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, sin u ^ (2 * k - 1)

theorem oneNodePrimitive_zero (k : ℕ) : oneNodePrimitive k 0 = 0 := by
  simp [oneNodePrimitive]

theorem oneNodePrimitive_raked_representation {k : ℕ} (hk : 1 ≤ k) :
    ∃ (c : ℝ) (a b : Fin k → ℝ), ∀ t,
      oneNodePrimitive k t = rakedPolynomial c a b t := by
  have hm : (fun t : ℝ => sin t ^ (2 * k - 1)) ∈ rakedHarmonicSpace k :=
    odd_harmonicSpace_le_raked hk (by simpa using shifted_sine_pow_mem 0 (2 * k - 1))
  obtain ⟨a, b, hab⟩ := hm
  let A : Fin k → ℝ := fun j => -b j / ((2 * j.val + 1 : ℕ) : ℝ)
  let B : Fin k → ℝ := fun j => a j / ((2 * j.val + 1 : ℕ) : ℝ)
  refine ⟨-rakedSum A B 0, A, B, ?_⟩
  intro t
  calc
    oneNodePrimitive k t = ∫ u in (0 : ℝ)..t, rakedSum a b u :=
      intervalIntegral.integral_congr (fun u _ => hab u)
    _ = rakedSum A B t - rakedSum A B 0 := integral_rakedSum a b t
    _ = rakedPolynomial (-rakedSum A B 0) A B t := by
      simp only [rakedPolynomial, rakedSum]
      ring

theorem oneNodePrimitive_add_pi {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    oneNodePrimitive k (t + π) = oneNodePrimitive k π - oneNodePrimitive k t := by
  obtain ⟨c, a, b, hab⟩ := oneNodePrimitive_raked_representation hk
  have hz : rakedPolynomial c a b 0 = 0 := by rw [← hab, oneNodePrimitive_zero]
  have hc := rakedPolynomial_add_pi c a b 0
  simp only [zero_add, hz, sub_zero] at hc
  rw [hab, rakedPolynomial_add_pi, hab, hab, hc]

theorem oneNodePrimitive_periodic {k : ℕ} (hk : 1 ≤ k) :
    Function.Periodic (oneNodePrimitive k) (2 * π) := by
  intro t
  have he : t + 2 * π = (t + π) + π := by ring
  rw [he, oneNodePrimitive_add_pi hk, oneNodePrimitive_add_pi hk]
  ring

theorem oneNodePrimitive_strictMonoOn (k : ℕ) :
    StrictMonoOn (oneNodePrimitive k) (Icc 0 π) := by
  intro u hu v hv huv
  have hc : Continuous (fun t : ℝ => sin t ^ (2 * k - 1)) := by fun_prop
  have hpos : 0 < ∫ t in u..v, sin t ^ (2 * k - 1) := by
    apply intervalIntegral.integral_pos huv hc.continuousOn
    · intro t ht
      exact pow_nonneg (sin_nonneg_of_mem_Icc
        ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩) _
    · refine ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact pow_pos (sin_pos_of_pos_of_lt_pi (by linarith [hu.1])
        (by linarith [hv.2])) _
  have hsub : oneNodePrimitive k v - oneNodePrimitive k u =
      ∫ t in u..v, sin t ^ (2 * k - 1) :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 v)
      (hc.intervalIntegrable 0 u)
  linarith

theorem oneNodePrimitive_pi_pos (k : ℕ) : 0 < oneNodePrimitive k π := by
  have h := oneNodePrimitive_strictMonoOn k (left_mem_Icc.mpr pi_pos.le)
    (right_mem_Icc.mpr pi_pos.le) pi_pos
  rwa [oneNodePrimitive_zero] at h

theorem oneNodePrimitive_fundamental {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Ico 0 (2 * π)) :
    0 ≤ oneNodePrimitive k t ∧ (oneNodePrimitive k t = 0 ↔ t = 0) := by
  have hstrict := oneNodePrimitive_strictMonoOn k
  by_cases htpi : t ≤ π
  · have hmem : t ∈ Icc 0 π := ⟨ht.1, htpi⟩
    have hn := hstrict.monotoneOn (left_mem_Icc.mpr pi_pos.le) hmem ht.1
    rw [oneNodePrimitive_zero] at hn
    refine ⟨hn, ?_⟩
    constructor
    · intro hz
      apply hstrict.injOn hmem (left_mem_Icc.mpr pi_pos.le)
      rwa [oneNodePrimitive_zero]
    · rintro rfl
      exact oneNodePrimitive_zero k
  · have hsub : t - π ∈ Icc 0 π := ⟨by linarith, by linarith [ht.2]⟩
    have hlt : oneNodePrimitive k (t - π) < oneNodePrimitive k π :=
      hstrict hsub (right_mem_Icc.mpr pi_pos.le) (by linarith [ht.2])
    have he : t = (t - π) + π := by ring
    have hp : 0 < oneNodePrimitive k t := by
      rw [he, oneNodePrimitive_add_pi hk]
      linarith
    exact ⟨hp.le, ⟨fun hz => False.elim (by linarith),
      fun hz => False.elim (by linarith [pi_pos])⟩⟩

theorem oneNodePrimitive_nonnegative {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    0 ≤ oneNodePrimitive k t := by
  obtain ⟨v, hv, htv⟩ := (oneNodePrimitive_periodic hk).exists_mem_Ico₀
    (by positivity : 0 < 2 * π) t
  rw [htv]
  exact (oneNodePrimitive_fundamental hk hv).1

theorem oneNodePrimitive_zero_iff_curve_eq {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    oneNodePrimitive k t = 0 ↔ symmetricMomentCurve k t = symmetricMomentCurve k 0 := by
  constructor
  · intro hz
    let H : ℝ → ℝ × CurveSpace k := fun u => (oneNodePrimitive k u, symmetricMomentCurve k u)
    have hp : Function.Periodic H (2 * π) := by
      intro u
      exact Prod.ext (oneNodePrimitive_periodic hk u) (periodic_symmetricMomentCurve k u)
    obtain ⟨v, hv, htv⟩ := hp.exists_mem_Ico₀ (by positivity : 0 < 2 * π) t
    have hG : oneNodePrimitive k t = oneNodePrimitive k v := congrArg Prod.fst htv
    have hU : symmetricMomentCurve k t = symmetricMomentCurve k v := congrArg Prod.snd htv
    have hv0 := (oneNodePrimitive_fundamental hk hv).2.mp (hG.symm.trans hz)
    simpa only [hv0] using hU
  · intro he
    obtain ⟨c, a, b, hab⟩ := oneNodePrimitive_raked_representation hk
    rw [hab, ← rakedAffine_curve, he, rakedAffine_curve, ← hab, oneNodePrimitive_zero]

theorem hasDerivAt_oneNodePrimitive (k : ℕ) (t : ℝ) :
    HasDerivAt (oneNodePrimitive k) (sin t ^ (2 * k - 1)) t := by
  have hc : Continuous (fun u : ℝ => sin u ^ (2 * k - 1)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem oneNodePrimitive_analyticAt {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    AnalyticAt ℝ (oneNodePrimitive k) t := by
  obtain ⟨c, a, b, hab⟩ := oneNodePrimitive_raked_representation hk
  rw [show oneNodePrimitive k = rakedPolynomial c a b from funext hab]
  exact rakedPolynomial_analyticAt c a b t

theorem oneNodePrimitive_order_lower {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k : ℕ) : ℕ∞) ≤ (oneNodePrimitive_analyticAt hk 0).order := by
  have hsin : (real_sin_analyticAt 0).order = 1 := by
    simpa only [sub_zero] using shifted_sin_order_center 0
  have hd : (oneNodePrimitive_analyticAt hk 0).deriv.order = ((2 * k - 1 : ℕ) : ℕ∞) := by
    have he := (oneNodePrimitive_analyticAt hk 0).deriv.order_congr
      (Eventually.of_forall fun t => (hasDerivAt_oneNodePrimitive k t).deriv)
    rw [← he, AnalyticAt.order_pow, hsin]
    simp
  have h := (succ_le_order_iff (oneNodePrimitive_analyticAt hk 0) (2 * k - 1)).mpr
    ⟨oneNodePrimitive_zero k, hd.ge⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] using h

/-- The normalized one-node polynomial exists in the actual curve
coordinates, is globally nonnegative, has full order `2k`, and has only
the prescribed zero curve point. -/
theorem exists_oneNode_interpolant_zero {k : ℕ} (hk : 1 ≤ k) :
    ∃ a b : Fin k → ℝ,
      (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      ((2 * k : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b 0).order ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t = symmetricMomentCurve k 0) := by
  obtain ⟨c, a, b, hab⟩ := oneNodePrimitive_raked_representation hk
  let I : ℝ := oneNodePrimitive k π
  have hI : 0 < I := oneNodePrimitive_pi_pos k
  have hz : rakedPolynomial c a b 0 = 0 := by rw [← hab, oneNodePrimitive_zero]
  have hc : 2 * c = I := by
    have hh := rakedPolynomial_add_pi c a b 0
    rw [zero_add, hz, sub_zero, ← hab] at hh
    exact hh.symm
  let s : ℝ := 2 / I
  have hs : 0 < s := by dsimp [s]; positivity
  have hsc : s * c = 1 := by
    dsimp [s]
    rw [div_mul_eq_mul_div, hc, div_self hI.ne']
  have he (t : ℝ) : rakedPolynomial 1 (s • a) (s • b) t = s * oneNodePrimitive k t := by
    rw [← hsc, rakedPolynomial_smul, hab]
  refine ⟨s • a, s • b, ?_, ?_, ?_⟩
  · intro t
    rw [he]
    exact mul_nonneg hs.le (oneNodePrimitive_nonnegative hk t)
  · have hf := (analyticAt_const (v := s)).mul (oneNodePrimitive_analyticAt hk 0)
    have hsorder : (analyticAt_const (v := s) (x := (0 : ℝ))).order = 0 :=
      (AnalyticAt.order_eq_zero_iff (analyticAt_const (v := s) (x := (0 : ℝ)))).mpr hs.ne'
    have hord : ((2 * k : ℕ) : ℕ∞) ≤ hf.order := by
      rw [AnalyticAt.order_mul, hsorder, zero_add]
      exact oneNodePrimitive_order_lower hk
    have ho := hf.order_congr (Eventually.of_forall fun t => (he t).symm)
    exact hord.trans_eq ho.symm
  · intro t
    rw [he, mul_eq_zero, or_iff_right hs.ne']
    exact oneNodePrimitive_zero_iff_curve_eq hk t

/-- Translation of the parameter preserves the normalized raked form
through the actual cosine/sine coefficient rotation. -/
theorem rakedPolynomial_sub_parameter {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (z t : ℝ) :
    rakedPolynomial c
      (fun j => a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * z) -
        b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * z))
      (fun j => a j * sin (((2 * j.val + 1 : ℕ) : ℝ) * z) +
        b j * cos (((2 * j.val + 1 : ℕ) : ℝ) * z)) t =
      rakedPolynomial c a b (t - z) := by
  unfold rakedPolynomial
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_sub, cos_sub, sin_sub]
  ring

theorem curve_sub_eq_zero_iff {k : ℕ} (hk : 0 < k) (z t : ℝ) :
    symmetricMomentCurve k (t - z) = symmetricMomentCurve k 0 ↔
      symmetricMomentCurve k t = symmetricMomentCurve k z := by
  rw [← singleton_support_zero_iff hk 0 (t - z),
    ← singleton_support_zero_iff hk z t,
    singleton_support_polynomial, singleton_support_polynomial]
  simp

/-- The single-node base at an arbitrary real parameter. -/
theorem exists_oneNode_interpolant {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    ∃ a b : Fin k → ℝ,
      (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      ((2 * k : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b z).order ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t = symmetricMomentCurve k z) := by
  obtain ⟨a, b, hn, ho, hz⟩ := exists_oneNode_interpolant_zero hk
  let A : Fin k → ℝ := fun j => a j * cos (((2 * j.val + 1 : ℕ) : ℝ) * z) -
    b j * sin (((2 * j.val + 1 : ℕ) : ℝ) * z)
  let B : Fin k → ℝ := fun j => a j * sin (((2 * j.val + 1 : ℕ) : ℝ) * z) +
    b j * cos (((2 * j.val + 1 : ℕ) : ℝ) * z)
  have he (t : ℝ) : rakedPolynomial 1 A B t = rakedPolynomial 1 a b (t - z) :=
    rakedPolynomial_sub_parameter 1 a b z t
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro t
    rw [he]
    exact hn (t - z)
  · have hf : AnalyticAt ℝ (rakedPolynomial 1 a b) (z - z) :=
      rakedPolynomial_analyticAt 1 a b (z - z)
    have hφ : AnalyticAt ℝ (fun t : ℝ => t - z) z := analyticAt_id.sub analyticAt_const
    have hd : deriv (fun t : ℝ => t - z) z ≠ 0 := by
      have hd' : deriv (fun t : ℝ => t - z) z = 1 := by
        simpa only [id_eq] using ((hasDerivAt_id z).sub_const z).deriv
      rw [hd']
      norm_num
    have hcomp := PolynomialMultiplicity.order_comp_of_deriv_ne_zero
      (φ := fun t : ℝ => t - z) hf hφ hd
    have hord : ((2 * k : ℕ) : ℕ∞) ≤ hf.order := by simpa only [sub_self] using ho
    have hcongr := (hf.comp (f := fun t : ℝ => t - z) hφ).order_congr
      (Eventually.of_forall fun t => (he t).symm)
    exact (hord.trans_eq hcomp.symm).trans_eq hcongr.symm
  · intro t
    rw [he, hz]
    exact curve_sub_eq_zero_iff (by omega) z t

/-- Every normalized interpolant with all `2k` vanishing conditions at
one node has the global positivity and exact zero set of the explicit
one-node primitive. This form is convenient for induction on the number
of distinct weighted nodes. -/
theorem oneNode_interpolant_nonnegative_and_zero_iff {k : ℕ} (hk : 1 ≤ k)
    (z : ℝ) (a b : Fin k → ℝ)
    (ho : ((2 * k : ℕ) : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b z).order) :
    (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t = symmetricMomentCurve k z) := by
  obtain ⟨a', b', hn', ho', hz'⟩ := exists_oneNode_interpolant hk z
  have he := rakedPolynomial_eq_of_orders hk a b a' b' 1
    (fun _ : Unit => z) (fun _ : Unit => 2 * k) z
    (fun _ _ _ => Subsingleton.elim _ _)
    (by intro i; simp only [sub_self, mem_Ioo]; constructor <;> linarith [pi_pos])
    (by simp) (fun _ => ho) (fun _ => ho')
  rw [he]
  exact ⟨hn', hz'⟩

end
end BLN.Geometry
