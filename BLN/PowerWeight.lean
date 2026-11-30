import BLN.Problem
import BLN.Transport
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The actual projective power weight

These results apply to the concrete `BLN.Analytic.powerWeight` definition,
not to an abstract function assumed to satisfy the desired identities.
They establish its derivatives, continuity, signs, half-integer
normalization, and the derivative law required by endpoint transport.
The final BLN endpoint and balancing targets remain open.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem Q_hasDerivAt (r x : ℝ) : HasDerivAt (Q r) (2 * (x - r)) x := by
  have h := (((hasDerivAt_id x).pow 2).sub
    ((hasDerivAt_id x).const_mul (2 * r))).add_const 1
  apply h.congr_deriv
  dsimp only [id]
  norm_num
  ring

theorem Q_continuous (r : ℝ) : Continuous (Q r) :=
  (show Differentiable ℝ (Q r) from fun x => (Q_hasDerivAt r x).differentiableAt).continuous

/-- The product-rule derivative, valid at zero as well as elsewhere. -/
theorem powerWeight_hasDerivAt_raw (a : ℕ) (K : ℝ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (x : ℝ) :
    HasDerivAt (powerWeight a K r)
      ((a : ℝ) * x ^ (a - 1) * (Q r x) ^ (-K) +
        x ^ a * (2 * (x - r) * (-K) * (Q r x) ^ (-K - 1))) x := by
  exact (hasDerivAt_pow a x).mul
    ((Q_hasDerivAt r x).rpow_const (Or.inl (ne_of_gt (Q_pos hrlo hrhi))))

theorem powerWeight_differentiable (a : ℕ) (K : ℝ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : Differentiable ℝ (powerWeight a K r) :=
  fun x => (powerWeight_hasDerivAt_raw a K hrlo hrhi x).differentiableAt

theorem powerWeight_continuous (a : ℕ) (K : ℝ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : Continuous (powerWeight a K r) :=
  (powerWeight_differentiable a K hrlo hrhi).continuous

/-- Factored derivative away from zero. The signed natural power of `x`
is retained, so this also applies on the negative half-line. -/
theorem powerWeight_hasDerivAt (a : ℕ) (K : ℝ) {r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hx : x ≠ 0) :
    HasDerivAt (powerWeight a K r)
      (((a : ℝ) / x - 2 * K * (x - r) / Q r x) * powerWeight a K r x) x := by
  apply (powerWeight_hasDerivAt_raw a K hrlo hrhi x).congr_deriv
  have hQ : Q r x ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  rw [Real.rpow_sub_one hQ]
  unfold powerWeight
  by_cases ha : a = 0
  · subst a
    norm_num
    ring
  · simp only [← pow_sub_one_mul ha x]
    field_simp [hx, hQ]
    ring

/-- The zero-point regularity needed by transport is proved for the
actual weight, without assigning a logarithmic derivative there. -/
theorem powerWeight_regular_at_zero (a : ℕ) (K : ℝ) {r : ℝ}
    (ha : 0 < a) (hrlo : -1 < r) (hrhi : r < 1) :
    powerWeight a K r 0 = 0 ∧ DifferentiableAt ℝ (powerWeight a K r) 0 := by
  exact ⟨powerWeight_zero ha K r, powerWeight_differentiable a K hrlo hrhi 0⟩

/-- Exact conversion from a real half-integer exponent to a natural power
and the positive square root. -/
theorem powerWeight_half_integer (a k : ℕ) {r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    powerWeight a ((k : ℝ) + 1 / 2) r x =
      x ^ a / ((Q r x) ^ k * Real.sqrt (Q r x)) := by
  have hQ : 0 < Q r x := Q_pos hrlo hrhi
  unfold powerWeight
  rw [Real.rpow_neg hQ.le, Real.rpow_add hQ, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Reflection changes the arc parameter's sign and preserves the natural
power's actual parity. -/
theorem powerWeight_reflection (a : ℕ) (K r x : ℝ) :
    powerWeight a K r (-x) = (-1 : ℝ) ^ a * powerWeight a K (-r) x := by
  have hQ : Q r (-x) = Q (-r) x := by unfold Q; ring
  unfold powerWeight
  rw [hQ, neg_pow]
  ring

theorem powerWeight_reflection_odd {a : ℕ} (ha : Odd a) (K r x : ℝ) :
    powerWeight a K r (-x) = -powerWeight a K (-r) x := by
  have hQ : Q r (-x) = Q (-r) x := by unfold Q; ring
  unfold powerWeight
  rw [hQ, ha.neg_pow]
  ring

/-- Increasing the denominator exponent by one divides the actual weight
by the projective quadratic. -/
theorem powerWeight_increment (a : ℕ) (K : ℝ) {r x : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    powerWeight a (K + 1) r x = powerWeight a K r x / Q r x := by
  have hQ : Q r x ≠ 0 := ne_of_gt (Q_pos hrlo hrhi)
  unfold powerWeight
  have hexp : -(K + 1) = -K - 1 := by ring
  rw [hexp, Real.rpow_sub_one hQ]
  ring

/-- The two modules use definitionally identical quadratics. -/
theorem Q_eq_transport_Q (r x : ℝ) : Q r x = BLN.Transport.Q r x := rfl

/-- Actual physical weight derivative in precisely the form consumed by
the transport theorem. The cast of the natural subtraction is justified
by the positive endpoint multiplicity hypothesis. -/
theorem physical_weight_transport_derivative {p q : ℕ} (hp : 1 ≤ p)
    {r x : ℝ} (hrlo : -1 < r) (hrhi : r < 1) (hx : x ≠ 0) :
    HasDerivAt (powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r)
      (((2 * (p : ℝ) - 1) / x -
        BLN.Transport.C (p : ℝ) (q : ℝ) * (x - r) / BLN.Transport.Q r x) *
        powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r x) x := by
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub htwo]
    norm_num
  have h := powerWeight_hasDerivAt (2 * p - 1)
    ((p : ℝ) + (q : ℝ) + 1 / 2) hrlo hrhi hx
  apply h.congr_deriv
  rw [hcast, Q_eq_transport_Q]
  unfold BLN.Transport.C
  ring

/-- An explicit tail bound, uniform in `r ≤ 1`. For `x ≥ 2` the
quadratic is at least `x²/4`. -/
theorem powerWeight_tail_bound (a : ℕ) {K r x : ℝ}
    (hK : 0 ≤ K) (hr : r ≤ 1) (hx : 2 ≤ x) :
    powerWeight a K r x ≤ (4 : ℝ) ^ K * x ^ ((a : ℝ) - 2 * K) := by
  have hx0 : 0 < x := by linarith
  have hprod : 0 ≤ (1 - r) * x := mul_nonneg (sub_nonneg.mpr hr) hx0.le
  have hquadratic : 0 ≤ (x - 2) * (3 * x - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hQ : x ^ 2 / 4 ≤ Q r x := by
    unfold Q
    nlinarith
  have hbase : 0 < x ^ 2 / 4 := div_pos (pow_pos hx0 2) (by norm_num)
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hQ (neg_nonpos.mpr hK)
  have hexponents : x ^ a * (x ^ 2) ^ (-K) = x ^ ((a : ℝ) - 2 * K) := by
    rw [← Real.rpow_natCast x a, ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    ring
  have hnormal : x ^ a * (x ^ 2 / 4) ^ (-K) =
      (4 : ℝ) ^ K * x ^ ((a : ℝ) - 2 * K) := by
    rw [Real.div_rpow (sq_nonneg x) (by norm_num),
      Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), div_inv_eq_mul]
    calc
      x ^ a * ((x ^ 2) ^ (-K) * (4 : ℝ) ^ K) =
          (4 : ℝ) ^ K * (x ^ a * (x ^ 2) ^ (-K)) := by ring
      _ = _ := by rw [hexponents]
  calc
    powerWeight a K r x = x ^ a * (Q r x) ^ (-K) := rfl
    _ ≤ x ^ a * (x ^ 2 / 4) ^ (-K) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg hx0.le a)
    _ = _ := hnormal

theorem powerWeight_isBigO_atTop (a : ℕ) {K r : ℝ}
    (hK : 0 ≤ K) (hrlo : -1 < r) (hrhi : r < 1) :
    Asymptotics.IsBigO atTop (powerWeight a K r)
      (fun x : ℝ => x ^ ((a : ℝ) - 2 * K)) := by
  apply Asymptotics.IsBigO.of_bound ((4 : ℝ) ^ K)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (powerWeight_nonneg hrlo hrhi hx0),
    abs_of_nonneg (Real.rpow_nonneg hx0 ((a : ℝ) - 2 * K))] using
    powerWeight_tail_bound a hK hrhi.le hx

/-- Concrete positive-half-line integrability for the exact sharp tail
condition `a + 1 < 2K`. Continuity handles the finite portion near zero. -/
theorem powerWeight_integrableOn_Ici_zero (a : ℕ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) + 1 < 2 * K) :
    IntegrableOn (powerWeight a K r) (Ici (0 : ℝ)) := by
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hK : 0 ≤ K := by linarith
  have hexponent : (a : ℝ) - 2 * K < -1 := by linarith
  exact ((powerWeight_continuous a K hrlo hrhi).locallyIntegrable.locallyIntegrableOn
    (Ici (0 : ℝ))).integrableOn_of_isBigO_atTop
      (powerWeight_isBigO_atTop a hK hrlo hrhi)
      (integrableAtFilter_rpow_atTop_iff.mpr hexponent)

/-- Absolute integrability of the actual signed power weight on the real
line. Reflection supplies the negative tail without changing its parity. -/
theorem powerWeight_integrable (a : ℕ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) + 1 < 2 * K) :
    Integrable (powerWeight a K r) := by
  have hpositive := powerWeight_integrableOn_Ici_zero a hrlo hrhi hdegree
  have hnegative : IntegrableOn (powerWeight a K r) (Iic (0 : ℝ)) := by
    have hm0 := powerWeight_integrableOn_Ici_zero a
      (K := K) (r := -r) (by linarith) (by linarith) hdegree
    have hm : IntegrableOn (fun x => powerWeight a K (-r) (-x)) (Iic (0 : ℝ)) :=
      MeasureTheory.IntegrableOn.comp_neg_Iic (c := (0 : ℝ))
        (by simpa only [neg_zero] using hm0)
    have hm' : IntegrableOn (fun x => (-1 : ℝ) ^ a * powerWeight a K r x) (Iic (0 : ℝ)) := by
      simpa only [powerWeight_reflection, neg_neg, neg_zero] using hm
    have hc : (-1 : ℝ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
    have hm'' := hm'.const_mul (((-1 : ℝ) ^ a)⁻¹)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using hm''
  have hu := hnegative.union hpositive
  simpa only [Iic_union_Ici, integrableOn_univ] using hu

theorem powerWeight_mul_pow (a n : ℕ) (K r x : ℝ) :
    x ^ n * powerWeight a K r x = powerWeight (a + n) K r x := by
  unfold powerWeight
  rw [pow_add]
  ring

theorem powerWeight_monomial_integrable (a n : ℕ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1)
    (hdegree : (a : ℝ) + (n : ℝ) + 1 < 2 * K) :
    Integrable (fun x => x ^ n * powerWeight a K r x) := by
  have h := powerWeight_integrable (a + n) hrlo hrhi (by simpa only [Nat.cast_add] using hdegree)
  simpa only [powerWeight_mul_pow] using h

theorem powerWeight_linear_integrable (a : ℕ) (t : ℝ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) + 2 < 2 * K) :
    Integrable (fun x => (t - x) * powerWeight a K r x) := by
  have h0 := powerWeight_integrable a hrlo hrhi (by linarith)
  have h1 : Integrable (fun x => x * powerWeight a K r x) := by
    simpa only [pow_one] using
      powerWeight_monomial_integrable a 1 hrlo hrhi (by norm_num; linarith)
  simpa only [sub_mul] using (h0.const_mul t).sub h1

/-- The actual weight tends to zero at the positive tail whenever its
tail exponent is negative. -/
theorem powerWeight_tendsto_zero_atTop (a : ℕ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) < 2 * K) :
    Tendsto (powerWeight a K r) atTop (𝓝 0) := by
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have hK : 0 ≤ K := by linarith
  apply (powerWeight_isBigO_atTop a hK hrlo hrhi).trans_tendsto
  have hexp : (a : ℝ) - 2 * K = -(2 * K - (a : ℝ)) := by ring
  rw [hexp]
  exact tendsto_rpow_neg_atTop (by linarith)

theorem powerWeight_tendsto_zero_atBot (a : ℕ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) < 2 * K) :
    Tendsto (powerWeight a K r) atBot (𝓝 0) := by
  have h := (powerWeight_tendsto_zero_atTop a
    (K := K) (r := -r) (by linarith) (by linarith) hdegree).comp tendsto_neg_atBot_atTop
  have h' := h.const_mul ((-1 : ℝ) ^ a)
  have hc : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
    rw [← mul_pow]
    norm_num
  simpa only [Function.comp_apply, powerWeight_reflection, neg_neg, mul_zero,
    ← mul_assoc, hc, one_mul] using h'

/-- Decay of the exact quadratic transport boundary term follows from
the two concrete higher-degree weight limits. -/
theorem transport_boundary_tendsto_zero (a : ℕ) (p q μ : ℝ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) + 2 < 2 * K) :
    Tendsto (fun x => BLN.Transport.P p q r μ x * powerWeight a K r x) atBot (𝓝 0) := by
  have h1 := powerWeight_tendsto_zero_atBot (a + 1) hrlo hrhi
    (by norm_num; linarith : ((a + 1 : ℕ) : ℝ) < 2 * K)
  have h2 := powerWeight_tendsto_zero_atBot (a + 2) hrlo hrhi
    (by norm_num; linarith : ((a + 2 : ℕ) : ℝ) < 2 * K)
  have h := ((h1.const_mul (BLN.Transport.A p q r μ)).sub
    (h2.const_mul (BLN.Transport.B q))).div_const (BLN.Transport.denominator p q r μ)
  have heq : (fun x => BLN.Transport.P p q r μ x * powerWeight a K r x) =
      (fun x => (BLN.Transport.A p q r μ * powerWeight (a + 1) K r x -
        BLN.Transport.B q * powerWeight (a + 2) K r x) /
          BLN.Transport.denominator p q r μ) := by
    funext x
    unfold BLN.Transport.P powerWeight
    rw [pow_add, pow_add]
    norm_num
    ring
  rw [heq]
  simpa only [mul_zero, sub_zero, zero_div] using h

/-- Every projective moment in its stated convergence range is the
integral of an absolutely integrable concrete function. -/
theorem moment_integrable {k j : ℕ} (hj : j < 2 * k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    Integrable (powerWeight j ((k : ℝ) + 1 / 2) r) := by
  have hjr : (j : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hj
  exact powerWeight_integrable j hrlo hrhi (by linarith)

/-- Strict positivity of the actual projective moments. -/
theorem moment_pos {k j : ℕ} (hj : j < 2 * k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < moment k j r := by
  let f : ℝ → ℝ := powerWeight j ((k : ℝ) + 1 / 2) r
  have hfi : IntegrableOn f (Ioi (0 : ℝ)) := (moment_integrable hj hrlo hrhi).integrableOn
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (powerWeight_pos hrlo hrhi hx).le
  have hsupp : Function.support f ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨ne_of_gt (powerWeight_pos hrlo hrhi hx), hx⟩
  change 0 < ∫ x in Ioi (0 : ℝ), f x
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hfi).2
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The concrete moment-ratio mean is positive whenever the dimension
parameter is nonzero; the physical index range is a special case. -/
theorem mean_pos {k h : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < mean k h r := by
  unfold mean
  exact div_pos (moment_pos (by omega : k - h < 2 * k) hrlo hrhi)
    (moment_pos (by omega : k - 1 - h < 2 * k) hrlo hrhi)

/-- The concrete power-weight endpoint sign step.

All derivative, regularity, integrability, decay, and positive-kernel
hypotheses of `Transport.incremented_integral_obstruction_pos` are now
discharged for the actual physical weight. The remaining hypotheses are
the old critical signed integral and the two scalar bounds on `r` and `μ`.
Identifying `μ` and the transported mean with the ratios of the manuscript's
moments, and proving those scalar bounds at their critical parameters,
remain separate tasks. -/
theorem physical_incremented_signed_obstruction_pos {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {r μ : ℝ}
    (hr : 1 / BLN.Transport.C (p : ℝ) (q : ℝ) < r) (hrhi : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hcritical : (∫ x in Iic μ,
      (μ - x) * powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r x) = 0) :
    0 < BLN.Transport.obstruction
      (powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) r)
      (BLN.Transport.ν (p : ℝ) (q : ℝ) r μ) := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let w : ℝ → ℝ := powerWeight a K r
  have ha : 0 < a := by dsimp [a]; omega
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : (a : ℝ) = 2 * (p : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub htwo]
    norm_num
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hC : 0 < BLN.Transport.C (p : ℝ) (q : ℝ) :=
    BLN.Transport.C_pos hp0 hq0.le
  have hr0 : 0 < r := lt_trans (one_div_pos.mpr hC) hr
  have hrlo : -1 < r := by linarith
  have hdegree : (a : ℝ) + 2 < 2 * K := by
    dsimp [K]
    rw [hcast]
    linarith
  have hkfun : (fun x => w x / BLN.Transport.Q r x) = powerWeight a (K + 1) r := by
    funext x
    exact (powerWeight_increment a K hrlo hrhi).symm
  have hkpoint : ∀ x, w x / BLN.Transport.Q r x = powerWeight a (K + 1) r x :=
    fun x => congrFun hkfun x
  have hk : Integrable (fun x => w x / BLN.Transport.Q r x) := by
    rw [hkfun]
    exact powerWeight_integrable a hrlo hrhi (by linarith)
  have hxk : Integrable (fun x => x * (w x / BLN.Transport.Q r x)) := by
    have hnew := powerWeight_monomial_integrable a 1
      (K := K + 1) hrlo hrhi (by norm_num; linarith)
    simpa only [pow_one, hkpoint] using hnew
  have hw0 : w 0 = 0 := powerWeight_zero ha K r
  have hwd0 : DifferentiableAt ℝ w 0 := powerWeight_differentiable a K hrlo hrhi 0
  have hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * (p : ℝ) - 1) / x -
        BLN.Transport.C (p : ℝ) (q : ℝ) * (x - r) / BLN.Transport.Q r x) * w x) x := by
    intro x hx
    exact physical_weight_transport_derivative hp hrlo hrhi hx
  have hwpositive : ∀ x, 0 < x → 0 < w x := by
    intro x hx
    exact powerWeight_pos hrlo hrhi hx
  have hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ) :=
    (powerWeight_linear_integrable a μ hrlo hrhi hdegree).integrableOn
  have hdecay : Tendsto
      (fun x => BLN.Transport.P (p : ℝ) (q : ℝ) r μ x * w x) atBot (𝓝 0) :=
    transport_boundary_tendsto_zero a (p : ℝ) (q : ℝ) μ hrlo hrhi hdegree
  have h := BLN.Transport.incremented_integral_obstruction_pos
    hp0 hq0 hr hrhi hμ0 hμ1 hw0 hwd0 hwd hwpositive
    hk.integrableOn hxk.integrableOn hk.integrableOn hxk.integrableOn hold hcritical hdecay
  rw [hkfun] at h
  exact h

/-- Concrete endpoint sign step using only the exact positive transport
bracket. The stronger reference-parameter estimate is unnecessary here. -/
theorem physical_incremented_signed_obstruction_pos_of_bracket {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {r μ : ℝ}
    (hr0 : 0 ≤ r) (hrhi : r < 1) (hμ0 : 0 < μ)
    (hbracket : μ < BLN.Transport.C (p : ℝ) (q : ℝ) * r)
    (hcritical : (∫ x in Iic μ,
      (μ - x) * powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r x) = 0) :
    0 < BLN.Transport.obstruction
      (powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) r)
      (BLN.Transport.ν (p : ℝ) (q : ℝ) r μ) := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let w : ℝ → ℝ := powerWeight a K r
  have ha : 0 < a := by dsimp [a]; omega
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : (a : ℝ) = 2 * (p : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub htwo]
    norm_num
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hrlo : -1 < r := by linarith
  have hdegree : (a : ℝ) + 2 < 2 * K := by dsimp [K]; rw [hcast]; linarith
  have hkfun : (fun x => w x / BLN.Transport.Q r x) = powerWeight a (K + 1) r := by
    funext x
    exact (powerWeight_increment a K hrlo hrhi).symm
  have hkpoint : ∀ x, w x / BLN.Transport.Q r x = powerWeight a (K + 1) r x :=
    fun x => congrFun hkfun x
  have hk : Integrable (fun x => w x / BLN.Transport.Q r x) := by
    rw [hkfun]
    exact powerWeight_integrable a hrlo hrhi (by linarith)
  have hxk : Integrable (fun x => x * (w x / BLN.Transport.Q r x)) := by
    have hnew := powerWeight_monomial_integrable a 1
      (K := K + 1) hrlo hrhi (by norm_num; linarith)
    simpa only [pow_one, hkpoint] using hnew
  have hw0 : w 0 = 0 := powerWeight_zero ha K r
  have hwd0 : DifferentiableAt ℝ w 0 := powerWeight_differentiable a K hrlo hrhi 0
  have hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * (p : ℝ) - 1) / x -
        BLN.Transport.C (p : ℝ) (q : ℝ) * (x - r) / BLN.Transport.Q r x) * w x) x := by
    intro x hx
    exact physical_weight_transport_derivative hp hrlo hrhi hx
  have hwpositive : ∀ x, 0 < x → 0 < w x := by
    intro x hx
    exact powerWeight_pos hrlo hrhi hx
  have hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ) :=
    (powerWeight_linear_integrable a μ hrlo hrhi hdegree).integrableOn
  have hdecay : Tendsto
      (fun x => BLN.Transport.P (p : ℝ) (q : ℝ) r μ x * w x) atBot (𝓝 0) :=
    transport_boundary_tendsto_zero a (p : ℝ) (q : ℝ) μ hrlo hrhi hdegree
  have h := BLN.Transport.incremented_integral_obstruction_pos_of_bracket
    hp0 hq0 hr0 hrhi hμ0 hbracket hw0 hwd0 hwd hwpositive
    hk.integrableOn hxk.integrableOn hk.integrableOn hxk.integrableOn hold hcritical hdecay
  rw [hkfun] at h
  exact h

end

end BLN.Analytic
