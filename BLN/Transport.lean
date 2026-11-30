import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Algebra and sign of the BLN endpoint transport

This module verifies the exact rational identity used when the larger
endpoint multiplicity is increased. It also verifies the positivity of its
critical boundary term and the final conditional supporting-tangent
inference.

The parameters below are real numbers; the algebraic identity does not
require integrality. Physical endpoint multiplicities are a special case.
`P_hasDerivAt` proves the analytic derivative of the transport polynomial.
The generic improper FTC transfer and critical tangent identity are proved
under explicit derivative, integrability, and boundary-decay hypotheses on
the weight. Verifying those hypotheses for the manuscript's specific power
weight, identifying the transported mean, proving the critical-parameter
lower bound, and the geometric reduction remain outside this module.
The supporting-tangent inequality for a generic signed kernel is proved
directly from integral positivity; the final theorem combines it with FTC
and the positive critical boundary term.
-/

namespace BLN.Transport

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

/-- The positive quadratic used in the projective integrals. -/
def Q (r x : ℝ) : ℝ := x ^ 2 - 2 * r * x + 1

/-- Twice the total multiplicity parameter plus one. -/
def C (p q : ℝ) : ℝ := 2 * (p + q) + 1

/-- The denominator in the formula for the incremented positive-side mean. -/
def D (p q r μ : ℝ) : ℝ :=
  (2 * q + 1) * (1 - r ^ 2) + 2 * p * r ^ 2 + 2 * q * r * μ

def A (p q r μ : ℝ) : ℝ := C p q * r + 2 * q * μ

def B (q : ℝ) : ℝ := 2 * q + 1

def denominator (p q r μ : ℝ) : ℝ := C p q * D p q r μ

def ν (p q r μ : ℝ) : ℝ := (2 * p * r + 2 * q * μ) / D p q r μ

def α (p q r μ : ℝ) : ℝ :=
  2 * q * (2 * q + 1) / denominator p q r μ

def P (p q r μ x : ℝ) : ℝ :=
  x * (A p q r μ - B q * x) / denominator p q r μ

/-- The derivative of `P` in `x`, proved by `P_hasDerivAt`. -/
def PDerivative (p q r μ x : ℝ) : ℝ :=
  (A p q r μ - 2 * B q * x) / denominator p q r μ

/-- The explicit derivative really is the derivative of the transport
polynomial; no nonzero-denominator hypothesis is needed for this assertion. -/
theorem P_hasDerivAt (p q r μ x : ℝ) :
    HasDerivAt (P p q r μ) (PDerivative p q r μ x) x := by
  have hlin := ((hasDerivAt_id x).const_mul (B q)).const_sub (A p q r μ)
  have hprod := ((hasDerivAt_id x).mul hlin).div_const (denominator p q r μ)
  apply hprod.congr_deriv
  unfold PDerivative
  dsimp only [id]
  ring

/-- Exact transport identity after clearing the common denominator and
cancelling the factor `x` in the logarithmic derivative of the weight.
This polynomial identity is valid without any side conditions. -/
theorem transport_cleared (p q r μ x : ℝ) :
    C p q * (2 * p * r + 2 * q * μ - x * D p q r μ) =
      2 * q * (2 * q + 1) * (μ - x) * Q r x +
      Q r x * (A p q r μ - 2 * B q * x) +
      ((2 * p - 1) * Q r x - C p q * x * (x - r)) *
        (A p q r μ - B q * x) := by
  unfold A B C D Q
  ring

/-- Rational version with the removable `x` denominator already cancelled.
Unlike the logarithmic-derivative version, it is valid also at `x = 0`. -/
theorem transport_identity_cancelled (p q r μ x : ℝ)
    (hC : C p q ≠ 0) (hD : D p q r μ ≠ 0) :
    ν p q r μ - x =
      α p q r μ * (μ - x) * Q r x +
      Q r x * PDerivative p q r μ x +
      (((2 * p - 1) * Q r x - C p q * x * (x - r)) *
        (A p q r μ - B q * x)) / denominator p q r μ := by
  unfold ν α PDerivative denominator
  field_simp [hC, hD]
  have h := congrArg (fun z : ℝ => z * D p q r μ) (transport_cleared p q r μ x)
  dsimp only at h
  nlinarith [h]

/-- The exact pointwise algebra obtained from the transport differential
identity by dividing by the weight and multiplying by `Q`.
Here `C * (x-r)` is `(k+1/2) * Q'(x)` with `k=p+q`. -/
theorem transport_identity (p q r μ x : ℝ)
    (hC : C p q ≠ 0) (hD : D p q r μ ≠ 0) (hx : x ≠ 0) :
    ν p q r μ - x =
      α p q r μ * (μ - x) * Q r x +
      Q r x * PDerivative p q r μ x +
      ((2 * p - 1) * Q r x / x - C p q * (x - r)) * P p q r μ x := by
  have hcancel :
      ((2 * p - 1) * Q r x / x - C p q * (x - r)) * P p q r μ x =
      (((2 * p - 1) * Q r x - C p q * x * (x - r)) *
        (A p q r μ - B q * x)) / denominator p q r μ := by
    unfold P denominator
    field_simp [hx, hC, hD]
    ring
  rw [hcancel]
  exact transport_identity_cancelled p q r μ x hC hD

/-- Actual pointwise differential transport, assuming the explicitly
stated derivative law for the weight at a nonzero point. -/
theorem transport_hasDerivAt {w : ℝ → ℝ} (p q r μ x : ℝ)
    (hC : C p q ≠ 0) (hD : D p q r μ ≠ 0) (hx : x ≠ 0)
    (hQ : Q r x ≠ 0)
    (hw : HasDerivAt w
      (((2 * p - 1) / x - C p q * (x - r) / Q r x) * w x) x) :
    HasDerivAt (fun y => P p q r μ y * w y)
      ((ν p q r μ - x) * w x / Q r x - α p q r μ * (μ - x) * w x) x := by
  apply ((P_hasDerivAt p q r μ x).mul hw).congr_deriv
  have h := congrArg (fun z : ℝ => z * w x * Q r x)
    (transport_identity p q r μ x hC hD hx)
  field_simp [hx, hQ] at h ⊢
  nlinarith [h]

/-- The removable zero point is handled directly by the product rule;
no logarithmic-derivative formula at zero is assumed. -/
theorem transport_hasDerivAt_zero {w : ℝ → ℝ} (p q r μ : ℝ)
    (hw0 : w 0 = 0) (hwd : DifferentiableAt ℝ w 0) :
    HasDerivAt (fun y => P p q r μ y * w y)
      ((ν p q r μ - 0) * w 0 / Q r 0 - α p q r μ * (μ - 0) * w 0) 0 := by
  have h := (P_hasDerivAt p q r μ 0).mul hwd.hasDerivAt
  simpa only [hw0, P, zero_mul, zero_div, mul_zero, add_zero, sub_zero] using h

/-- The improper FTC actually integrates the transport identity.

All analytic obligations on the weight are explicit: the derivative law
away from zero, differentiability and vanishing at zero, integrability of
the two weighted terms, and decay of `P * w` at minus infinity. -/
theorem integrated_transport {w : ℝ → ℝ} (p q r μ : ℝ)
    (hC : C p q ≠ 0) (hD : D p q r μ ≠ 0) (hQ : ∀ x, Q r x ≠ 0)
    (hw0 : w 0 = 0) (hwd0 : DifferentiableAt ℝ w 0)
    (hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * p - 1) / x - C p q * (x - r) / Q r x) * w x) x)
    (hnew : IntegrableOn (fun x => (ν p q r μ - x) * w x / Q r x) (Iic μ))
    (hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ))
    (hdecay : Tendsto (fun x => P p q r μ x * w x) atBot (𝓝 0)) :
    (∫ x in Iic μ, (ν p q r μ - x) * w x / Q r x) =
      α p q r μ * (∫ x in Iic μ, (μ - x) * w x) + P p q r μ μ * w μ := by
  have hderiv : ∀ x ∈ Iic μ,
      HasDerivAt (fun y => P p q r μ y * w y)
        ((ν p q r μ - x) * w x / Q r x - α p q r μ * ((μ - x) * w x)) x := by
    intro x _
    by_cases hx : x = 0
    · subst x
      simpa only [mul_assoc] using transport_hasDerivAt_zero p q r μ hw0 hwd0
    · simpa only [mul_assoc] using
        transport_hasDerivAt p q r μ x hC hD hx (hQ x) (hwd x hx)
  have hint : IntegrableOn
      (fun x => (ν p q r μ - x) * w x / Q r x - α p q r μ * ((μ - x) * w x))
      (Iic μ) := hnew.sub (hold.const_mul (α p q r μ))
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint hdecay
  rw [integral_sub hnew (hold.const_mul (α p q r μ)), integral_const_mul, sub_zero] at hftc
  linarith

/-- At an old critical zero, the integrated transport identity has the
precise supporting-tangent value used by the manuscript.

The second integral is the proposed derivative of the new obstruction;
the separate differentiation theorem for that obstruction is not assumed
or asserted here. This theorem establishes the integral identity itself. -/
theorem critical_tangent_integral_identity {w : ℝ → ℝ} (p q r μ : ℝ)
    (hC : C p q ≠ 0) (hD : D p q r μ ≠ 0) (hQ : ∀ x, Q r x ≠ 0)
    (hw0 : w 0 = 0) (hwd0 : DifferentiableAt ℝ w 0)
    (hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * p - 1) / x - C p q * (x - r) / Q r x) * w x) x)
    (hmoment : IntegrableOn (fun x => (μ - x) * w x / Q r x) (Iic μ))
    (hkernel : IntegrableOn (fun x => w x / Q r x) (Iic μ))
    (hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ))
    (hcritical : (∫ x in Iic μ, (μ - x) * w x) = 0)
    (hdecay : Tendsto (fun x => P p q r μ x * w x) atBot (𝓝 0)) :
    (∫ x in Iic μ, (μ - x) * w x / Q r x) +
      (ν p q r μ - μ) * (∫ x in Iic μ, w x / Q r x) = P p q r μ μ * w μ := by
  have heq : (fun x => (ν p q r μ - x) * w x / Q r x) =
      (fun x => (μ - x) * w x / Q r x + (ν p q r μ - μ) * (w x / Q r x)) := by
    funext x
    ring
  have hnew : IntegrableOn (fun x => (ν p q r μ - x) * w x / Q r x) (Iic μ) := by
    rw [heq]
    exact hmoment.add (hkernel.const_mul (ν p q r μ - μ))
  have h := integrated_transport p q r μ hC hD hQ hw0 hwd0 hwd hnew hold hdecay
  rw [hcritical, mul_zero, zero_add, heq,
    integral_add hmoment (hkernel.const_mul (ν p q r μ - μ)), integral_const_mul] at h
  exact h

/-- The signed obstruction functional. The kernel may have either sign on
the negative half-line. -/
def obstruction (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Iic t, (t - x) * κ x

/-- Supporting-tangent inequality for a signed obstruction, proved
directly by splitting the integrals.

Only the kernel's sign on the positive half-line matters when both
arguments are positive. The tangent remainder is an oriented integral
between the two arguments; it is nonnegative in either order. -/
theorem obstruction_support {κ : ℝ → ℝ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hκ : ∀ x, 0 < x → 0 ≤ κ x)
    (hκs : IntegrableOn κ (Iic s))
    (hxs : IntegrableOn (fun x => x * κ x) (Iic s))
    (hκt : IntegrableOn κ (Iic t))
    (hxt : IntegrableOn (fun x => x * κ x) (Iic t)) :
    obstruction κ s + (t - s) * (∫ x in Iic s, κ x) ≤ obstruction κ t := by
  have hgs : IntegrableOn (fun x => (t - x) * κ x) (Iic s) := by
    simpa only [sub_mul] using (hκs.const_mul t).sub hxs
  have hgt : IntegrableOn (fun x => (t - x) * κ x) (Iic t) := by
    simpa only [sub_mul] using (hκt.const_mul t).sub hxt
  have hss : IntegrableOn (fun x => (s - x) * κ x) (Iic s) := by
    simpa only [sub_mul] using (hκs.const_mul s).sub hxs
  have hdiff := intervalIntegral.integral_Iic_sub_Iic hgs hgt
  have htail : 0 ≤ ∫ x in s..t, (t - x) * κ x := by
    by_cases hst : s ≤ t
    · apply intervalIntegral.integral_nonneg hst
      intro x hx
      exact mul_nonneg (sub_nonneg.mpr hx.2) (hκ x (lt_of_lt_of_le hs hx.1))
    · have hts : t ≤ s := le_of_not_ge hst
      have hpositive : 0 ≤ ∫ x in t..s, (x - t) * κ x := by
        apply intervalIntegral.integral_nonneg hts
        intro x hx
        exact mul_nonneg (sub_nonneg.mpr hx.1) (hκ x (lt_of_lt_of_le ht hx.1))
      have heq : (fun x => (t - x) * κ x) = (fun x => -((x - t) * κ x)) := by
        funext x
        ring
      rw [intervalIntegral.integral_symm, heq, intervalIntegral.integral_neg, neg_neg]
      exact hpositive
  have hshift : (∫ x in Iic s, (t - x) * κ x) =
      (∫ x in Iic s, (s - x) * κ x) + (t - s) * (∫ x in Iic s, κ x) := by
    have heq : (fun x => (t - x) * κ x) =
        (fun x => (s - x) * κ x + (t - s) * κ x) := by
      funext x
      ring
    rw [heq, integral_add hss (hκs.const_mul (t - s)), integral_const_mul]
  rw [hshift] at hdiff
  unfold obstruction
  linarith

/-- Substitution at the old mean leaves the decisive linear bracket. -/
theorem P_at_mean (p q r μ : ℝ) :
    P p q r μ μ =
      μ * (C p q * r - μ) / denominator p q r μ := by
  unfold P A B
  ring

theorem C_pos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 < C p q := by
  unfold C
  linarith

theorem Q_pos {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < Q r x := by
  have hc : 0 < 1 - r ^ 2 := by
    have hm := mul_pos (sub_pos.mpr hr1) (show 0 < 1 + r by linarith)
    nlinarith
  unfold Q
  nlinarith [sq_nonneg (x - r)]

/-- Positivity of the mean denominator in the physical parameter range. -/
theorem D_pos {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hμ : 0 ≤ μ) : 0 < D p q r μ := by
  have hc : 0 < 1 - r ^ 2 := by
    have hm := mul_pos (sub_pos.mpr hr1) (show 0 < 1 + r by linarith)
    nlinarith
  have hfirst : 0 < (2 * q + 1) * (1 - r ^ 2) :=
    mul_pos (by linarith) hc
  have hsecond : 0 ≤ 2 * p * r ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hthird : 0 ≤ 2 * q * r * μ :=
    mul_nonneg (mul_nonneg (by linarith) hr0) hμ
  unfold D
  linarith

theorem denominator_pos {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hμ : 0 ≤ μ) : 0 < denominator p q r μ := by
  exact mul_pos (C_pos hp hq) (D_pos hp hq hr0 hr1 hμ)

/-- The transported mean is positive under the physical hypotheses. -/
theorem ν_pos {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hμ : 0 < μ) : 0 < ν p q r μ := by
  have hfirst : 0 ≤ 2 * p * r := mul_nonneg (by linarith) hr0
  have hsecond : 0 < 2 * q * μ := mul_pos (by linarith) hμ
  have hnum : 0 < 2 * p * r + 2 * q * μ := by linarith
  exact div_pos hnum (D_pos hp hq.le hr0 hr1 hμ.le)

theorem α_pos {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hμ : 0 ≤ μ) : 0 < α p q r μ := by
  have hnum : 0 < 2 * q * (2 * q + 1) := mul_pos (by linarith) (by linarith)
  exact div_pos hnum (denominator_pos hp hq.le hr0 hr1 hμ)

/-- The safe-point lower bound and `μ ≤ 1` imply a strictly positive
critical bracket. -/
theorem critical_bracket_pos {p q r μ : ℝ}
    (hC : 0 < C p q) (hr : 1 / C p q < r) (hμ : μ ≤ 1) :
    0 < C p q * r - μ := by
  have hmul : 1 < r * C p q := (div_lt_iff₀ hC).1 hr
  nlinarith

/-- Positivity of the coefficient of the old positive weight in the
critical integrated transport identity. -/
theorem P_at_mean_pos {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 1 / C p q < r) (hr1 : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) : 0 < P p q r μ μ := by
  have hC : 0 < C p q := C_pos hp hq
  have hr0 : 0 < r := lt_trans (one_div_pos.mpr hC) hr
  rw [P_at_mean]
  exact div_pos (mul_pos hμ0 (critical_bracket_pos hC hr hμ1))
    (denominator_pos hp hq hr0.le hr1 hμ0.le)

/-- Conditional supporting-tangent inference. The two analytic hypotheses
are deliberately exposed: this theorem does not assert that they hold
for the manuscript's signed integral without an additional proof. -/
theorem incremented_obstruction_pos
    {H : ℝ → ℝ} {p q r μ newMean slope weight : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 1 / C p q < r) (hr1 : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hweight : 0 < weight)
    (hintegrated : H μ + (newMean - μ) * slope = P p q r μ μ * weight)
    (hsupport : H μ + (newMean - μ) * slope ≤ H newMean) :
    0 < H newMean := by
  have hboundary : 0 < P p q r μ μ * weight :=
    mul_pos (P_at_mean_pos hp hq hr hr1 hμ0 hμ1) hweight
  linarith

/-- Conditional analytic endpoint step with the integral and tangent
arguments proved, rather than assumed.

What remains explicit is exactly the data needed to apply it to a concrete
weight: its derivative law and regularity, positive-half-line sign,
integrability, decay, old critical zero, and the two scalar bounds on `r`
and `μ`. No assertion about the BLN geometric threshold is implicit here. -/
theorem incremented_integral_obstruction_pos {w : ℝ → ℝ} {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q)
    (hr : 1 / C p q < r) (hr1 : r < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hw0 : w 0 = 0) (hwd0 : DifferentiableAt ℝ w 0)
    (hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * p - 1) / x - C p q * (x - r) / Q r x) * w x) x)
    (hwpositive : ∀ x, 0 < x → 0 < w x)
    (hκμ : IntegrableOn (fun x => w x / Q r x) (Iic μ))
    (hxμ : IntegrableOn (fun x => x * (w x / Q r x)) (Iic μ))
    (hκν : IntegrableOn (fun x => w x / Q r x) (Iic (ν p q r μ)))
    (hxν : IntegrableOn (fun x => x * (w x / Q r x)) (Iic (ν p q r μ)))
    (hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ))
    (hcritical : (∫ x in Iic μ, (μ - x) * w x) = 0)
    (hdecay : Tendsto (fun x => P p q r μ x * w x) atBot (𝓝 0)) :
    0 < obstruction (fun x => w x / Q r x) (ν p q r μ) := by
  have hC : 0 < C p q := C_pos hp hq.le
  have hr0 : 0 < r := lt_trans (one_div_pos.mpr hC) hr
  have hD : 0 < D p q r μ := D_pos hp hq.le hr0.le hr1 hμ0.le
  have hQ : ∀ x, Q r x ≠ 0 := fun x => ne_of_gt (Q_pos (x := x) hr0.le hr1)
  have hν : 0 < ν p q r μ := ν_pos hp hq hr0.le hr1 hμ0
  have hmoment : IntegrableOn (fun x => (μ - x) * w x / Q r x) (Iic μ) := by
    have heq : (fun x => (μ - x) * w x / Q r x) =
        (fun x => μ * (w x / Q r x) - x * (w x / Q r x)) := by
      funext x
      ring
    rw [heq]
    exact (hκμ.const_mul μ).sub hxμ
  have htangent := critical_tangent_integral_identity p q r μ
    (ne_of_gt hC) (ne_of_gt hD) hQ hw0 hwd0 hwd hmoment hκμ hold hcritical hdecay
  have htangent' : obstruction (fun x => w x / Q r x) μ +
      (ν p q r μ - μ) * (∫ x in Iic μ, w x / Q r x) = P p q r μ μ * w μ := by
    simpa only [obstruction, mul_div_assoc] using htangent
  have hκpositive : ∀ x, 0 < x → 0 ≤ w x / Q r x := by
    intro x hx
    exact (div_pos (hwpositive x hx) (Q_pos (x := x) hr0.le hr1)).le
  have hsupport := obstruction_support hμ0 hν hκpositive hκμ hxμ hκν hxν
  have hboundary : 0 < P p q r μ μ * w μ :=
    mul_pos (P_at_mean_pos hp hq.le hr hr1 hμ0 hμ1) (hwpositive μ hμ0)
  linarith

/-- The same analytic endpoint step under the exact positive-bracket
condition. It needs neither `μ ≤ 1` nor the stronger bound `r > 1/C`. -/
theorem incremented_integral_obstruction_pos_of_bracket
    {w : ℝ → ℝ} {p q r μ : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hμ0 : 0 < μ) (hbracket : μ < C p q * r)
    (hw0 : w 0 = 0) (hwd0 : DifferentiableAt ℝ w 0)
    (hwd : ∀ x, x ≠ 0 → HasDerivAt w
      (((2 * p - 1) / x - C p q * (x - r) / Q r x) * w x) x)
    (hwpositive : ∀ x, 0 < x → 0 < w x)
    (hκμ : IntegrableOn (fun x => w x / Q r x) (Iic μ))
    (hxμ : IntegrableOn (fun x => x * (w x / Q r x)) (Iic μ))
    (hκν : IntegrableOn (fun x => w x / Q r x) (Iic (ν p q r μ)))
    (hxν : IntegrableOn (fun x => x * (w x / Q r x)) (Iic (ν p q r μ)))
    (hold : IntegrableOn (fun x => (μ - x) * w x) (Iic μ))
    (hcritical : (∫ x in Iic μ, (μ - x) * w x) = 0)
    (hdecay : Tendsto (fun x => P p q r μ x * w x) atBot (𝓝 0)) :
    0 < obstruction (fun x => w x / Q r x) (ν p q r μ) := by
  have hC : 0 < C p q := C_pos hp hq.le
  have hD : 0 < D p q r μ := D_pos hp hq.le hr0 hr1 hμ0.le
  have hQ : ∀ x, Q r x ≠ 0 := fun x => ne_of_gt (Q_pos (x := x) hr0 hr1)
  have hν : 0 < ν p q r μ := ν_pos hp hq hr0 hr1 hμ0
  have hmoment : IntegrableOn (fun x => (μ - x) * w x / Q r x) (Iic μ) := by
    have heq : (fun x => (μ - x) * w x / Q r x) =
        (fun x => μ * (w x / Q r x) - x * (w x / Q r x)) := by
      funext x
      ring
    rw [heq]
    exact (hκμ.const_mul μ).sub hxμ
  have htangent := critical_tangent_integral_identity p q r μ
    (ne_of_gt hC) (ne_of_gt hD) hQ hw0 hwd0 hwd hmoment hκμ hold hcritical hdecay
  have htangent' : obstruction (fun x => w x / Q r x) μ +
      (ν p q r μ - μ) * (∫ x in Iic μ, w x / Q r x) = P p q r μ μ * w μ := by
    simpa only [obstruction, mul_div_assoc] using htangent
  have hκpositive : ∀ x, 0 < x → 0 ≤ w x / Q r x := by
    intro x hx
    exact (div_pos (hwpositive x hx) (Q_pos (x := x) hr0 hr1)).le
  have hsupport := obstruction_support hμ0 hν hκpositive hκμ hxμ hκν hxν
  have hP : 0 < P p q r μ μ := by
    rw [P_at_mean]
    exact div_pos (mul_pos hμ0 (sub_pos.mpr hbracket))
      (denominator_pos hp hq.le hr0 hr1 hμ0.le)
  have hboundary : 0 < P p q r μ μ * w μ := mul_pos hP (hwpositive μ hμ0)
  linarith

end

end BLN.Transport
