import BLN.EndpointConnection

/-!
# Contraction at the right angle from the actual endpoint transport

At `r = 0`, the transport polynomial vanishes at the new mean as well as
at zero. Finite-interval FTC therefore gives an exact scaled truncation
formula for the new inner mass. Improper FTC and odd reflection give the
same scale factor for the outer mass. The smaller integration interval
then proves contraction of the actual obstruction ratio.

This route uses the concrete power weights and moment-ratio means. It
does not assume a beta-distribution representation or a Markov kernel.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

theorem rightAngle_transport_mean_formula (p q μ : ℝ) :
    BLN.Transport.ν p q 0 μ = 2 * q * μ / (2 * q + 1) := by
  simp [BLN.Transport.ν, BLN.Transport.D]

theorem rightAngle_transport_boundary (p q μ : ℝ) (hq : 2 * q + 1 ≠ 0) :
    BLN.Transport.P p q 0 μ (BLN.Transport.ν p q 0 μ) = 0 := by
  have hfactor : BLN.Transport.A p q 0 μ -
      BLN.Transport.B q * BLN.Transport.ν p q 0 μ = 0 := by
    rw [rightAngle_transport_mean_formula]
    unfold BLN.Transport.A BLN.Transport.B
    field_simp [hq]
  rw [BLN.Transport.P, hfactor, mul_zero, zero_div]

theorem rightAngle_transport_mean_lt {p q μ : ℝ} (hq : 0 ≤ q) (hμ : 0 < μ) :
    BLN.Transport.ν p q 0 μ < μ := by
  rw [rightAngle_transport_mean_formula]
  apply (div_lt_iff₀ (show 0 < 2 * q + 1 by linarith)).2
  nlinarith

private theorem rightAngle_physical_degree {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((2 * p - 1 : ℕ) : ℝ) + 2 < 2 * ((p : ℝ) + (q : ℝ) + 1 / 2) := by
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub htwo]
    norm_num
  have hqreal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [hcast]
  linarith

/-- The full concrete derivative identity at the right angle, including
the removable zero point. -/
theorem rightAngle_transport_hasDerivAt {p q : ℕ} (hp : 1 ≤ p) (μ x : ℝ) :
    HasDerivAt
      (fun y => BLN.Transport.P (p : ℝ) (q : ℝ) 0 μ y *
        powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) 0 y)
      ((BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ - x) *
          powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) 0 x -
        BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ *
          ((μ - x) * powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) 0 x)) x := by
  let w : ℝ → ℝ := powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) 0
  have hC : BLN.Transport.C (p : ℝ) (q : ℝ) ≠ 0 :=
    ne_of_gt (BLN.Transport.C_pos (Nat.cast_nonneg p) (Nat.cast_nonneg q))
  have hD : BLN.Transport.D (p : ℝ) (q : ℝ) 0 μ ≠ 0 := by
    simp only [BLN.Transport.D, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
      mul_one, mul_zero, add_zero]
    exact ne_of_gt (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  have hw0 : w 0 = 0 := powerWeight_zero (by omega : 0 < 2 * p - 1) _ _
  have hwd0 : DifferentiableAt ℝ w 0 :=
    powerWeight_differentiable _ _ (by norm_num) (by norm_num) 0
  have hderiv : HasDerivAt
      (fun y => BLN.Transport.P (p : ℝ) (q : ℝ) 0 μ y * w y)
      ((BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ - x) * w x / BLN.Transport.Q 0 x -
        BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ * ((μ - x) * w x)) x := by
    by_cases hx : x = 0
    · subst x
      simpa only [mul_assoc] using
        BLN.Transport.transport_hasDerivAt_zero (p : ℝ) (q : ℝ) 0 μ hw0 hwd0
    · simpa only [mul_assoc] using
        BLN.Transport.transport_hasDerivAt (p : ℝ) (q : ℝ) 0 μ x hC hD hx
          (ne_of_gt (Q_pos (r := 0) (x := x) (by norm_num) (by norm_num)))
          (physical_weight_transport_derivative hp (by norm_num) (by norm_num) hx)
  have hkernel : w x / BLN.Transport.Q 0 x =
      powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) 0 x :=
    (powerWeight_increment _ _ (by norm_num) (by norm_num)).symm
  rw [mul_div_assoc, hkernel] at hderiv
  exact hderiv

/-- At the right angle the new inner mass is exactly a scaled integral
of the old linear weight, truncated at the transported mean. -/
theorem rightAngle_inner_transport {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (μ : ℝ) :
    (∫ x in (0 : ℝ)..BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ,
      (BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ - x) *
        powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) 0 x) =
      BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ *
        (∫ x in (0 : ℝ)..BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ,
          (μ - x) * powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) 0 x) := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let β : ℝ := BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ
  let c : ℝ := BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ
  let w : ℝ → ℝ := powerWeight a K 0
  let wn : ℝ → ℝ := powerWeight a (K + 1) 0
  have hdegree : (a : ℝ) + 2 < 2 * K := rightAngle_physical_degree hp hq
  have hold : Integrable (fun x => (μ - x) * w x) :=
    powerWeight_linear_integrable a μ (by norm_num) (by norm_num) hdegree
  have hnew : Integrable (fun x => (β - x) * wn x) :=
    powerWeight_linear_integrable a β (by norm_num) (by norm_num) (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_hx : x ∈ uIcc (0 : ℝ) β) => rightAngle_transport_hasDerivAt hp μ x)
    ((hnew.sub (hold.const_mul c)).intervalIntegrable)
  rw [intervalIntegral.integral_sub hnew.intervalIntegrable
      (hold.const_mul c).intervalIntegrable, intervalIntegral.integral_const_mul] at hftc
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hboundary := rightAngle_transport_boundary (p : ℝ) (q : ℝ) μ
    (by linarith : 2 * (q : ℝ) + 1 ≠ 0)
  change BLN.Transport.P (p : ℝ) (q : ℝ) 0 μ β = 0 at hboundary
  rw [hboundary] at hftc
  simp only [BLN.Transport.P, zero_mul, zero_div, mul_zero, sub_zero] at hftc
  change (∫ x in (0 : ℝ)..β, (β - x) * wn x) =
    c * (∫ x in (0 : ℝ)..β, (μ - x) * w x)
  linarith

/-- Odd reflection and improper FTC give exactly the same scale factor
for the right-angle outer integral. -/
theorem rightAngle_outer_transport {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (μ : ℝ) :
    (∫ x in Ioi (0 : ℝ),
      (BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ + x) *
        powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2 + 1) 0 x) =
      BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ *
        (∫ x in Ioi (0 : ℝ),
          (μ + x) * powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) 0 x) := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let β : ℝ := BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ
  let c : ℝ := BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ
  let w : ℝ → ℝ := powerWeight a K 0
  let wn : ℝ → ℝ := powerWeight a (K + 1) 0
  have ha : Odd a := ⟨p - 1, by dsimp [a]; omega⟩
  have hdegree : (a : ℝ) + 2 < 2 * K := rightAngle_physical_degree hp hq
  have hold : Integrable (fun x => (μ - x) * w x) :=
    powerWeight_linear_integrable a μ (by norm_num) (by norm_num) hdegree
  have hnew : Integrable (fun x => (β - x) * wn x) :=
    powerWeight_linear_integrable a β (by norm_num) (by norm_num) (by linarith)
  have hboundary : Tendsto
      (fun x => BLN.Transport.P (p : ℝ) (q : ℝ) 0 μ x * w x) atBot (𝓝 0) :=
    transport_boundary_tendsto_zero a (p : ℝ) (q : ℝ) μ
      (by norm_num) (by norm_num) hdegree
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x (_hx : x ∈ Iic (0 : ℝ)) => rightAngle_transport_hasDerivAt hp μ x)
    (hnew.sub (hold.const_mul c)).integrableOn hboundary
  rw [integral_sub hnew.integrableOn (hold.const_mul c).integrableOn,
    integral_const_mul] at hftc
  simp only [BLN.Transport.P, zero_mul, zero_div, mul_zero, sub_zero] at hftc
  have hreflect (t L : ℝ) :
      (∫ x in Iic (0 : ℝ), (t - x) * powerWeight a L 0 x) =
        -(∫ x in Ioi (0 : ℝ), (t + x) * powerWeight a L 0 x) := by
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun x => (t - x) * powerWeight a L 0 x)
    have heq : (fun x => (t - -x) * powerWeight a L 0 (-x)) =
        (fun x => -((t + x) * powerWeight a L 0 x)) := by
      funext x
      rw [powerWeight_reflection_odd ha, neg_zero]
      ring
    rw [neg_zero, heq, integral_neg] at h
    exact h.symm
  change (∫ x in Iic (0 : ℝ), (β - x) * powerWeight a (K + 1) 0 x) -
    c * (∫ x in Iic (0 : ℝ), (μ - x) * powerWeight a K 0 x) = 0 at hftc
  rw [hreflect β (K + 1), hreflect μ K] at hftc
  change (∫ x in Ioi (0 : ℝ), (β + x) * wn x) =
    c * (∫ x in Ioi (0 : ℝ), (μ + x) * w x)
  linarith

/-- The concrete mean strictly decreases when the larger endpoint
multiplicity is incremented at the right angle. -/
theorem rightAngle_mean_decreases {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    mean (p + q + 1) (q - p + 1) 0 < mean (p + q) (q - p) 0 := by
  rw [← physical_transported_mean hp hpq (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)]
  exact rightAngle_transport_mean_lt (Nat.cast_nonneg q)
    (mean_pos (by omega : 0 < p + q) (by norm_num) (by norm_num))

/-- The two actual masses obey the same positive scaling factor, with
an inequality for the inner mass because its interval becomes smaller. -/
theorem rightAngle_masses_transport {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    innerMass (p + q + 1) (q - p + 1) 0 ≤
        BLN.Transport.α (p : ℝ) (q : ℝ) 0 (mean (p + q) (q - p) 0) *
          innerMass (p + q) (q - p) 0 ∧
      outerMass (p + q + 1) (q - p + 1) 0 =
        BLN.Transport.α (p : ℝ) (q : ℝ) 0 (mean (p + q) (q - p) 0) *
          outerMass (p + q) (q - p) 0 := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let μ : ℝ := mean (p + q) (q - p) 0
  let β : ℝ := BLN.Transport.ν (p : ℝ) (q : ℝ) 0 μ
  let c : ℝ := BLN.Transport.α (p : ℝ) (q : ℝ) 0 μ
  let w : ℝ → ℝ := powerWeight a K 0
  let wn : ℝ → ℝ := powerWeight a (K + 1) 0
  have hq : 1 ≤ q := by omega
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hμ : 0 < μ := mean_pos (by omega : 0 < p + q) (by norm_num) (by norm_num)
  have hβ : 0 < β := BLN.Transport.ν_pos (Nat.cast_nonneg p) hqreal
    (by norm_num) (by norm_num) hμ
  have hβμ : β < μ := rightAngle_transport_mean_lt hqreal.le hμ
  have hc : 0 < c := BLN.Transport.α_pos (Nat.cast_nonneg p) hqreal
    (by norm_num) (by norm_num) hμ.le
  have hmean : β = mean (p + q + 1) (q - p + 1) 0 :=
    physical_transported_mean hp hpq (by norm_num) (by norm_num)
  have hindex : p + q - 1 - (q - p) = a := by dsimp [a]; omega
  have hnewindex : p + q + 1 - 1 - (q - p + 1) = a := by dsimp [a]; omega
  have hK : ((p + q : ℕ) : ℝ) + 1 / 2 = K := by simp only [K, Nat.cast_add]
  have hnewK : ((p + q + 1 : ℕ) : ℝ) + 1 / 2 = K + 1 := by
    simp only [K, Nat.cast_add, Nat.cast_one]
    ring
  have hinnerOld : innerMass (p + q) (q - p) 0 =
      ∫ x in (0 : ℝ)..μ, (μ - x) * w x := by
    simp only [innerMass, hindex, hK]
    rfl
  have hinnerNew : innerMass (p + q + 1) (q - p + 1) 0 =
      ∫ x in (0 : ℝ)..β, (β - x) * wn x := by
    simp only [innerMass, hnewindex, hnewK, ← hmean]
    rfl
  have houterOld : outerMass (p + q) (q - p) 0 =
      ∫ x in Ioi (0 : ℝ), (μ + x) * w x := by
    simp only [outerMass, hindex, hK, neg_zero]
    rfl
  have houterNew : outerMass (p + q + 1) (q - p + 1) 0 =
      ∫ x in Ioi (0 : ℝ), (β + x) * wn x := by
    simp only [outerMass, hnewindex, hnewK, ← hmean, neg_zero]
    rfl
  have hdegree : (a : ℝ) + 2 < 2 * K := rightAngle_physical_degree hp hq
  have hold : Integrable (fun x => (μ - x) * w x) :=
    powerWeight_linear_integrable a μ (by norm_num) (by norm_num) hdegree
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) μ)] (fun x => (μ - x) * w x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (sub_nonneg.mpr hx.2)
      (powerWeight_nonneg (by norm_num) (by norm_num) hx.1.le)
  have hmono : (∫ x in (0 : ℝ)..β, (μ - x) * w x) ≤
      ∫ x in (0 : ℝ)..μ, (μ - x) * w x :=
    intervalIntegral.integral_mono_interval le_rfl hβ.le hβμ.le hnonneg hold.intervalIntegrable
  constructor
  · rw [hinnerNew, hinnerOld]
    change (∫ x in (0 : ℝ)..β, (β - x) * wn x) ≤
      c * (∫ x in (0 : ℝ)..μ, (μ - x) * w x)
    calc
      _ = c * (∫ x in (0 : ℝ)..β, (μ - x) * w x) := rightAngle_inner_transport hp hq μ
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hc.le
  · rw [houterNew, houterOld]
    exact rightAngle_outer_transport hp hq μ

/-- The right-angle obstruction decreases under an increment of the
larger endpoint multiplicity. Every quantity is the actual integral or
moment-ratio definition from `Problem`. -/
theorem rightAngle_obstruction_increment {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    obstruction (p + q + 1) (q - p + 1) 0 ≤ obstruction (p + q) (q - p) 0 := by
  have hmass := rightAngle_masses_transport hp hpq
  have hμ : 0 < mean (p + q) (q - p) 0 :=
    mean_pos (by omega : 0 < p + q) (by norm_num) (by norm_num)
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hc : 0 < BLN.Transport.α (p : ℝ) (q : ℝ) 0 (mean (p + q) (q - p) 0) :=
    BLN.Transport.α_pos (Nat.cast_nonneg p) hqreal (by norm_num) (by norm_num) hμ.le
  have hden : 0 < outerMass (p + q) (q - p) 0 :=
    outerMass_pos (by omega : 0 < p + q) (by norm_num) (by norm_num)
  unfold obstruction
  rw [hmass.2]
  calc
    _ ≤ (BLN.Transport.α (p : ℝ) (q : ℝ) 0 (mean (p + q) (q - p) 0) *
          innerMass (p + q) (q - p) 0) /
        (BLN.Transport.α (p : ℝ) (q : ℝ) 0 (mean (p + q) (q - p) 0) *
          outerMass (p + q) (q - p) 0) :=
      div_le_div_of_nonneg_right hmass.1 (mul_pos hc hden).le
    _ = _ := mul_div_mul_left _ _ (ne_of_gt hc)

/-- Increasing the larger endpoint by any natural number contracts the
actual right-angle ratio. This also permits comparison with a noncentral
base case, such as the split `(1, 3)`. -/
theorem rightAngle_obstruction_antitone_larger {p q q' : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hqq' : q ≤ q') :
    obstruction (p + q') (q' - p) 0 ≤ obstruction (p + q) (q - p) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hqq'
  clear hqq'
  induction n with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ n ih =>
      have h := rightAngle_obstruction_increment hp (show p ≤ q + n by omega)
      have hsum : p + (q + (n + 1)) = p + (q + n) + 1 := by omega
      have hdiff : q + (n + 1) - p = q + n - p + 1 := by omega
      rw [hsum, hdiff]
      exact le_trans h ih

/-- Iterating the actual increment compares every physical split with
its equal-endpoint right-angle reference. -/
theorem rightAngle_obstruction_le_center {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    obstruction (p + q) (q - p) 0 ≤ obstruction (2 * p) 0 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction n with
  | zero => simp only [Nat.add_zero, Nat.add_sub_cancel_left, Nat.sub_self, ← two_mul, le_refl]
  | succ n ih =>
      have h := rightAngle_obstruction_increment hp (show p ≤ p + n by omega)
      have hsum : p + (p + (n + 1)) = p + (p + n) + 1 := by omega
      have hdiff : p + (n + 1) - p = p + n - p + 1 := by omega
      rw [hsum, hdiff]
      exact le_trans h (ih (by omega))

end

end BLN.Analytic
