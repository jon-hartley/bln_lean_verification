import BLN.PowerWeight

/-!
# Connecting the signed transport argument to the concrete BLN obstruction

This module works with the actual moment and mass definitions in `Problem`.
It supplies the signed-integral split and the denominator positivity needed
to turn a positive signed obstruction into a strict ratio comparison.
The all-dimension geometric targets remain separate from these lemmas.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private theorem positive_halfline_integral_pos {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioi (0 : ℝ)))
    (hpos : ∀ x, 0 < x → 0 < f x) : 0 < ∫ x in Ioi (0 : ℝ), f x := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hpos x hx).le
  have hsupp : Function.support f ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨ne_of_gt (hpos x hx), hx⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).2
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The negative half-line is exactly minus the outer projective integral
when the signed numerator power is odd. -/
theorem signed_power_obstruction_split (a : ℕ) (K μ : ℝ) {r : ℝ}
    (ha : Odd a) (hrlo : -1 < r) (hrhi : r < 1)
    (hdegree : (a : ℝ) + 2 < 2 * K) :
    BLN.Transport.obstruction (powerWeight a K r) μ =
      (∫ x in (0 : ℝ)..μ, (μ - x) * powerWeight a K r x) -
      (∫ x in Ioi (0 : ℝ), (μ + x) * powerWeight a K (-r) x) := by
  have hint := powerWeight_linear_integrable a μ hrlo hrhi hdegree
  have hsplit := intervalIntegral.integral_Iic_sub_Iic
    (hint.integrableOn (s := Iic (0 : ℝ))) (hint.integrableOn (s := Iic μ))
  have hreflection := integral_comp_neg_Ioi (0 : ℝ)
    (fun x => (μ - x) * powerWeight a K r x)
  have heq : (fun x => (μ - -x) * powerWeight a K r (-x)) =
      (fun x => -((μ + x) * powerWeight a K (-r) x)) := by
    funext x
    rw [powerWeight_reflection_odd ha]
    ring
  rw [neg_zero, heq, integral_neg] at hreflection
  unfold BLN.Transport.obstruction
  linarith

/-- The transport signed integral equals the actual inner mass minus
outer mass for a physical split. -/
theorem physical_signed_obstruction_eq_masses {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    BLN.Transport.obstruction
      (powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r)
      (mean (p + q) (q - p) r) =
        innerMass (p + q) (q - p) r - outerMass (p + q) (q - p) r := by
  have hindex : p + q - 1 - (q - p) = 2 * p - 1 := by omega
  have ha : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 := by
    rw [Nat.cast_sub htwo]
    norm_num
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdegree : ((2 * p - 1 : ℕ) : ℝ) + 2 <
      2 * ((p : ℝ) + (q : ℝ) + 1 / 2) := by rw [hcast]; linarith
  have h := signed_power_obstruction_split (2 * p - 1)
    ((p : ℝ) + (q : ℝ) + 1 / 2) (mean (p + q) (q - p) r) ha hrlo hrhi hdegree
  simpa only [innerMass, outerMass, hindex, Nat.cast_add] using h

/-- Denominator positivity for the actual ratio, with no abstract mass
or positivity assumption. -/
theorem outerMass_pos {k h : ℕ} (hk : 0 < k) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) : 0 < outerMass k h r := by
  let a : ℕ := k - 1 - h
  let K : ℝ := (k : ℝ) + 1 / 2
  let μ : ℝ := mean k h r
  let f : ℝ → ℝ := fun x => (μ + x) * powerWeight a K (-r) x
  have hμ : 0 < μ := mean_pos hk hrlo hrhi
  have hnat : a + 1 ≤ k := by dsimp [a]; omega
  have hcast : (a : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
  have hkreal : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdegree : (a : ℝ) + 2 < 2 * K := by dsimp [K]; linarith
  have hm := powerWeight_linear_integrable a (-μ)
    (K := K) (r := -r) (by linarith) (by linarith) hdegree
  have heq : f = (fun x => -((-μ - x) * powerWeight a K (-r) x)) := by
    funext x
    dsimp [f]
    ring
  have hf : Integrable f := by rw [heq]; exact hm.neg
  change 0 < ∫ x in Ioi (0 : ℝ), f x
  apply positive_halfline_integral_pos hf.integrableOn
  intro x hx
  exact mul_pos (by linarith) (powerWeight_pos (by linarith) (by linarith) hx)

/-- A root of the actual obstruction ratio gives exactly the signed
critical zero needed in the concrete transport theorem. -/
theorem physical_critical_signed_zero {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1)
    (hroot : obstruction (p + q) (q - p) r = 1) :
    BLN.Transport.obstruction
      (powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r)
      (mean (p + q) (q - p) r) = 0 := by
  rw [physical_signed_obstruction_eq_masses hp hpq hrlo hrhi]
  have hden := outerMass_pos (h := q - p) (show 0 < p + q by omega) hrlo hrhi
  unfold obstruction at hroot
  have heq := (div_eq_iff (ne_of_gt hden)).1 hroot
  simpa only [one_mul] using sub_eq_zero.mpr heq

/-- The concrete moment-ratio mean annihilates the positive-side signed
first moment for each physical split. -/
theorem physical_mean_integral_zero {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) :
    (∫ x in Ioi (0 : ℝ), (mean (p + q) (q - p) r - x) *
      powerWeight (2 * p - 1) ((p : ℝ) + (q : ℝ) + 1 / 2) r x) = 0 := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let μ : ℝ := mean (p + q) (q - p) r
  let w : ℝ → ℝ := powerWeight a K r
  have hindex0 : p + q - 1 - (q - p) = a := by dsimp [a]; omega
  have hindex1 : p + q - (q - p) = 2 * p := by omega
  have hasucc : a + 1 = 2 * p := by dsimp [a]; omega
  have hJ0 : (∫ x in Ioi (0 : ℝ), w x) = moment (p + q) a r := by
    simp only [w, K, moment, Nat.cast_add]
  have hJ1 : (∫ x in Ioi (0 : ℝ), x * w x) = moment (p + q) (2 * p) r := by
    have hfun : (fun x => x * w x) = powerWeight (2 * p) K r := by
      funext x
      simpa only [pow_one, hasucc] using powerWeight_mul_pow a 1 K r x
    rw [hfun]
    simp only [K, moment, Nat.cast_add]
  have hden : 0 < moment (p + q) a r :=
    moment_pos (by dsimp [a]; omega) hrlo hrhi
  have hmean : μ * moment (p + q) a r = moment (p + q) (2 * p) r := by
    dsimp [μ, mean]
    rw [hindex0, hindex1]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have h0 : Integrable w := by
    have h := moment_integrable (k := p + q) (j := a) (by dsimp [a]; omega) hrlo hrhi
    simpa only [w, K, Nat.cast_add] using h
  have h1 : Integrable (fun x => x * w x) := by
    have h := moment_integrable (k := p + q) (j := 2 * p) (by omega) hrlo hrhi
    have heq : (fun x => x * w x) = powerWeight (2 * p) K r := by
      funext x
      simpa only [pow_one, hasucc] using powerWeight_mul_pow a 1 K r x
    rw [heq]
    simpa only [K, Nat.cast_add] using h
  have heq : (fun x => (μ - x) * w x) = (fun x => μ * w x - x * w x) := by
    funext x
    ring
  change (∫ x in Ioi (0 : ℝ), (μ - x) * w x) = 0
  rw [heq, integral_sub (h0.const_mul μ).integrableOn h1.integrableOn,
    integral_const_mul, hJ0, hJ1, hmean, sub_self]

private theorem linear_integral_zero_unique {f : ℝ → ℝ} {s t : ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hxf : IntegrableOn (fun x => x * f x) (Ioi (0 : ℝ)))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), f x)
    (hs : (∫ x in Ioi (0 : ℝ), (s - x) * f x) = 0)
    (ht : (∫ x in Ioi (0 : ℝ), (t - x) * f x) = 0) : s = t := by
  have hsplit : ∀ u : ℝ, (∫ x in Ioi (0 : ℝ), (u - x) * f x) =
      u * (∫ x in Ioi (0 : ℝ), f x) - ∫ x in Ioi (0 : ℝ), x * f x := by
    intro u
    simp only [sub_mul]
    rw [integral_sub (hf.const_mul u) hxf, integral_const_mul]
  rw [hsplit] at hs ht
  have heq : (s - t) * (∫ x in Ioi (0 : ℝ), f x) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (ne_of_gt hpos))

theorem transport_boundary_tendsto_zero_atTop (a : ℕ) (p q μ : ℝ) {K r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hdegree : (a : ℝ) + 2 < 2 * K) :
    Tendsto (fun x => BLN.Transport.P p q r μ x * powerWeight a K r x) atTop (𝓝 0) := by
  have h1 := powerWeight_tendsto_zero_atTop (a + 1) hrlo hrhi
    (by norm_num; linarith : ((a + 1 : ℕ) : ℝ) < 2 * K)
  have h2 := powerWeight_tendsto_zero_atTop (a + 2) hrlo hrhi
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

/-- The rationally transported mean is the actual incremented moment
ratio. This is obtained by integrating the concrete differential identity
over the positive half-line; it is not an assumed moment relation. -/
theorem physical_transported_mean {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ} (hr0 : 0 ≤ r) (hrhi : r < 1) :
    BLN.Transport.ν (p : ℝ) (q : ℝ) r (mean (p + q) (q - p) r) =
      mean (p + q + 1) (q - p + 1) r := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let μ : ℝ := mean (p + q) (q - p) r
  let β : ℝ := BLN.Transport.ν (p : ℝ) (q : ℝ) r μ
  let newMean : ℝ := mean (p + q + 1) (q - p + 1) r
  let w : ℝ → ℝ := powerWeight a K r
  let wn : ℝ → ℝ := powerWeight a (K + 1) r
  have hrlo : -1 < r := by linarith
  have ha : 0 < a := by dsimp [a]; omega
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : (a : ℝ) = 2 * (p : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub htwo]
    norm_num
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdegree : (a : ℝ) + 2 < 2 * K := by dsimp [K]; rw [hcast]; linarith
  have hμ : 0 < μ := mean_pos (show 0 < p + q by omega) hrlo hrhi
  have hC : BLN.Transport.C (p : ℝ) (q : ℝ) ≠ 0 :=
    ne_of_gt (BLN.Transport.C_pos (Nat.cast_nonneg p) hq.le)
  have hD : BLN.Transport.D (p : ℝ) (q : ℝ) r μ ≠ 0 :=
    ne_of_gt (BLN.Transport.D_pos (Nat.cast_nonneg p) hq.le hr0 hrhi hμ.le)
  have hQ : ∀ x, BLN.Transport.Q r x ≠ 0 := fun x =>
    ne_of_gt (Q_pos (x := x) hrlo hrhi)
  have hw0 : w 0 = 0 := powerWeight_zero ha K r
  have hwd0 : DifferentiableAt ℝ w 0 := powerWeight_differentiable a K hrlo hrhi 0
  have hkernel : ∀ x, w x / BLN.Transport.Q r x = wn x := by
    intro x
    exact (powerWeight_increment a K hrlo hrhi).symm
  have hnewfun : (fun x => (β - x) * w x / BLN.Transport.Q r x) =
      (fun x => (β - x) * wn x) := by
    funext x
    rw [mul_div_assoc, hkernel]
  have hnew : Integrable (fun x => (β - x) * w x / BLN.Transport.Q r x) := by
    rw [hnewfun]
    exact powerWeight_linear_integrable a β (K := K + 1) hrlo hrhi (by linarith)
  have hold : Integrable (fun x => (μ - x) * w x) :=
    powerWeight_linear_integrable a μ hrlo hrhi hdegree
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun y => BLN.Transport.P (p : ℝ) (q : ℝ) r μ y * w y)
      ((β - x) * w x / BLN.Transport.Q r x -
        BLN.Transport.α (p : ℝ) (q : ℝ) r μ * ((μ - x) * w x)) x := by
    intro x _
    by_cases hx : x = 0
    · subst x
      simpa only [mul_assoc] using
        BLN.Transport.transport_hasDerivAt_zero (p : ℝ) (q : ℝ) r μ hw0 hwd0
    · simpa only [mul_assoc] using
        BLN.Transport.transport_hasDerivAt (p : ℝ) (q : ℝ) r μ x hC hD hx (hQ x)
          (physical_weight_transport_derivative hp hrlo hrhi hx)
  have hint : IntegrableOn
      (fun x => (β - x) * w x / BLN.Transport.Q r x -
        BLN.Transport.α (p : ℝ) (q : ℝ) r μ * ((μ - x) * w x)) (Ioi (0 : ℝ)) :=
    hnew.integrableOn.sub (hold.const_mul (BLN.Transport.α (p : ℝ) (q : ℝ) r μ)).integrableOn
  have hboundary : Tendsto
      (fun x => BLN.Transport.P (p : ℝ) (q : ℝ) r μ x * w x) atTop (𝓝 0) :=
    transport_boundary_tendsto_zero_atTop a (p : ℝ) (q : ℝ) μ hrlo hrhi hdegree
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hboundary
  rw [integral_sub hnew.integrableOn
      (hold.const_mul (BLN.Transport.α (p : ℝ) (q : ℝ) r μ)).integrableOn,
    integral_const_mul] at hftc
  have hzero := physical_mean_integral_zero hp hpq hrlo hrhi
  change (∫ x in Ioi (0 : ℝ), (μ - x) * w x) = 0 at hzero
  rw [hzero, mul_zero, sub_zero, hnewfun] at hftc
  simp only [BLN.Transport.P, zero_mul, zero_div, mul_zero, sub_zero] at hftc
  have hNewZero := physical_mean_integral_zero hp (show p ≤ q + 1 by omega) hrlo hrhi
  have hsum : p + (q + 1) = p + q + 1 := by omega
  have hdiff : q + 1 - p = q - p + 1 := by omega
  have hexp : (p : ℝ) + ((q + 1 : ℕ) : ℝ) + 1 / 2 = K + 1 := by
    dsimp [K]
    norm_num
    ring
  rw [hsum, hdiff, hexp] at hNewZero
  change (∫ x in Ioi (0 : ℝ), (newMean - x) * wn x) = 0 at hNewZero
  have hwn : Integrable wn := powerWeight_integrable a hrlo hrhi (by linarith)
  have hxwn : Integrable (fun x => x * wn x) := by
    simpa only [pow_one] using
      powerWeight_monomial_integrable a 1 (K := K + 1) hrlo hrhi (by norm_num; linarith)
  have hwnpos : 0 < ∫ x in Ioi (0 : ℝ), wn x := by
    apply positive_halfline_integral_pos hwn.integrableOn
    intro x hx
    exact powerWeight_pos hrlo hrhi hx
  exact linear_integral_zero_unique hwn.integrableOn hxwn.integrableOn hwnpos hftc hNewZero

/-- Direct endpoint increment for the actual `Problem.obstruction`,
conditional only on the exact positive bracket at the old critical root.
Every weight, integral, normalization, and mean-transport step is proved. -/
theorem endpoint_increment_of_positive_bracket {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1)
    (hroot : obstruction (p + q) (q - p) r = 1)
    (hbracket : mean (p + q) (q - p) r < BLN.Transport.C (p : ℝ) (q : ℝ) * r) :
    1 < obstruction (p + q + 1) (q - p + 1) r := by
  have hμ : 0 < mean (p + q) (q - p) r :=
    mean_pos (show 0 < p + q by omega) hrlo hrhi
  have hC : 0 < BLN.Transport.C (p : ℝ) (q : ℝ) :=
    BLN.Transport.C_pos (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hr0 : 0 < r := by
    by_contra h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hC.le (le_of_not_gt h)
    linarith
  have hzero := physical_critical_signed_zero hp hpq hrlo hrhi hroot
  unfold BLN.Transport.obstruction at hzero
  have hsign := physical_incremented_signed_obstruction_pos_of_bracket
    hp (show 1 ≤ q by omega) hr0.le hrhi hμ hbracket hzero
  rw [physical_transported_mean hp hpq hr0.le hrhi] at hsign
  have hnew := physical_signed_obstruction_eq_masses hp (show p ≤ q + 1 by omega) hrlo hrhi
  have hsum : p + (q + 1) = p + q + 1 := by omega
  have hdiff : q + 1 - p = q - p + 1 := by omega
  have hexp : (p : ℝ) + ((q + 1 : ℕ) : ℝ) + 1 / 2 =
      (p : ℝ) + (q : ℝ) + 1 / 2 + 1 := by norm_num; ring
  rw [hsum, hdiff, hexp] at hnew
  rw [hnew] at hsign
  have hden := outerMass_pos (h := q - p + 1) (show 0 < p + q + 1 by omega) hrlo hrhi
  unfold obstruction
  apply (lt_div_iff₀ hden).2
  linarith

end

end BLN.Analytic
