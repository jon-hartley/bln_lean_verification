import BLN.EndpointConnection
import BLN.CriticalKernel
import BLN.MomentIdentities

/-!
# The actual critical bracket and endpoint increment target

The pointwise kernel comparison is integrated on the inner interval.
The strictly positive outer tail makes the full comparison strict.
Consequently an actual critical root satisfies exactly the bracket needed
by endpoint transport, with no gamma estimate or numerical certificate.

The final theorem proves `BLN.Analytic.EndpointIncrementTarget` for the
concrete moment-integral obstruction. Its geometric interpretation remains
the separate published BLN reduction.
-/

namespace BLN.Analytic

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

private theorem positive_Ioi_integral {f : ℝ → ℝ} {c : ℝ}
    (hint : IntegrableOn f (Ioi c)) (hpos : ∀ x, c < x → 0 < f x) :
    0 < ∫ x in Ioi c, f x := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hpos x hx).le
  have hsupp : Function.support f ∩ Ioi c = Ioi c := by
    ext x
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨ne_of_gt (hpos x hx), hx⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).2
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Any pointwise inner comparison becomes a strict full comparison
because the outer integral also contains a strictly positive tail. -/
theorem inner_lt_outer_of_comparison (a : ℕ) (K μ : ℝ) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1) (hμ : 0 < μ)
    (hdegree : (a : ℝ) + 2 < 2 * K)
    (hcomp : ∀ x, 0 < x → x < μ →
      (μ - x) * powerWeight a K r x ≤ (μ + x) * powerWeight a K (-r) x) :
    (∫ x in (0 : ℝ)..μ, (μ - x) * powerWeight a K r x) <
      ∫ x in Ioi (0 : ℝ), (μ + x) * powerWeight a K (-r) x := by
  let f : ℝ → ℝ := fun x => (μ - x) * powerWeight a K r x
  let g : ℝ → ℝ := fun x => (μ + x) * powerWeight a K (-r) x
  have hf : Integrable f := powerWeight_linear_integrable a μ hrlo hrhi hdegree
  have hg : Integrable g := by
    have hm := powerWeight_linear_integrable a (-μ)
      (K := K) (r := -r) (by linarith) (by linarith) hdegree
    have heq : g = (fun x => -((-μ - x) * powerWeight a K (-r) x)) := by
      funext x
      dsimp [g]
      ring
    rw [heq]
    exact hm.neg
  have hprefix : (∫ x in (0 : ℝ)..μ, f x) ≤ ∫ x in (0 : ℝ)..μ, g x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hμ.le hf.intervalIntegrable hg.intervalIntegrable
      (fun x hx => hcomp x hx.1 hx.2)
  have htail : 0 < ∫ x in Ioi μ, g x := by
    apply positive_Ioi_integral hg.integrableOn
    intro x hx
    have hx0 : 0 < x := lt_trans hμ hx
    exact mul_pos (by linarith) (powerWeight_pos (by linarith) (by linarith) hx0)
  have hdisjoint : Disjoint (Ioc (0 : ℝ) μ) (Ioi μ) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  have hsplit := setIntegral_union hdisjoint measurableSet_Ioi
    (hg.integrableOn (s := Ioc (0 : ℝ) μ)) (hg.integrableOn (s := Ioi μ))
  rw [Ioc_union_Ioi_eq_Ioi hμ.le] at hsplit
  have hsplit' : (∫ x in Ioi (0 : ℝ), g x) =
      (∫ x in (0 : ℝ)..μ, g x) + ∫ x in Ioi μ, g x := by
    rw [intervalIntegral.integral_of_le hμ.le]
    exact hsplit
  change (∫ x in (0 : ℝ)..μ, f x) < ∫ x in Ioi (0 : ℝ), g x
  linarith

/-- Every actual physical critical root has a strictly positive transport
bracket. This replaces the stronger auxiliary root estimate by precisely
the inequality the endpoint argument requires. -/
theorem critical_mean_lt_transport_bracket {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {r : ℝ}
    (hrlo : -1 < r) (hrhi : r < 1)
    (hroot : obstruction (p + q) (q - p) r = 1) :
    mean (p + q) (q - p) r < BLN.Transport.C (p : ℝ) (q : ℝ) * r := by
  let a : ℕ := 2 * p - 1
  let K : ℝ := (p : ℝ) + (q : ℝ) + 1 / 2
  let μ : ℝ := mean (p + q) (q - p) r
  have hμ0 : 0 < μ := mean_pos (show 0 < p + q by omega) hrlo hrhi
  have hμ1 : μ ≤ 1 := mean_le_one (show 0 < p + q by omega)
    (show q - p ≤ p + q - 1 by omega) hrlo hrhi
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hK : 1 / 2 ≤ K := by dsimp [K]; linarith
  have htwo : 1 ≤ 2 * p := by omega
  have hcast : (a : ℝ) = 2 * (p : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub htwo]
    norm_num
  have hdegree : (a : ℝ) + 2 < 2 * K := by dsimp [K]; rw [hcast]; linarith
  by_contra h
  have hc : 2 * K = BLN.Transport.C (p : ℝ) (q : ℝ) := by
    dsimp [K, BLN.Transport.C]
    ring
  have hbound : 2 * K * r ≤ μ := by
    rw [hc]
    exact le_of_not_gt h
  have hcomp : ∀ x, 0 < x → x < μ →
      (μ - x) * powerWeight a K r x ≤ (μ + x) * powerWeight a K (-r) x := by
    intro x hx0 hxμ
    exact critical_powerWeight_comparison a hK hrlo hrhi hμ0 hμ1 hbound hx0 hxμ
  have hstrict := inner_lt_outer_of_comparison a K μ hrlo hrhi hμ0 hdegree hcomp
  have hindex : p + q - 1 - (q - p) = a := by dsimp [a]; omega
  have hmass : innerMass (p + q) (q - p) r < outerMass (p + q) (q - p) r := by
    simpa only [innerMass, outerMass, hindex, Nat.cast_add] using hstrict
  have hden := outerMass_pos (h := q - p) (show 0 < p + q by omega) hrlo hrhi
  have hlt : obstruction (p + q) (q - p) r < 1 := by
    unfold obstruction
    apply (div_lt_iff₀ hden).2
    simpa only [one_mul] using hmass
  rw [hroot] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

/-- The all-dimension endpoint increment for the actual moment-integral
obstruction. No critical-root estimate, weight regularity, or comparison
inequality is assumed. -/
theorem endpoint_increment_target : EndpointIncrementTarget := by
  intro p q hp hpq r hrlo hrhi hroot
  exact endpoint_increment_of_positive_bracket hp hpq hrlo hrhi hroot
    (critical_mean_lt_transport_bracket hp hpq hrlo hrhi hroot)

end

end BLN.Analytic
