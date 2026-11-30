import BLN.CriticalArcs
import BLN.GeometricReduction

/-!
# Canonical critical arcs for the actual projective integrals

The proved unique critical root defines a symmetric endpoint arc family.
No root existence, integrability, or differential identity is supplied as
a hypothesis. The value zero at an index with a zero endpoint is only a
total-function convention; all conclusions concern positive endpoints.

The balanced minimum and threshold decrease in this file are conditional
only on the explicitly defined `BalancedEndpointTarget`. The small final
assembly in `AnalyticConclusions` supplies that proved target. The later module
`GeometricEndpointConclusions` identifies this family with the critical
lengths of the actual endpoint polynomials. `GlobalNeighborliness` then
proves the full identification with the independently defined geometric
neighborliness threshold, using actual weighted interpolation, moving
roots, and coalescing limits. No geometric premise is needed for the
analytic results in this file.
-/

namespace BLN.Analytic

noncomputable section

open Set

/-- The unique actual critical arc, after sorting the two endpoint
multiplicities. Zero endpoints receive the harmless default value zero. -/
def canonicalArc (p q : ℕ) : ℝ :=
  if hp : 1 ≤ min p q then
    Classical.choose
      (analytic_critical_arc_exists_unique hp (min_le_max : min p q ≤ max p q)).exists
  else 0

theorem canonicalArc_symm (p q : ℕ) : canonicalArc p q = canonicalArc q p := by
  simp only [canonicalArc, min_comm p q, max_comm p q]

/-- The definition satisfies the critical equation for the sorted pair. -/
theorem canonicalArc_critical_sorted {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    CriticalArc (min p q) (max p q) (canonicalArc p q) := by
  have hmin : 1 ≤ min p q := le_min hp hq
  simp only [canonicalArc, dif_pos hmin]
  exact Classical.choose_spec
    (analytic_critical_arc_exists_unique hmin (min_le_max : min p q ≤ max p q)).exists

/-- An ordered positive pair has its canonical arc as an actual root. -/
theorem canonicalArc_critical {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    CriticalArc p q (canonicalArc p q) := by
  simpa only [min_eq_left hpq, max_eq_right hpq] using
    canonicalArc_critical_sorted hp (hp.trans hpq)

theorem canonicalArc_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    0 < canonicalArc p q :=
  (canonicalArc_critical_sorted hp hq).1

theorem canonicalArc_lt_pi {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    canonicalArc p q < Real.pi :=
  (canonicalArc_critical_sorted hp hq).2.1

/-- The choice in the definition does not affect the value: every actual
critical arc for the ordered pair equals the canonical one. -/
theorem canonicalArc_eq_of_critical {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {L : ℝ} (hL : CriticalArc p q L) : canonicalArc p q = L := by
  obtain ⟨M, _, huniq⟩ := analytic_critical_arc_exists_unique hp hpq
  exact (huniq _ (canonicalArc_critical hp hpq)).trans (huniq _ hL).symm

/-- Increasing the larger endpoint gives a strictly smaller canonical
arc. This theorem does not use the balanced comparison. -/
theorem canonicalArc_increment_right_lt {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    canonicalArc p (q + 1) < canonicalArc p q := by
  exact endpoint_critical_arc_order hp hpq (canonicalArc_critical hp hpq)
    (canonicalArc_critical hp (by omega))

/-- The canonical balanced critical arc. Its minimum property is proved
below, rather than included in the definition. -/
def canonicalThreshold (k : ℕ) : ℝ := canonicalArc (k / 2) ((k + 1) / 2)

theorem canonicalThreshold_critical {k : ℕ} (hk : 2 ≤ k) :
    CriticalArc (k / 2) ((k + 1) / 2) (canonicalThreshold k) := by
  have hidx := GeometricReduction.balanced_indices hk
  exact canonicalArc_critical hidx.1 hidx.2.1

theorem canonicalThreshold_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < canonicalThreshold k :=
  (canonicalThreshold_critical hk).1

theorem canonicalThreshold_lt_pi {k : ℕ} (hk : 2 ≤ k) :
    canonicalThreshold k < Real.pi :=
  (canonicalThreshold_critical hk).2.1

theorem canonical_balanced_le_of_target (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k) :
    canonicalThreshold k ≤ canonicalArc p q := by
  have hk : 2 ≤ k := by omega
  exact GeometricReduction.balanced_minimizes_with_pi canonicalArc hbalanced
    canonicalArc_symm hk (canonicalThreshold_critical hk)
    (fun _ _ hp hpq _ => Or.inl (canonicalArc_critical hp hpq)) hp hq hsum

/-- The balanced canonical arc is an attained minimum of the actual
endpoint arc family, assuming only the balanced analytic comparison. -/
theorem canonical_balanced_minimum_of_target (hbalanced : BalancedEndpointTarget)
    {k : ℕ} (hk : 2 ≤ k) :
    GeometricReduction.EndpointMinimumAt canonicalArc (canonicalThreshold k) k := by
  have hidx := GeometricReduction.balanced_indices hk
  refine ⟨⟨k / 2, (k + 1) / 2, hidx.1, by omega, hidx.2.2.1, rfl⟩, ?_⟩
  intro p q hp hq hsum
  exact canonical_balanced_le_of_target hbalanced hp hq hsum

/-- Strictness for each ordered unbalanced endpoint split. -/
theorem canonical_unbalanced_lt_of_target (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hunbalanced : p < k / 2) : canonicalThreshold k < canonicalArc p q := by
  exact GeometricReduction.balanced_strictly_minimizes_ordered canonicalArc hbalanced
    (fun _ _ hp hpq => canonicalArc_critical hp hpq) hp hpq hsum hunbalanced

/-- Strictness also has a symmetric form without an endpoint ordering
hypothesis. -/
theorem canonical_unbalanced_lt_unordered_of_target (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k)
    (hunbalanced : min p q < k / 2) : canonicalThreshold k < canonicalArc p q := by
  by_cases hpq : p ≤ q
  · exact canonical_unbalanced_lt_of_target hbalanced hp hpq hsum
      (by simpa only [min_eq_left hpq] using hunbalanced)
  · have hqp : q ≤ p := by omega
    rw [canonicalArc_symm p q]
    exact canonical_unbalanced_lt_of_target hbalanced hq hqp (by omega)
      (by simpa only [min_eq_right hqp] using hunbalanced)

/-- Once the balanced comparison is supplied, successive balanced
thresholds decrease strictly in every dimension starting at two. -/
theorem canonical_threshold_decreases_of_target (hbalanced : BalancedEndpointTarget)
    {k : ℕ} (hk : 2 ≤ k) : canonicalThreshold (k + 1) < canonicalThreshold k := by
  exact GeometricReduction.threshold_strictly_decreases canonicalArc canonicalThreshold
    canonicalArc_symm (fun _ _ hp hpq => canonicalArc_critical hp hpq)
    (canonical_balanced_minimum_of_target hbalanced hk)
    (canonical_balanced_minimum_of_target hbalanced (by omega))

/-- The preceding successive inequality gives strict antitonicity on
all natural dimensions at least two. -/
theorem canonical_threshold_strictAntiOn_of_target (hbalanced : BalancedEndpointTarget) :
    StrictAntiOn canonicalThreshold (Ici (2 : ℕ)) := by
  apply strictAntiOn_of_succ_lt ordConnected_Ici
  intro k _ hk _
  exact canonical_threshold_decreases_of_target hbalanced hk

end

end BLN.Analytic
