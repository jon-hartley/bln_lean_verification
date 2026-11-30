import BLN.EndpointOrder
import BLN.Calculus
import BLN.Problem

/-!
# Abstract comparison interface for endpoint minima

This file retains the abstract comparison interface used by the analytic
assembly. No geometric assertion is introduced as an axiom.

The actual symmetric moment curve, convex hull, supporting faces, constructed
endpoint polynomial, trigonometric substitutions, endpoint symmetry, and
identification of its critical lengths with the analytic roots are now proved
in `CurveGeometry`, `RakedFaces`, and the trigonometric/endpoint modules.
`GeometricEndpointConclusions` specializes the conclusions to that actual
endpoint family without a supplied identification or symmetry hypothesis.

The published global reduction is Barvinok--Lee--Novik, *Neighborliness of
the symmetric moment curve*, Mathematika 59 (2013), 223--249,
DOI 10.1112/S0025579312000010, Theorem 5.1 and Lemma 5.7. It identifies
ordinary local neighborliness with the minimum over endpoint critical arcs.
The full geometric identification is proved later in `GlobalNeighborliness`
using arbitrary weighted interpolation, actual moving roots, and concrete
coalescence limits. The generic `EndpointMinimumAt` below remains an
ordinary premise of modular comparison lemmas. Its canonical analytic
instance is proved in `CanonicalArcs`, while
`NeighborlinessMinimumReduction` in `GeometricEndpointConclusions` names
the actual geometric proposition subsequently proved in
`GlobalNeighborliness`; it is not assumed by the final conclusions.

The convention allowing a competing arc to equal pi is retained here for
compatibility. The actual constructed endpoint family has a unique critical
arc strictly below pi for every positive pair, proved using the trigonometric
bridge and analytic root existence. The critical equation itself is not
being attributed to BLN: its projective normalization is proved separately.
-/

namespace BLN.GeometricReduction

noncomputable section

open Set BLN.Analytic

/-- An attained minimum over all positive endpoint splits. This is an
explicit supplied contract, not a theorem about the orbitope. -/
def EndpointMinimumAt (L : ℕ → ℕ → ℝ) (value : ℝ) (k : ℕ) : Prop :=
  (∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = k ∧ value = L p q) ∧
    ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q = k → value ≤ L p q

theorem balanced_indices {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ k / 2 ∧ k / 2 ≤ (k + 1) / 2 ∧
      k / 2 + (k + 1) / 2 = k ∧ (k + 1) / 2 - k / 2 = k % 2 := by
  omega

theorem arc_lt_of_parameter_lt {L M : ℝ}
    (hL0 : 0 < L) (hLpi : L < Real.pi)
    (hM0 : 0 < M) (hMpi : M < Real.pi)
    (hparam : -Real.cos L < -Real.cos M) : L < M := by
  by_contra hn
  have hML : M ≤ L := le_of_not_gt hn
  have hcos := Real.strictAntiOn_cos.antitoneOn
    (show M ∈ Icc 0 Real.pi from ⟨hM0.le, hMpi.le⟩)
    (show L ∈ Icc 0 Real.pi from ⟨hL0.le, hLpi.le⟩) hML
  linarith

/-- The proved analytic balanced comparison orders any supplied critical
arcs strictly whenever the ordered split is unbalanced. -/
theorem balanced_critical_arc_lt
    (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hunbalanced : p < k / 2) {LB LU : ℝ}
    (hB : CriticalArc (k / 2) ((k + 1) / 2) LB)
    (hU : CriticalArc p q LU) : LB < LU := by
  have hk : 2 ≤ k := by omega
  have hidx := balanced_indices hk
  have hphys : PhysicalUnbalanced k (q - p) := by
    refine ⟨hk, ?_, ?_, ?_⟩ <;> omega
  have hBparam := arc_parameter_mem hB.1 hB.2.1
  have hUparam := arc_parameter_mem hU.1 hU.2.1
  have hBroot : obstruction k (k % 2) (-Real.cos LB) = 1 := by
    simpa only [hidx.2.2.1, hidx.2.2.2] using hB.2.2
  have hUroot : obstruction k (q - p) (-Real.cos LU) = 1 := by
    simpa only [hsum] using hU.2.2
  have hbelow := hbalanced k (q - p) hphys (-Real.cos LB)
    hBparam.1 hBparam.2 hBroot
  have horder := BLN.critical_parameter_order
    (obstruction_strictMono hk (by omega : q - p ≤ k - 2)).monotoneOn
    hBparam hUparam hbelow hUroot
  exact arc_lt_of_parameter_lt hB.1 hB.2.1 hU.1 hU.2.1 horder

/-- The same strict comparison permits the manuscript's `pi` convention
for the competing endpoint threshold. -/
theorem balanced_arc_lt_critical_or_pi
    (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hunbalanced : p < k / 2) {LB LU : ℝ}
    (hB : CriticalArc (k / 2) ((k + 1) / 2) LB)
    (hU : CriticalArc p q LU ∨ LU = Real.pi) : LB < LU := by
  rcases hU with hU | rfl
  · exact balanced_critical_arc_lt hbalanced hp hpq hsum hunbalanced hB hU
  · exact hB.2.1

theorem balanced_minimizes_ordered_with_pi
    (L : ℕ → ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hB : CriticalArc (k / 2) ((k + 1) / 2) (L (k / 2) ((k + 1) / 2)))
    (hU : CriticalArc p q (L p q) ∨ L p q = Real.pi) :
    L (k / 2) ((k + 1) / 2) ≤ L p q := by
  by_cases hunbalanced : p < k / 2
  · exact (balanced_arc_lt_critical_or_pi hbalanced hp hpq hsum hunbalanced hB hU).le
  · have hpB : p = k / 2 := by omega
    have hqB : q = (k + 1) / 2 := by omega
    rw [hpB, hqB]

/-- A family of actual critical arcs is enough for balanced minimization
on ordered endpoint splits. The family hypothesis includes root existence. -/
theorem balanced_minimizes_ordered
    (L : ℕ → ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    (hcritical : ∀ p q : ℕ, 1 ≤ p → p ≤ q → CriticalArc p q (L p q))
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k) :
    L (k / 2) ((k + 1) / 2) ≤ L p q := by
  have hidx := balanced_indices (show 2 ≤ k by omega)
  exact balanced_minimizes_ordered_with_pi L hbalanced hp hpq hsum
    (hcritical _ _ hidx.1 hidx.2.1) (Or.inl (hcritical p q hp hpq))

theorem balanced_strictly_minimizes_ordered
    (L : ℕ → ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    (hcritical : ∀ p q : ℕ, 1 ≤ p → p ≤ q → CriticalArc p q (L p q))
    {k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hsum : p + q = k)
    (hunbalanced : p < k / 2) : L (k / 2) ((k + 1) / 2) < L p q := by
  have hidx := balanced_indices (show 2 ≤ k by omega)
  exact balanced_critical_arc_lt hbalanced hp hpq hsum hunbalanced
    (hcritical _ _ hidx.1 hidx.2.1) (hcritical p q hp hpq)

/-- Endpoint symmetry reduces arbitrary positive splits to the ordered case.
Competitors at the fallback value `pi` remain permitted. -/
theorem balanced_minimizes_with_pi
    (L : ℕ → ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    (hsym : ∀ p q : ℕ, L p q = L q p)
    {k : ℕ} (hk : 2 ≤ k)
    (hB : CriticalArc (k / 2) ((k + 1) / 2) (L (k / 2) ((k + 1) / 2)))
    (hident : ∀ p q : ℕ, 1 ≤ p → p ≤ q → p + q = k →
      CriticalArc p q (L p q) ∨ L p q = Real.pi)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hsum : p + q = k) :
    L (k / 2) ((k + 1) / 2) ≤ L p q := by
  by_cases hpq : p ≤ q
  · exact balanced_minimizes_ordered_with_pi L hbalanced hp hpq hsum hB
      (hident p q hp hpq hsum)
  · have hqp : q ≤ p := by omega
    have hsum' : q + p = k := by omega
    rw [hsym p q]
    exact balanced_minimizes_ordered_with_pi L hbalanced hq hqp hsum' hB
      (hident q p hq hqp hsum')

/-- The balanced formula follows from the supplied geometric minimum and
identification contracts, with `pi` competitors explicitly allowed. -/
theorem threshold_eq_balanced_with_pi
    (L : ℕ → ℕ → ℝ) (phi : ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    (hsym : ∀ p q : ℕ, L p q = L q p)
    {k : ℕ} (hk : 2 ≤ k)
    (hB : CriticalArc (k / 2) ((k + 1) / 2) (L (k / 2) ((k + 1) / 2)))
    (hident : ∀ p q : ℕ, 1 ≤ p → p ≤ q → p + q = k →
      CriticalArc p q (L p q) ∨ L p q = Real.pi)
    (hminimum : EndpointMinimumAt L (phi k) k) :
    phi k = L (k / 2) ((k + 1) / 2) := by
  have hidx := balanced_indices hk
  apply le_antisymm
  · exact hminimum.2 _ _ hidx.1 (by omega) hidx.2.2.1
  · obtain ⟨p, q, hp, hq, hsum, hvalue⟩ := hminimum.1
    rw [hvalue]
    exact balanced_minimizes_with_pi L hbalanced hsym hk hB hident hp hq hsum

theorem threshold_eq_balanced
    (L : ℕ → ℕ → ℝ) (phi : ℕ → ℝ) (hbalanced : BalancedEndpointTarget)
    (hsym : ∀ p q : ℕ, L p q = L q p)
    (hcritical : ∀ p q : ℕ, 1 ≤ p → p ≤ q → CriticalArc p q (L p q))
    {k : ℕ} (hk : 2 ≤ k) (hminimum : EndpointMinimumAt L (phi k) k) :
    phi k = L (k / 2) ((k + 1) / 2) := by
  have hidx := balanced_indices hk
  exact threshold_eq_balanced_with_pi L phi hbalanced hsym hk
    (hcritical _ _ hidx.1 hidx.2.1)
    (fun p q hp hpq _ => Or.inl (hcritical p q hp hpq)) hminimum

theorem ordered_minimizer_of_minimum
    (L : ℕ → ℕ → ℝ) (hsym : ∀ p q : ℕ, L p q = L q p)
    {k : ℕ} {value : ℝ} (hminimum : EndpointMinimumAt L value k) :
    ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ p + q = k ∧ value = L p q := by
  obtain ⟨p, q, hp, hq, hsum, hvalue⟩ := hminimum.1
  by_cases hpq : p ≤ q
  · exact ⟨p, q, hp, hpq, hsum, hvalue⟩
  · refine ⟨q, p, hq, by omega, by omega, ?_⟩
    exact hvalue.trans (hsym p q)

/-- Strict threshold decrease follows from the geometric minimum contract
and the proved endpoint order. It does not assume balanced minimization. -/
theorem threshold_strictly_decreases
    (L : ℕ → ℕ → ℝ) (phi : ℕ → ℝ)
    (hsym : ∀ p q : ℕ, L p q = L q p)
    (hcritical : ∀ p q : ℕ, 1 ≤ p → p ≤ q → CriticalArc p q (L p q))
    {k : ℕ} (hminimum : EndpointMinimumAt L (phi k) k)
    (hminimumNext : EndpointMinimumAt L (phi (k + 1)) (k + 1)) :
    phi (k + 1) < phi k := by
  apply BLN.threshold_decreases_of_endpoint L phi k
    (ordered_minimizer_of_minimum L hsym hminimum) hminimumNext.2
  intro p q hp hpq
  exact endpoint_critical_arc_order hp hpq (hcritical p q hp hpq)
    (hcritical p (q + 1) hp (by omega))

end

end BLN.GeometricReduction
