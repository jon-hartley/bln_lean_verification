import BLN.NeighborlinessFaces
import BLN.GeneralZeroCount
import BLN.GeometricEndpointConclusions

/-!
# Geometric inputs and real threshold assembly for the global reduction

This file connects an actual exposed sample face to the unique normalized
double-node interpolant, and develops the elementary supremum properties
of the threshold defined from exposed faces. It does not assume or assert
the still separate deformation/coalescing theorem identifying that
threshold with the endpoint-critical minimum. That separate theorem is
now proved by the moving/coalescing development in `GlobalNeighborliness`.
-/

namespace BLN.Geometry

noncomputable section

open Set Filter Trigonometric
open scoped Topology BigOperators

/-- Any normalized raked interpolant with double zeros at `k` distinct
parameters in a common open semicircle is the genuine supporting
polynomial whenever their sample hull is an exposed face. In particular
it must be globally nonnegative, with no other zero curve points. -/
theorem double_node_interpolant_of_isExposed {k : ℕ} (hk : 1 ≤ k)
    (T : Finset ℝ) (hcard : T.card = k) (c : ℝ)
    (hchart : ∀ t ∈ T, t - c ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (a b : Fin k → ℝ)
    (horder : ∀ t ∈ T, (2 : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b t).order)
    (hex : IsExposed ℝ (orbitope k) (samplePolytope k T)) :
    (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
      (∀ t, rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ)) := by
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a', b', hn, ho, hz⟩ :=
    exists_nonnegative_double_node_polynomial_of_isExposed (by omega) T hT hex
  have he := rakedPolynomial_eq_of_orders hk a b a' b' 1
    (fun i : T => (i : ℝ)) (fun _ : T => 2) c Subtype.val_injective
    (fun i => hchart i i.property)
    (by simp [hcard, Nat.mul_comm])
    (fun i => horder i i.property) (fun i => ho i i.property)
  rw [he]
  exact ⟨hn, hz⟩

/-- A negative value of the normalized double-node interpolant rules out
an exposed sample face. The premise refers to the actual interpolating
polynomial, not to an analytic obstruction assigned to the sample. -/
theorem not_isExposed_of_double_node_interpolant_negative {k : ℕ} (hk : 1 ≤ k)
    (T : Finset ℝ) (hcard : T.card = k) (c : ℝ)
    (hchart : ∀ t ∈ T, t - c ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (a b : Fin k → ℝ)
    (horder : ∀ t ∈ T, (2 : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b t).order)
    (hnegative : ∃ t, rakedPolynomial 1 a b t < 0) :
    ¬IsExposed ℝ (orbitope k) (samplePolytope k T) := by
  intro hex
  obtain ⟨t, ht⟩ := hnegative
  have hn := (double_node_interpolant_of_isExposed hk T hcard c hchart
    a b horder hex).1 t
  exact (not_lt_of_ge hn) ht

theorem le_neighborlinessThreshold {k : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (hLpi : L ≤ 2 * Real.pi)
    (h : HasExposedNeighborlyArcs k L) : L ≤ neighborlinessThreshold k := by
  exact le_csSup ⟨2 * Real.pi, fun _ hM => hM.2.1⟩ ⟨hL, hLpi, h⟩

/-- Every strictly shorter length than the geometric supremum already
has the exposed-face property. No attainment of the supremum is needed. -/
theorem hasExposedNeighborlyArcs_of_lt_threshold {k : ℕ} {L : ℝ}
    (hL : L < neighborlinessThreshold k) : HasExposedNeighborlyArcs k L := by
  obtain ⟨M, hM, hLM⟩ := exists_lt_of_lt_csSup
    (show ({M : ℝ | 0 ≤ M ∧ M ≤ 2 * Real.pi ∧ HasExposedNeighborlyArcs k M}).Nonempty
      from ⟨0, le_rfl, by positivity, hasExposedNeighborlyArcs_zero k⟩) hL
  exact hM.2.2.mono hLM.le

theorem neighborlinessThreshold_le_of_not_neighborly {k : ℕ} {L : ℝ}
    (h : ¬HasExposedNeighborlyArcs k L) : neighborlinessThreshold k ≤ L := by
  by_contra hn
  exact h (hasExposedNeighborlyArcs_of_lt_threshold (lt_of_not_ge hn))

/-- Above a semicircle an arc contains two antipodal curve points. Their
sample hull cannot be a proper exposed face of a centrally symmetric
orbitope. Here this obstruction is checked on the recovered normalized
supporting polynomial. -/
theorem not_hasExposedNeighborlyArcs_of_pi_lt {k : ℕ} (hk : 2 ≤ k)
    {L : ℝ} (hL : Real.pi < L) : ¬HasExposedNeighborlyArcs k L := by
  classical
  intro h
  let T : Finset ℝ := {0, Real.pi}
  have hTcard : T.card ≤ k := by
    have hcard : T.card ≤ 2 := (Finset.card_insert_le 0 {Real.pi}).trans (by simp)
    exact hcard.trans hk
  have hTarc : ∀ t ∈ T, t ∈ Ioo ((Real.pi - L) / 2) ((Real.pi - L) / 2 + L) := by
    intro t ht
    have ht' : t = 0 ∨ t = Real.pi := by simpa [T] using ht
    rcases ht' with rfl | rfl
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
  have hex := h ((Real.pi - L) / 2) T hTcard hTarc
  obtain ⟨a, b, _, hz⟩ := exists_normalized_polynomial_of_samplePolytope_isExposed
    (by omega) T (by simp [T]) hex
  have hzero : rakedPolynomial 1 a b 0 = 0 :=
    (hz 0).mpr ⟨0, by simp [T], rfl⟩
  have hpi : rakedPolynomial 1 a b Real.pi = 0 :=
    (hz Real.pi).mpr ⟨Real.pi, by simp [T], rfl⟩
  have hanti := rakedPolynomial_add_pi 1 a b 0
  simp only [zero_add, hzero, hpi] at hanti
  norm_num at hanti

theorem neighborlinessThreshold_le_pi {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k ≤ Real.pi := by
  by_contra h
  have hpi : Real.pi < neighborlinessThreshold k := lt_of_not_ge h
  obtain ⟨L, hLlo, hLhi⟩ := exists_between hpi
  exact not_hasExposedNeighborlyArcs_of_pi_lt hk hLlo
    (hasExposedNeighborlyArcs_of_lt_threshold hLhi)

/-- The lower half of a threshold identification is supplied by genuine
neighborliness on every shorter positive arc. This elementary limit
step does not presume neighborliness at the endpoint length itself. -/
theorem le_neighborlinessThreshold_of_shorter_arcs {k : ℕ} {E : ℝ}
    (hEpi : E ≤ 2 * Real.pi)
    (hbelow : ∀ L : ℝ, 0 < L → L < E → HasExposedNeighborlyArcs k L) :
    E ≤ neighborlinessThreshold k := by
  by_contra hn
  have hlt : neighborlinessThreshold k < E := lt_of_not_ge hn
  obtain ⟨L, hLlo, hLhi⟩ := exists_between hlt
  have hLpos := lt_of_le_of_lt (neighborlinessThreshold_nonneg k) hLlo
  have hle := le_neighborlinessThreshold hLpos.le (hLhi.le.trans hEpi)
    (hbelow L hLpos hLhi)
  exact (not_lt_of_ge hle) hLlo

/-- To prove the upper threshold bound it suffices to find a failure in
every strictly larger arc below a fixed upper length. -/
theorem neighborlinessThreshold_le_of_longer_arc_failures {k : ℕ} {E U : ℝ}
    (hEU : E < U)
    (habove : ∀ L : ℝ, E < L → L < U → ¬HasExposedNeighborlyArcs k L) :
    neighborlinessThreshold k ≤ E := by
  by_contra hn
  have hEt : E < neighborlinessThreshold k := lt_of_not_ge hn
  obtain ⟨L, hEL, hL⟩ := exists_between (lt_min hEt hEU)
  have hLf := habove L hEL (lt_of_lt_of_le hL (min_le_right _ _))
  exact hLf (hasExposedNeighborlyArcs_of_lt_threshold
    (lt_of_lt_of_le hL (min_le_left _ _)))

end
end BLN.Geometry

namespace BLN.Trigonometric

theorem endpointCriticalMinimum_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < endpointCriticalMinimum k := by
  rw [geometric_balanced_endpoint_minimum hk]
  have hi := GeometricReduction.balanced_indices hk
  exact (geometricEndpointArc_critical hi.1 (by omega)).1

theorem endpointCriticalMinimum_lt_pi {k : ℕ} (hk : 2 ≤ k) :
    endpointCriticalMinimum k < Real.pi := by
  rw [geometric_balanced_endpoint_minimum hk]
  have hi := GeometricReduction.balanced_indices hk
  exact (geometricEndpointArc_critical hi.1 (by omega)).2.1

end BLN.Trigonometric
