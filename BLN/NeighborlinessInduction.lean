import BLN.TwoNodeInterpolation
import BLN.RakedDeformation
import BLN.RakedNodeMerging
import BLN.RakedMovingFamily
import BLN.NeighborlinessAssembly

/-!
# Weighted interpolation below the actual endpoint minimum

The induction in this file uses the actual normalized raked polynomial.
The one-node and two-node bases are supplied by explicit trigonometric
constructions. Interior-node motion and its confluent boundary limits
reduce every larger finite configuration to these bases.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric
open scoped BigOperators Topology

/-- Global nonnegativity and strict positivity away from the prescribed
curve points, stated for an actual normalized raked polynomial. -/
def RakedInterpolationSafe {ι : Type*} {k : ℕ}
    (x : ι → ℝ) (a b : Fin k → ℝ) : Prop :=
  (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
    ∀ t, (∀ i, symmetricMomentCurve k t ≠ symmetricMomentCurve k (x i)) →
      0 < rakedPolynomial 1 a b t

theorem one_node_weighted_safe {k : ℕ} (hk : 1 ≤ k)
    (x : Fin 1 → ℝ) (m : Fin 1 → ℕ) (a b : Fin k → ℝ)
    (htotal : ∑ i, m i = 2 * k)
    (ho : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order) :
    RakedInterpolationSafe x a b := by
  have hm : m 0 = 2 * k := by simpa only [Fin.sum_univ_one] using htotal
  have horder : ((2 * k : ℕ) : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 a b (x 0)).order := by
    simpa only [hm] using ho 0
  have h := oneNode_interpolant_nonnegative_and_zero_iff hk (x 0) a b horder
  refine ⟨h.1, ?_⟩
  intro t ht
  apply lt_of_le_of_ne (h.1 t)
  intro he
  exact ht 0 ((h.2 t).mp he.symm)

theorem two_node_weighted_safe {k : ℕ}
    (x : Fin 2 → ℝ) (m : Fin 2 → ℕ) (a b : Fin k → ℝ)
    (hx : StrictMono x) (hm : ∀ i, 0 < m i) (heven : ∀ i, Even (m i))
    (htotal : ∑ i, m i = 2 * k)
    (hspan : x 1 - x 0 < endpointCriticalMinimum k)
    (ho : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order) :
    RakedInterpolationSafe x a b := by
  have hsum : m 0 + m 1 = 2 * k := by simpa only [Fin.sum_univ_two] using htotal
  have h := twoNode_interpolant_of_even_orders (hm 0) (hm 1) (heven 0) (heven 1)
    hsum (x 0) (x 1) a b (hx (by decide)) hspan (ho 0) (ho 1)
  refine ⟨h.1, ?_⟩
  intro t ht
  apply lt_of_le_of_ne (h.1 t)
  intro he
  rcases (h.2 t).mp he.symm with hz | hz
  · exact ht 0 hz
  · exact ht 1 hz

/-- The complete moving-node principle transfers to any normalized
interpolant at the original nodes by the proved Hermite uniqueness. -/
theorem rakedInterpolationSafe_of_middle_motion {n k : ℕ} (hk : 1 ≤ k)
    (x : Fin (n + 3) → ℝ) (m : Fin (n + 3) → ℕ) (a b : Fin k → ℝ)
    (hx : StrictMono x) (hm : ∀ i, 0 < m i) (heven : ∀ i, Even (m i))
    (htotal : ∑ i, m i = 2 * k)
    (hwidth : x (Fin.last (n + 2)) - x 0 < π)
    (ho : ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order)
    (v : ℝ → CurveSpace k)
    (hvcont : ContinuousOn v (Icc (x 0) (x 2)))
    (hvdiff : ∀ s ∈ Ioo (x 0) (x 2), DifferentiableAt ℝ v s)
    (hvo : ∀ s ∈ Ioo (x 0) (x 2), ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2)
        (Function.update x (mergePivot n) s i)).order)
    (hleft : ∀ t, 0 ≤ rakedPolynomial 1
      (fun j => (v (x 0) j).1) (fun j => (v (x 0) j).2) t)
    (hright : ∀ t, 0 ≤ rakedPolynomial 1
      (fun j => (v (x 2) j).1) (fun j => (v (x 2) j).2) t) :
    RakedInterpolationSafe x a b := by
  have hs := mergePivot_mem_Ioo hx
  have hsafe := moving_node_nonnegative hk x m (mergePivot n) (x 0) (x 2)
    (x 0) (x (Fin.last (n + 2))) v hvcont hvdiff hm heven htotal
    (fun _ hs => update_middle_injective hx hs) hwidth
    (fun _ hs i => update_middle_mem_Icc hx ⟨hs.1.le, hs.2.le⟩ i)
    hvo hleft hright hs
  rw [Function.update_eq_self] at hsafe
  have hchart (i : Fin (n + 3)) :
      x i - (x 0 + x (Fin.last (n + 2))) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    have hlo := hx.monotone (Fin.zero_le i)
    have hhi := hx.monotone (Fin.le_last i)
    constructor <;> linarith
  have horders := hvo (x (mergePivot n)) hs
  rw [Function.update_eq_self] at horders
  have he := rakedPolynomial_eq_of_orders hk a b
    (fun j => (v (x (mergePivot n)) j).1) (fun j => (v (x (mergePivot n)) j).2)
    1 x m ((x 0 + x (Fin.last (n + 2))) / 2) hx.injective hchart htotal ho horders
  refine ⟨?_, ?_⟩
  · intro t
    rw [he]
    exact hsafe.1 t
  · intro t ht
    rw [he]
    apply rakedPolynomial_pos_of_fundamental_period x 1 _ _ ?_ t ht
    intro u hu hn
    exact hsafe.2 u ⟨hu.1.le, hu.2⟩ hn

/-- Every finite positive even multiplicity configuration of total
`2k` below the actual endpoint-critical minimum has a globally
nonnegative normalized interpolant, strictly positive off its prescribed
curve points. The induction uses actual adjacent-node collisions. -/
theorem weighted_interpolant_safe_below_endpointMinimum {k : ℕ} (hk : 2 ≤ k) :
    ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ),
      StrictMono x → (∀ i, 0 < m i) → (∀ i, Even (m i)) →
      (∑ i, m i) = 2 * k → x (Fin.last n) - x 0 < endpointCriticalMinimum k →
      ∀ a b : Fin k → ℝ,
        (∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order) →
        RakedInterpolationSafe x a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x m hx hm heven htotal hspan a b ho
    cases n with
    | zero => exact one_node_weighted_safe (by omega) x m a b htotal ho
    | succ n =>
      cases n with
      | zero => exact two_node_weighted_safe x m a b hx hm heven htotal hspan ho
      | succ n =>
        let y := remainingNodes x
        let mL := mergedNodeWeights (mergeLeftMap n) m
        let mR := mergedNodeWeights (mergeRightMap n) m
        let c := (x 0 + x (Fin.last (n + 2))) / 2
        have hk1 : 1 ≤ k := by omega
        have hwidth : x (Fin.last (n + 2)) - x 0 < π :=
          hspan.trans (endpointCriticalMinimum_lt_pi hk)
        have hy : StrictMono y := remainingNodes_strictMono hx
        have hychart (j : Fin (n + 2)) : y j - c ∈ Ioo (-(π / 2)) (π / 2) := by
          have hmem := remainingNodes_mem_Icc hx j
          dsimp [y, c]
          constructor <;> linarith [hmem.1, hmem.2]
        have hchart : ∀ s ∈ Ioo (x 0) (x 2), ∀ i,
            Function.update x (mergePivot n) s i - c ∈ Ioo (-(π / 2)) (π / 2) := by
          intro s hs i
          have hmem := update_middle_mem_Icc hx ⟨hs.1.le, hs.2.le⟩ i
          dsimp [c]
          constructor <;> linarith [hmem.1, hmem.2]
        have hsumL : ∑ j, mL j = 2 * k := (sum_mergedNodeWeights _ _).trans htotal
        have hsumR : ∑ j, mR j = 2 * k := (sum_mergedNodeWeights _ _).trans htotal
        have hspanY : y (Fin.last (n + 1)) - y 0 < endpointCriticalMinimum k := by
          simpa only [y, remainingNodes_last, remainingNodes_zero] using hspan
        obtain ⟨v, hvL, hvR, hvcont, hvdiff, hvo⟩ := exists_closed_moving_family
          hk1 x m (mergePivot n) (x 0) (x 2) c (mergeLeftMap n) (mergeRightMap n)
          y y (hx (by change (0 : ℕ) < 2; omega)) hm htotal
          (fun _ hs => update_middle_injective hx hs)
          hchart hy.injective hy.injective hychart hychart
          (mergeLeft_update_identity x) (mergeRight_update_identity x)
        have hleft : ∀ t, 0 ≤ rakedPolynomial 1
            (fun j => (v (x 0) j).1) (fun j => (v (x 0) j).2) t := by
          rw [hvL]
          exact (ih (n + 1) (by omega) y mL hy
            (mergedNodeWeights_pos _ (mergeLeftMap_surjective n) m hm)
            (mergedNodeWeights_even _ m heven) hsumL hspanY _ _
            (normalizedInterpolantCoefficients_orders hk1 y mL c hy.injective hychart hsumL)).1
        have hright : ∀ t, 0 ≤ rakedPolynomial 1
            (fun j => (v (x 2) j).1) (fun j => (v (x 2) j).2) t := by
          rw [hvR]
          exact (ih (n + 1) (by omega) y mR hy
            (mergedNodeWeights_pos _ (mergeRightMap_surjective n) m hm)
            (mergedNodeWeights_even _ m heven) hsumR hspanY _ _
            (normalizedInterpolantCoefficients_orders hk1 y mR c hy.injective hychart hsumR)).1
        exact rakedInterpolationSafe_of_middle_motion hk1 x m a b hx hm heven htotal
          hwidth ho v hvcont hvdiff hvo hleft hright

theorem weightedInterpolationPositiveBelow_endpointMinimum {k : ℕ} (hk : 2 ≤ k) :
    WeightedInterpolationPositiveBelow k (endpointCriticalMinimum k) := by
  intro n x m hx hm heven htotal hspan a b ho
  exact (weighted_interpolant_safe_below_endpointMinimum hk n x m hx hm heven
    htotal hspan a b ho).2

end

end BLN.Geometry
