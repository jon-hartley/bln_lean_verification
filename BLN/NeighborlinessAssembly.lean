import BLN.NeighborlinessUpper
import BLN.RakedInterpolation
import BLN.NormalizedZeroCount

/-!
# From weighted interpolation positivity to geometric neighborliness

The transition proved here is independent of the moving-node induction:
one gives each point of a nonempty finite sample a positive even weight,
puts the surplus weight at its first point, and uses the actual normalized
interpolant and its exact zero curve set to expose the sampled hull.
The uniform weighted positivity premise is explicit in these assembly
lemmas and is not asserted here without proof.
-/

namespace BLN.Geometry

noncomputable section

open Set Filter Real Trigonometric AnalyticJets
open scoped BigOperators Topology

/-- The lower interpolation statement needed for the global geometric
reduction. Nodes are genuinely distinct and ordered, the multiplicities
are positive even integers of total `2k`, and positivity is asserted
away from their actual curve points. This is a theorem specification,
not an axiom or a replacement definition of neighborliness. -/
def WeightedInterpolationPositiveBelow (k : ℕ) (E : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ),
    StrictMono x → (∀ i, 0 < m i) → (∀ i, Even (m i)) →
    (∑ i, m i) = 2 * k → x (Fin.last n) - x 0 < E →
    ∀ a b : Fin k → ℝ,
      (∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order) →
      ∀ t : ℝ, (∀ i, symmetricMomentCurve k t ≠ symmetricMomentCurve k (x i)) →
        0 < rakedPolynomial 1 a b t

/-- Positivity away from the node parameters in one open fundamental
period yields positivity away from their actual curve points globally.
The first node itself supplies the missing left endpoint of the period. -/
theorem rakedPolynomial_pos_of_fundamental_period {k n : ℕ}
    (x : Fin (n + 1) → ℝ) (c : ℝ) (a b : Fin k → ℝ)
    (hpos : ∀ t ∈ Ioo (x 0) (x 0 + 2 * π),
      (∀ i, t ≠ x i) → 0 < rakedPolynomial c a b t)
    (t : ℝ) (hoff : ∀ i, symmetricMomentCurve k t ≠ symmetricMomentCurve k (x i)) :
    0 < rakedPolynomial c a b t := by
  let H : ℝ → ℝ × CurveSpace k := fun u =>
    (rakedPolynomial c a b u, symmetricMomentCurve k u)
  have hper : Function.Periodic H (2 * π) := by
    intro u
    exact Prod.ext (rakedPolynomial_periodic c a b u) (periodic_symmetricMomentCurve k u)
  obtain ⟨v, hv, htv⟩ := hper.exists_mem_Ico (by positivity : 0 < 2 * π) t (x 0)
  have hp : rakedPolynomial c a b t = rakedPolynomial c a b v := congrArg Prod.fst htv
  have hU : symmetricMomentCurve k t = symmetricMomentCurve k v := congrArg Prod.snd htv
  have hvne (i : Fin (n + 1)) : v ≠ x i := by
    intro hi
    exact hoff i (hU.trans (congrArg (symmetricMomentCurve k) hi))
  rw [hp]
  exact hpos v ⟨lt_of_le_of_ne hv.1 (hvne 0).symm, hv.2⟩ hvne

/-- A canonical-interpolant theorem on the fundamental period suffices
for the arbitrary-coefficient, global curve-image formulation used by
the geometric assembly. The only conversion inputs are the proved
semicircle interpolation theorem and actual periodicity. -/
theorem weighted_positive_of_canonical_fundamental {k : ℕ} (hk : 1 ≤ k)
    {E : ℝ} (hEpi : E ≤ π)
    (hcanonical : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (m : Fin (n + 1) → ℕ),
      StrictMono x → (∀ i, 0 < m i) → (∀ i, Even (m i)) →
      (∑ i, m i) = 2 * k → x (Fin.last n) - x 0 < E →
      ∀ t ∈ Ioo (x 0) (x 0 + 2 * π), (∀ i, t ≠ x i) →
        0 < normalizedRakedInterpolant k x m t) :
    WeightedInterpolationPositiveBelow k E := by
  intro n x m hx hmpos hmeven hmsum hspan a b ho t hoff
  let c : ℝ := (x 0 + x (Fin.last n)) / 2
  have hchart (i : Fin (n + 1)) : x i - c ∈ Ioo (-(π / 2)) (π / 2) := by
    have hlo := hx.monotone (Fin.zero_le i)
    have hhi := hx.monotone (Fin.le_last i)
    dsimp [c]
    constructor <;> linarith
  obtain ⟨a', b', hfun, ho'⟩ := normalizedRakedInterpolant_spec hk x m c
    hx.injective hchart hmsum
  have he := rakedPolynomial_eq_of_orders hk a b a' b' 1 x m c
    hx.injective hchart hmsum ho ho'
  apply rakedPolynomial_pos_of_fundamental_period x 1 a b ?_ t hoff
  intro u hu hune
  rw [he, ← hfun]
  exact hcanonical n x m hx hmpos hmeven hmsum hspan u hu hune

theorem exists_positive_even_weights {n k : ℕ} (hnk : n + 1 ≤ k) :
    ∃ m : Fin (n + 1) → ℕ,
      (∀ i, 0 < m i) ∧ (∀ i, Even (m i)) ∧ (∑ i, m i) = 2 * k := by
  classical
  let m : Fin (n + 1) → ℕ := fun i => 2 * (1 + if i = 0 then k - (n + 1) else 0)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    dsimp [m]
    omega
  · intro i
    exact even_two_mul _
  · change (∑ i : Fin (n + 1), 2 * (1 + if i = 0 then k - (n + 1) else 0)) = 2 * k
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega

/-- Weighted interpolation positivity below `E` implies actual local
exposed neighborliness on every open arc of length at most `E`. The argument
covers every finite sample of size at most `k`, including the empty set. -/
theorem hasExposedNeighborlyArcs_of_weighted_positive {k : ℕ} (hk : 1 ≤ k)
    {E L : ℝ} (hEpi : E ≤ π) (hLE : L ≤ E)
    (hsafe : WeightedInterpolationPositiveBelow k E) :
    HasExposedNeighborlyArcs k L := by
  classical
  intro start T hcard hTarc
  by_cases hT : T.Nonempty
  · obtain ⟨n, hTcard⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hT)
    let x : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hTcard
    have hxmem (i : Fin (n + 1)) : x i ∈ T := T.orderEmbOfFin_mem hTcard i
    have hnx : n + 1 ≤ k := by omega
    obtain ⟨m, hmpos, hmeven, hmsum⟩ := exists_positive_even_weights hnx
    have hspan : x (Fin.last n) - x 0 < E := by
      have hfirst := hTarc (x 0) (hxmem 0)
      have hlast := hTarc (x (Fin.last n)) (hxmem (Fin.last n))
      linarith [hfirst.1, hlast.2]
    have hchart (i : Fin (n + 1)) :
        x i - (start + L / 2) ∈ Ioo (-(π / 2)) (π / 2) := by
      have hi := hTarc (x i) (hxmem i)
      constructor <;> linarith [hi.1, hi.2]
    obtain ⟨a, b, ho⟩ := exists_normalized_raked_interpolant hk x m (start + L / 2)
      x.injective hchart hmsum
    have hpos := hsafe n x m x.strictMono hmpos hmeven hmsum hspan a b ho
    have hzero (i : Fin (n + 1)) : rakedPolynomial 1 a b (x i) = 0 := by
      have hi := (nat_le_order_iff_iteratedDeriv_eq_zero
        (rakedPolynomial_analyticAt 1 a b (x i)) (m i)).mp (ho i) 0 (hmpos i)
      simpa only [iteratedDeriv_zero] using hi
    have hcurveZero (t : ℝ) (i : Fin (n + 1))
        (hti : symmetricMomentCurve k t = symmetricMomentCurve k (x i)) :
        rakedPolynomial 1 a b t = 0 := by
      rw [← rakedAffine_curve, hti, rakedAffine_curve, hzero]
    have hnonneg (t : ℝ) : 0 ≤ rakedPolynomial 1 a b t := by
      by_cases ht : ∃ i, symmetricMomentCurve k t = symmetricMomentCurve k (x i)
      · obtain ⟨i, hi⟩ := ht
        rw [hcurveZero t i hi]
      · exact (hpos t (by simpa only [not_exists] using ht)).le
    have hzeros (t : ℝ) : rakedPolynomial 1 a b t = 0 ↔
        symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ) := by
      constructor
      · intro ht
        by_contra hnot
        have hstrict := hpos t (by
          intro i hi
          exact hnot ⟨x i, hxmem i, hi.symm⟩)
        linarith
      · rintro ⟨u, hu, hut⟩
        have hrange : u ∈ Set.range x := by
          change u ∈ Set.range (T.orderEmbOfFin hTcard)
          rw [T.range_orderEmbOfFin hTcard]
          exact hu
        obtain ⟨i, hi⟩ := hrange
        exact hcurveZero t i (hut.symm.trans (congrArg (symmetricMomentCurve k) hi.symm))
    exact samplePolytope_isExposed_of_polynomial T 1 a b hnonneg hzeros
  · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst T
    simpa [samplePolytope, curveHull] using
      (isExposed_empty : IsExposed ℝ (orbitope k) (∅ : Set (CurveSpace k)))

theorem le_neighborlinessThreshold_of_weighted_positive {k : ℕ} (hk : 1 ≤ k)
    {E : ℝ} (hEpi : E ≤ π) (hsafe : WeightedInterpolationPositiveBelow k E) :
    E ≤ neighborlinessThreshold k := by
  apply le_neighborlinessThreshold_of_shorter_arcs (by linarith [pi_pos])
  intro L _hL hLE
  exact hasExposedNeighborlyArcs_of_weighted_positive hk hEpi hLE.le hsafe

/-- The open-arc convention gives attainment at the endpoint minimum:
every finite configuration in the open arc has strictly smaller span. -/
theorem hasExposedNeighborlyArcs_at_endpointMinimum_of_weighted_positive
    {k : ℕ} (hk : 2 ≤ k)
    (hsafe : WeightedInterpolationPositiveBelow k (endpointCriticalMinimum k)) :
    HasExposedNeighborlyArcs k (endpointCriticalMinimum k) :=
  hasExposedNeighborlyArcs_of_weighted_positive (by omega)
    (endpointCriticalMinimum_lt_pi hk).le le_rfl hsafe

/-- Once the uniform weighted positivity theorem is proved, the actual
geometric threshold equals the actual endpoint-critical minimum. The
upper direction is the unconditional coalescing theorem already proved
in `NeighborlinessUpper`; the lower premise is displayed explicitly. -/
theorem neighborlinessThreshold_eq_endpointMinimum_of_weighted_positive
    {k : ℕ} (hk : 2 ≤ k)
    (hsafe : WeightedInterpolationPositiveBelow k (endpointCriticalMinimum k)) :
    neighborlinessThreshold k = endpointCriticalMinimum k := by
  exact le_antisymm (neighborlinessThreshold_le_endpointCriticalMinimum hk)
    (le_neighborlinessThreshold_of_weighted_positive (by omega)
      (endpointCriticalMinimum_lt_pi hk).le hsafe)

end
end BLN.Geometry
