import BLN.CurveGeometry

/-!
# Raked polynomials and actual exposed faces

A nonnegative affine functional cuts out an exposed face of a convex hull.
The face is exactly the convex hull of the generating points at which the
functional vanishes. The specialization to the symmetric moment curve uses
its trigonometric coordinates and no analytic obstruction hypotheses.
-/

namespace BLN.Geometry

noncomputable section

open Set
open scoped BigOperators Pointwise

/-- The zero slice of an actual affine functional on an ambient set. -/
def supportingFace {k : ℕ} (C : Set (CurveSpace k)) (c : ℝ)
    (a b : Fin k → ℝ) : Set (CurveSpace k) :=
  {x | x ∈ C ∧ rakedAffine c a b x = 0}

/-- The exposed zero slice in the full symmetric moment orbitope. -/
def orbitopeFace {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) : Set (CurveSpace k) :=
  supportingFace (orbitope k) c a b

/-- The exposed zero slice in a finite sampled polytope. -/
def sampleFace {k : ℕ} (T : Finset ℝ) (c : ℝ)
    (a b : Fin k → ℝ) : Set (CurveSpace k) :=
  supportingFace (samplePolytope k T) c a b

theorem rakedAffine_convexCombination {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (x y : CurveSpace k) {s t : ℝ} (hst : s + t = 1) :
    rakedAffine c a b (s • x + t • y) =
      s * rakedAffine c a b x + t * rakedAffine c a b y := by
  change c + rakedLinear a b (s • x + t • y) =
    s * (c + rakedLinear a b x) + t * (c + rakedLinear a b y)
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun z : ℝ => c * z) hst]

/-- Nonnegativity makes the zero slice an exposed set in mathlib's sense.
The assertion includes the empty-face case, as does `IsExposed`. -/
theorem supportingFace_isExposed {k : ℕ} {C : Set (CurveSpace k)}
    (c : ℝ) (a b : Fin k → ℝ)
    (hC : C ⊆ supportingHalfspace c a b) :
    IsExposed ℝ C (supportingFace C c a b) := by
  rintro ⟨w, hwC, hw⟩
  refine ⟨-rakedContinuousLinear a b, ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, hx⟩
    refine ⟨hxC, ?_⟩
    intro y hyC
    have hy := hC hyC
    change 0 ≤ c + rakedLinear a b y at hy
    change c + rakedLinear a b x = 0 at hx
    change -rakedLinear a b y ≤ -rakedLinear a b x
    linarith
  · rintro ⟨hxC, hxmax⟩
    refine ⟨hxC, ?_⟩
    have hx := hC hxC
    have hmax := hxmax w hwC
    change 0 ≤ c + rakedLinear a b x at hx
    change c + rakedLinear a b w = 0 at hw
    change -rakedLinear a b w ≤ -rakedLinear a b x at hmax
    change c + rakedLinear a b x = 0
    linarith

theorem supportingFace_isExtreme {k : ℕ} {C : Set (CurveSpace k)}
    (c : ℝ) (a b : Fin k → ℝ)
    (hC : C ⊆ supportingHalfspace c a b) :
    IsExtreme ℝ C (supportingFace C c a b) :=
  (supportingFace_isExposed c a b hC).isExtreme

theorem convex_supportingFace {k : ℕ} {C : Set (CurveSpace k)}
    (c : ℝ) (a b : Fin k → ℝ) (hC : Convex ℝ C) :
    Convex ℝ (supportingFace C c a b) :=
  hC.inter ((convex_singleton (0 : ℝ)).affine_preimage (rakedAffine c a b))

/-- A supporting hyperplane meets a convex hull exactly in the convex hull
of its generating zero points. This proof uses only the actual affine
functional and convexity, with no finite-dimensional or compactness premise. -/
theorem supportingFace_convexHull_eq {k : ℕ} (S : Set (CurveSpace k))
    (c : ℝ) (a b : Fin k → ℝ)
    (hS : S ⊆ supportingHalfspace c a b) :
    supportingFace (convexHull ℝ S) c a b =
      convexHull ℝ {x | x ∈ S ∧ rakedAffine c a b x = 0} := by
  let Z : Set (CurveSpace k) := {x | x ∈ S ∧ rakedAffine c a b x = 0}
  let P : Set (CurveSpace k) := {x | 0 ≤ rakedAffine c a b x ∧
    (rakedAffine c a b x = 0 → x ∈ convexHull ℝ Z)}
  have hSP : S ⊆ P := by
    intro x hx
    exact ⟨hS hx, fun hz => subset_convexHull ℝ Z ⟨hx, hz⟩⟩
  have hPconv : Convex ℝ P := by
    intro x hx y hy s t hs ht hst
    have hcomb := rakedAffine_convexCombination c a b x y hst
    refine ⟨?_, ?_⟩
    · rw [hcomb]
      exact add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1)
    · intro hz
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        simpa [hs0, ht1] using hy.2 (by simpa [hs0, ht1] using hz)
      by_cases ht0 : t = 0
      · have hs1 : s = 1 := by linarith
        simpa [hs1, ht0] using hx.2 (by simpa [hs1, ht0] using hz)
      have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hxzero : rakedAffine c a b x = 0 := by
        have hyterm := mul_nonneg ht hy.1
        have hxnonneg := hx.1
        rw [hcomb] at hz
        nlinarith
      have hyzero : rakedAffine c a b y = 0 := by
        have hxterm := mul_nonneg hs hx.1
        have hynonneg := hy.1
        rw [hcomb] at hz
        nlinarith
      exact convex_convexHull ℝ Z (hx.2 hxzero) (hy.2 hyzero) hs ht hst
  have hHP : convexHull ℝ S ⊆ P := convexHull_min hSP hPconv
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hz⟩
    exact (hHP hx).2 hz
  · apply convexHull_min
    · rintro x ⟨hx, hz⟩
      exact ⟨subset_convexHull ℝ S hx, hz⟩
    · exact convex_supportingFace c a b (convex_convexHull ℝ S)

/-- The zero set of a nonnegative raked polynomial generates the whole
exposed face of the corresponding portion of the moment curve. -/
theorem curveHull_face_eq_zero_hull {k : ℕ} (A : Set ℝ)
    (c : ℝ) (a b : Fin k → ℝ)
    (h : ∀ t ∈ A, 0 ≤ rakedPolynomial c a b t) :
    supportingFace (curveHull k A) c a b =
      curveHull k {t | t ∈ A ∧ rakedPolynomial c a b t = 0} := by
  have hs : symmetricMomentCurve k '' A ⊆ supportingHalfspace c a b := by
    rintro x ⟨t, ht, rfl⟩
    exact h t ht
  rw [curveHull, supportingFace_convexHull_eq _ c a b hs, curveHull]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hz⟩
    exact ⟨t, ⟨ht, hz⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, hz⟩

theorem orbitopeFace_eq_zero_hull {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (h : ∀ t, 0 ≤ rakedPolynomial c a b t) :
    orbitopeFace c a b = curveHull k {t | rakedPolynomial c a b t = 0} := by
  simpa [orbitopeFace] using curveHull_face_eq_zero_hull Set.univ c a b (by simpa using h)

theorem orbitopeFace_isExposed {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (h : ∀ t, 0 ≤ rakedPolynomial c a b t) :
    IsExposed ℝ (orbitope k) (orbitopeFace c a b) :=
  supportingFace_isExposed c a b ((nonnegative_iff_orbitope_subset c a b).mp h)

theorem orbitopeFace_isExtreme {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (h : ∀ t, 0 ≤ rakedPolynomial c a b t) :
    IsExtreme ℝ (orbitope k) (orbitopeFace c a b) :=
  (orbitopeFace_isExposed c a b h).isExtreme

@[simp] theorem curve_mem_orbitopeFace_iff {k : ℕ} (c : ℝ)
    (a b : Fin k → ℝ) (t : ℝ) :
    symmetricMomentCurve k t ∈ orbitopeFace c a b ↔ rakedPolynomial c a b t = 0 := by
  change (symmetricMomentCurve k t ∈ orbitope k ∧
    rakedAffine c a b (symmetricMomentCurve k t) = 0) ↔ _
  simp only [curve_mem_orbitope, true_and, rakedAffine_curve]

theorem sampleFace_eq_zero_hull {k : ℕ} (T : Finset ℝ) (c : ℝ)
    (a b : Fin k → ℝ) (h : ∀ t ∈ T, 0 ≤ rakedPolynomial c a b t) :
    sampleFace T c a b =
      curveHull k {t | t ∈ T ∧ rakedPolynomial c a b t = 0} :=
  curveHull_face_eq_zero_hull (T : Set ℝ) c a b h

theorem sampleFace_isExposed {k : ℕ} (T : Finset ℝ) (c : ℝ)
    (a b : Fin k → ℝ) (h : ∀ t ∈ T, 0 ≤ rakedPolynomial c a b t) :
    IsExposed ℝ (samplePolytope k T) (sampleFace T c a b) :=
  supportingFace_isExposed c a b ((nonnegative_iff_samplePolytope_subset c a b T).mp h)

/-- Prescribed zeros, once proved to be the entire zero set of a nonnegative
polynomial, determine an actual exposed face of the full orbitope. -/
theorem zero_hull_isExposed {k : ℕ} (Z : Set ℝ) (c : ℝ)
    (a b : Fin k → ℝ) (h : ∀ t, 0 ≤ rakedPolynomial c a b t)
    (hzeros : ∀ t, rakedPolynomial c a b t = 0 ↔ t ∈ Z) :
    IsExposed ℝ (orbitope k) (curveHull k Z) := by
  have hz : {t | rakedPolynomial c a b t = 0} = Z := Set.ext hzeros
  rw [← hz, ← orbitopeFace_eq_zero_hull c a b h]
  exact orbitopeFace_isExposed c a b h


/-- The first cosine coefficient of the elementary supporting polynomial
`1 - cos(s-t)`. -/
def singletonCosCoefficients {k : ℕ} (hk : 0 < k) (t : ℝ) : Fin k → ℝ :=
  Pi.single ⟨0, hk⟩ (-Real.cos t)

/-- The corresponding first sine coefficient. -/
def singletonSinCoefficients {k : ℕ} (hk : 0 < k) (t : ℝ) : Fin k → ℝ :=
  Pi.single ⟨0, hk⟩ (-Real.sin t)

theorem singleton_support_polynomial {k : ℕ} (hk : 0 < k) (t s : ℝ) :
    rakedPolynomial 1 (singletonCosCoefficients hk t)
      (singletonSinCoefficients hk t) s = 1 - Real.cos (s - t) := by
  classical
  simp [rakedPolynomial, singletonCosCoefficients, singletonSinCoefficients,
    Pi.single_apply, Finset.sum_add_distrib, Real.cos_sub]
  ring

theorem singleton_support_nonnegative {k : ℕ} (hk : 0 < k) (t s : ℝ) :
    0 ≤ rakedPolynomial 1 (singletonCosCoefficients hk t)
      (singletonSinCoefficients hk t) s := by
  rw [singleton_support_polynomial]
  exact sub_nonneg.mpr (Real.cos_le_one _)

/-- Its only curve zero is the specified curve point; real parameters that
represent that point modulo `2π` are deliberately not identified by fiat. -/
theorem singleton_support_zero_iff {k : ℕ} (hk : 0 < k) (t s : ℝ) :
    rakedPolynomial 1 (singletonCosCoefficients hk t)
      (singletonSinCoefficients hk t) s = 0 ↔
      symmetricMomentCurve k s = symmetricMomentCurve k t := by
  constructor
  · intro h
    rw [singleton_support_polynomial] at h
    have hcos : Real.cos (s - t) = 1 := by linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hcos
    have hs : s = t + (n : ℝ) * (2 * Real.pi) := by linarith
    rw [hs]
    exact (periodic_symmetricMomentCurve k).int_mul n t
  · intro h
    rw [← rakedAffine_curve, h, rakedAffine_curve, singleton_support_polynomial]
    simp

theorem singleton_support_face {k : ℕ} (hk : 0 < k) (t : ℝ) :
    orbitopeFace 1 (singletonCosCoefficients hk t) (singletonSinCoefficients hk t) =
      {symmetricMomentCurve k t} := by
  rw [orbitopeFace_eq_zero_hull _ _ _ (singleton_support_nonnegative hk t), curveHull]
  have himage : symmetricMomentCurve k ''
      {s | rakedPolynomial 1 (singletonCosCoefficients hk t)
        (singletonSinCoefficients hk t) s = 0} = {symmetricMomentCurve k t} := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (singleton_support_zero_iff hk t s).mp hs
    · intro hx
      have hx' : x = symmetricMomentCurve k t := hx
      subst x
      exact ⟨t, (singleton_support_zero_iff hk t t).mpr rfl, rfl⟩
  rw [himage, convexHull_singleton]

/-- Every actual curve point is exposed by an explicit first-harmonic
functional. This proves genuine geometric extremality. -/
theorem curve_singleton_isExposed {k : ℕ} (hk : 0 < k) (t : ℝ) :
    IsExposed ℝ (orbitope k) {symmetricMomentCurve k t} := by
  rw [← singleton_support_face hk t]
  exact orbitopeFace_isExposed _ _ _ (singleton_support_nonnegative hk t)

theorem curve_mem_extremePoints {k : ℕ} (hk : 0 < k) (t : ℝ) :
    symmetricMomentCurve k t ∈ (orbitope k).extremePoints ℝ :=
  (curve_singleton_isExposed hk t).isExtreme.mem_extremePoints

/-- There are no other extreme points of the convex hull. -/
theorem extremePoints_orbitope {k : ℕ} (hk : 0 < k) :
    (orbitope k).extremePoints ℝ = Set.range (symmetricMomentCurve k) := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro x ⟨t, rfl⟩
  exact curve_mem_extremePoints hk t

/-- A normalized nonnegative polynomial always cuts out a proper face,
because the origin belongs to the orbitope and has affine value one. -/
theorem zero_not_mem_normalized_orbitopeFace {k : ℕ} (a b : Fin k → ℝ) :
    (0 : CurveSpace k) ∉ orbitopeFace 1 a b := by
  intro h
  have hz := h.2
  simp [rakedAffine_apply] at hz

theorem normalized_orbitopeFace_ne_orbitope {k : ℕ} (a b : Fin k → ℝ) :
    orbitopeFace 1 a b ≠ orbitope k := by
  intro h
  have hz := zero_mem_orbitope k
  rw [← h] at hz
  exact zero_not_mem_normalized_orbitopeFace a b hz


/-- The parametrization is injective on a lifted open arc of length at most
`2π`. In particular, distinct finite parameters in such an arc really give
distinct curve points. -/
theorem symmetricMomentCurve_injOn_arc {k : ℕ} (hk : 0 < k)
    (start length : ℝ) (hlength : length ≤ 2 * Real.pi) :
    Set.InjOn (symmetricMomentCurve k) (Set.Ioo start (start + length)) := by
  intro s hs t ht heq
  have hz := (singleton_support_zero_iff hk t s).mpr heq
  rw [singleton_support_polynomial] at hz
  have hcos : Real.cos (s - t) = 1 := by linarith
  have hlo : -(2 * Real.pi) < s - t := by linarith [hs.1, hs.2, ht.1, ht.2]
  have hhi : s - t < 2 * Real.pi := by linarith [hs.1, hs.2, ht.1, ht.2]
  have hd := (Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos
  linarith

/-- A full zero-locus description, expressed as curve points to respect
periodicity, is sufficient to make a sampled polytope an actual exposed
face of the full orbitope. -/
theorem samplePolytope_isExposed_of_polynomial {k : ℕ} (T : Finset ℝ)
    (c : ℝ) (a b : Fin k → ℝ)
    (hnonneg : ∀ t, 0 ≤ rakedPolynomial c a b t)
    (hzeros : ∀ t, rakedPolynomial c a b t = 0 ↔
      symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ)) :
    IsExposed ℝ (orbitope k) (samplePolytope k T) := by
  have himage : symmetricMomentCurve k '' {t | rakedPolynomial c a b t = 0} =
      symmetricMomentCurve k '' (T : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (hzeros t).mp ht
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, (hzeros t).mpr ⟨t, ht, rfl⟩, rfl⟩
  have hface : orbitopeFace c a b = samplePolytope k T := by
    rw [orbitopeFace_eq_zero_hull c a b hnonneg]
    simp only [curveHull, samplePolytope, himage]
  rw [← hface]
  exact orbitopeFace_isExposed c a b hnonneg

/-- The extreme-subset version of local `k`-neighborliness. Every choice
of at most `k` parameters in a lifted open arc spans an extreme subset of
the actual orbitope. This weaker predicate is kept separate from the
supporting-hyperplane face convention used in `neighborlinessThreshold`;
no equivalence with the exposed-face predicate is assumed. -/
def HasExtremeNeighborlyArcs (k : ℕ) (length : ℝ) : Prop :=
  ∀ start : ℝ, ∀ T : Finset ℝ, T.card ≤ k →
    (∀ t ∈ T, t ∈ Set.Ioo start (start + length)) →
    IsExtreme ℝ (orbitope k) (samplePolytope k T)

/-- Local `k`-neighborliness using supporting-hyperplane faces, matching
the exposed-face convention. Polynomial witnesses establish this predicate
for actual finite samples of the symmetric moment curve. -/
def HasExposedNeighborlyArcs (k : ℕ) (length : ℝ) : Prop :=
  ∀ start : ℝ, ∀ T : Finset ℝ, T.card ≤ k →
    (∀ t ∈ T, t ∈ Set.Ioo start (start + length)) →
    IsExposed ℝ (orbitope k) (samplePolytope k T)

theorem HasExposedNeighborlyArcs.hasExtremeNeighborlyArcs {k : ℕ} {length : ℝ}
    (h : HasExposedNeighborlyArcs k length) : HasExtremeNeighborlyArcs k length := by
  intro start T hcard hT
  exact (h start T hcard hT).isExtreme

theorem HasExposedNeighborlyArcs.mono {k : ℕ} {L M : ℝ}
    (hM : HasExposedNeighborlyArcs k M) (hLM : L ≤ M) :
    HasExposedNeighborlyArcs k L := by
  intro start T hcard hT
  apply hM start T hcard
  intro t ht
  exact ⟨(hT t ht).1, lt_of_lt_of_le (hT t ht).2 (add_le_add_left hLM start)⟩

theorem HasExtremeNeighborlyArcs.mono {k : ℕ} {L M : ℝ}
    (hM : HasExtremeNeighborlyArcs k M) (hLM : L ≤ M) : HasExtremeNeighborlyArcs k L := by
  intro start T hcard hT
  apply hM start T hcard
  intro t ht
  exact ⟨(hT t ht).1, lt_of_lt_of_le (hT t ht).2 (add_le_add_left hLM start)⟩

theorem hasExposedNeighborlyArcs_zero (k : ℕ) : HasExposedNeighborlyArcs k 0 := by
  intro start T _ hT
  have hTempty : T = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro t ht
    have hh := hT t ht
    simp only [add_zero, Set.mem_Ioo] at hh
    exact lt_asymm hh.1 hh.2
  subst T
  simpa [samplePolytope, curveHull] using
    (isExposed_empty : IsExposed ℝ (orbitope k) (∅ : Set (CurveSpace k)))

/-- This threshold is defined solely from actual exposed faces and actual
open arcs. It uses the supporting-hyperplane face convention, not the
weaker extreme-subset predicate. The bound `2π` fixes the range of lengths
of circular arcs; there is no reference to an analytic critical root or
endpoint minimum. -/
def neighborlinessThreshold (k : ℕ) : ℝ :=
  sSup {L : ℝ | 0 ≤ L ∧ L ≤ 2 * Real.pi ∧ HasExposedNeighborlyArcs k L}

theorem neighborlinessThreshold_nonneg (k : ℕ) : 0 ≤ neighborlinessThreshold k := by
  apply le_csSup
  · exact ⟨2 * Real.pi, fun L hL => hL.2.1⟩
  · exact ⟨le_rfl, by positivity, hasExposedNeighborlyArcs_zero k⟩

theorem neighborlinessThreshold_le_two_pi (k : ℕ) :
    neighborlinessThreshold k ≤ 2 * Real.pi := by
  apply csSup_le
  · exact ⟨0, le_rfl, by positivity,
      hasExposedNeighborlyArcs_zero k⟩
  · intro L hL
    exact hL.2.1

/-- A genuine polynomial-witness criterion for geometric local
neighborliness. Existence of such witnesses is a substantive theorem,
not part of the definition of neighborliness. -/
theorem hasExposedNeighborlyArcs_of_polynomial_witnesses {k : ℕ} {length : ℝ}
    (hw : ∀ start : ℝ, ∀ T : Finset ℝ, T.card ≤ k →
      (∀ t ∈ T, t ∈ Set.Ioo start (start + length)) →
      ∃ a b : Fin k → ℝ,
        (∀ t, 0 ≤ rakedPolynomial 1 a b t) ∧
        (∀ t, rakedPolynomial 1 a b t = 0 ↔
          symmetricMomentCurve k t ∈ symmetricMomentCurve k '' (T : Set ℝ))) :
    HasExposedNeighborlyArcs k length := by
  intro start T hcard hT
  obtain ⟨a, b, hnonneg, hzeros⟩ := hw start T hcard hT
  exact samplePolytope_isExposed_of_polynomial T 1 a b hnonneg hzeros

end
end BLN.Geometry
