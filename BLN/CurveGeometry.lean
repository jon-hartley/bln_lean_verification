import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The symmetric moment curve and its actual convex geometry

The ambient space is `Fin k → ℝ × ℝ`, with the cosine and sine coordinate
of each odd frequency grouped together. The full orbitope and the sampled
polytopes below are real convex hulls of actual trigonometric points.
No analytic obstruction, critical-root predicate, or geometric contract
enters their definitions.
-/

namespace BLN.Geometry

noncomputable section

open Set
open scoped BigOperators Pointwise

/-- The real `2k`-coordinate space, grouped by odd frequency. -/
abbrev CurveSpace (k : ℕ) := Fin k → ℝ × ℝ

/-- The symmetric moment curve with odd frequencies `1, 3, ..., 2k-1`. -/
def symmetricMomentCurve (k : ℕ) (t : ℝ) : CurveSpace k :=
  fun j => (Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * t),
    Real.sin (((2 * j.val + 1 : ℕ) : ℝ) * t))

/-- The convex hull of the portion of the curve parametrized by `A`. -/
def curveHull (k : ℕ) (A : Set ℝ) : Set (CurveSpace k) :=
  convexHull ℝ (symmetricMomentCurve k '' A)

/-- The full symmetric moment orbitope, as an actual real convex hull. -/
def orbitope (k : ℕ) : Set (CurveSpace k) :=
  convexHull ℝ (Set.range (symmetricMomentCurve k))

/-- The polytope sampled at the finite set of parameters `T`. -/
def samplePolytope (k : ℕ) (T : Finset ℝ) : Set (CurveSpace k) :=
  curveHull k (T : Set ℝ)

@[simp] theorem curveHull_univ (k : ℕ) : curveHull k Set.univ = orbitope k := by
  simp [curveHull, orbitope]

theorem convex_curveHull (k : ℕ) (A : Set ℝ) : Convex ℝ (curveHull k A) :=
  convex_convexHull ℝ _

theorem convex_orbitope (k : ℕ) : Convex ℝ (orbitope k) :=
  convex_convexHull ℝ _

theorem curve_mem_curveHull {k : ℕ} {A : Set ℝ} {t : ℝ} (ht : t ∈ A) :
    symmetricMomentCurve k t ∈ curveHull k A :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ ht)

theorem curve_mem_orbitope (k : ℕ) (t : ℝ) :
    symmetricMomentCurve k t ∈ orbitope k :=
  subset_convexHull ℝ _ ⟨t, rfl⟩

theorem curve_mem_samplePolytope {k : ℕ} {T : Finset ℝ} {t : ℝ} (ht : t ∈ T) :
    symmetricMomentCurve k t ∈ samplePolytope k T :=
  curve_mem_curveHull ht

theorem curveHull_subset_orbitope (k : ℕ) (A : Set ℝ) :
    curveHull k A ⊆ orbitope k := by
  apply convexHull_mono
  rintro x ⟨t, _, rfl⟩
  exact ⟨t, rfl⟩

theorem samplePolytope_subset_orbitope (k : ℕ) (T : Finset ℝ) :
    samplePolytope k T ⊆ orbitope k :=
  curveHull_subset_orbitope k _

theorem continuous_symmetricMomentCurve (k : ℕ) : Continuous (symmetricMomentCurve k) := by
  apply continuous_pi
  intro j
  exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- The actual odd frequencies make the curve antipodal after a half-turn. -/
theorem symmetricMomentCurve_add_pi (k : ℕ) (t : ℝ) :
    symmetricMomentCurve k (t + Real.pi) = -symmetricMomentCurve k t := by
  funext j
  apply Prod.ext
  · change Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * (t + Real.pi)) =
      -Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * t)
    rw [mul_add, Real.cos_add_nat_mul_pi]
    simp [pow_add, pow_mul]
  · change Real.sin (((2 * j.val + 1 : ℕ) : ℝ) * (t + Real.pi)) =
      -Real.sin (((2 * j.val + 1 : ℕ) : ℝ) * t)
    rw [mul_add, Real.sin_add_nat_mul_pi]
    simp [pow_add, pow_mul]

theorem periodic_symmetricMomentCurve (k : ℕ) :
    Function.Periodic (symmetricMomentCurve k) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring]
  rw [symmetricMomentCurve_add_pi, symmetricMomentCurve_add_pi, neg_neg]

theorem isCompact_curve_range (k : ℕ) :
    IsCompact (Set.range (symmetricMomentCurve k)) :=
  (periodic_symmetricMomentCurve k).compact_of_continuous
    (by positivity) (continuous_symmetricMomentCurve k)

theorem isCompact_samplePolytope (k : ℕ) (T : Finset ℝ) :
    IsCompact (samplePolytope k T) :=
  (T.finite_toSet.image (symmetricMomentCurve k)).isCompact_convexHull

theorem isClosed_samplePolytope (k : ℕ) (T : Finset ℝ) :
    IsClosed (samplePolytope k T) :=
  (isCompact_samplePolytope k T).isClosed

/-- Central symmetry is proved from the trigonometric antipodal identity. -/
theorem neg_mem_orbitope {k : ℕ} {x : CurveSpace k} (hx : x ∈ orbitope k) :
    -x ∈ orbitope k := by
  have h : orbitope k ⊆ -orbitope k := by
    apply convexHull_min
    · rintro y ⟨t, rfl⟩
      rw [Set.mem_neg]
      rw [← symmetricMomentCurve_add_pi]
      exact curve_mem_orbitope k _
    · exact (convex_orbitope k).neg
  simpa only [Set.mem_neg] using h hx

@[simp] theorem neg_mem_orbitope_iff {k : ℕ} {x : CurveSpace k} :
    -x ∈ orbitope k ↔ x ∈ orbitope k :=
  ⟨fun h => by simpa using neg_mem_orbitope h, neg_mem_orbitope⟩

theorem neg_orbitope (k : ℕ) : -orbitope k = orbitope k := by
  ext x
  simp only [Set.mem_neg, neg_mem_orbitope_iff]

theorem zero_mem_orbitope (k : ℕ) : (0 : CurveSpace k) ∈ orbitope k := by
  have h := convex_orbitope k (curve_mem_orbitope k 0)
    (neg_mem_orbitope (curve_mem_orbitope k 0))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simpa using h

/-- The linear functional with cosine coefficients `a` and sine coefficients `b`. -/
def rakedLinear {k : ℕ} (a b : Fin k → ℝ) : CurveSpace k →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (a j * (x j).1 + b j * (x j).2)
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' s x := by
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The continuous functional used by mathlib's exposed-face predicate. -/
def rakedContinuousLinear {k : ℕ} (a b : Fin k → ℝ) : CurveSpace k →L[ℝ] ℝ :=
  (rakedLinear a b).toContinuousLinearMap

@[simp] theorem rakedContinuousLinear_apply {k : ℕ} (a b : Fin k → ℝ)
    (x : CurveSpace k) :
    rakedContinuousLinear a b x = ∑ j, (a j * (x j).1 + b j * (x j).2) := rfl

/-- The actual affine functional whose restriction is a raked trigonometric polynomial. -/
def rakedAffine {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) : CurveSpace k →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (CurveSpace k) c + (rakedLinear a b).toAffineMap

@[simp] theorem rakedAffine_apply {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (x : CurveSpace k) :
    rakedAffine c a b x = c + ∑ j, (a j * (x j).1 + b j * (x j).2) := rfl

/-- A raked trigonometric polynomial, with its constant term included. -/
def rakedPolynomial {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) (t : ℝ) : ℝ :=
  c + ∑ j, (a j * Real.cos (((2 * j.val + 1 : ℕ) : ℝ) * t) +
    b j * Real.sin (((2 * j.val + 1 : ℕ) : ℝ) * t))

@[simp] theorem rakedAffine_curve {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) (t : ℝ) :
    rakedAffine c a b (symmetricMomentCurve k t) = rakedPolynomial c a b t := rfl

/-- The closed affine halfspace associated to a polynomial. -/
def supportingHalfspace {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) : Set (CurveSpace k) :=
  {x | 0 ≤ rakedAffine c a b x}

theorem convex_supportingHalfspace {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) :
    Convex ℝ (supportingHalfspace c a b) :=
  (convex_Ici (0 : ℝ)).affine_preimage (rakedAffine c a b)

/-- Nonnegativity on any parameter set is exactly the halfspace condition on its convex hull. -/
theorem nonnegative_iff_curveHull_subset {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (A : Set ℝ) :
    (∀ t ∈ A, 0 ≤ rakedPolynomial c a b t) ↔
      curveHull k A ⊆ supportingHalfspace c a b := by
  constructor
  · intro h
    apply convexHull_min _ (convex_supportingHalfspace c a b)
    rintro x ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h (curve_mem_curveHull ht)

theorem nonnegative_iff_orbitope_subset {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) :
    (∀ t, 0 ≤ rakedPolynomial c a b t) ↔ orbitope k ⊆ supportingHalfspace c a b := by
  simpa using nonnegative_iff_curveHull_subset c a b Set.univ

theorem nonnegative_iff_samplePolytope_subset {k : ℕ} (c : ℝ) (a b : Fin k → ℝ)
    (T : Finset ℝ) :
    (∀ t ∈ T, 0 ≤ rakedPolynomial c a b t) ↔
      samplePolytope k T ⊆ supportingHalfspace c a b :=
  nonnegative_iff_curveHull_subset c a b (T : Set ℝ)


/-- The cosine coordinate vectors of the actual ambient real vector space. -/
def cosineBasisVector {k : ℕ} (j : Fin k) : CurveSpace k :=
  Pi.single j (1, 0)

/-- The sine coordinate vectors of the actual ambient real vector space. -/
def sineBasisVector {k : ℕ} (j : Fin k) : CurveSpace k :=
  Pi.single j (0, 1)

/-- Every ambient linear functional has the required odd-frequency coefficient form. -/
theorem linear_eq_rakedLinear {k : ℕ} (L : CurveSpace k →ₗ[ℝ] ℝ) :
    L = rakedLinear (fun j => L (cosineBasisVector j))
      (fun j => L (sineBasisVector j)) := by
  apply LinearMap.ext
  intro x
  change L x = ∑ j, (L (cosineBasisVector j) * (x j).1 +
    L (sineBasisVector j) * (x j).2)
  calc
    L x = L (∑ j, Pi.single j (x j)) := by rw [Finset.univ_sum_single]
    _ = ∑ j, L (Pi.single j (x j)) := map_sum L _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have hsplit : Pi.single j (x j) =
          (x j).1 • cosineBasisVector j + (x j).2 • sineBasisVector j := by
        ext i <;> by_cases hij : i = j <;>
          simp [cosineBasisVector, sineBasisVector, Pi.single_apply, hij]
      rw [hsplit, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring

theorem exists_rakedLinear {k : ℕ} (L : CurveSpace k →ₗ[ℝ] ℝ) :
    ∃ a b : Fin k → ℝ, L = rakedLinear a b :=
  ⟨_, _, linear_eq_rakedLinear L⟩

/-- Thus every affine functional, not merely a preselected family of
functionals, restricts to a raked trigonometric polynomial. -/
theorem exists_rakedAffine {k : ℕ} (f : CurveSpace k →ᵃ[ℝ] ℝ) :
    ∃ c : ℝ, ∃ a b : Fin k → ℝ, f = rakedAffine c a b := by
  obtain ⟨a, b, hab⟩ := exists_rakedLinear f.linear
  refine ⟨f 0, a, b, ?_⟩
  ext x
  change f x = f 0 + rakedLinear a b x
  have h := f.map_vadd (0 : CurveSpace k) x
  simpa [vadd_eq_add, hab, add_comm] using h

theorem affine_curve_is_raked {k : ℕ} (f : CurveSpace k →ᵃ[ℝ] ℝ) :
    ∃ c : ℝ, ∃ a b : Fin k → ℝ,
      ∀ t, f (symmetricMomentCurve k t) = rakedPolynomial c a b t := by
  obtain ⟨c, a, b, rfl⟩ := exists_rakedAffine f
  exact ⟨c, a, b, fun _ => rfl⟩

@[simp] theorem rakedPolynomial_constant {k : ℕ} (c t : ℝ) :
    rakedPolynomial (k := k) c 0 0 t = c := by
  simp [rakedPolynomial]

theorem rakedPolynomial_add {k : ℕ} (c d : ℝ)
    (a b a' b' : Fin k → ℝ) (t : ℝ) :
    rakedPolynomial (c + d) (a + a') (b + b') t =
      rakedPolynomial c a b t + rakedPolynomial d a' b' t := by
  simp only [rakedPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem rakedPolynomial_smul {k : ℕ} (s c : ℝ)
    (a b : Fin k → ℝ) (t : ℝ) :
    rakedPolynomial (s * c) (s • a) (s • b) t = s * rakedPolynomial c a b t := by
  simp only [rakedPolynomial, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]

theorem rakedPolynomial_add_pi {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) (t : ℝ) :
    rakedPolynomial c a b (t + Real.pi) = 2 * c - rakedPolynomial c a b t := by
  rw [← rakedAffine_curve, symmetricMomentCurve_add_pi, ← rakedAffine_curve]
  change c + rakedLinear a b (-symmetricMomentCurve k t) =
    2 * c - (c + rakedLinear a b (symmetricMomentCurve k t))
  rw [map_neg]
  ring

theorem continuous_rakedPolynomial {k : ℕ} (c : ℝ) (a b : Fin k → ℝ) :
    Continuous (rakedPolynomial c a b) :=
  (rakedAffine c a b).continuous_of_finiteDimensional.comp
    (continuous_symmetricMomentCurve k)

end
end BLN.Geometry
