import BLN.GeneralZeroCount
import BLN.HarmonicIndependence
import BLN.AnalyticJets
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Normalized raked interpolation for arbitrary finite configurations

The coefficient-to-jet map has dimension `2k` on both sides. Its kernel
is zero by the proved semicircle zero count and uniqueness of actual
harmonic coefficients. Finite-dimensional linear algebra therefore gives
existence as well as uniqueness of the normalized Hermite interpolant.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Trigonometric AnalyticJets
open scoped BigOperators

def rakedFunctionLinear (k : ℕ) : CurveSpace k →ₗ[ℝ] (ℝ → ℝ) where
  toFun v := rakedPolynomial 0 (fun j => (v j).1) (fun j => (v j).2)
  map_add' v w := by
    funext t
    simpa only [zero_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] using
      rakedPolynomial_add 0 0 (fun j => (v j).1) (fun j => (v j).2)
        (fun j => (w j).1) (fun j => (w j).2) t
  map_smul' s v := by
    funext t
    simpa only [mul_zero, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply] using
      rakedPolynomial_smul s 0 (fun j => (v j).1) (fun j => (v j).2) t

@[simp] theorem rakedFunctionLinear_apply {k : ℕ} (v : CurveSpace k) (t : ℝ) :
    rakedFunctionLinear k v t =
      rakedPolynomial 0 (fun j => (v j).1) (fun j => (v j).2) t := rfl

theorem rakedFunctionLinear_analyticAt {k : ℕ} (v : CurveSpace k) (t : ℝ) :
    AnalyticAt ℝ (rakedFunctionLinear k v) t :=
  rakedPolynomial_analyticAt 0 _ _ t

theorem rakedFunctionLinear_injective (k : ℕ) : Function.Injective (rakedFunctionLinear k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hc := rakedPolynomial_coefficients_eq_zero (fun j => (v j).1) (fun j => (v j).2) hv
  funext j
  exact Prod.ext (congrFun hc.1 j) (congrFun hc.2 j)

abbrev RakedJetIndex {ι : Type*} (m : ι → ℕ) := Σ i, Fin (m i)

def rakedJetMap {ι : Type*} (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) :
    CurveSpace k →ₗ[ℝ] (RakedJetIndex m → ℝ) where
  toFun v j := iteratedDeriv j.2.val (rakedFunctionLinear k v) (x j.1)
  map_add' v w := by
    funext j
    rw [map_add]
    exact iteratedDeriv_add (rakedFunctionLinear_analyticAt v (x j.1)).contDiffAt
      (rakedFunctionLinear_analyticAt w (x j.1)).contDiffAt
  map_smul' s v := by
    funext j
    rw [map_smul]
    exact iteratedDeriv_const_smul (rakedFunctionLinear_analyticAt v (x j.1)).contDiffAt s

@[simp] theorem rakedJetMap_apply {ι : Type*} {k : ℕ} (x : ι → ℝ) (m : ι → ℕ)
    (v : CurveSpace k) (j : RakedJetIndex m) :
    rakedJetMap k x m v j = iteratedDeriv j.2.val (rakedFunctionLinear k v) (x j.1) := rfl

theorem rakedJetMap_injective {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) : Function.Injective (rakedJetMap k x m) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have ho (i : ι) : (m i : ℕ∞) ≤ (rakedFunctionLinear_analyticAt v (x i)).order := by
    apply (nat_le_order_iff_iteratedDeriv_eq_zero _ (m i)).mpr
    intro j hj
    exact congrFun hv ⟨i, ⟨j, hj⟩⟩
  have hz := rakedPolynomial_eq_zero_of_orders (fun j => (v j).1) (fun j => (v j).2)
    x m c hx hchart ho (by omega)
  exact (rakedFunctionLinear_injective k) (hz.trans (map_zero (rakedFunctionLinear k)).symm)

theorem rakedJetMap_bijective {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) : Function.Bijective (rakedJetMap k x m) := by
  have hinj := rakedJetMap_injective hk x m c hx hchart hm
  have hdim : Module.finrank ℝ (CurveSpace k) =
      Module.finrank ℝ (RakedJetIndex m → ℝ) := by
    simp [CurveSpace, RakedJetIndex, Module.finrank_pi_fintype, Module.finrank_prod,
      Fintype.card_sigma, hm, Nat.mul_comm]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Arbitrary finite derivative jets have a unique zero-constant raked
interpolant when their total number is `2k` on an open semicircle. -/
theorem rakedJetMap_exists_unique {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) (d : RakedJetIndex m → ℝ) :
    ∃! v : CurveSpace k, rakedJetMap k x m v = d := by
  have hbij := rakedJetMap_bijective hk x m c hx hchart hm
  obtain ⟨v, hv⟩ := hbij.2 d
  exact ⟨v, hv, fun w hw => hbij.1 (hw.trans hv.symm)⟩

def normalizedRakedJetData {ι : Type*} (m : ι → ℕ) : RakedJetIndex m → ℝ :=
  fun j => if j.2.val = 0 then -1 else 0

theorem rakedPolynomial_one_eq {k : ℕ} (v : CurveSpace k) :
    rakedPolynomial 1 (fun j => (v j).1) (fun j => (v j).2) =
      fun t => 1 + rakedFunctionLinear k v t := by
  funext t
  simp [rakedPolynomial]

theorem rakedJetMap_eq_normalizedData_iff {ι : Type*} {k : ℕ}
    (x : ι → ℝ) (m : ι → ℕ) (v : CurveSpace k) :
    rakedJetMap k x m v = normalizedRakedJetData m ↔
      ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1
        (fun j => (v j).1) (fun j => (v j).2) (x i)).order := by
  constructor
  · intro hv i
    apply (nat_le_order_iff_iteratedDeriv_eq_zero _ (m i)).mpr
    intro n hn
    have hj := congrFun hv ⟨i, ⟨n, hn⟩⟩
    change iteratedDeriv n (rakedFunctionLinear k v) (x i) =
      (if n = 0 then -1 else 0) at hj
    rw [rakedPolynomial_one_eq]
    by_cases hn0 : n = 0
    · subst n
      simp only [iteratedDeriv_zero, if_true] at hj ⊢
      linarith
    · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn0) 1]
      simpa [hn0] using hj
  · intro hv
    funext j
    have hj := (nat_le_order_iff_iteratedDeriv_eq_zero _ (m j.1)).mp
      (hv j.1) j.2.val j.2.isLt
    rw [rakedPolynomial_one_eq] at hj
    change iteratedDeriv j.2.val (rakedFunctionLinear k v) (x j.1) =
      (if j.2.val = 0 then -1 else 0)
    by_cases hj0 : j.2.val = 0
    · rw [hj0, iteratedDeriv_zero] at hj ⊢
      simp only [if_true]
      linarith
    · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hj0) 1] at hj
      simpa [hj0] using hj

/-- Existence of a constant-one raked polynomial with every prescribed
endpoint or interior multiplicity, for an arbitrary finite configuration. -/
theorem exists_normalized_raked_interpolant {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) :
    ∃ a b : Fin k → ℝ, ∀ i,
      (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order := by
  obtain ⟨v, hv⟩ := (rakedJetMap_bijective hk x m c hx hchart hm).2 (normalizedRakedJetData m)
  exact ⟨fun j => (v j).1, fun j => (v j).2,
    (rakedJetMap_eq_normalizedData_iff x m v).mp hv⟩

/-- The general interpolation specification uses the actual harmonic
representation and standard analytic zero orders. -/
def IsRakedInterpolant {ι : Type*} (k : ℕ) (x : ι → ℝ) (m : ι → ℕ)
    (f : ℝ → ℝ) : Prop :=
  ∃ a b : Fin k → ℝ, f = rakedPolynomial 1 a b ∧
    ∀ i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 a b (x i)).order

/-- Existence and uniqueness of the normalized Hermite interpolant for
arbitrary finite nodes and multiplicities of total `2k` in a semicircle. -/
theorem rakedInterpolant_exists_unique {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) :
    ∃! f : ℝ → ℝ, IsRakedInterpolant k x m f := by
  obtain ⟨a, b, hab⟩ := exists_normalized_raked_interpolant hk x m c hx hchart hm
  refine ⟨rakedPolynomial 1 a b, ⟨a, b, rfl, hab⟩, ?_⟩
  rintro f ⟨a', b', rfl, hab'⟩
  exact rakedPolynomial_eq_of_orders hk a' b' a b 1 x m c hx hchart hm hab' hab

end

end BLN.Geometry
