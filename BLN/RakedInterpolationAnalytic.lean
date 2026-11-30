import BLN.RakedInterpolation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Analytic dependence of the actual finite Hermite interpolant

The coefficient-to-jet operator depends analytically on the interpolation
nodes. Its actual inverse therefore gives analytic coefficient dependence
where the nodes are distinct and lie in a common open semicircle.
-/

namespace BLN.InterpolationAnalysis

noncomputable section

open scoped Topology

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analyticAt_clm_of_apply {A : P → E →L[ℝ] F} {p : P}
    (h : ∀ v, AnalyticAt ℝ (fun x => A x v) p) : AnalyticAt ℝ A p := by
  let d := Module.finrank ℝ E
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin d → ℝ) :=
    (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] Fin d → ℝ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ : (E →L[ℝ] F) ≃L[ℝ] Fin d → F :=
    (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have ha : AnalyticAt ℝ (fun x => e₂ (A x)) p := by
    apply AnalyticAt.pi
    intro i
    exact h _
  have hb := (e₂.symm.toContinuousLinearMap.analyticAt (e₂ (A p))).comp
    (f := fun x => e₂ (A x)) ha
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hb

theorem analyticAt_clm_inverse [FiniteDimensional ℝ F]
    {A : P → E →L[ℝ] F} {p : P} (hA : AnalyticAt ℝ A p)
    (e : E ≃L[ℝ] F) (he : A p = e.toContinuousLinearMap) :
    AnalyticAt ℝ (fun x => (A x).inverse) p := by
  let B : P → E →L[ℝ] E := fun x => e.symm.toContinuousLinearMap.comp (A x)
  have hB : AnalyticAt ℝ B p := by
    apply analyticAt_clm_of_apply
    intro v
    exact (e.symm.toContinuousLinearMap.analyticAt (A p v)).comp
      (f := fun x => A x v)
      ((ContinuousLinearMap.apply ℝ F v).analyticAt (A p) |>.comp hA)
  have hBp : B p = 1 := by
    ext v
    simp [B, he]
  have hi : AnalyticAt ℝ (fun x => Ring.inverse (B x)) p := by
    have hi0 : AnalyticAt ℝ Ring.inverse (B p) := by
      rw [hBp]
      exact analyticAt_inverse (1 : (E →L[ℝ] E)ˣ)
    exact hi0.comp hB
  have hc : AnalyticAt ℝ
      (fun x => (Ring.inverse (B x)).comp e.symm.toContinuousLinearMap) p := by
    apply analyticAt_clm_of_apply
    intro v
    exact ((ContinuousLinearMap.apply ℝ E (e.symm v)).analyticAt _).comp hi
  convert hc using 1
  funext x
  exact ContinuousLinearMap.inverse_eq_ringInverse e (A x)

end

end BLN.InterpolationAnalysis

namespace BLN.Geometry

noncomputable section

open Real Set Trigonometric InterpolationAnalysis
open scoped BigOperators Topology

def rakedJetCLM {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) :
    CurveSpace k →L[ℝ] (RakedJetIndex m → ℝ) :=
  LinearMap.toContinuousLinearMap (rakedJetMap k x m)

@[simp] theorem rakedJetCLM_apply {ι : Type*} [Fintype ι] {k : ℕ}
    (x : ι → ℝ) (m : ι → ℕ) (v : CurveSpace k) :
    rakedJetCLM k x m v = rakedJetMap k x m v := rfl

theorem analyticAt_rakedJetCLM {ι : Type*} [Fintype ι]
    (k : ℕ) (m : ι → ℕ) (x : ι → ℝ) :
    AnalyticAt ℝ (fun y => rakedJetCLM k y m) x := by
  apply analyticAt_clm_of_apply
  intro v
  apply AnalyticAt.pi
  intro j
  have hd : AnalyticAt ℝ (iteratedDeriv j.2.val (rakedFunctionLinear k v)) (x j.1) := by
    rw [iteratedDeriv_eq_iterate]
    exact (rakedFunctionLinear_analyticAt v (x j.1)).iterated_deriv j.2.val
  exact hd.comp (f := fun y : ι → ℝ => y j.1)
    ((ContinuousLinearMap.proj j.1 : (ι → ℝ) →L[ℝ] ℝ).analyticAt x)

def rakedJetSolution {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ) (m : ι → ℕ)
    (d : RakedJetIndex m → ℝ) : CurveSpace k :=
  (rakedJetCLM k x m).inverse d

theorem analyticAt_rakedJetSolution {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) (d : RakedJetIndex m → ℝ) :
    AnalyticAt ℝ (fun y => rakedJetSolution k y m d) x := by
  let e : CurveSpace k ≃L[ℝ] (RakedJetIndex m → ℝ) :=
    (LinearEquiv.ofBijective (rakedJetMap k x m)
      (rakedJetMap_bijective hk x m c hx hchart hm)).toContinuousLinearEquiv
  have he : rakedJetCLM k x m = e.toContinuousLinearMap := rfl
  have hi := analyticAt_clm_inverse (analyticAt_rakedJetCLM k m x) e he
  exact ((ContinuousLinearMap.apply ℝ (CurveSpace k) d).analyticAt _).comp hi

theorem rakedJetSolution_spec {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) (d : RakedJetIndex m → ℝ) :
    rakedJetMap k x m (rakedJetSolution k x m d) = d := by
  let e : CurveSpace k ≃L[ℝ] (RakedJetIndex m → ℝ) :=
    (LinearEquiv.ofBijective (rakedJetMap k x m)
      (rakedJetMap_bijective hk x m c hx hchart hm)).toContinuousLinearEquiv
  change e ((e : CurveSpace k →L[ℝ] (RakedJetIndex m → ℝ)).inverse d) = d
  simp

def normalizedInterpolantCoefficients {ι : Type*} [Fintype ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) : CurveSpace k :=
  rakedJetSolution k x m (normalizedRakedJetData m)

def normalizedRakedInterpolant {ι : Type*} [Fintype ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) (t : ℝ) : ℝ :=
  rakedPolynomial 1 (fun j => (normalizedInterpolantCoefficients k x m j).1)
    (fun j => (normalizedInterpolantCoefficients k x m j).2) t

theorem normalizedRakedInterpolant_spec {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hm : ∑ i, m i = 2 * k) :
    IsRakedInterpolant k x m (normalizedRakedInterpolant k x m) := by
  refine ⟨_, _, rfl, ?_⟩
  exact (rakedJetMap_eq_normalizedData_iff x m _).mp
    (rakedJetSolution_spec hk x m c hx hchart hm (normalizedRakedJetData m))

def rakedDerivCLM (k n : ℕ) (t : ℝ) : CurveSpace k →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (⟨(), ⟨n, Nat.lt_succ_self n⟩⟩ :
    RakedJetIndex (fun _ : Unit => n + 1))).comp
      (rakedJetCLM k (fun _ : Unit => t) (fun _ => n + 1))

@[simp] theorem rakedDerivCLM_apply {k n : ℕ} (t : ℝ) (v : CurveSpace k) :
    rakedDerivCLM k n t v = iteratedDeriv n (rakedFunctionLinear k v) t := rfl

theorem analyticAt_rakedDerivCLM (k n : ℕ) (t : ℝ) :
    AnalyticAt ℝ (rakedDerivCLM k n) t := by
  apply analyticAt_clm_of_apply
  intro v
  change AnalyticAt ℝ (iteratedDeriv n (rakedFunctionLinear k v)) t
  rw [iteratedDeriv_eq_iterate]
  exact (rakedFunctionLinear_analyticAt v t).iterated_deriv n

theorem analyticAt_joint_rakedDeriv (k n : ℕ) (z : CurveSpace k × ℝ) :
    AnalyticAt ℝ
      (fun w : CurveSpace k × ℝ => iteratedDeriv n (rakedFunctionLinear k w.1) w.2) z := by
  have ht : AnalyticAt ℝ (fun w : CurveSpace k × ℝ => rakedDerivCLM k n w.2) z :=
    (analyticAt_rakedDerivCLM k n z.2).comp (f := Prod.snd) analyticAt_snd
  exact ((ContinuousLinearMap.apply ℝ ℝ :
    CurveSpace k →L[ℝ] (CurveSpace k →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt_bilinear _).comp₂
      analyticAt_fst ht

theorem iteratedDeriv_rakedPolynomial_coefficients (k n : ℕ) (constant t : ℝ)
    (v : CurveSpace k) :
    iteratedDeriv n (rakedPolynomial constant (fun j => (v j).1) (fun j => (v j).2)) t =
      (if n = 0 then constant else 0) + iteratedDeriv n (rakedFunctionLinear k v) t := by
  have heq : rakedPolynomial constant (fun j => (v j).1) (fun j => (v j).2) =
      fun u => constant + rakedFunctionLinear k v u := by
    funext u
    simp [rakedPolynomial]
  rw [heq]
  by_cases hn : n = 0
  · simp [hn]
  · rw [iteratedDeriv_const_add (Nat.pos_of_ne_zero hn)]
    simp [hn]

theorem continuous_joint_rakedPolynomial_jet (k n : ℕ) :
    Continuous (fun z : (ℝ × CurveSpace k) × ℝ =>
      iteratedDeriv n (rakedPolynomial z.1.1
        (fun j => (z.1.2 j).1) (fun j => (z.1.2 j).2)) z.2) := by
  simp_rw [iteratedDeriv_rakedPolynomial_coefficients]
  have hzero : Continuous (fun z : (ℝ × CurveSpace k) × ℝ =>
      if n = 0 then z.1.1 else 0) := by
    split_ifs <;> fun_prop
  have hder : Continuous (fun z : CurveSpace k × ℝ =>
      iteratedDeriv n (rakedFunctionLinear k z.1) z.2) :=
    continuous_iff_continuousAt.mpr fun z => (analyticAt_joint_rakedDeriv k n z).continuousAt
  exact hzero.add (hder.comp (by fun_prop :
    Continuous (fun z : (ℝ × CurveSpace k) × ℝ => (z.1.2, z.2))))

theorem tendsto_rakedPolynomial_jet {α : Type*} {l : Filter α} {k n : ℕ}
    {c : α → ℝ} {v : α → CurveSpace k} {x : α → ℝ}
    {c₀ : ℝ} {v₀ : CurveSpace k} {x₀ : ℝ}
    (hc : Filter.Tendsto c l (𝓝 c₀)) (hv : Filter.Tendsto v l (𝓝 v₀))
    (hx : Filter.Tendsto x l (𝓝 x₀)) :
    Filter.Tendsto (fun a => iteratedDeriv n
      (rakedPolynomial (c a) (fun j => (v a j).1) (fun j => (v a j).2)) (x a)) l
      (𝓝 (iteratedDeriv n (rakedPolynomial c₀
        (fun j => (v₀ j).1) (fun j => (v₀ j).2)) x₀)) :=
  (continuous_joint_rakedPolynomial_jet k n).continuousAt.tendsto.comp
    ((hc.prodMk_nhds hv).prodMk_nhds hx)

end

end BLN.Geometry
