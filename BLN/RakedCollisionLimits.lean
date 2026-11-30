import BLN.RakedInterpolationAnalytic
import BLN.CoalescingRoots
import Mathlib.Topology.Sequences

/-!
# Limits of raked interpolation when prescribed nodes collide

Weighted Rolle estimates preserve all multiplicities at clustered limits.
Projective normalization of the coefficient vectors supplies compactness
even when global nonnegativity has not yet been proved.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric CoalescingRoots AnalyticJets
open scoped BigOperators Topology

theorem nat_le_raked_order_smul {k n : ℕ} (constant s z : ℝ)
    (v : CurveSpace k)
    (ho : (n : ℕ∞) ≤ (rakedPolynomial_analyticAt constant
      (fun j => (v j).1) (fun j => (v j).2) z).order) :
    (n : ℕ∞) ≤ (rakedPolynomial_analyticAt (s * constant)
      (fun j => ((s • v) j).1) (fun j => ((s • v) j).2) z).order := by
  apply (nat_le_order_iff_iteratedDeriv_eq_zero _ n).mpr
  intro j hj
  have heq : rakedPolynomial (s * constant)
      (fun j => ((s • v) j).1) (fun j => ((s • v) j).2) =
      fun t => s * rakedPolynomial constant (fun j => (v j).1) (fun j => (v j).2) t := by
    funext t
    simpa only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      rakedPolynomial_smul s constant (fun j => (v j).1) (fun j => (v j).2) t
  rw [heq, iteratedDeriv_const_mul
    (rakedPolynomial_analyticAt constant (fun j => (v j).1) (fun j => (v j).2) z).contDiffAt]
  rw [(nat_le_order_iff_iteratedDeriv_eq_zero _ n).mp ho j hj, mul_zero]

theorem coalesced_raked_orders {β : Type} [Fintype β]
    {ι : β → Type} [∀ b, Fintype (ι b)] {k : ℕ}
    (v : ℕ → CurveSpace k) (constant : ℕ → ℝ)
    (x : ℕ → (Σ b, ι b) → ℝ) (m : (Σ b, ι b) → ℕ)
    (y : β → ℝ) {v₀ : CurveSpace k} {c₀ : ℝ}
    (hv : Tendsto v atTop (𝓝 v₀)) (hc : Tendsto constant atTop (𝓝 c₀))
    (hx : ∀ N, Function.Injective (x N)) (hm : ∀ i, 0 < m i)
    (hxy : ∀ b i, Tendsto (fun N => x N ⟨b, i⟩) atTop (𝓝 (y b)))
    (ho : ∀ N i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt (constant N)
      (fun j => (v N j).1) (fun j => (v N j).2) (x N i)).order) :
    ∀ b, ((∑ i : ι b, m ⟨b, i⟩ : ℕ) : ℕ∞) ≤
      (rakedPolynomial_analyticAt c₀ (fun j => (v₀ j).1) (fun j => (v₀ j).2) (y b)).order := by
  intro b
  let radius : ℕ → ℝ := fun N => ‖fun i : ι b => x N ⟨b, i⟩ - y b‖
  have hr : Tendsto radius atTop (𝓝 0) := by
    have ht : Tendsto (fun N => fun i : ι b => x N ⟨b, i⟩ - y b)
        atTop (𝓝 (0 : ι b → ℝ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa only [sub_self, Pi.zero_apply] using
        (hxy b i).sub (tendsto_const_nhds (x := y b))
    simpa only [norm_zero] using ht.norm
  have hb (N : ℕ) (i : ι b) :
      x N ⟨b, i⟩ ∈ Icc (y b - radius N) (y b + radius N) := by
    have h := norm_le_pi_norm (fun i : ι b => x N ⟨b, i⟩ - y b) i
    rw [Real.norm_eq_abs, abs_le] at h
    constructor <;> dsimp [radius] at * <;> linarith
  apply order_ge_of_coalescing_weighted_nodes
    (fun N => rakedPolynomial (constant N) (fun j => (v N j).1) (fun j => (v N j).2))
    (rakedPolynomial c₀ (fun j => (v₀ j).1) (fun j => (v₀ j).2)) (y b)
    (fun N t => rakedPolynomial_analyticAt _ _ _ t) (rakedPolynomial_analyticAt _ _ _ _)
    (fun N i => x N ⟨b, i⟩) (fun i => m ⟨b, i⟩)
    (fun N => y b - radius N) (fun N => y b + radius N)
  · intro N i j hij
    have he := hx N hij
    cases he
    rfl
  · exact fun i => hm ⟨b, i⟩
  · exact hb
  · exact fun N i => ho N ⟨b, i⟩
  · simpa only [sub_zero] using tendsto_const_nhds.sub hr
  · simpa only [add_zero] using tendsto_const_nhds.add hr
  · intro j _ u hu
    exact tendsto_rakedPolynomial_jet hc hv hu

private theorem tendsto_of_every_subsequence_has_subsequence
    {E : Type*} [TopologicalSpace E] (v : ℕ → E) (w : E)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (v ∘ φ ∘ ψ) atTop (𝓝 w)) : Tendsto v atTop (𝓝 w) := by
  rw [Filter.tendsto_def]
  intro s hs
  by_contra hn
  have hf : ∃ᶠ n in atTop, v n ∉ s := not_eventually.mp hn
  obtain ⟨φ, hφ, havoid⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ, _, hv⟩ := h φ hφ
  have he := hv.eventually hs
  obtain ⟨n, hn⟩ := he.exists
  exact havoid (ψ n) hn

/-- Even without a sign assumption, interpolation coefficients have a
convergent subsequence at any prescribed collision pattern whose limiting
distinct nodes remain in a common open semicircle. -/
theorem exists_subseq_tendsto_raked_coalescing {β : Type} [Fintype β]
    {ι : β → Type} [∀ b, Fintype (ι b)] {k : ℕ} (hk : 1 ≤ k)
    (v : ℕ → CurveSpace k) (x : ℕ → (Σ b, ι b) → ℝ)
    (m : (Σ b, ι b) → ℕ) (y : β → ℝ) (c : ℝ)
    (hx : ∀ N, Function.Injective (x N)) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = 2 * k) (hy : Function.Injective y)
    (hchart : ∀ b, y b - c ∈ Ioo (-(π / 2)) (π / 2))
    (hxy : ∀ b i, Tendsto (fun N => x N ⟨b, i⟩) atTop (𝓝 (y b)))
    (ho : ∀ N i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1
      (fun j => (v N j).1) (fun j => (v N j).2) (x N i)).order) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (v ∘ φ) atTop
        (𝓝 (normalizedInterpolantCoefficients k y (fun b => ∑ i : ι b, m ⟨b, i⟩))) := by
  classical
  let raw : ℕ → ℝ × CurveSpace k := fun N => (1, v N)
  let a : ℕ → ℝ := fun N => ‖raw N‖⁻¹
  let z : ℕ → ℝ × CurveSpace k := fun N => a N • raw N
  have hraw (N : ℕ) : raw N ≠ 0 := by
    intro he
    have h := congrArg Prod.fst he
    simp [raw] at h
  have ha (N : ℕ) : a N ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hraw N))
  have hzNorm (N : ℕ) : ‖z N‖ = 1 := by
    simp only [z, a, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw N))
  have hzBall (N : ℕ) : z N ∈ Metric.closedBall (0 : ℝ × CurveSpace k) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hzNorm] using (le_refl (1 : ℝ))
  obtain ⟨w, _, φ, hφ, hw⟩ :=
    (isCompact_closedBall (0 : ℝ × CurveSpace k) 1).tendsto_subseq hzBall
  have hwNorm : ‖w‖ = 1 := by
    have ht : Tendsto (fun N => ‖z (φ N)‖) atTop (𝓝 (1 : ℝ)) := by
      simpa only [hzNorm] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hw.norm ht
  have hc : Tendsto (fun N => (z (φ N)).1) atTop (𝓝 w.1) := hw.fst_nhds
  have hv : Tendsto (fun N => (z (φ N)).2) atTop (𝓝 w.2) := hw.snd_nhds
  have hscaled (N : ℕ) (i : Σ b, ι b) : (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt (z (φ N)).1
        (fun j => ((z (φ N)).2 j).1) (fun j => ((z (φ N)).2 j).2)
        (x (φ N) i)).order := by
    simpa only [z, raw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] using
      nat_le_raked_order_smul 1 (a (φ N)) (x (φ N) i) (v (φ N)) (ho (φ N) i)
  have hord := coalesced_raked_orders
    (fun N => (z (φ N)).2) (fun N => (z (φ N)).1)
    (fun N => x (φ N)) m y hv hc (fun N => hx (φ N)) hm
    (fun b i => (hxy b i).comp hφ.tendsto_atTop) hscaled
  have hsum' : ∑ b, ∑ i : ι b, m ⟨b, i⟩ = 2 * k := by
    simpa only [Fintype.sum_sigma] using hsum
  have hcne : w.1 ≠ 0 := by
    intro hc0
    have hzfun : rakedPolynomial 0 (fun j => (w.2 j).1) (fun j => (w.2 j).2) = 0 := by
      apply rakedPolynomial_eq_zero_of_orders _ _ y (fun b => ∑ i : ι b, m ⟨b, i⟩)
        c hy hchart
      · intro b
        simpa only [hc0] using hord b
      · omega
    have hcoef := rakedPolynomial_coefficients_eq_zero _ _ hzfun
    have hw0 : w = 0 := by
      apply Prod.ext hc0
      funext j
      exact Prod.ext (congrFun hcoef.1 j) (congrFun hcoef.2 j)
    simp [hw0] at hwNorm
  let limit : CurveSpace k := w.1⁻¹ • w.2
  have hlim : Tendsto (v ∘ φ) atTop (𝓝 limit) := by
    have ht := (hc.inv₀ hcne).smul hv
    have he (N : ℕ) : (z (φ N)).1⁻¹ • (z (φ N)).2 = v (φ N) := by
      simp only [z, raw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [smul_smul, inv_mul_cancel₀ (ha (φ N)), one_smul]
    simpa only [he, Function.comp_def] using ht
  have hlimitOrders (b : β) : ((∑ i : ι b, m ⟨b, i⟩ : ℕ) : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (limit j).1) (fun j => (limit j).2) (y b)).order := by
    simpa only [inv_mul_cancel₀ hcne] using
      nat_le_raked_order_smul w.1 w.1⁻¹ (y b) w.2 (hord b)
  have hlimitSpec : rakedJetMap k y (fun b => ∑ i : ι b, m ⟨b, i⟩) limit =
      normalizedRakedJetData (fun b => ∑ i : ι b, m ⟨b, i⟩) :=
    (rakedJetMap_eq_normalizedData_iff y _ limit).mpr hlimitOrders
  have heq : limit = normalizedInterpolantCoefficients k y (fun b => ∑ i : ι b, m ⟨b, i⟩) := by
    apply rakedJetMap_injective hk y _ c hy hchart hsum'
    exact hlimitSpec.trans
      (rakedJetSolution_spec hk y _ c hy hchart hsum' (normalizedRakedJetData _)).symm
  exact ⟨φ, hφ, heq ▸ hlim⟩

/-- The actual normalized interpolation coefficients converge to the
unique confluent interpolant, for arbitrary fixed clusters and weights. -/
theorem tendsto_rakedCoefficients_of_coalescing {β : Type} [Fintype β]
    {ι : β → Type} [∀ b, Fintype (ι b)] {k : ℕ} (hk : 1 ≤ k)
    (v : ℕ → CurveSpace k) (x : ℕ → (Σ b, ι b) → ℝ)
    (m : (Σ b, ι b) → ℕ) (y : β → ℝ) (c : ℝ)
    (hx : ∀ N, Function.Injective (x N)) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = 2 * k) (hy : Function.Injective y)
    (hchart : ∀ b, y b - c ∈ Ioo (-(π / 2)) (π / 2))
    (hxy : ∀ b i, Tendsto (fun N => x N ⟨b, i⟩) atTop (𝓝 (y b)))
    (ho : ∀ N i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1
      (fun j => (v N j).1) (fun j => (v N j).2) (x N i)).order) :
    Tendsto v atTop
      (𝓝 (normalizedInterpolantCoefficients k y (fun b => ∑ i : ι b, m ⟨b, i⟩))) := by
  apply tendsto_of_every_subsequence_has_subsequence
  intro φ hφ
  exact exists_subseq_tendsto_raked_coalescing hk (v ∘ φ) (fun N => x (φ N)) m y c
    (fun N => hx (φ N)) hm hsum hy hchart
    (fun b i => (hxy b i).comp hφ.tendsto_atTop) (fun N i => ho (φ N) i)

/-- A finite-map form of the collision theorem. The fibers of `τ` are
the clusters, so no separate sigma reindexing is needed by callers. -/
theorem tendsto_rakedCoefficients_of_coalescing_map
    {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k)
    (v : ℕ → CurveSpace k) (x : ℕ → ι → ℝ)
    (m : ι → ℕ) (τ : ι → β) (y : β → ℝ) (c : ℝ)
    (hx : ∀ N, Function.Injective (x N)) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = 2 * k) (hy : Function.Injective y)
    (hchart : ∀ b, y b - c ∈ Ioo (-(π / 2)) (π / 2))
    (hxy : ∀ i, Tendsto (fun N => x N i) atTop (𝓝 (y (τ i))))
    (ho : ∀ N i, (m i : ℕ∞) ≤ (rakedPolynomial_analyticAt 1
      (fun j => (v N j).1) (fun j => (v N j).2) (x N i)).order) :
    Tendsto v atTop (𝓝 (normalizedInterpolantCoefficients k y
      (fun b => ∑ i : {i : ι // τ i = b}, m i.val))) := by
  classical
  let e := Equiv.sigmaFiberEquiv τ
  apply tendsto_rakedCoefficients_of_coalescing hk v
    (fun N i => x N (e i)) (fun i => m (e i)) y c
  · exact fun N => (hx N).comp e.injective
  · exact fun i => hm (e i)
  · exact (e.sum_comp m).trans hsum
  · exact hy
  · exact hchart
  · intro b i
    simpa only [e, Equiv.sigmaFiberEquiv_apply, i.property] using hxy i.val
  · exact fun N i => ho N (e i)

end

end BLN.Geometry
