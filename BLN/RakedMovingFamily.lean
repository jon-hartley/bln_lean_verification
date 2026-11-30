import BLN.RakedDeformation
import BLN.RakedCollisionLimits

/-!
# A moving interpolation node with confluent boundary values

The interior coefficients are the actual inverse-jet interpolant.
At the two ends they are replaced by the corresponding merged-node
interpolants. The collision theorem proves continuity of this closed
family, including both boundary points.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric
open scoped BigOperators Topology

theorem tendsto_normalizedInterpolant_update_of_coalescing
    {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (a b e c : ℝ)
    (τ : ι → β) (y : β → ℝ) (hab : a < b)
    (hm : ∀ i, 0 < m i) (htotal : ∑ i, m i = 2 * k)
    (hx : ∀ s ∈ Ioo a b, Function.Injective (Function.update x i₀ s))
    (hchart : ∀ s ∈ Ioo a b, ∀ i,
      Function.update x i₀ s i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hy : Function.Injective y)
    (hychart : ∀ j, y j - c ∈ Ioo (-(π / 2)) (π / 2))
    (hendpoint : ∀ i, Function.update x i₀ e i = y (τ i)) :
    Tendsto (fun s => normalizedInterpolantCoefficients k (Function.update x i₀ s) m)
      (𝓝[Ioo a b] e)
      (𝓝 (normalizedInterpolantCoefficients k y
        (fun j => ∑ i : {i : ι // τ i = j}, m i.val))) := by
  classical
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  have hrmem : ∀ᶠ N in atTop, r N ∈ Ioo a b := hr.eventually self_mem_nhdsWithin
  have hr0 : Tendsto r atTop (𝓝 e) := hr.mono_right nhdsWithin_le_nhds
  let q : ℕ → ℝ := fun N => if r N ∈ Ioo a b then r N else (a + b) / 2
  have hqmem (N : ℕ) : q N ∈ Ioo a b := by
    dsimp [q]
    split_ifs with h
    · exact h
    · constructor <;> linarith
  have heq : q =ᶠ[atTop] r := by
    filter_upwards [hrmem] with N hN
    simp only [q, if_pos hN]
  have hq : Tendsto q atTop (𝓝 e) := hr0.congr' heq.symm
  have hxy (i : ι) : Tendsto (fun N => Function.update x i₀ (q N) i)
      atTop (𝓝 (y (τ i))) := by
    rw [← hendpoint i]
    by_cases hi : i = i₀
    · subst i
      simpa only [Function.update_self] using hq
    · simpa only [Function.update_of_ne hi] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i)))
  have hcoeff := tendsto_rakedCoefficients_of_coalescing_map hk
    (fun N => normalizedInterpolantCoefficients k (Function.update x i₀ (q N)) m)
    (fun N => Function.update x i₀ (q N)) m τ y c
    (fun N => hx (q N) (hqmem N)) hm htotal hy hychart hxy
    (fun N => normalizedInterpolantCoefficients_orders hk _ m c
      (hx (q N) (hqmem N)) (hchart (q N) (hqmem N)) htotal)
  apply hcoeff.congr'
  filter_upwards [heq] with N hN
  simp only [Function.comp_apply, hN]

def closedMovingCoefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι)
    (a b : ℝ) (vL vR : CurveSpace k) (s : ℝ) : CurveSpace k :=
  if s = a then vL else if s = b then vR
  else normalizedInterpolantCoefficients k (Function.update x i₀ s) m

theorem closedMovingCoefficients_left {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι)
    (a b : ℝ) (vL vR : CurveSpace k) :
    closedMovingCoefficients k x m i₀ a b vL vR a = vL := by
  simp only [closedMovingCoefficients, if_true]

theorem closedMovingCoefficients_right {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι)
    {a b : ℝ} (hab : a < b) (vL vR : CurveSpace k) :
    closedMovingCoefficients k x m i₀ a b vL vR b = vR := by
  simp only [closedMovingCoefficients, if_neg (ne_of_gt hab), if_true]

theorem closedMovingCoefficients_interior {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι)
    (a b : ℝ) (vL vR : CurveSpace k) {s : ℝ} (hs : s ∈ Ioo a b) :
    closedMovingCoefficients k x m i₀ a b vL vR s =
      normalizedInterpolantCoefficients k (Function.update x i₀ s) m := by
  simp only [closedMovingCoefficients, if_neg (ne_of_gt hs.1), if_neg (ne_of_lt hs.2)]

/-- The closed moving family, with canonical confluent endpoint values,
exists and has the continuity and actual interpolation properties used
by the root-motion theorem. Endpoint maps specify the collision pattern
exactly; the interior conditions require no limit or continuity premise. -/
theorem exists_closed_moving_family
    {ι βL βR : Type} [Fintype ι] [Fintype βL] [Fintype βR]
    [DecidableEq ι] [DecidableEq βL] [DecidableEq βR]
    {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (a b c : ℝ)
    (τL : ι → βL) (τR : ι → βR) (yL : βL → ℝ) (yR : βR → ℝ)
    (hab : a < b) (hm : ∀ i, 0 < m i) (htotal : ∑ i, m i = 2 * k)
    (hx : ∀ s ∈ Ioo a b, Function.Injective (Function.update x i₀ s))
    (hchart : ∀ s ∈ Ioo a b, ∀ i,
      Function.update x i₀ s i - c ∈ Ioo (-(π / 2)) (π / 2))
    (hyL : Function.Injective yL) (hyR : Function.Injective yR)
    (hyLchart : ∀ j, yL j - c ∈ Ioo (-(π / 2)) (π / 2))
    (hyRchart : ∀ j, yR j - c ∈ Ioo (-(π / 2)) (π / 2))
    (hleft : ∀ i, Function.update x i₀ a i = yL (τL i))
    (hright : ∀ i, Function.update x i₀ b i = yR (τR i)) :
    ∃ v : ℝ → CurveSpace k,
      v a = normalizedInterpolantCoefficients k yL
        (fun j => ∑ i : {i : ι // τL i = j}, m i.val) ∧
      v b = normalizedInterpolantCoefficients k yR
        (fun j => ∑ i : {i : ι // τR i = j}, m i.val) ∧
      ContinuousOn v (Icc a b) ∧
      (∀ s ∈ Ioo a b, DifferentiableAt ℝ v s) ∧
      (∀ s ∈ Ioo a b, ∀ i, (m i : ℕ∞) ≤
        (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2)
          (Function.update x i₀ s i)).order) := by
  classical
  let vL := normalizedInterpolantCoefficients k yL
    (fun j => ∑ i : {i : ι // τL i = j}, m i.val)
  let vR := normalizedInterpolantCoefficients k yR
    (fun j => ∑ i : {i : ι // τR i = j}, m i.val)
  let V := closedMovingCoefficients k x m i₀ a b vL vR
  have hVL : V a = vL := closedMovingCoefficients_left k x m i₀ a b vL vR
  have hVR : V b = vR := closedMovingCoefficients_right k x m i₀ hab vL vR
  have hVI (s : ℝ) (hs : s ∈ Ioo a b) :
      V s = normalizedInterpolantCoefficients k (Function.update x i₀ s) m :=
    closedMovingCoefficients_interior k x m i₀ a b vL vR hs
  have hVA (s : ℝ) (hs : s ∈ Ioo a b) : AnalyticAt ℝ V s := by
    apply (analyticAt_normalizedInterpolant_update hk x m i₀ c s
      (hx s hs) (hchart s hs) htotal).congr
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hVI r hr).symm
  have hTL : Tendsto V (𝓝[Ioo a b] a) (𝓝 vL) := by
    apply (tendsto_normalizedInterpolant_update_of_coalescing hk x m i₀ a b a c
      τL yL hab hm htotal hx hchart hyL hyLchart hleft).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hVI s hs).symm
  have hTR : Tendsto V (𝓝[Ioo a b] b) (𝓝 vR) := by
    apply (tendsto_normalizedInterpolant_update_of_coalescing hk x m i₀ a b b c
      τR yR hab hm htotal hx hchart hyR hyRchart hright).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hVI s hs).symm
  refine ⟨V, hVL, hVR, ?_, (fun s hs => (hVA s hs).differentiableAt), ?_⟩
  · intro s hs
    have hbase : ContinuousWithinAt V (Ioo a b) s := by
      by_cases hsa : s = a
      · subst s
        change Tendsto V (𝓝[Ioo a b] a) (𝓝 (V a))
        rwa [hVL]
      · by_cases hsb : s = b
        · subst s
          change Tendsto V (𝓝[Ioo a b] b) (𝓝 (V b))
          rwa [hVR]
        · exact (hVA s ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa),
            lt_of_le_of_ne hs.2 hsb⟩).continuousAt.continuousWithinAt
    have hi : ContinuousWithinAt V (insert a (insert b (Ioo a b))) s :=
      hbase.insert'.insert'
    apply hi.mono
    intro t ht
    by_cases hta : t = a
    · exact mem_insert_iff.mpr (Or.inl hta)
    · by_cases htb : t = b
      · exact mem_insert_iff.mpr (Or.inr (mem_insert_iff.mpr (Or.inl htb)))
      · exact mem_insert_iff.mpr (Or.inr (mem_insert_iff.mpr (Or.inr
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩)))
  · intro s hs i
    simpa only [hVI s hs] using normalizedInterpolantCoefficients_orders hk
      (Function.update x i₀ s) m c (hx s hs) (hchart s hs) htotal i

end

end BLN.Geometry
