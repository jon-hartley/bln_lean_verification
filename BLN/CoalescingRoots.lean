import BLN.GeneralizedRolle
import BLN.AnalyticJets

/-!
# Coalescing real zeros

Repeated Rolle's theorem is first proved for ordinary real functions with
analytic derivatives. It is then applied to distinct double nodes in a
shrinking interval. Convergence of the derivative jets at moving points
preserves the full doubled multiplicity at the limit. No assertion about
limits of roots, or about complex polynomial factorization, is assumed.
-/

namespace BLN.CoalescingRoots

noncomputable section

open Set Filter GeneralizedRolle AnalyticJets
open scoped BigOperators Topology

theorem exists_iteratedDeriv_zero {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hxab : ∀ i, x i ∈ Icc a b) (hz : ∀ i, f (x i) = 0) :
    ∃ t ∈ Icc a b, iteratedDeriv n f t = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, hxab 0, by simpa using hz 0⟩
  | succ n ih =>
    have hg (j : Fin (n + 1)) :
        ∃ t ∈ Ioo (x j.castSucc) (x j.succ), deriv f t = 0 :=
      exists_deriv_eq_zero (hx (by simp))
        (fun t _ => (hf t).continuousAt.continuousWithinAt) ((hz _).trans (hz _).symm)
    choose g hgi hgz using hg
    have hgmono : StrictMono g := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        exact hij
      exact (hgi i).2.trans_le ((hx.monotone hle).trans (hgi j).1.le)
    have hgmem (i : Fin (n + 1)) : g i ∈ Icc a b :=
      ⟨(hxab i.castSucc).1.trans (hgi i).1.le,
        (hgi i).2.le.trans (hxab i.succ).2⟩
    obtain ⟨t, ht, hzero⟩ := ih (fun u => (hf u).deriv) g hgmono hgmem hgz
    exact ⟨t, ht, by simpa only [iteratedDeriv_succ'] using hzero⟩

/-- The nodes need not be supplied in sorted order. Any requested
derivative below their cardinality has a zero in the same closed interval. -/
theorem exists_iteratedDeriv_zero_of_finite_nodes {ι : Type*} [Fintype ι]
    {j : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (x : ι → ℝ) (hx : Function.Injective x)
    (hxab : ∀ i, x i ∈ Icc a b) (hz : ∀ i, f (x i) = 0)
    (hj : j + 1 ≤ Fintype.card ι) :
    ∃ t ∈ Icc a b, iteratedDeriv j f t = 0 := by
  classical
  let S := Finset.univ.image x
  have hcard : S.card = Fintype.card ι := by
    simp only [S, Finset.card_image_of_injective _ hx, Finset.card_univ]
  let e := S.orderEmbOfCardLe (show j + 1 ≤ S.card by omega)
  have he (i : Fin (j + 1)) : ∃ z, x z = e i := by
    have hm := S.orderEmbOfCardLe_mem (show j + 1 ≤ S.card by omega) i
    rcases Finset.mem_image.mp hm with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  apply exists_iteratedDeriv_zero hf e e.strictMono
  · intro i
    obtain ⟨z, hz⟩ := he i
    simpa only [← hz] using hxab z
  · intro i
    obtain ⟨z, hzi⟩ := he i
    simpa only [← hzi] using hz z

/-- Distinct double nodes give every derivative zero below the full
doubled total, somewhere in the same interval. -/
theorem exists_iteratedDeriv_zero_of_double_nodes {n j : ℕ}
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hxab : ∀ i, x i ∈ Icc a b)
    (ho : ∀ i, (2 : ℕ∞) ≤ (hf (x i)).order)
    (hj : j < 2 * (n + 1)) :
    ∃ t ∈ Icc a b, iteratedDeriv j f t = 0 := by
  classical
  cases j with
  | zero =>
    exact ⟨x 0, hxab 0, by
      simpa only [iteratedDeriv_zero] using
        (one_le_order_iff (hf (x 0))).mp (le_trans (by norm_num) (ho 0))⟩
  | succ j =>
    obtain ⟨y, hy, hleft, hgap, hord, _⟩ :=
      exists_derivative_configuration hf x hx (fun _ => 2) (by norm_num) ho
    have hymem (i : Fin (n + 1) ⊕ Fin n) : y i ∈ Icc a b := by
      cases i with
      | inl i => simpa only [hleft] using hxab i
      | inr i => exact ⟨(hxab i.castSucc).1.trans (hgap i).1.le,
          (hgap i).2.le.trans (hxab i.succ).2⟩
    have hyzero (i : Fin (n + 1) ⊕ Fin n) : deriv f (y i) = 0 := by
      apply (one_le_order_iff (hf (y i)).deriv).mp
      cases i <;> simpa using hord _
    have hcard : j + 1 ≤ Fintype.card (Fin (n + 1) ⊕ Fin n) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    obtain ⟨t, ht, hz⟩ := exists_iteratedDeriv_zero_of_finite_nodes
      (fun u => (hf u).deriv) y hy hymem hyzero hcard
    exact ⟨t, ht, by simpa only [iteratedDeriv_succ'] using hz⟩

/-- Repeated Rolle with arbitrary positive multiplicities. The indexing
type is an ordinary finite type; no order of its nodes is required. -/
theorem exists_iteratedDeriv_zero_of_weighted_nodes {ι : Type} [Fintype ι]
    {j : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t)
    (x : ι → ℝ) (hx : Function.Injective x)
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hxab : ∀ i, x i ∈ Icc a b)
    (ho : ∀ i, (m i : ℕ∞) ≤ (hf (x i)).order)
    (hj : j < ∑ i, m i) :
    ∃ t ∈ Icc a b, iteratedDeriv j f t = 0 := by
  classical
  induction j generalizing ι f with
  | zero =>
    cases isEmpty_or_nonempty ι with
    | inl he => simp at hj
    | inr he =>
      letI : Nonempty ι := he
      let i : ι := Classical.arbitrary ι
      refine ⟨x i, hxab i, ?_⟩
      have hm1 : (1 : ℕ∞) ≤ (m i : ℕ) := by exact_mod_cast hm i
      simpa only [iteratedDeriv_zero] using
        (one_le_order_iff (hf (x i))).mp (hm1.trans (ho i))
  | succ j ih =>
    cases isEmpty_or_nonempty ι with
    | inl he => simp at hj
    | inr he =>
      letI : Nonempty ι := he
      letI : LinearOrder ι := LinearOrder.lift' x hx
      let n := Fintype.card ι - 1
      have hcard : Fintype.card ι = n + 1 := by
        have hp := Fintype.card_pos_iff.mpr he
        dsimp [n]
        omega
      let e := Fintype.orderIsoFinOfCardEq ι hcard
      have hmono : StrictMono (fun i => x (e i)) := fun _ _ hij => e.strictMono hij
      obtain ⟨y, hy, hleft, hgap, hord, hsum⟩ :=
        exists_derivative_configuration hf (fun i => x (e i)) hmono
          (fun i => m (e i)) (fun i => hm (e i)) (fun i => ho (e i))
      let w : Fin (n + 1) ⊕ Fin n → ℕ :=
        Sum.elim (fun i => m (e i) - 1) (fun _ => 1)
      let σ := {i : Fin (n + 1) ⊕ Fin n // 0 < w i}
      have hsum' : (∑ i : σ, w i.val) = ∑ i, w i := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < w i)) (by simp) w]
        simpa only [Nat.pos_iff_ne_zero] using (Finset.sum_filter_ne_zero (f := w) Finset.univ)
      have hmeme (i : Fin (n + 1) ⊕ Fin n) : y i ∈ Icc a b := by
        cases i with
        | inl i => simpa only [hleft] using hxab (e i)
        | inr i => exact ⟨(hxab (e i.castSucc)).1.trans (hgap i).1.le,
            (hgap i).2.le.trans (hxab (e i.succ)).2⟩
      have hsumorig : (∑ i : Fin (n + 1), m (e i)) = ∑ i, m i := e.toEquiv.sum_comp m
      have hj' : j < ∑ i : σ, w i.val := by
        change (∑ i, w i) + 1 = _ at hsum
        rw [hsumorig] at hsum
        omega
      obtain ⟨t, ht, hz⟩ := ih (ι := σ) (fun t => (hf t).deriv)
        (fun i => y i.val) (hy.comp Subtype.val_injective)
        (fun i => w i.val) (fun i => i.property) (fun i => hmeme i.val)
        (fun i => hord i.val) hj'
      exact ⟨t, ht, by simpa only [iteratedDeriv_succ'] using hz⟩

/-- Double nodes which coalesce at one point retain all their
multiplicities, provided the actual derivative jets converge there.
The convergence assumption is the usual moving-point form of convergence
of jets, and can be discharged by joint continuity in polynomial
coefficients and the evaluation point. -/
theorem order_ge_of_coalescing_double_nodes {n : ℕ}
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (z : ℝ)
    (hf : ∀ N t, AnalyticAt ℝ (f N) t) (hg : AnalyticAt ℝ g z)
    (x : ℕ → Fin (n + 1) → ℝ) (lo hi : ℕ → ℝ)
    (hx : ∀ N, StrictMono (x N))
    (hxab : ∀ N i, x N i ∈ Icc (lo N) (hi N))
    (ho : ∀ N i, (2 : ℕ∞) ≤ (hf N (x N i)).order)
    (hlo : Tendsto lo atTop (𝓝 z)) (hhi : Tendsto hi atTop (𝓝 z))
    (hjets : ∀ j < 2 * (n + 1), ∀ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 z) →
      Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (iteratedDeriv j g z))) :
    ((2 * (n + 1) : ℕ) : ℕ∞) ≤ hg.order := by
  apply (nat_le_order_iff_iteratedDeriv_eq_zero hg _).mpr
  intro j hj
  have hex (N : ℕ) : ∃ t ∈ Icc (lo N) (hi N), iteratedDeriv j (f N) t = 0 :=
    exists_iteratedDeriv_zero_of_double_nodes (hf N) (x N) (hx N)
      (hxab N) (ho N) hj
  choose u humem huzero using hex
  have hu : Tendsto u atTop (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun N => (humem N).1) (fun N => (humem N).2)
  have hz : Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [huzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (hjets j hj u hu) hz

/-- Arbitrary fixed multiplicities add when their distinct nodes
coalesce. This is the real-variable multiplicity-preservation theorem
used at collisions of adjacent interpolation nodes. -/
theorem order_ge_of_coalescing_weighted_nodes {ι : Type} [Fintype ι]
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (z : ℝ)
    (hf : ∀ N t, AnalyticAt ℝ (f N) t) (hg : AnalyticAt ℝ g z)
    (x : ℕ → ι → ℝ) (m : ι → ℕ) (lo hi : ℕ → ℝ)
    (hx : ∀ N, Function.Injective (x N)) (hm : ∀ i, 0 < m i)
    (hxab : ∀ N i, x N i ∈ Icc (lo N) (hi N))
    (ho : ∀ N i, (m i : ℕ∞) ≤ (hf N (x N i)).order)
    (hlo : Tendsto lo atTop (𝓝 z)) (hhi : Tendsto hi atTop (𝓝 z))
    (hjets : ∀ j < ∑ i, m i, ∀ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 z) →
      Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (iteratedDeriv j g z))) :
    ((∑ i, m i : ℕ) : ℕ∞) ≤ hg.order := by
  apply (nat_le_order_iff_iteratedDeriv_eq_zero hg _).mpr
  intro j hj
  have hex (N : ℕ) : ∃ t ∈ Icc (lo N) (hi N), iteratedDeriv j (f N) t = 0 :=
    exists_iteratedDeriv_zero_of_weighted_nodes (hf N) (x N) (hx N)
      m hm (hxab N) (ho N) hj
  choose u humem huzero using hex
  have hu : Tendsto u atTop (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun N => (humem N).1) (fun N => (humem N).2)
  have hz : Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [huzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (hjets j hj u hu) hz

end

end BLN.CoalescingRoots
