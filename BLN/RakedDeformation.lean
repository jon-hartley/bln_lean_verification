import BLN.RakedInterpolationAnalytic
import BLN.NormalizedZeroCount
import BLN.RakedSign
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating a moving raked interpolation node

All parameter derivatives are computed in the actual finite coefficient
space. The diagonal jet chain rule distinguishes coefficient motion from
motion of the evaluation point. It implies the fixed-node and moving-node
multiplicity statements needed for root deformation.
-/

namespace BLN.Geometry

noncomputable section

open Real Set Filter Trigonometric AnalyticJets
open scoped BigOperators Topology

theorem normalizedInterpolantCoefficients_orders {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) (x : ι → ℝ) (m : ι → ℕ) (c : ℝ)
    (hx : Function.Injective x)
    (hchart : ∀ i, x i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k) :
    ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1
        (fun j => (normalizedInterpolantCoefficients k x m j).1)
        (fun j => (normalizedInterpolantCoefficients k x m j).2) (x i)).order :=
  (rakedJetMap_eq_normalizedData_iff x m _).mp
    (rakedJetSolution_spec hk x m c hx hchart htotal (normalizedRakedJetData m))

theorem analyticAt_update_nodes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i₀ : ι) (s : ℝ) :
    AnalyticAt ℝ (fun r => Function.update x i₀ r) s := by
  apply AnalyticAt.pi
  intro i
  by_cases hi : i = i₀
  · subst i
    simpa only [Function.update_self] using (analyticAt_id : AnalyticAt ℝ (id : ℝ → ℝ) s)
  · simpa only [Function.update_of_ne hi] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => x i) s)

/-- The canonical interpolation coefficients are analytic while one
node moves without collision. This supplies the differentiability
premise of the moving-root principle from the concrete inverse jet map. -/
theorem analyticAt_normalizedInterpolant_update {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (c s : ℝ)
    (hx : Function.Injective (Function.update x i₀ s))
    (hchart : ∀ i, Function.update x i₀ s i - c ∈ Ioo (-(π / 2)) (π / 2))
    (htotal : ∑ i, m i = 2 * k) :
    AnalyticAt ℝ (fun r => normalizedInterpolantCoefficients k (Function.update x i₀ r) m) s :=
  (analyticAt_rakedJetSolution hk (Function.update x i₀ s) m c hx hchart htotal
    (normalizedRakedJetData m)).comp (analyticAt_update_nodes x i₀ s)

theorem hasDerivAt_rakedDerivCLM (k n : ℕ) (s : ℝ) :
    HasDerivAt (rakedDerivCLM k n) (rakedDerivCLM k (n + 1) s) s := by
  have hA := (analyticAt_rakedDerivCLM k n s).differentiableAt.hasDerivAt
  have hderiv : deriv (rakedDerivCLM k n) s = rakedDerivCLM k (n + 1) s := by
    ext v
    have he := hA.clm_apply (hasDerivAt_const s v)
    have hf : AnalyticAt ℝ (iteratedDeriv n (rakedFunctionLinear k v)) s := by
      rw [iteratedDeriv_eq_iterate]
      exact (rakedFunctionLinear_analyticAt v s).iterated_deriv n
    have hh := hf.differentiableAt.hasDerivAt
    rw [← iteratedDeriv_succ] at hh
    have he' : HasDerivAt (iteratedDeriv n (rakedFunctionLinear k v))
        (deriv (rakedDerivCLM k n) s v) s := by
      simpa only [rakedDerivCLM_apply, map_zero, add_zero] using he
    exact he'.unique hh
  simpa only [hderiv] using hA

theorem hasDerivAt_raked_jet_parameter {k n : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s) (t : ℝ) :
    HasDerivAt (fun r => iteratedDeriv n (rakedFunctionLinear k (v r)) t)
      (iteratedDeriv n (rakedFunctionLinear k v') t) s := by
  simpa only [rakedDerivCLM_apply, ContinuousLinearMap.zero_apply, zero_add] using
    (hasDerivAt_const s (rakedDerivCLM k n t)).clm_apply hv

/-- The derivative along the moving evaluation point has one term from
the coefficients and one term from the next spatial derivative. -/
theorem hasDerivAt_raked_jet_diagonal {k n : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => iteratedDeriv n (rakedFunctionLinear k (v r)) r)
      (iteratedDeriv n (rakedFunctionLinear k v') s +
        iteratedDeriv (n + 1) (rakedFunctionLinear k (v s)) s) s := by
  simpa only [rakedDerivCLM_apply, add_comm] using
    (hasDerivAt_rakedDerivCLM k n s).clm_apply hv

theorem hasDerivAt_normalized_jet_parameter {k n : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s) (t : ℝ) :
    HasDerivAt (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) t)
      (iteratedDeriv n (rakedFunctionLinear k v') t) s := by
  simpa only [iteratedDeriv_rakedPolynomial_coefficients] using
    (hasDerivAt_raked_jet_parameter (n := n) hv t).const_add (if n = 0 then 1 else 0)

theorem hasDerivAt_normalized_jet_diagonal {k n : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) r)
      (iteratedDeriv n (rakedFunctionLinear k v') s +
        iteratedDeriv (n + 1)
          (rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2)) s) s := by
  simpa only [iteratedDeriv_rakedPolynomial_coefficients,
    Nat.succ_ne_zero, if_false, zero_add] using
    (hasDerivAt_raked_jet_diagonal (n := n) hv).const_add (if n = 0 then 1 else 0)

/-- A fixed root retains its entire prescribed multiplicity under
differentiation with respect to the coefficient parameter. -/
theorem parameter_derivative_fixed_node_order {k m : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s t : ℝ}
    (hv : HasDerivAt v v' s)
    (ho : ∀ᶠ r in 𝓝 s, (m : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2) t).order) :
    (m : ℕ∞) ≤ (rakedFunctionLinear_analyticAt v' t).order := by
  apply (nat_le_order_iff_iteratedDeriv_eq_zero _ m).mpr
  intro n hn
  have heq : (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) t)
      =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho] with r hr
    exact (nat_le_order_iff_iteratedDeriv_eq_zero _ m).mp hr n hn
  have hz : deriv (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) t) s = 0 := by
    simpa only [deriv_const'] using heq.deriv_eq
  exact (hasDerivAt_normalized_jet_parameter (n := n) hv t).deriv.symm.trans hz

/-- A root moving with the parameter loses at most one prescribed
multiplicity under parameter differentiation. -/
theorem parameter_derivative_moving_node_order {k m : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s)
    (ho : ∀ᶠ r in 𝓝 s, (m : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2) r).order) :
    ((m - 1 : ℕ) : ℕ∞) ≤ (rakedFunctionLinear_analyticAt v' s).order := by
  apply (nat_le_order_iff_iteratedDeriv_eq_zero _ (m - 1)).mpr
  intro n hn
  have heq : (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) r)
      =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho] with r hr
    exact (nat_le_order_iff_iteratedDeriv_eq_zero _ m).mp hr n (by omega)
  have hz : deriv (fun r => iteratedDeriv n
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) r) s = 0 := by
    simpa only [deriv_const'] using heq.deriv_eq
  have hnxt := (nat_le_order_iff_iteratedDeriv_eq_zero _ m).mp
    ho.self_of_nhds (n + 1) (by omega)
  have hchain := (hasDerivAt_normalized_jet_diagonal (n := n) hv).deriv
  rw [hz, hnxt, add_zero] at hchain
  exact hchain.symm

/-- If the moving root has exact finite multiplicity, parameter
differentiation cannot annihilate the entire raked polynomial. -/
theorem parameter_derivative_ne_zero_of_exact_moving_node {k m : ℕ}
    {v : ℝ → CurveSpace k} {v' : CurveSpace k} {s : ℝ}
    (hv : HasDerivAt v v' s) (hm : 0 < m)
    (ho : ∀ᶠ r in 𝓝 s, (m : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2) r).order)
    (htop : iteratedDeriv m
      (rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2)) s ≠ 0) :
    rakedFunctionLinear k v' ≠ 0 := by
  intro hzero
  have heq : (fun r => iteratedDeriv (m - 1)
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) r)
      =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho] with r hr
    exact (nat_le_order_iff_iteratedDeriv_eq_zero _ m).mp hr (m - 1) (by omega)
  have hz : deriv (fun r => iteratedDeriv (m - 1)
      (rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2)) r) s = 0 := by
    simpa only [deriv_const'] using heq.deriv_eq
  have hchain := (hasDerivAt_normalized_jet_diagonal (n := m - 1) hv).deriv
  rw [hz, hzero] at hchain
  have hindex : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hzfun (n : ℕ) : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      exact deriv_const t 0
  apply htop
  simpa only [hzfun, Pi.zero_apply, zero_add, hindex] using hchain.symm

/-- At a nonpositive value on the opposite semicircle, moving one
interpolation node cannot give a stationary parameter value. The
coefficient family is differentiated as an actual map into `CurveSpace`.
Its interpolation conditions are required on a neighborhood, not as
formal derivative hypotheses. -/
theorem moving_node_parameter_derivative_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (c : ℝ)
    {v : ℝ → CurveSpace k} {s t : ℝ}
    (hv : DifferentiableAt ℝ v s)
    (hm : ∀ i, 0 < m i) (htotal : ∑ i, m i = 2 * k)
    (hx : Function.Injective (Function.update x i₀ s))
    (hchart : ∀ i, Function.update x i₀ s i - c ∈ Ioo (-(π / 2)) (π / 2))
    (ho : ∀ᶠ r in 𝓝 s, ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2)
        (Function.update x i₀ r i)).order)
    (ht : t - π - c ∈ Ioo (-(π / 2)) (π / 2))
    (hnonpos : rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t ≤ 0) :
    deriv (fun r => rakedPolynomial 1 (fun j => (v r j).1) (fun j => (v r j).2) t) s ≠ 0 := by
  classical
  let v' := deriv v s
  let z := t - π
  let X := Function.update x i₀ s
  let w : ι → ℕ := fun i => if i = i₀ then m i - 1 else m i
  have hvs : HasDerivAt v v' s := hv.hasDerivAt
  have hcurrent := ho.self_of_nhds
  have hmove : ∀ᶠ r in 𝓝 s, (m i₀ : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2) r).order := by
    filter_upwards [ho] with r hr
    simpa only [Function.update_self] using hr i₀
  have htop : iteratedDeriv (m i₀)
      (rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2)) s ≠ 0 := by
    simpa only [X, Function.update_self] using
      normalized_interpolant_first_nonzero_derivative hk _ _ X m c hx hm hchart
        htotal hcurrent i₀
  have hnonzero : rakedFunctionLinear k v' ≠ 0 :=
    parameter_derivative_ne_zero_of_exact_moving_node hvs (hm i₀) hmove htop
  have hgo (i : ι) : (w i : ℕ∞) ≤ (rakedFunctionLinear_analyticAt v' (X i)).order := by
    by_cases hi : i = i₀
    · subst i
      simpa only [w, if_true, X, Function.update_self] using
        parameter_derivative_moving_node_order hvs hmove
    · have hfixed : ∀ᶠ r in 𝓝 s, (m i : ℕ∞) ≤
          (rakedPolynomial_analyticAt 1 (fun j => (v r j).1) (fun j => (v r j).2) (x i)).order := by
        filter_upwards [ho] with r hr
        simpa only [Function.update_of_ne hi] using hr i
      simpa only [w, if_neg hi, X, Function.update_of_ne hi] using
        parameter_derivative_fixed_node_order hvs hfixed
  have hsum : (∑ i, w i) + 1 = 2 * k := by
    have he (i : ι) : w i + (if i = i₀ then 1 else 0) = m i := by
      by_cases hi : i = i₀
      · simp only [w, if_pos hi]
        exact Nat.sub_add_cancel (hm i)
      · simp only [w, if_neg hi, Nat.add_zero]
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, htotal] using hh
  have hnot (i : ι) : z ≠ X i := by
    intro he
    have hm1 : (1 : ℕ∞) ≤ (m i : ℕ) := by exact_mod_cast hm i
    have hz0 := (GeneralizedRolle.one_le_order_iff
      (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2) (X i))).mp
        (hm1.trans (hcurrent i))
    have hpi := rakedPolynomial_add_pi 1 (fun j => (v s j).1) (fun j => (v s j).2) z
    have hzt : z + π = t := by dsimp [z]; ring
    rw [hzt, he, hz0] at hpi
    linarith
  intro hstat
  have hparam := (hasDerivAt_normalized_jet_parameter (n := 0) hvs t).deriv
  simp only [iteratedDeriv_zero] at hparam
  have hgt : rakedFunctionLinear k v' t = 0 := hparam.symm.trans hstat
  have hgz : rakedFunctionLinear k v' z = 0 := by
    have hpi := rakedPolynomial_add_pi 0 (fun j => (v' j).1) (fun j => (v' j).2) z
    have hzt : z + π = t := by dsimp [z]; ring
    change rakedFunctionLinear k v' (z + π) = 2 * 0 - rakedFunctionLinear k v' z at hpi
    rw [hzt, hgt] at hpi
    linarith
  let y : Option ι → ℝ := fun i => i.elim z X
  let W : Option ι → ℕ := fun i => i.elim 1 w
  have hy : Function.Injective y := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (hnot j he)
    | some i =>
      cases j with
      | none => exact False.elim (hnot i he.symm)
      | some j => exact congrArg Option.some (hx he)
  have hychart (i : Option ι) : y i - c ∈ Ioo (-(π / 2)) (π / 2) := by
    cases i with
    | none => exact ht
    | some i => exact hchart i
  have hyorder (i : Option ι) : (W i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 0 (fun j => (v' j).1) (fun j => (v' j).2) (y i)).order := by
    cases i with
    | none => exact (GeneralizedRolle.one_le_order_iff (rakedFunctionLinear_analyticAt v' z)).mpr hgz
    | some i => exact hgo i
  have hdegree : 2 * k - 1 < ∑ i, W i := by
    simp only [W, Fintype.sum_option, Option.elim_none, Option.elim_some]
    omega
  exact hnonzero (rakedPolynomial_eq_zero_of_orders (fun j => (v' j).1)
    (fun j => (v' j).2) y W c hy hychart hyorder hdegree)

private theorem exists_stationary_nonpositive {f : ℝ → ℝ} {a b s : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    (hs : s ∈ Ioo a b) (hfs : f s ≤ 0) :
    ∃ r ∈ Ioo a b, f r ≤ 0 ∧ deriv f r = 0 := by
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨s, hs.1.le, hs.2.le⟩ hc
  by_cases hri : r ∈ Ioo a b
  · exact ⟨r, hri, (hmin ⟨hs.1.le, hs.2.le⟩).trans hfs,
      (hmin.isLocalMin (Icc_mem_nhds hri.1 hri.2)).deriv_eq_zero⟩
  · have hfr : 0 ≤ f r := by
      by_cases hra : r = a
      · simpa only [hra] using ha
      · have hrb : r = b := by
          by_contra hrb
          exact hri ⟨lt_of_le_of_ne hr.1 (Ne.symm hra), lt_of_le_of_ne hr.2 hrb⟩
        simpa only [hrb] using hb
    have hmins : IsMinOn f (Icc a b) s := fun t ht => hfs.trans (hfr.trans (hmin ht))
    exact ⟨s, hs, hfs, (hmins.isLocalMin (Icc_mem_nhds hs.1 hs.2)).deriv_eq_zero⟩

/-- The root-motion principle on the opposite semicircle. If both
boundary coefficient limits give nonnegative values, every interior
interpolant has a strictly positive value there. The endpoints may be
coalesced configurations: only continuity is required at them. -/
theorem moving_node_positive_on_opposite_chart {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (c a b : ℝ)
    (v : ℝ → CurveSpace k)
    (hvcont : ContinuousOn v (Icc a b))
    (hvdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ v s)
    (hm : ∀ i, 0 < m i) (htotal : ∑ i, m i = 2 * k)
    (hx : ∀ s ∈ Ioo a b, Function.Injective (Function.update x i₀ s))
    (hchart : ∀ s ∈ Ioo a b, ∀ i,
      Function.update x i₀ s i - c ∈ Ioo (-(π / 2)) (π / 2))
    (ho : ∀ s ∈ Ioo a b, ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2)
        (Function.update x i₀ s i)).order)
    {s t : ℝ} (hs : s ∈ Ioo a b)
    (ht : t - π - c ∈ Ioo (-(π / 2)) (π / 2))
    (ha : 0 ≤ rakedPolynomial 1 (fun j => (v a j).1) (fun j => (v a j).2) t)
    (hb : 0 ≤ rakedPolynomial 1 (fun j => (v b j).1) (fun j => (v b j).2) t) :
    0 < rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t := by
  let F : ℝ → ℝ := fun r => rakedPolynomial 1
    (fun j => (v r j).1) (fun j => (v r j).2) t
  have hF : ContinuousOn F (Icc a b) := by
    have hc : Continuous (fun z : (ℝ × CurveSpace k) × ℝ =>
        rakedPolynomial z.1.1 (fun j => (z.1.2 j).1) (fun j => (z.1.2 j).2) z.2) := by
      simpa only [iteratedDeriv_zero] using continuous_joint_rakedPolynomial_jet k 0
    exact hc.comp_continuousOn ((continuousOn_const.prodMk hvcont).prodMk continuousOn_const)
  by_contra! hnonpos
  obtain ⟨r, hr, hfr, hstat⟩ := exists_stationary_nonpositive hF ha hb hs hnonpos
  have hor : ∀ᶠ z in 𝓝 r, ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v z j).1) (fun j => (v z j).2)
        (Function.update x i₀ z i)).order := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
    exact ho z hz
  exact (moving_node_parameter_derivative_ne_zero hk x m i₀ c (hvdiff r hr)
    hm htotal (hx r hr) (hchart r hr) hor ht hfr) hstat

/-- No additional zero can occur when a root moves between two
nonnegative boundary interpolants, including coalesced boundaries. -/
theorem moving_node_no_extra_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (a b u w : ℝ)
    (v : ℝ → CurveSpace k)
    (hvcont : ContinuousOn v (Icc a b))
    (hvdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ v s)
    (hm : ∀ i, 0 < m i) (htotal : ∑ i, m i = 2 * k)
    (hx : ∀ s ∈ Ioo a b, Function.Injective (Function.update x i₀ s))
    (hwidth : w - u < π)
    (hnodes : ∀ s ∈ Ioo a b, ∀ i, Function.update x i₀ s i ∈ Icc u w)
    (ho : ∀ s ∈ Ioo a b, ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2)
        (Function.update x i₀ s i)).order)
    (ha : ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v a j).1) (fun j => (v a j).2) t)
    (hb : ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v b j).1) (fun j => (v b j).2) t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ico u (u + 2 * π))
    (hz : rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t = 0) :
    ∃ i, t = Function.update x i₀ s i := by
  classical
  by_contra hnot
  have hn : ∀ i, t ≠ Function.update x i₀ s i := by simpa only [not_exists] using hnot
  have htopp := normalized_interpolant_extra_zero_opposite hk _ _
    (Function.update x i₀ s) m (hx s hs) hm hwidth (hnodes s hs) htotal (ho s hs) ht hn hz
  have hchart : ∀ r ∈ Ioo a b, ∀ i,
      Function.update x i₀ r i - (u + w) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    intro r hr i
    constructor <;> linarith [(hnodes r hr i).1, (hnodes r hr i).2]
  have htc : t - π - (u + w) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> linarith [htopp.1, htopp.2]
  have hpositive := moving_node_positive_on_opposite_chart hk x m i₀ ((u + w) / 2)
    a b v hvcont hvdiff hm htotal hx hchart ho hs htc (ha t) (hb t)
  exact (ne_of_gt hpositive) hz

/-- The complete moving-root nonnegativity principle with even
multiplicities. All roots and all coefficient limits are concrete. -/
theorem moving_node_nonnegative {ι : Type*} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k)
    (x : ι → ℝ) (m : ι → ℕ) (i₀ : ι) (a b u w : ℝ)
    (v : ℝ → CurveSpace k)
    (hvcont : ContinuousOn v (Icc a b))
    (hvdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ v s)
    (hm : ∀ i, 0 < m i) (heven : ∀ i, Even (m i)) (htotal : ∑ i, m i = 2 * k)
    (hx : ∀ s ∈ Ioo a b, Function.Injective (Function.update x i₀ s))
    (hwidth : w - u < π)
    (hnodes : ∀ s ∈ Ioo a b, ∀ i, Function.update x i₀ s i ∈ Icc u w)
    (ho : ∀ s ∈ Ioo a b, ∀ i, (m i : ℕ∞) ≤
      (rakedPolynomial_analyticAt 1 (fun j => (v s j).1) (fun j => (v s j).2)
        (Function.update x i₀ s i)).order)
    (ha : ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v a j).1) (fun j => (v a j).2) t)
    (hb : ∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v b j).1) (fun j => (v b j).2) t)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    (∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t) ∧
    (∀ t ∈ Ico u (u + 2 * π),
      (∀ i, t ≠ Function.update x i₀ s i) →
      0 < rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t) := by
  have hchart : ∀ i,
      Function.update x i₀ s i - (u + w) / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    intro i
    constructor <;> linarith [(hnodes s hs i).1, (hnodes s hs i).2]
  have hnoextra : ∀ t ∈ Ico u (u + 2 * π),
      rakedPolynomial 1 (fun j => (v s j).1) (fun j => (v s j).2) t = 0 →
      ∃ i, t = Function.update x i₀ s i := by
    intro t ht hz
    exact moving_node_no_extra_zero hk x m i₀ a b u w v hvcont hvdiff hm htotal hx
      hwidth hnodes ho ha hb hs ht hz
  constructor
  · exact normalized_interpolant_nonneg_of_no_extra_zeros hk _ _ (Function.update x i₀ s)
      m ((u + w) / 2) u (hx s hs) hm heven hchart htotal (ho s hs) hnoextra
  · intro t ht hn
    exact normalized_interpolant_pos_of_no_extra_zeros hk _ _ (Function.update x i₀ s)
      m ((u + w) / 2) u (hx s hs) hm heven hchart htotal (ho s hs) hnoextra ht hn

end

end BLN.Geometry
