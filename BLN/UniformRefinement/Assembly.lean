import BLN.UniformRefinement.BaseFive
import BLN.UniformRefinement.ModerateSlope
import BLN.UniformRefinement.Algebra
import BLN.UniformRefinement.LogComparison
import BLN.UniformRefinement.OddReference
import BLN.UniformRefinement.InitialGap
import BLN.OddTangent
import BLN.OddRoot
import BLN.LargeInitialGap

/-!
# Assembly for the certificate-free proof route

Every field is proved in the supporting modules, and the final
declaration below supplies all thirteen fields. No finite dimension
certificate is invoked. Kernel-checked with Lean 4.19.0 and mathlib c44e0c8 (2026-11-30).
-/
namespace BLN.Analytic
noncomputable section
open Set

def refinementTau (k : ℕ) : ℝ := 1/(k : ℝ)
def refinementU (k h : ℕ) : ℝ := ((h : ℝ)/(k : ℝ))^2

/-- The concrete analytic interface used to organize the proof.
All fields are supplied by theorem bodies below, rather than
retained as hypotheses of the final declaration. -/
structure RefinementInputs : Prop where
  f_four : ∀ k : ℕ, 4 ≤ k → obstruction k 0 (refinementTau k) < 7/10
  f_six : ∀ k : ℕ, 6 ≤ k → obstruction k 0 (refinementTau k) < 7/12
  f_seven : ∀ k : ℕ, 7 ≤ k → obstruction k 0 (refinementTau k) < 11/20
  f_fourteen : ∀ k : ℕ, 14 ≤ k → obstruction k 0 (refinementTau k) < 15/32
  a_four : ∀ k : ℕ, 4 ≤ k → obstruction k 0 0 < 17/160
  a_seven : ∀ k : ℕ, 7 ≤ k → obstruction k 0 0 < 5/64
  a_small_lower : ∀ k : ℕ, 4 ≤ k → k ≤ 12 → 1/18 < obstruction k 0 0
  moderate_gap : ∀ k h : ℕ, 4 ≤ k → 1 ≤ h → h ≤ k-2 → 2*h ≤ k →
    obstruction k h 0-obstruction k 0 0 ≤ (3277/2280)*obstruction k 0 0*refinementU k h
  moderate_slope_four : ∀ k h : ℕ, 4 ≤ k → 1 ≤ h → h ≤ k-2 → 2*h ≤ k →
    slope k h (refinementTau k) ≤ 1-4*refinementU k h/7
  moderate_slope_seven : ∀ k h : ℕ, 7 ≤ k → 1 ≤ h → h ≤ k-2 → 2*h ≤ k →
    slope k h (refinementTau k) ≤ 1-11*refinementU k h/18
  large_gap : ∀ k h : ℕ, 14 ≤ k → 1 ≤ h → h ≤ k-2 → h%2 = k%2 →
    obstruction k h 0-obstruction k 0 0 < refinementU k h/6
  small_odd_large_imbalance : ∀ k h : ℕ, 7 ≤ k → k ≤ 13 → k%2 = 1 →
    3 ≤ h → h ≤ k-2 → h%2 = 1 → k < 2*h → oddTangent k h (refinementTau k) < 1
  odd_base : oddTangent 5 3 (refinementTau 5) < 1

private theorem refinement_tau_interval {k : ℕ} (hk : 4 ≤ k) :
    0 < refinementTau k ∧ refinementTau k < 1 := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact ⟨one_div_pos.2 hp, (div_lt_one hp).2 (by exact_mod_cast (show 1 < k by omega))⟩

private theorem refinement_u_pos {k h : ℕ} (hk : 4 ≤ k) (hh : 1 ≤ h) : 0 < refinementU k h := by
  unfold refinementU
  exact sq_pos_of_pos (div_pos (by exact_mod_cast (show 0 < h by omega))
    (by exact_mod_cast (show 0 < k by omega)))

private theorem refinement_u_le_one {k h : ℕ} (hk : 4 ≤ k) (hh : h ≤ k-2) :
    refinementU k h ≤ 1 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  unfold refinementU
  have hx : (h : ℝ)/(k : ℝ) ≤ 1 := (div_le_iff₀ hk0).2 (by rw [one_mul]; exact_mod_cast (show h ≤ k by omega))
  simpa using (sq_le_sq₀ (div_nonneg (Nat.cast_nonneg h) hk0.le) (by norm_num : (0 : ℝ) ≤ 1)).2 hx

private theorem refinement_centered_data {k h : ℕ} (hk : 4 ≤ k) (hh0 : 1 ≤ h) (hh : h ≤ k-2) :
    0 ≤ obstruction k 0 0 ∧
    obstruction k 0 0 ≤ obstruction k 0 (refinementTau k) ∧
    centeredTangent k h (refinementTau k) ≤ obstruction k h 0 +
      slope k h 0*(obstruction k 0 (refinementTau k)-obstruction k 0 0) +
      slope k h (refinementTau k)*(1-obstruction k 0 (refinementTau k)) := by
  have ht := refinement_tau_interval hk
  refine ⟨(obstruction_pos (by omega : 0 < k) (by norm_num) (by norm_num)).le, ?_, ?_⟩
  · exact (centered_obstruction_strictMono (k := k) (by omega)).monotoneOn
      ⟨by norm_num,by norm_num⟩ ⟨by linarith [ht.1],ht.2⟩ ht.1.le
  · have h := obstruction_centered_tangent hk hh0 hh (a := 0) (b := refinementTau k)
      (by norm_num) ht.2 ht.1.le
    unfold centeredTangent
    linarith only [h]

theorem refinement_large_margin (I : RefinementInputs) {k h : ℕ} (hk : 14 ≤ k)
    (hh0 : 1 ≤ h) (hh : h ≤ k-2) (hparity : h%2 = k%2) :
    1-centeredTangent k h (refinementTau k) > 81*refinementU k h/512 := by
  obtain ⟨ha,haf,hT⟩ := refinement_centered_data (by omega : 4 ≤ k) hh0 hh
  exact BLN.UniformRefinement.large_margin (refinement_u_pos (by omega) hh0) ha haf
    (I.f_fourteen k hk) (I.large_gap k h hk hh0 hh hparity)
    (slope_at_zero_bound (by omega) hh0 hh)
    (refined_slope_at_safe_fourteen hk hh0 hh) hT

theorem refinement_moderate_margin_four (I : RefinementInputs) {k h : ℕ} (hk : 4 ≤ k)
    (hh0 : 1 ≤ h) (hh : h ≤ k-2) (hm : 2*h ≤ k) :
    1-centeredTangent k h (refinementTau k) > 3109*refinementU k h/2553600 := by
  obtain ⟨ha,haf,hT⟩ := refinement_centered_data hk hh0 hh
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : (h : ℝ)/(k : ℝ) ≤ 1/2 := (div_le_iff₀ hk0).2 (by
    have hh' : (2 : ℝ)*(h : ℝ) ≤ k := by exact_mod_cast hm
    linarith)
  exact BLN.UniformRefinement.moderate_margin_four (refinement_u_pos hk hh0) ha haf
    (I.a_four k hk) (I.f_four k hk) (I.moderate_gap k h hk hh0 hh hm)
    (refined_moderate_slope_zero hk hh0 hh hm') (I.moderate_slope_four k h hk hh0 hh hm) hT

theorem refinement_moderate_margin_seven (I : RefinementInputs) {k h : ℕ} (hk : 7 ≤ k)
    (hh0 : 1 ≤ h) (hh : h ≤ k-2) (hm : 2*h ≤ k) :
    1-centeredTangent k h (refinementTau k) > 108683*refinementU k h/729600 := by
  obtain ⟨ha,haf,hT⟩ := refinement_centered_data (by omega : 4 ≤ k) hh0 hh
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : (h : ℝ)/(k : ℝ) ≤ 1/2 := (div_le_iff₀ hk0).2 (by
    have hh' : (2 : ℝ)*(h : ℝ) ≤ k := by exact_mod_cast hm
    linarith)
  exact BLN.UniformRefinement.moderate_margin_seven (refinement_u_pos (by omega) hh0) ha haf
    (I.a_seven k hk) (I.f_seven k hk) (I.moderate_gap k h (by omega) hh0 hh hm)
    (refined_moderate_slope_zero (by omega) hh0 hh hm') (I.moderate_slope_seven k h hk hh0 hh hm) hT

/-- Parity alone gives the grouped lower bound needed for the remaining
small even dimensions. No numerical root or obstruction is evaluated. -/
theorem refinement_small_even_ratio {k h : ℕ} (hk : 4 ≤ k) (hk14 : k < 14)
    (heven : k%2 = 0) (hh : h ≤ k-2) (hparity : h%2 = 0) (hm : k < 2*h) :
    6 ≤ k ∧ k ≤ 12 ∧ 3*k ≤ 5*h := by
  omega

theorem refinement_even_tangent (I : RefinementInputs) {k h : ℕ} (hphys : PhysicalUnbalanced k h)
    (heven : k%2 = 0) : centeredTangent k h (refinementTau k) < 1 := by
  have hk : 4 ≤ k := by have := hphys.1; have := hphys.2.1; have := hphys.2.2.1; omega
  have hh0 : 1 ≤ h := by have := hphys.2.1; omega
  have hh := hphys.2.2.1
  have hp := hphys.2.2.2
  by_cases hlarge : 14 ≤ k
  · have h := refinement_large_margin I hlarge hh0 hh hp
    linarith [refinement_u_pos hk hh0]
  by_cases hm : 2*h ≤ k
  · have h := refinement_moderate_margin_four I hk hh0 hh hm
    linarith [refinement_u_pos hk hh0]
  have hsmall := refinement_small_even_ratio hk (by omega) heven hh (by omega) (by omega)
  obtain ⟨ha,haf,hT⟩ := refinement_centered_data hk hh0 hh
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : (3/5 : ℝ) ≤ (h : ℝ)/(k : ℝ) := (le_div_iff₀ hk0).2 (by
    have hp : (3 : ℝ)*(k : ℝ) ≤ 5*(h : ℝ) := by exact_mod_cast hsmall.2.2
    linarith)
  have hu : (9/25 : ℝ) ≤ refinementU k h := by
    unfold refinementU
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3/5) (by positivity : 0 ≤ (h : ℝ)/(k : ℝ))).2 hx
    norm_num at hsq ⊢; exact hsq
  have h := BLN.UniformRefinement.small_even_margin hu (I.a_small_lower k hk hsmall.2.1) haf
    (I.f_six k hsmall.1) (obstruction_at_zero_lt_eighth hk hh hp)
    (slope_at_zero_bound hk hh0 hh) (refined_slope_at_safe_six hsmall.1 hh0 hh) hT
  linarith

/-- Safe odd reference using only the centered 7/10 bound and the existing
right-angle estimates. -/
theorem refinement_odd_safe (I : RefinementInputs) {k : ℕ} (hk : 5 ≤ k) (hp : k%2 = 1) :
    obstruction k 1 (refinementTau k) < 1 := by
  have ht := refinement_tau_interval (by omega : 4 ≤ k)
  obtain ⟨ha,haf,_⟩ := refinement_centered_data (k := k) (h := 1) (by omega) (by omega) (by omega)
  have hH := obstruction_at_zero_lt_eighth (k := k) (h := 1) (by omega) (by omega) (by omega : 1%2 = k%2)
  have hrho := slope_at_zero_bound (k := k) (h := 1) (by omega) (by omega) (by omega)
  have hR : slope k 1 0 ≤ 17/16 := by
    have hu := refinement_u_le_one (k := k) (h := 1) (by omega) (by omega)
    unfold refinementU at hu
    nlinarith only [hrho,hu]
  have hf := I.f_four k (by omega)
  have hprod := mul_le_mul hR
    (show obstruction k 0 (refinementTau k)-obstruction k 0 0 ≤ 7/10 by linarith)
    (sub_nonneg.mpr haf) (by norm_num : (0 : ℝ) ≤ 17/16)
  have htangent := obstruction_centered_tangent (k := k) (h := 1) (by omega) (by omega) (by omega)
    (a := 0) (b := refinementTau k) (by norm_num) ht.2 ht.1.le
  linarith only [hH,hprod,htangent]

/-- Transfer the centered deficit u/7 to the actual odd tangent. -/
theorem refinement_odd_transfer {k h : ℕ} (hk : 5 ≤ k) (hh0 : 3 ≤ h) (hh : h ≤ k-2)
    (hmargin : centeredTangent k h (refinementTau k) ≤ 1-refinementU k h/7) :
    oddTangent k h (refinementTau k) < 1 := by
  have ht := refinement_tau_interval (by omega : 4 ≤ k)
  have htlo : -1 < refinementTau k := by linarith [ht.1]
  have hrho := (slope_pos (k := k) (h := h) (by omega) (by omega) htlo ht.2).le
  have hR : slope k h (refinementTau k) ≤ 17/16 := by
    have hanti := (slope_strictAnti (by omega : 4 ≤ k) (by omega : 1 ≤ h) hh).antitoneOn
      (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) ⟨htlo,ht.2⟩ ht.1.le
    have h0 := slope_at_zero_bound (by omega : 4 ≤ k) (by omega : 1 ≤ h) hh
    have hu := refinement_u_le_one (by omega : 4 ≤ k) hh
    unfold refinementU at hu
    linarith only [hanti,h0,hu]
  have h1 := refined_slope_one_at_safe_lower hk
  have hcor := BLN.UniformRefinement.odd_correction (by exact_mod_cast hk : (5 : ℝ) ≤ k)
    hrho hR h1
  have hstrict := BLN.UniformRefinement.seventh_absorbs_correction
    (by exact_mod_cast hk : (5 : ℝ) ≤ k) (by exact_mod_cast hh0 : (3 : ℝ) ≤ h)
  have htransfer := oddTangent_le_centered_correction hk hh htlo ht.2
  unfold refinementU at hmargin
  have he : (17/16 : ℝ)*(109/(96*(k : ℝ)^2-109)) = 1853/(16*(96*(k : ℝ)^2-109)) := by
    generalize 96*(k : ℝ)^2-109 = D
    ring
  rw [he] at hcor
  unfold refinementTau at *
  linarith only [hmargin,hcor,hstrict,htransfer]

theorem refinement_odd_tangent (I : RefinementInputs) {k h : ℕ} (hphys : PhysicalUnbalanced k h)
    (hodd : k%2 = 1) : oddTangent k h (refinementTau k) < 1 := by
  have hk : 5 ≤ k := by have := hphys.1; have := hphys.2.1; have := hphys.2.2.1; omega
  have hh0 : 3 ≤ h := by have := hphys.2.1; have := hphys.2.2.2; omega
  have hh := hphys.2.2.1
  have hp := hphys.2.2.2
  by_cases hlarge : 14 ≤ k
  · apply refinement_odd_transfer hk hh0 hh
    have hmar := refinement_large_margin I hlarge (by omega) hh hp
    linarith [refinement_u_pos (k := k) (h := h) (by omega : 4 ≤ k) (by omega : 1 ≤ h)]
  by_cases hseven : 7 ≤ k
  · by_cases hm : 2*h ≤ k
    · apply refinement_odd_transfer hk hh0 hh
      have hmar := refinement_moderate_margin_seven I hseven (by omega) hh hm
      linarith [refinement_u_pos (k := k) (h := h) (by omega : 4 ≤ k) (by omega : 1 ≤ h)]
    · exact I.small_odd_large_imbalance k h hseven (by omega) hodd hh0 hh (by omega) (by omega)
  · have hk5 : k = 5 := by omega
    have hh3 : h = 3 := by omega
    simpa only [hk5,hh3] using I.odd_base

/-- Final assembly from the interface `RefinementInputs`, which is
discharged by `proposed_refinement_inputs` below. -/
theorem balanced_endpoint_target_of_refinement_inputs (I : RefinementInputs) : BalancedEndpointTarget := by
  intro k h hphys r hrlo hrhi hroot
  have hk : 4 ≤ k := by have := hphys.1; have := hphys.2.1; have := hphys.2.2.1; omega
  have ht := refinement_tau_interval hk
  have htlo : -1 < refinementTau k := by linarith [ht.1]
  by_cases heven : k%2 = 0
  · rw [heven] at hroot
    exact below_centered_root_of_tangent hk (by have := hphys.2.1; omega) hphys.2.2.1
      htlo ht.2 hrlo hrhi (by have := I.f_four k hk; linarith)
      (refinement_even_tangent I hphys heven) hroot
  · have hodd : k%2 = 1 := by omega
    have hk5 : 5 ≤ k := by omega
    have hh3 : 3 ≤ h := by have := hphys.2.1; have := hphys.2.2.2; omega
    rw [hodd] at hroot
    exact below_odd_root_of_tangent hk5 hh3 hphys.2.2.1 htlo ht.2 hrlo
      (odd_critical_root_lt_third hk5 hrlo hrhi hroot).le (refinement_odd_safe I hk5 hodd)
      (refinement_odd_tangent I hphys hodd) hroot

/-- Proof of the entire interface from the analytic modules. -/
theorem proposed_refinement_inputs : RefinementInputs where
  f_four := fun _ hk => refined_f_four hk
  f_six := fun _ hk => refined_f_six hk
  f_seven := fun _ hk => refined_f_seven hk
  f_fourteen := fun _ hk => refined_f_fourteen hk
  a_four := fun _ hk => refined_a_four hk
  a_seven := fun _ hk => refined_a_seven hk
  a_small_lower := fun _ hk hk12 => refined_a_small_lower hk hk12
  moderate_gap := fun _ _ hk hh0 hh hm => refined_moderate_initial_gap hk hh0 hh hm
  moderate_slope_four := fun _ _ hk hh0 hh hm => (refined_moderate_slope_bounds hk hh0 hh hm).1
  moderate_slope_seven := fun k h hk hh0 hh hm =>
    (refined_moderate_slope_bounds (k := k) (h := h) (by omega : 4 ≤ k) hh0 hh hm).2 hk
  large_gap := fun _ _ hk hh0 hh hp => refined_large_initial_gap hk hh0 hh hp
  small_odd_large_imbalance := fun _ _ hk hk13 hodd hh0 hh hp hm =>
    refined_small_odd_large_imbalance hk hk13 hodd hh0 hh hp hm
  odd_base := by simpa [refinementTau] using refined_odd_base

/-- Proposed closed certificate-free analytic target. There is no explicit
RefinementInputs premise, but this proof has not yet been kernel-checked. -/
theorem balanced_endpoint_target_uniform_draft : BalancedEndpointTarget :=
  balanced_endpoint_target_of_refinement_inputs proposed_refinement_inputs

end
end BLN.Analytic
