import BLN.NeighborlinessReduction
import BLN.RakedCompactness
import BLN.CoalescingRoots
import BLN.RakedInterpolationAnalytic

/-!
# The upper geometric neighborliness bound by endpoint coalescence

Distinct double nodes in two explicit clusters converge to the two
endpoints. Supporting polynomials are obtained from actual exposed
sample faces, their coefficients have a nonnegative convergent
subsequence, and repeated Rolle preserves all endpoint multiplicities.
The already proved endpoint interpolation uniqueness then identifies the
limit with the concrete endpoint polynomial.
-/

namespace BLN.Geometry

noncomputable section

open Set Filter Real Trigonometric
open scoped BigOperators Topology

private def clusterScale (L : ℝ) (N : ℕ) : ℝ := L / ((N : ℝ) + 2)

private theorem clusterScale_pos {L : ℝ} (hL : 0 < L) (N : ℕ) :
    0 < clusterScale L N := by
  unfold clusterScale
  positivity

private theorem clusterScale_le_half {L : ℝ} (hL : 0 < L) (N : ℕ) :
    clusterScale L N ≤ L / 2 := by
  unfold clusterScale
  exact div_le_div_of_nonneg_left hL.le (by norm_num)
    (by have hN := Nat.cast_nonneg (α := ℝ) N; linarith)

private theorem clusterScale_tendsto_zero (L : ℝ) :
    Tendsto (clusterScale L) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 2).2
    (tendsto_const_div_atTop_nhds_zero_nat L)
  simpa only [clusterScale, Nat.cast_add, Nat.cast_ofNat] using h

private def leftCluster (p : ℕ) (L : ℝ) (N : ℕ) (i : Fin p) : ℝ :=
  ((i.val : ℝ) + 1) / ((p : ℝ) + 1) * clusterScale L N

private def rightCluster (q : ℕ) (L : ℝ) (N : ℕ) (i : Fin q) : ℝ :=
  L - ((q : ℝ) - (i.val : ℝ)) / ((q : ℝ) + 1) * clusterScale L N

private theorem leftCluster_mem {p : ℕ} {L : ℝ} (hL : 0 < L) (N : ℕ) (i : Fin p) :
    leftCluster p L N i ∈ Ioo 0 (clusterScale L N) := by
  have hip : (i.val : ℝ) < (p : ℝ) := by exact_mod_cast i.isLt
  have hp : 0 < (p : ℝ) + 1 := by positivity
  have hlo : 0 < ((i.val : ℝ) + 1) / ((p : ℝ) + 1) := by positivity
  have hhi : ((i.val : ℝ) + 1) / ((p : ℝ) + 1) < 1 :=
    (div_lt_one hp).mpr (by linarith)
  exact ⟨mul_pos hlo (clusterScale_pos hL N),
    mul_lt_of_lt_one_left (clusterScale_pos hL N) hhi⟩

private theorem rightCluster_mem {q : ℕ} {L : ℝ} (hL : 0 < L) (N : ℕ) (i : Fin q) :
    rightCluster q L N i ∈ Ioo (L - clusterScale L N) L := by
  have hiq : (i.val : ℝ) < (q : ℝ) := by exact_mod_cast i.isLt
  have hq : 0 < (q : ℝ) + 1 := by positivity
  have hlo : 0 < ((q : ℝ) - (i.val : ℝ)) / ((q : ℝ) + 1) :=
    div_pos (by linarith) hq
  have hhi : ((q : ℝ) - (i.val : ℝ)) / ((q : ℝ) + 1) < 1 :=
    (div_lt_one hq).mpr (by have hi := Nat.cast_nonneg (α := ℝ) i.val; linarith)
  have hpos := mul_pos hlo (clusterScale_pos hL N)
  have hbound := mul_lt_of_lt_one_left (clusterScale_pos hL N) hhi
  exact ⟨by dsimp [rightCluster]; linarith, by dsimp [rightCluster]; linarith⟩

private theorem leftCluster_strictMono {p : ℕ} {L : ℝ} (hL : 0 < L) (N : ℕ) :
    StrictMono (leftCluster p L N) := by
  intro i j hij
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < (p : ℝ) + 1)).mpr (by linarith))
    (clusterScale_pos hL N)

private theorem rightCluster_strictMono {q : ℕ} {L : ℝ} (hL : 0 < L) (N : ℕ) :
    StrictMono (rightCluster q L N) := by
  intro i j hij
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hd := mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < (q : ℝ) + 1)).mpr
      (show (q : ℝ) - (j.val : ℝ) < (q : ℝ) - (i.val : ℝ) by linarith))
    (clusterScale_pos hL N)
  dsimp [rightCluster]
  linarith

private def splitSample (p q : ℕ) (L : ℝ) (N : ℕ) : Finset ℝ :=
  Finset.univ.image (Sum.elim (leftCluster p L N) (rightCluster q L N))

private theorem splitSample_card_le (p q : ℕ) (L : ℝ) (N : ℕ) :
    (splitSample p q L N).card ≤ p + q := by
  calc
    (splitSample p q L N).card ≤ (Finset.univ : Finset (Fin p ⊕ Fin q)).card :=
      Finset.card_image_le
    _ = p + q := by simp

private theorem leftCluster_mem_splitSample (p q : ℕ) (L : ℝ) (N : ℕ) (i : Fin p) :
    leftCluster p L N i ∈ splitSample p q L N :=
  Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩

private theorem rightCluster_mem_splitSample (p q : ℕ) (L : ℝ) (N : ℕ) (i : Fin q) :
    rightCluster q L N i ∈ splitSample p q L N :=
  Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩

private theorem splitSample_mem_arc {p q : ℕ} {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∀ t ∈ splitSample p q L N, t ∈ Ioo 0 L := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  cases i with
  | inl i =>
    have hm := leftCluster_mem hL N i
    exact ⟨hm.1, lt_of_lt_of_le hm.2 (by linarith [clusterScale_le_half hL N])⟩
  | inr i =>
    have hm := rightCluster_mem hL N i
    exact ⟨lt_of_le_of_lt (by linarith [clusterScale_le_half hL N]) hm.1, hm.2⟩

private theorem order_ge_of_coalescing_positive_double_nodes {p : ℕ} (hp : 1 ≤ p)
    (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (z : ℝ)
    (hf : ∀ N t, AnalyticAt ℝ (f N) t) (hg : AnalyticAt ℝ g z)
    (x : ℕ → Fin p → ℝ) (lo hi : ℕ → ℝ)
    (hx : ∀ N, StrictMono (x N))
    (hxab : ∀ N i, x N i ∈ Icc (lo N) (hi N))
    (ho : ∀ N i, (2 : ℕ∞) ≤ (hf N (x N i)).order)
    (hlo : Tendsto lo atTop (𝓝 z)) (hhi : Tendsto hi atTop (𝓝 z))
    (hjets : ∀ j < 2 * p, ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 z) →
      Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (iteratedDeriv j g z))) :
    ((2 * p : ℕ) : ℕ∞) ≤ hg.order := by
  cases p with
  | zero => omega
  | succ n =>
    exact CoalescingRoots.order_ge_of_coalescing_double_nodes
      f g z hf hg x lo hi hx hxab ho hlo hhi hjets

/-- Local exposed neighborliness forces the actual normalized endpoint
polynomial to be globally nonnegative for every positive endpoint split.
All supporting coefficients and all endpoint multiplicities are
constructed from the sampled faces and a convergent subsequence. -/
theorem endpointPolynomial_nonnegative_of_neighborly_arcs {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (hneighbor : HasExposedNeighborlyArcs (p + q) L) :
    ∀ t, 0 ≤ endpointPolynomial p q L (endpointPhase p q L) t := by
  classical
  have hcoeff (N : ℕ) : ∃ v : CurveSpace (p + q),
      (∀ t, 0 ≤ rakedPolynomial 1 (fun j => (v j).1) (fun j => (v j).2) t) ∧
      (∀ t ∈ splitSample p q L N,
        (2 : ℕ∞) ≤ (rakedPolynomial_analyticAt 1 (fun j => (v j).1)
          (fun j => (v j).2) t).order) := by
    have hT : (splitSample p q L N).Nonempty :=
      ⟨leftCluster p L N ⟨0, by omega⟩,
        leftCluster_mem_splitSample p q L N ⟨0, by omega⟩⟩
    have hex := hneighbor 0 (splitSample p q L N) (splitSample_card_le p q L N)
      (by simpa only [zero_add] using splitSample_mem_arc (p := p) (q := q) hL N)
    obtain ⟨a, b, hn, ho, _⟩ :=
      exists_nonnegative_double_node_polynomial_of_isExposed (by omega)
        (splitSample p q L N) hT hex
    exact ⟨fun j => (a j, b j), hn, ho⟩
  choose v hn ho using hcoeff
  obtain ⟨w, φ, hφ, hv, hw⟩ := exists_subseq_tendsto_nonnegative_raked v hn
  let f : ℕ → ℝ → ℝ := fun N =>
    rakedPolynomial 1 (fun j => (v (φ N) j).1) (fun j => (v (φ N) j).2)
  let g : ℝ → ℝ := rakedPolynomial 1 (fun j => (w j).1) (fun j => (w j).2)
  have hf (N : ℕ) (t : ℝ) : AnalyticAt ℝ (f N) t :=
    rakedPolynomial_analyticAt 1 _ _ t
  have hg (t : ℝ) : AnalyticAt ℝ g t := rakedPolynomial_analyticAt 1 _ _ t
  have hscale : Tendsto (fun N => clusterScale L (φ N)) atTop (𝓝 0) :=
    (clusterScale_tendsto_zero L).comp hφ.tendsto_atTop
  have hjets (j : ℕ) (z : ℝ) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 z)) :
      Tendsto (fun N => iteratedDeriv j (f N) (u N)) atTop (𝓝 (iteratedDeriv j g z)) := by
    simpa only [f, g, Function.comp_apply] using
      (tendsto_rakedPolynomial_jet (n := j) tendsto_const_nhds hv hu)
  have hzero : ((2 * p : ℕ) : ℕ∞) ≤ (hg 0).order := by
    apply order_ge_of_coalescing_positive_double_nodes hp f g 0 hf (hg 0)
      (fun N => leftCluster p L (φ N)) (fun _ => 0)
      (fun N => clusterScale L (φ N))
      (fun N => leftCluster_strictMono hL (φ N))
    · intro N i
      exact ⟨(leftCluster_mem hL (φ N) i).1.le, (leftCluster_mem hL (φ N) i).2.le⟩
    · intro N i
      exact ho (φ N) _ (leftCluster_mem_splitSample p q L (φ N) i)
    · exact tendsto_const_nhds
    · exact hscale
    · intro j _ u hu
      exact hjets j 0 u hu
  have hlength : ((2 * q : ℕ) : ℕ∞) ≤ (hg L).order := by
    apply order_ge_of_coalescing_positive_double_nodes hq f g L hf (hg L)
      (fun N => rightCluster q L (φ N)) (fun N => L - clusterScale L (φ N))
      (fun _ => L) (fun N => rightCluster_strictMono hL (φ N))
    · intro N i
      exact ⟨(rightCluster_mem hL (φ N) i).1.le, (rightCluster_mem hL (φ N) i).2.le⟩
    · intro N i
      exact ho (φ N) _ (rightCluster_mem_splitSample p q L (φ N) i)
    · simpa only [sub_zero] using tendsto_const_nhds.sub hscale
    · exact tendsto_const_nhds
    · intro j _ u hu
      exact hjets j L u hu
  have he := rakedPolynomial_eq_canonicalEndpointPolynomial hp hq
    (fun j => (w j).1) (fun j => (w j).2) hL hLpi hzero hlength
  rwa [← he]

/-- Every geometrically neighborly arc below pi is no longer than the
critical endpoint arc for any ordered positive split. -/
theorem arc_le_geometricEndpointArc_of_neighborly {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L : ℝ} (hL : 0 < L) (hLpi : L < π)
    (hneighbor : HasExposedNeighborlyArcs (p + q) L) :
    L ≤ geometricEndpointArc p q := by
  have hs := endpointPhase_spec p q hL hLpi
  have hnonneg := endpointPolynomial_nonnegative_of_neighborly_arcs hp (hp.trans hpq)
    hL hLpi hneighbor
  have hF := (endpointPolynomial_nonneg_iff_obstruction hp hpq hL hLpi hs.1 hs.2).mp hnonneg
  have hcrit := (endpointCritical_iff_analyticCriticalArc hp hpq _).mp
    (geometricEndpointArc_critical hp (hp.trans hpq))
  by_contra hn
  have hless : geometricEndpointArc p q < L := lt_of_not_ge hn
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hcrit.1.le hLpi.le hless
  have hmono := Analytic.obstruction_strictMono (k := p + q) (h := q - p)
    (by omega) (by omega) (Analytic.arc_parameter_mem hcrit.1 hcrit.2.1)
    (Analytic.arc_parameter_mem hL hLpi) (by linarith : -cos (geometricEndpointArc p q) < -cos L)
  rw [hcrit.2.2] at hmono
  exact (not_lt_of_ge hF) hmono

/-- The ordinary exposed-face neighborliness threshold is bounded above
by the actual endpoint-critical minimum. This direction of the global
BLN reduction is unconditional and uses genuine coalescence of sampled
faces, rather than a geometric reduction premise. -/
theorem neighborlinessThreshold_le_endpointCriticalMinimum {k : ℕ} (hk : 2 ≤ k) :
    neighborlinessThreshold k ≤ endpointCriticalMinimum k := by
  apply neighborlinessThreshold_le_of_longer_arc_failures (endpointCriticalMinimum_lt_pi hk)
  intro L hEL hLpi hneighbor
  have hi := GeometricReduction.balanced_indices hk
  have hLpos : 0 < L := lt_trans (endpointCriticalMinimum_pos hk) hEL
  have hbound := arc_le_geometricEndpointArc_of_neighborly hi.1 hi.2.1 hLpos hLpi
    (by simpa only [hi.2.2.1] using hneighbor)
  rw [← geometric_balanced_endpoint_minimum hk] at hbound
  exact (not_lt_of_ge hbound) hEL

end
end BLN.Geometry
