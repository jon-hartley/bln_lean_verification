import BLN.RakedInterpolation

/-!
# Adjacent merging of a finite sorted node configuration

The second node moves between the first and third. Removing that node
preserves both outer endpoints. Explicit left and right quotient maps
describe the endpoint collisions, and fiber sums preserve positive even
multiplicities and their total.
-/

namespace BLN.Geometry

noncomputable section

open Set Real
open scoped BigOperators

def mergedNodeWeights {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (τ : ι → κ) (m : ι → ℕ) (j : κ) : ℕ :=
  ∑ i : {i : ι // τ i = j}, m i.val

theorem mergedNodeWeights_pos {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (τ : ι → κ) (hτ : Function.Surjective τ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (j : κ) :
    0 < mergedNodeWeights τ m j := by
  classical
  obtain ⟨i, hi⟩ := hτ j
  apply Finset.sum_pos' (by intros; positivity)
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, hm i⟩

theorem mergedNodeWeights_even {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (τ : ι → κ) (m : ι → ℕ) (hm : ∀ i, Even (m i)) (j : κ) :
    Even (mergedNodeWeights τ m j) :=
  Finset.even_sum _ (fun i _ => hm i.val)

theorem sum_mergedNodeWeights {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (τ : ι → κ) (m : ι → ℕ) :
    ∑ j, mergedNodeWeights τ m j = ∑ i, m i :=
  Fintype.sum_fiberwise τ m

def mergePivot (n : ℕ) : Fin (n + 3) := 1

def remainingNodes {n : ℕ} (x : Fin (n + 3) → ℝ) : Fin (n + 2) → ℝ :=
  fun j => x ((mergePivot n).succAbove j)

def mergeLeftMap (n : ℕ) : Fin (n + 3) → Fin (n + 2) :=
  (0 : Fin (n + 2)).predAbove

def mergeRightMap (n : ℕ) : Fin (n + 3) → Fin (n + 2) :=
  (1 : Fin (n + 2)).predAbove

@[simp] theorem mergeLeftMap_pivot (n : ℕ) : mergeLeftMap n (mergePivot n) = 0 := by
  simpa only [mergeLeftMap, mergePivot, Fin.succ_zero_eq_one] using
    Fin.predAbove_succ_self (0 : Fin (n + 2))

@[simp] theorem mergeRightMap_pivot (n : ℕ) : mergeRightMap n (mergePivot n) = 1 := by
  simpa only [mergeRightMap, mergePivot, Fin.castSucc_one] using
    Fin.predAbove_castSucc_self (1 : Fin (n + 2))

@[simp] theorem mergeLeftMap_succAbove (n : ℕ) (j : Fin (n + 2)) :
    mergeLeftMap n ((mergePivot n).succAbove j) = j := by
  apply Fin.succAbove_right_injective (p := mergePivot n)
  have hne : (mergePivot n).succAbove j ≠ (0 : Fin (n + 2)).succ := by
    simpa only [Fin.succ_zero_eq_one, mergePivot] using Fin.succAbove_ne (mergePivot n) j
  simpa only [mergeLeftMap, mergePivot, Fin.succ_zero_eq_one] using
    Fin.succ_succAbove_predAbove hne

@[simp] theorem mergeRightMap_succAbove (n : ℕ) (j : Fin (n + 2)) :
    mergeRightMap n ((mergePivot n).succAbove j) = j := by
  simpa only [mergeRightMap, mergePivot, Fin.castSucc_one] using
    Fin.predAbove_succAbove (1 : Fin (n + 2)) j

theorem mergeLeftMap_surjective (n : ℕ) : Function.Surjective (mergeLeftMap n) :=
  fun j => ⟨(mergePivot n).succAbove j, mergeLeftMap_succAbove n j⟩

theorem mergeRightMap_surjective (n : ℕ) : Function.Surjective (mergeRightMap n) :=
  fun j => ⟨(mergePivot n).succAbove j, mergeRightMap_succAbove n j⟩

@[simp] theorem remainingNodes_zero {n : ℕ} (x : Fin (n + 3) → ℝ) :
    remainingNodes x 0 = x 0 := by
  unfold remainingNodes
  rw [Fin.succAbove_ne_zero_zero (by simp [mergePivot])]

@[simp] theorem remainingNodes_one {n : ℕ} (x : Fin (n + 3) → ℝ) :
    remainingNodes x 1 = x 2 := by
  have he := Fin.succAbove_castSucc_self (1 : Fin (n + 2))
  simpa only [remainingNodes, mergePivot, Fin.castSucc_one, Fin.succ_one_eq_two] using congrArg x he

@[simp] theorem remainingNodes_last {n : ℕ} (x : Fin (n + 3) → ℝ) :
    remainingNodes x (Fin.last (n + 1)) = x (Fin.last (n + 2)) := by
  unfold remainingNodes
  rw [Fin.succAbove_ne_last_last]
  intro h
  have he := congrArg Fin.val h
  simp [mergePivot] at he

theorem remainingNodes_strictMono {n : ℕ} {x : Fin (n + 3) → ℝ} (hx : StrictMono x) :
    StrictMono (remainingNodes x) := hx.comp (Fin.strictMono_succAbove (mergePivot n))

theorem mergeLeft_update_identity {n : ℕ} (x : Fin (n + 3) → ℝ) (i : Fin (n + 3)) :
    Function.update x (mergePivot n) (x 0) i = remainingNodes x (mergeLeftMap n i) := by
  classical
  by_cases hi : i = mergePivot n
  · subst i
    rw [Function.update_self, mergeLeftMap_pivot, remainingNodes_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Function.update_of_ne (Fin.succAbove_ne _ _), mergeLeftMap_succAbove]
    rfl

theorem mergeRight_update_identity {n : ℕ} (x : Fin (n + 3) → ℝ) (i : Fin (n + 3)) :
    Function.update x (mergePivot n) (x 2) i = remainingNodes x (mergeRightMap n i) := by
  classical
  by_cases hi : i = mergePivot n
  · subst i
    rw [Function.update_self, mergeRightMap_pivot, remainingNodes_one]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [Function.update_of_ne (Fin.succAbove_ne _ _), mergeRightMap_succAbove]
    rfl

theorem update_middle_strictMono {n : ℕ} {x : Fin (n + 3) → ℝ}
    (hx : StrictMono x) {s : ℝ} (hs : s ∈ Ioo (x 0) (x 2)) :
    StrictMono (Function.update x (mergePivot n) s) := by
  classical
  intro i j hij
  by_cases hi : i = mergePivot n
  · subst i
    have hj : j ≠ mergePivot n := ne_of_gt hij
    rw [Function.update_self, Function.update_of_ne hj]
    have htwo : (2 : Fin (n + 3)) ≤ j := by
      have hval := hij
      change (mergePivot n).val < j.val at hval
      change (2 : Fin (n + 3)).val ≤ j.val
      simp only [mergePivot, Fin.val_one, Fin.val_two] at hval ⊢
      omega
    exact hs.2.trans_le (hx.monotone htwo)
  · by_cases hj : j = mergePivot n
    · subst j
      have hi0 : i = 0 := by
        apply Fin.ext
        have hval := hij
        change i.val < (mergePivot n).val at hval
        simp only [mergePivot, Fin.val_one] at hval
        simp only [Fin.val_zero]
        omega
      rw [Function.update_of_ne hi, Function.update_self, hi0]
      exact hs.1
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]
      exact hx hij

theorem update_middle_injective {n : ℕ} {x : Fin (n + 3) → ℝ}
    (hx : StrictMono x) {s : ℝ} (hs : s ∈ Ioo (x 0) (x 2)) :
    Function.Injective (Function.update x (mergePivot n) s) :=
  (update_middle_strictMono hx hs).injective

theorem update_middle_mem_Icc {n : ℕ} {x : Fin (n + 3) → ℝ}
    (hx : StrictMono x) {s : ℝ} (hs : s ∈ Icc (x 0) (x 2)) (i : Fin (n + 3)) :
    Function.update x (mergePivot n) s i ∈ Icc (x 0) (x (Fin.last (n + 2))) := by
  classical
  by_cases hi : i = mergePivot n
  · subst i
    rw [Function.update_self]
    exact ⟨hs.1, hs.2.trans (hx.monotone (Fin.le_last _))⟩
  · rw [Function.update_of_ne hi]
    exact ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩

theorem remainingNodes_mem_Icc {n : ℕ} {x : Fin (n + 3) → ℝ}
    (hx : StrictMono x) (j : Fin (n + 2)) :
    remainingNodes x j ∈ Icc (x 0) (x (Fin.last (n + 2))) :=
  ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩

theorem mergePivot_mem_Ioo {n : ℕ} {x : Fin (n + 3) → ℝ} (hx : StrictMono x) :
    x (mergePivot n) ∈ Ioo (x 0) (x 2) := by
  constructor
  · apply hx
    simp [mergePivot]
  · apply hx
    change (mergePivot n).val < (2 : Fin (n + 3)).val
    simp only [mergePivot, Fin.val_one, Fin.val_two]
    omega

end

end BLN.Geometry
