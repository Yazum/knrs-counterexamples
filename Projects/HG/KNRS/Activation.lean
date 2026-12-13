import Projects.HG.KNRS.Walsh
import Support.Kernels.FiniteKernels

/-! # Exact overlap moments of the half law -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
open KNRSKernels
noncomputable section

def draw (e : Link) (σ : Bool) : FiniteProbability Draw where
  weight := drawWeight e σ
  nonneg := draw_nonneg e σ
  total := draw_total e σ

def active (e : Link) (d : Draw) (γ : Link) := if γ ∈ mask e d.1 then sign (d.2 γ) else 0

def phi (e : Link) (s : Mask) (d : Draw) := ∏ γ ∈ s, active e d γ

def moment (e : Link) (σ : Bool) (s t : Mask) :=
  ∑ d, drawWeight e σ d * (phi e s d * phi e t d)

theorem phi_eq (e : Link) (s : Mask) (d : Draw) :
    phi e s d = if s ⊆ mask e d.1 then walsh s d.2 else 0 := by
  split
  next h =>
    exact prod_congr rfl fun γ hγ => if_pos (h hγ)
  next h =>
    obtain ⟨γ,hγ,hn⟩ := not_subset.mp h
    exact prod_eq_zero hγ (if_neg hn)

theorem phi_le (e : Link) (s : Mask) (d : Draw) : |phi e s d| ≤ 1 := by
  rw [phi_eq]
  split <;> simp [walsh_abs]

theorem moment_le (e : Link) (σ : Bool) (s t : Mask) : |moment e σ s t| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum ?_).trans_eq (draw_total e σ)
  intro d _
  rw [abs_mul,abs_mul,abs_of_nonneg (draw_nonneg e σ d)]
  exact mul_le_of_le_one_right (draw_nonneg _ _ _)
    (mul_le_one₀ (phi_le e _ _) (abs_nonneg _) (phi_le e _ _))

theorem moment_empty (e : Link) (σ : Bool) : moment e σ ∅ ∅ = 1 := by
  simp [moment,phi,draw_total]

theorem branch_calc (e : Link) (σ b : Bool) (s t : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * (phi e s (b,ξ) * phi e t (b,ξ)) =
      if s ∪ t ⊆ mask e b then branchMoment e σ b (s ∆ t) / 2 else 0 := by
  simp only [union_subset_iff]
  by_cases hs : s ⊆ mask e b <;> by_cases ht : t ⊆ mask e b <;>
    simp [phi_eq,hs,ht,walsh_mul,branch_sum]

theorem moment_formula (e : Link) (σ : Bool) (s t : Mask) :
    moment e σ s t =
      (if s ∪ t ⊆ fringe e then branchMoment e σ true (s ∆ t) / 2 else 0) +
      (if s ∪ t ⊆ cover e then branchMoment e σ false (s ∆ t) / 2 else 0) := by
  rw [moment,Fintype.sum_prod_type,Fintype.sum_bool,branch_calc,branch_calc]
  rfl

theorem moment_support {e : Link} {σ : Bool} {s t : Mask} (h : moment e σ s t ≠ 0) :
    s ∪ t ⊆ cover e := by
  by_contra hn
  have hn' : ¬ s ∪ t ⊆ fringe e := fun hs => hn (hs.trans (erase_subset _ _))
  exact h (by rw [moment_formula, if_neg hn', if_neg hn, add_zero])

theorem moment_disjoint (e : Link) (σ : Bool) {s t : Mask} (hd : Disjoint s t)
    (hn : ¬ (s = ∅ ∧ t = ∅)) : moment e σ s t = 0 := by
  have hu : s ∪ t ≠ ∅ := by simpa using hn
  rw [moment_formula,symmDiff_eq_union hd]
  by_cases he : fringe e = s ∪ t
  · rw [← he, if_pos (Subset.rfl),if_pos (show fringe e ⊆ cover e from erase_subset _ _)]
    cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]
  · simp [branchMoment,hu,he]

theorem moment_first (e : Link) (σ : Bool) {s : Mask} (hn : s ≠ ∅) :
    ∑ d, drawWeight e σ d * phi e s d = 0 := by
  simpa [moment,phi] using moment_disjoint e σ (disjoint_empty_right s) (by simp [hn])

theorem moment_symm (e : Link) (σ : Bool) (s t : Mask) : moment e σ s t = moment e σ t s :=
  sum_congr rfl fun d _ => by rw [mul_comm (phi e s d)]

theorem moment_cross (e : Link) (σ : Bool) :
    moment e σ (boundary (sideA e)) (boundary (sideB e)) = sign σ / 4 := by
  have hn : ¬ cover e ⊆ fringe e := fun h => notMem_erase e _ (h (in_cover e))
  rw [moment_formula,fringe_eq]
  change (if cover e ⊆ fringe e then _ else _) + (if cover e ⊆ cover e then _ else _) = _
  rw [if_neg hn,if_pos (Subset.rfl),zero_add]
  cases σ <;> norm_num [branchMoment,fringe_nonempty,sign]

theorem moment_target (b : Corner) (e : Link) (σ : Bool) :
    moment (move b e) σ (target b (sideA e)) (target b (sideB e)) = sign σ / 4 := by
  unfold target
  rcases moved_sides b e with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,moment_cross]
  · rw [ha,hb,moment_symm,moment_cross]

end
end HG.KNRS.Tetra
