import Projects.HG.KNRS.Faces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two-branch law on the six signs -/

namespace HG.KNRS.Tetra
open Finset
open scoped symmDiff
noncomputable section

abbrev Signs := Link → Bool
abbrev Draw := Bool × Signs

def walsh (s : Mask) (ξ : Signs) := ∏ i ∈ s, sign (ξ i)

theorem walsh_univ (s : Mask) (ξ : Signs) :
    walsh s ξ = ∏ i, if i ∈ s then sign (ξ i) else 1 := by
  simp only [prod_ite_mem_eq,walsh]

theorem walsh_mul (s t : Mask) (ξ : Signs) :
    walsh s ξ * walsh t ξ = walsh (s ∆ t) ξ := by
  rw [walsh_univ,walsh_univ,walsh_univ,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs,ht,mem_symmDiff,← sq,sign_sq]

theorem walsh_sum (s : Mask) :
    ∑ ξ, walsh s ξ = if s = ∅ then (Fintype.card Signs : ℝ) else 0 := by
  by_cases h : s = ∅
  · simp [h,walsh]
  rw [if_neg h]
  simp_rw [walsh_univ]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if i ∈ s then sign b else 1)]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  apply prod_eq_zero (mem_univ i)
  simp [hi,sign]

theorem walsh_abs (s : Mask) (ξ : Signs) : |walsh s ξ| = 1 := by
  simp [walsh,abs_prod,sign_abs]

theorem signs_pos : (0:ℝ) < Fintype.card Signs := Nat.cast_pos.mpr Fintype.card_pos

/-- At theta = 1/2 the two signs of the modulation have densities 3/2 and 1/2. -/
def bias (e : Link) (σ b : Bool) (ξ : Signs) :=
  1 + sign b * sign σ / 2 * walsh (fringe e) ξ

def drawWeight (e : Link) (σ : Bool) (d : Draw) :=
  bias e σ d.1 d.2 / (2 * Fintype.card Signs)

theorem draw_nonneg (e : Link) (σ : Bool) (d : Draw) : 0 ≤ drawWeight e σ d := by
  apply div_nonneg _ (mul_nonneg (by norm_num) signs_pos.le)
  unfold bias
  have h : |sign d.1 * sign σ / 2 * walsh (fringe e) d.2| = 1/2 := by
    rw [abs_mul,abs_div,abs_mul,sign_abs,sign_abs,walsh_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  linarith [(abs_le.mp h.le).1]

def branchMoment (e : Link) (σ b : Bool) (s : Mask) :=
  (if s = ∅ then (1:ℝ) else 0) + if fringe e = s then sign b * sign σ / 2 else 0

theorem branch_sum (e : Link) (σ b : Bool) (s : Mask) :
    ∑ ξ, drawWeight e σ (b,ξ) * walsh s ξ = branchMoment e σ b s / 2 := by
  have hd : (Fintype.card Signs : ℝ) ≠ 0 := signs_pos.ne'
  simp only [drawWeight, div_eq_inv_mul]
  simp only [bias,add_mul,one_mul,mul_assoc,
    walsh_mul,sum_add_distrib,← mul_sum,walsh_sum,symmDiff_eq_empty,branchMoment]
  split_ifs <;> field_simp <;> ring

theorem draw_total (e : Link) (σ : Bool) : ∑ d, drawWeight e σ d = 1 := by
  have h (b : Bool) : ∑ ξ, drawWeight e σ (b,ξ) = 1/2 := by
    simpa [walsh,branchMoment,fringe_nonempty] using branch_sum e σ b ∅
  rw [Fintype.sum_prod_type,Fintype.sum_bool,h,h]
  norm_num

end
end HG.KNRS.Tetra
