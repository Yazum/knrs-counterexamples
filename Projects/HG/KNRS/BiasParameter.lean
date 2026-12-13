import Projects.HG.KNRS.Activation

/-! # Lemma 6.1 for an arbitrary bias parameter -/

namespace HG.KNRS.Tetra.Biased
open Finset
open scoped symmDiff Classical
noncomputable section
variable (θ : ℝ) (e : Link) (σ τ : Bool) (s t : Mask)

/-- Sample all six signs and ignore the ones outside the chosen support. -/
def weight (d : Draw) :=
  (1 + sign d.1 * sign σ * θ * walsh (fringe e) d.2) / (2 * Fintype.card Signs)

theorem positive (h : θ ∈ Set.Ioo (0:ℝ) 1) (d : Draw) : 0 < weight θ e σ d := by
  apply div_pos _ (mul_pos (by norm_num) signs_pos)
  have he : |sign d.1 * sign σ * θ * walsh (fringe e) d.2| = θ := by
    simp [abs_mul,sign_abs,walsh_abs,abs_of_pos h.1]
  linarith [h.2,(abs_le.mp he.le).1]

theorem interpolate (d : Draw) :
    weight θ e σ d = (1/2+θ) * drawWeight e σ d + (1/2-θ) * drawWeight e (!σ) d := by
  cases σ <;> simp [weight,drawWeight,bias,sign] <;> split_ifs <;> ring

theorem total : ∑ d, weight θ e σ d = 1 := by
  simp only [interpolate,sum_add_distrib,← mul_sum,draw_total]
  ring

theorem branch (b : Bool) : ∑ ξ, weight θ e σ (b,ξ) = 1/2 := by
  have h (v : Bool) : ∑ ξ, drawWeight e v (b,ξ) = 1/2 := by
    simpa [walsh,branchMoment,fringe_nonempty] using branch_sum e v b ∅
  simp only [interpolate,sum_add_distrib,← mul_sum,h]
  ring

def entry := ∑ d, weight θ e σ d * (phi e s d * phi e t d)

theorem affine :
    entry θ e σ s t = (1/2+θ) * moment e σ s t + (1/2-θ) * moment e (!σ) s t := by
  simp only [entry,interpolate,add_mul,mul_assoc,sum_add_distrib,← mul_sum,moment]

theorem first (h : s ≠ ∅) : ∑ d, weight θ e σ d * phi e s d = 0 := by
  simp only [interpolate,add_mul,mul_assoc,sum_add_distrib,← mul_sum,moment_first e _ h,
    mul_zero,add_zero]

theorem empty : entry θ e σ ∅ ∅ = 1 := by simp [entry,phi,total]

theorem disjoint (hd : Disjoint s t) (hn : ¬ (s = ∅ ∧ t = ∅)) : entry θ e σ s t = 0 := by
  simp [affine,moment_disjoint _ _ hd hn]

theorem support (h : entry θ e σ s t ≠ 0) : s ∪ t ⊆ cover e := by
  by_contra hn
  have he (v : Bool) : moment e v s t = 0 := not_ne_iff.mp (mt moment_support hn)
  exact h (by simp [affine,he])

theorem cross : entry θ e σ (boundary (sideA e)) (boundary (sideB e)) = sign σ * θ / 2 := by
  rw [affine,moment_cross,moment_cross]
  cases σ <;> simp [sign] <;> ring

theorem parity :
    entry θ e (!σ) s t = if s ∆ t = ∅ then entry θ e σ s t else -entry θ e σ s t := by
  have hm (v : Bool) : moment e (!v) s t =
      if s ∆ t = ∅ then moment e v s t else -moment e v s t := by
    rw [moment_formula,moment_formula]
    by_cases he : s ∆ t = ∅
    · simp [he,branchMoment,fringe_nonempty]
    cases v <;> simp [branchMoment,he,sign] <;> split_ifs <;> norm_num
  rw [affine,hm σ,hm (!σ),affine]
  split <;> ring

def paired := entry θ e σ s t * entry θ e τ s t

theorem flip : paired θ e (!σ) (!τ) s t = paired θ e σ τ s t := by
  rw [paired,parity,parity,paired]
  split <;> ring

theorem prescribed :
    paired θ e σ τ (boundary (sideA e)) (boundary (sideB e)) =
      sign σ * sign τ * (θ^2/4) := by
  rw [paired,cross,cross]
  ring

end
end HG.KNRS.Tetra.Biased
