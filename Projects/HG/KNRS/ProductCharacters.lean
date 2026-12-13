import Projects.HG.KNRS.Waves
import Mathlib.Analysis.Normed.Ring.Finite

/-! # The spatial character basis for the six coordinates -/

namespace HG.KNRS.Tetra
open Finset KNRSKernels FiniteProbability
open scoped Classical
noncomputable section
variable {M : Type} [AddCommGroup M] [Fintype M]

def character (m : Link → M) (x : Link → Spatial M) : ℂ := ∏ γ, x γ (m γ)

theorem orthogonal (m n : M) :
    ∑ x : Spatial M, (uniform.weight x : ℂ) * (x (-m) * x n) = if m = n then 1 else 0 := by
  simp_rw [← AddChar.map_add_eq_mul,character_mean,neg_add_eq_zero]

variable (μ : Bool → Law M)

def waves : Waves (walkHalf μ).coords (Link → M) where
  χ := character
  trivial _ := by simp [character]
  unit _ _ := by simp [character,norm_prod,AddChar.norm_apply]
  orth m n := by
    simp only [Half.coords_weight,walkHalf,Complex.ofReal_prod,character,Pi.neg_apply,
      ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (x : Spatial M) =>
      (uniform.weight x : ℂ) * (x (-m i) * x (n i)))]
    simp only [orthogonal]
    split
    · rename_i h
      subst n
      simp
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem joint_fourier (d : PairState) (x y : Spatial M) :
    ((walkHalf μ).joint d x y : ℂ) =
      ∑ m, spectrum μ d m * (x m * y (-m)) :=
  overlap_fourier _ _ _ _

theorem tensor_fourier (d : Link → PairState) (x y : Link → Spatial M) :
    ((∏ γ, (walkHalf μ).joint (d γ) (x γ) (y γ) : ℝ) : ℂ) =
      ∑ m : Link → M, (∏ γ, spectrum μ (d γ) (m γ)) *
        ((waves μ).χ m x * (waves μ).χ (-m) y) := by
  rw [Complex.ofReal_prod]
  simp_rw [joint_fourier]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro m _
  rw [prod_mul_distrib,prod_mul_distrib]
  rfl

end
end HG.KNRS.Tetra
