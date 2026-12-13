import Projects.HG.KNRS.DensityExpansion
import Projects.HG.KNRS.CharacterBalance

/-! # The exact pinned frequency sum for all choices of the two half laws -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

variable (μ : Bool → Law M) (w : Step → PairState)

def spectrum (d : PairState) (m : M) : ℂ :=
  coef (walkLaw μ d.1) m * coef (walkLaw μ d.2) (-m)

theorem walk_product (x : Node → Spatial M) :
    (sampleProduct (walkHalf μ) w x : ℂ) =
      ∑ a : Step → M, (∏ s, spectrum μ (w s) (a s)) *
        ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
  simp only [sampleProduct,Complex.ofReal_prod,Half.joint,walkHalf,overlap_fourier]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  rfl

theorem test_frequency_sum :
    ((walkHalf μ).test w : ℂ) = ∑ a : Step → M,
      if Conserved a then ∏ s, spectrum μ (w s) (a s) else 0 := by
  rw [Half.test,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,walk_product,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∏ s, spectrum μ (w s) (a s)) * ∑ x : Node → Spatial M,
        (uniform.assignmentMass x : ℂ) * ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      exact mul_left_comm _ _ _
    _ = _ := by rw [average_nodes]; split <;> simp

theorem test_pinned :
    ((walkHalf μ).test w : ℂ) =
      ∑ p : Potentials M, ∏ s : Step, spectrum μ (w s) (oriented p s.1) := by
  rw [test_frequency_sum,flow_sum (fun a => ∏ s, spectrum μ (w s) (a s))]
  rfl

end
end HG.KNRS.Tetra
