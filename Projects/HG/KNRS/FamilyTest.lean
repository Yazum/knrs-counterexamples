import Projects.HG.KNRS.FamilyFlow
import Projects.HG.KNRS.HalfSpectrum

/-! # Fourier inversion and the weighted rank sum for the full range of lengths -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open KNRSKernels FiniteProbability
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (B : Half X)

def sampleProduct (w : Step → PairState) (x : Node → X) :=
  ∏ s : Step, B.joint (w s) (x (src s)) (x (dst s))

def test (w : Step → PairState) :=
  ∑ x : Node → X, B.μ.assignmentMass x * sampleProduct B w x

theorem coordinate_test (w : Link → Step → PairState) :
    (∑ x : Node → Link → X, B.coords.assignmentMass x *
      ∏ γ, sampleProduct B (w γ) (fun v => x v γ)) = ∏ γ, test B (w γ) := by
  unfold test
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Node) (_ : Link) => X))
  intro x
  rw [prod_mul_distrib]
  change _ = (∏ γ, B.μ.assignmentMass (fun v => x v γ)) *
    ∏ γ, sampleProduct B (w γ) (fun v => x v γ)
  have he : B.coords.assignmentMass x = ∏ γ, B.μ.assignmentMass (fun v => x v γ) := by
    simp only [FiniteProbability.assignmentMass,Half.coords_weight]
    exact prod_comm
  rw [he]

variable {M : Type} [AddCommGroup M] [Fintype M]
variable (μ : Bool → Law M) (w : Step → PairState)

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
    (test (walkHalf μ) w : ℂ) = ∑ a : Step → M,
      if Conserved a then ∏ s, spectrum μ (w s) (a s) else 0 := by
  rw [test,Complex.ofReal_sum]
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
    (test (walkHalf μ) w : ℂ) =
      ∑ p : Potentials M, ∏ s : Step, spectrum μ (w s) (oriented p s.1) := by
  rw [test_frequency_sum,flow_sum (fun a => ∏ s, spectrum μ (w s) (a s))]
  rfl

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
variable (φ : Phase K)

theorem test_rank (n : ℕ) (w : Step → PairState) :
    test (walkHalf (φ.law (V := V) n)) w =
      ∑ p : Potentials (Sym K V), ∏ s : Step,
        pairSignal (w s) ^ rk (oriented p s.1) *
          ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk (oriented p s.1)) := by
  apply Complex.ofReal_injective
  rw [test_pinned,Complex.ofReal_sum]
  simp only [Phase.spectrum_rank,Complex.ofReal_prod]

end
end HG.KNRS.Tetra.Family
