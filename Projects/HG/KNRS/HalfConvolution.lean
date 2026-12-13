import Projects.HG.KNRS.HalfSpectrum

/-! # Evenness and convolution of the two half densities -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]
open FiniteProbability

namespace Phase
variable (φ : Phase K) (n : ℕ)

theorem even (σ : Bool) (x y : Spatial (Sym K V)) :
    transition (φ.law n σ) x y = transition (φ.law n σ) y x := by
  apply Complex.ofReal_injective
  rw [transition_fourier,transition_fourier]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro B
  rw [Equiv.neg_apply, neg_neg, law_coef, law_coef, rk_neg, mul_comm (y (-B))]

theorem convolution (σ τ : Bool) (x y : Spatial (Sym K V)) :
    ((∑ z, uniform.weight z * (transition (φ.law n σ) x z *
      transition (φ.law n τ) z y) : ℝ) : ℂ) =
    ∑ B : Sym K V, (((sign σ * sign τ) ^ rk B *
      ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk B) : ℝ) : ℂ) * (x B * y (-B)) := by
  simp_rw [φ.even n τ _ y]
  rw [← overlap,overlap_fourier]
  apply sum_congr rfl
  intro B _
  exact congrArg (fun r => r * (x B * y (-B)))
    (φ.spectrum_rank n (some σ, some τ) B)

theorem overlap_unique (σ τ σ' τ' : Bool) (he : sign σ * sign τ = sign σ' * sign τ')
    (x y : Spatial (Sym K V)) :
    overlap uniform (transition (φ.law n σ)) (transition (φ.law n τ)) x y =
    overlap uniform (transition (φ.law n σ')) (transition (φ.law n τ')) x y := by
  apply Complex.ofReal_injective
  rw [overlap_fourier,overlap_fourier]
  apply sum_congr rfl
  intro B _
  change spectrum (φ.law n) (some σ,some τ) B * _ =
    spectrum (φ.law n) (some σ',some τ') B * _
  simp only [spectrum_rank,pairSignal,signal,he]

end Phase
end
end HG.KNRS.Tetra
