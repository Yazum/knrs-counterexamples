import Projects.HG.KNRS.StrongTransfer
import Projects.HG.KNRS.EdgeTests

/-! # All consequences of a single strict Gram witness -/

namespace HG.KNRS
open KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ ρ : ℝ}

open KNRSKernels

def StrictGram (H : SimpleGraph V) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (μ : FiniteProbability X)
    (ν : FiniteProbability Y) (B : X → Y → ℝ), (∀ x, 0 < μ.weight x) ∧
    (∀ y, 0 < ν.weight y) ∧ BiMarkov μ ν B ∧ finiteDensity H μ (gram ν B) < 1

theorem StrictGram.strict_kernel (h : StrictGram H) : StrictKernel H := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hb,hs⟩ := h
  exact hb.strict_kernel hs

theorem StrictGram.transfer (h : StrictGram H) :
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit H p ∧ StrongWitnesses H p ε ∧ ¬Sidorenko H := by
  obtain ⟨p,ε,hp,he,hg,hs⟩ := h.strict_kernel.strong_transfer
  exact ⟨p,ε,hp,he,hg,hs,(show Counterexample H from ⟨p,ε,hp,he,hs.weak⟩).not_sidorenko⟩

theorem StrictGram.failures (h : StrictGram H) :
    ¬Bound H false ∧ ¬Bound H true ∧ ¬Sidorenko H ∧ ¬DNNBound H := by
  have c := h.strict_kernel.counterexample
  exact ⟨c.refutes false,c.refutes true,c.not_sidorenko,h.strict_kernel.not_dnn⟩

end
end HG.KNRS
