import Projects.HG.KNRS.DensityExpansion
import Projects.HG.KNRS.Transfer

/-! # Reduction to the one-coordinate face limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {X : A → Type} [∀ a, Fintype (X a)]
  (L : ∀ a, Half (X a))
  (ht : ∀ w, Tendsto (fun a => (L a).test w) l (𝓝 (faceProduct w)))

include ht in
theorem assembled_limit {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ) :
    Tendsto (fun a => finiteDensity graph (mainLaw (F := F) (L a) P ρ)
      (assembled (L a) P ρ F)) l (𝓝 (limitValue P ρ F)) := by
  simp_rw [density_expansion]
  unfold limitValue
  apply tendsto_finsetSum
  intro f _
  rw [← integrated_expansion]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro u _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ (fun γ _ => ht (observed u γ))

include ht in
theorem kernel_of_half_limit [l.NeBot] : StrictKernel graph := by
  obtain ⟨p,hp,P,ρ,hρ,hn⟩ := exists_negative_limit
  have hh := assembled_limit (F := ZMod p) L ht P ρ
  obtain ⟨a,ha⟩ := (hh.eventually (gt_mem_nhds hn)).exists
  exact (assembled_normalized (F := ZMod p) (L a) P ρ hρ.le).strict ha

end
end HG.KNRS.Tetra
