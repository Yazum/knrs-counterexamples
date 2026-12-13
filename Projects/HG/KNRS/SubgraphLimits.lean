import Projects.HG.KNRS.StepDensity
import Support.Kernels.IsolatedVertices

/-! # Simultaneous density limits including all choices of isolated vertices -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset Filter Topology KNRSKernels
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def projected (F : Type) [Field F] [Fintype F] (d : Step → Bool) : ℝ :=
  ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ β : Pattern, ∏ s, maskedFactor P ρ d f β s

theorem active_full (s : Step) : active graph s = true := by
  simp only [active,decide_eq_true_eq,edges]
  exact ⟨s,rfl⟩

theorem projected_full : projected P ρ F (active graph) = limitValue P ρ F := by
  unfold projected limitValue
  simp_rw [masked_on P ρ _ _ _ (active_full _)]

theorem missing {H : SimpleGraph Node} (h : H < graph) : ∃ s, active H s = false := by
  by_contra! he
  apply h.2
  intro x y hxy
  have hz : s(x,y) ∈ graph.edgeSet := hxy
  rw [edges] at hz
  obtain ⟨s,hs⟩ := hz
  have h' : active H s = true := Bool.eq_true_of_not_eq_false (he s)
  simp only [active,decide_eq_true_eq] at h'
  rw [hs] at h'
  exact h'

theorem projected_proper {H : SimpleGraph Node} (h : H < graph) :
    projected P ρ F (active H) = 1 := by
  unfold projected
  simp only [proper_face_sum P ρ (active H) (missing h),mul_one]
  unfold FiniteProbability.assignmentMass
  rw [← Fintype.prod_sum]
  simp only [FiniteProbability.total,prod_const_one]

variable {X : ℕ → Type} [∀ i, Fintype (X i)]
  (B : ∀ i, Half (X i))
  (ht : ∀ w : Step → PairState, Tendsto (fun i => test (B i) w) atTop (𝓝 (faceProduct w)))

include ht in
theorem subgraph_limit {H : SimpleGraph Node} (h : H ≤ graph) :
    Tendsto (fun i => finiteDensity H (mainLaw (F := F) (B i) P ρ)
      (assembled (B i) P ρ F)) atTop (𝓝 (projected P ρ F (active H))) := by
  simp_rw [density_expansion _ P ρ h]
  unfold projected
  apply tendsto_finsetSum
  intro f _
  rw [← integrated_expansion]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro u _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ (fun γ _ => ht (observed (active H) u γ))

include ht in
theorem full_limit :
    Tendsto (fun i => finiteDensity graph (mainLaw (F := F) (B i) P ρ)
      (assembled (B i) P ρ F)) atTop (𝓝 (limitValue P ρ F)) := by
  rw [← projected_full]
  exact subgraph_limit P ρ B ht le_rfl

include ht in
theorem proper_limit {H : SimpleGraph Node} (h : H < graph) :
    Tendsto (fun i => finiteDensity H (mainLaw (F := F) (B i) P ρ)
      (assembled (B i) P ρ F)) atTop (𝓝 1) := by
  simpa only [projected_proper P ρ h] using subgraph_limit (F := F) P ρ B ht h.le

include ht in
theorem proper_induced_limit {H : SimpleGraph Node} (h : H < graph)
    {S : Set Node} (hs : H.support ⊆ S) :
    Tendsto (fun i => finiteDensity (H.induce S) (mainLaw (F := F) (B i) P ρ)
      (assembled (B i) P ρ F)) atTop (𝓝 1) := by
  simp_rw [finiteDensity_induce_of_support_subset H hs]
  exact proper_limit P ρ B ht h

end
end HG.KNRS.Tetra.Family
