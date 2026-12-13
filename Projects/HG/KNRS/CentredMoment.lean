import Projects.HG.KNRS.GramSequence
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! # The full centred moment of the witness sequence -/

namespace HG.KNRS
open Finset SimpleGraph KNRSKernels Filter Topology
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

def Factor.centred (A : Factor) (H : SimpleGraph V) : ℝ :=
  ∑ x, A.μ.assignmentMass x * ∏ e ∈ H.edgeFinset, (A.P.edgeValue x e - 1)

theorem Factor.centred_eq (A : Factor) (H : SimpleGraph V) :
    A.centred H = ∑ t ∈ H.edgeFinset.powerset,
      (-1:ℝ)^t.card * A.density (H.deleteEdges ↑t) := by
  simp only [centred,prod_sub _ (fun _ => (1:ℝ)),prod_const_one,mul_one,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [density,finiteDensity,mul_sum,edgeFinset_deleteEdges]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem Factor.centred_diff (A : Factor) (H : SimpleGraph V)
    (he : H.edgeFinset.Nonempty) :
    A.centred H = ∑ t ∈ H.edgeFinset.powerset,
        (-1:ℝ)^t.card * (A.density (H.deleteEdges ↑t) - 1) := by
  have hz := prod_sub (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) H.edgeFinset
  simp only [sub_self,prod_const,one_pow,mul_one,zero_pow he.card_pos.ne'] at hz
  simp only [mul_sub,mul_one,sum_sub_distrib,← hz,sub_zero,centred_eq]

theorem delete_lt {H : SimpleGraph V} {t : Finset (Sym2 V)} (ht : t ⊆ H.edgeFinset)
    (hne : t ≠ ∅) : H.deleteEdges ↑t < H := by
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  refine ⟨H.deleteEdges_le _,fun h => ?_⟩
  have hh := edgeSet_mono h (mem_edgeFinset.mp (ht he))
  rw [edgeSet_deleteEdges] at hh
  exact hh.2 he

theorem centred_limit {A : ℕ → Factor} {η : ℝ} {H : SimpleGraph V}
    (he : H.edgeFinset.Nonempty)
    (hf : Tendsto (fun i => (A i).density H) atTop (𝓝 (1-η)))
    (hp : ∀ G : SimpleGraph V, G < H → Tendsto (fun i => (A i).density G) atTop (𝓝 1)) :
    Tendsto (fun i => (A i).centred H) atTop (𝓝 (-η)) := by
  simp_rw [Factor.centred_diff _ H he]
  have ht : ∑ t ∈ H.edgeFinset.powerset, (if t = ∅ then -η else 0) = -η := by simp
  rw [← ht]
  apply tendsto_finsetSum
  intro t h
  by_cases hn : t = ∅
  · subst t
    simpa [sub_right_comm] using hf.sub_const 1
  · rw [if_neg hn]
    have hw := hp _ (delete_lt (mem_powerset.mp h) hn)
    simpa only [sub_self,mul_zero] using (hw.sub_const 1).const_mul ((-1:ℝ)^t.card)

namespace Tetra.Family
variable [cfg : Layout]

theorem DensityLimits.centred {A : ℕ → Factor} {η : ℝ} (h : DensityLimits A η) :
    Tendsto (fun i => (A i).centred graph) atTop (𝓝 (-η)) := by
  apply centred_limit _ h.2.1 h.2.2.1
  exact ⟨edge (firstStep 0),mem_edgeFinset.mpr (by rw [edges]; exact ⟨_,rfl⟩)⟩

end Tetra.Family
end
end HG.KNRS
