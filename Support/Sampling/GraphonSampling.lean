import Support.Sampling.GraphonSamplingWeights
import Support.Sampling.RandomGraphCounting

/-! # Finite edge sampling and injective assignments -/

open scoped BigOperators Classical

namespace KNRSCounts
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonSamplingEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U V : Type*}

abbrev Bits (V : Type*) := UniformRandomGraph.EdgeCoordinate V → Bool

/-- Every sample is an ordinary unweighted simple graph. -/
def graph (b : Bits V) : SimpleGraph V :=
  (UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}

@[simp] theorem graph_edge (b : Bits V) (e : UniformRandomGraph.EdgeCoordinate V) :
    e.1 ∈ (graph b).edgeSet ↔ b e = true := by
  change e ∈ UniformRandomGraph.graphCodesEquiv V
    ((UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}) ↔ b e = true
  rw [Equiv.apply_symm_apply]
  rfl

variable [Fintype V]

variable [Fintype U]

/-- An injective vertex assignment sends different source edges to different
potential edges, including when the source has isolates or no edges. -/
def homEdgeEmbedding (H : SimpleGraph U) (f : U ↪ V) : H.edgeSet ↪ UniformRandomGraph.EdgeCoordinate V where
  toFun e := ⟨Sym2.map f e.1,
    (Sym2.isDiag_map f.injective).not.mpr (H.not_isDiag_of_mem_edgeSet e.2)⟩
  inj' _ _ h := Subtype.ext (f.sym2Map.injective (congrArg Subtype.val h))

def requiredEdges (H : SimpleGraph U) (f : U ↪ V) : Finset (UniformRandomGraph.EdgeCoordinate V) :=
  Finset.univ.map (homEdgeEmbedding H f)

omit [Fintype V] in
theorem hom_iff_all_required (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    (∀ u v, H.Adj u v → (graph b).Adj (f u) (f v)) ↔
      ∀ e ∈ requiredEdges H f, b e = true := by
  constructor
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    rcases a with ⟨a, ha⟩
    induction a using Sym2.inductionOn with
    | hf u v =>
      have ht := h u v ha
      exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), ha⟩)).mp ht
  · intro h u v huv
    have he := h (homEdgeEmbedding H f ⟨s(u, v), huv⟩)
      (Finset.mem_map.mpr ⟨⟨s(u, v), huv⟩, Finset.mem_univ _, rfl⟩)
    exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), huv⟩)).mpr he

end
end GraphonSampling
end KNRSCounts
