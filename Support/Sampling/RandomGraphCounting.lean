import Support.Sampling.FiniteGraphProfiles
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Sym.Card

/-!
# Uniform finite random graphs and fixed edge prescriptions

A graph is encoded by the subset of its nondiagonal unordered pairs. Uniform
counting on these codes is the independent fair-edge model. All sample points
remain ordinary unweighted loop-free graphs.
-/

open scoped Classical BigOperators

namespace KNRSCounts
namespace UniformRandomGraph

variable {V E : Type*}

abbrev EdgeCoordinate (V : Type*) := ↥((Sym2.diagSet : Set (Sym2 V))ᶜ)

/-- The complete set of independent binary edge coordinates of a simple graph. -/
noncomputable def graphCodesEquiv (V : Type*) : SimpleGraph V ≃ Set (EdgeCoordinate V) where
  toFun G := {e | e.val ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    have h : Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet} = G.edgeSet := by
      ext e
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet}) = G
    rw [h, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv s := by
    ext e
    change e.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' s)).edgeSet ↔ e ∈ s
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨a, ha, he⟩, _⟩
      exact (Subtype.ext he) ▸ ha
    · intro he
      exact ⟨⟨e, he, rfl⟩, e.property⟩

end UniformRandomGraph
end KNRSCounts
