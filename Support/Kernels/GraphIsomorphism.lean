import Support.Kernels.FiniteKernels
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Graph isomorphisms and finite kernel density

Both the assignment mass and the undirected edge product are unchanged by
reindexing vertices through a graph isomorphism. Empty vertex and edge sets
are included throughout.
-/

open scoped BigOperators Classical

namespace KNRSKernels

open SimpleGraph

variable {V W Ω : Type*}

/-- Product assignment mass is invariant under any equivalence of finite vertex types. -/
theorem FiniteProbability.assignmentMass_comp_equiv
    [Fintype Ω] [Fintype V] [Fintype W]
    (μ : FiniteProbability Ω) (e : V ≃ W) (x : W → Ω) :
    μ.assignmentMass (x ∘ e) = μ.assignmentMass x :=
  Equiv.prod_comp e (fun w => μ.weight (x w))

/-- A graph isomorphism reindexes the undirected edge product exactly. -/
theorem edgeProduct_graphIso [Fintype V] [Fintype W]
    {F : SimpleGraph V} {G : SimpleGraph W} (e : F ≃g G)
    (K : SymmetricKernel Ω) (x : W → Ω) :
    (∏ a ∈ F.edgeFinset, K.edgeValue (x ∘ e) a) =
      ∏ a ∈ G.edgeFinset, K.edgeValue x a := by
  classical
  calc
    (∏ a ∈ F.edgeFinset, K.edgeValue (x ∘ e) a) =
        ∏ a : F.edgeSet, K.edgeValue (x ∘ e) a.val :=
      (Finset.prod_set_coe F.edgeSet).symm
    _ = ∏ a : G.edgeSet, K.edgeValue x a.val := by
      apply Fintype.prod_equiv e.mapEdgeSet
      rintro ⟨a, ha⟩
      induction a using Sym2.inductionOn with
      | hf u v => rfl
    _ = ∏ a ∈ G.edgeFinset, K.edgeValue x a :=
      Finset.prod_set_coe G.edgeSet

/-- Finite kernel density is invariant under graph isomorphisms.

No nonnegativity or Markov hypothesis on the kernel is required.
-/
theorem finiteDensity_graphIso [Fintype V] [Fintype W] [Fintype Ω]
    {F : SimpleGraph V} {G : SimpleGraph W} (e : F ≃g G)
    (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity F μ K = finiteDensity G μ K := by
  classical
  unfold finiteDensity
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr e.toEquiv.symm (Equiv.refl Ω))
  intro x
  change μ.assignmentMass x * (∏ a ∈ G.edgeFinset, K.edgeValue x a) =
    μ.assignmentMass (x ∘ e) * (∏ a ∈ F.edgeFinset, K.edgeValue (x ∘ e) a)
  have hmass := μ.assignmentMass_comp_equiv e.toEquiv x
  change μ.assignmentMass (x ∘ e) = μ.assignmentMass x at hmass
  rw [hmass, edgeProduct_graphIso e K x]

end KNRSKernels
