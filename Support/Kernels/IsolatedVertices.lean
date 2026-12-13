import Support.Kernels.FiniteKernels
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Prod

/-!
# Removing isolated vertices

Restricting to any vertex set containing the graph support preserves the
finite weighted kernel density. All probability weights, including zero,
and all finite simple graphs, including the empty graph, are allowed.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {V Ω : Type*}

namespace FiniteProbability

variable [Fintype V] [Fintype Ω]

/-- Product mass splits over a vertex subset and its complement. -/
theorem assignmentMass_subtype_mul_compl (μ : FiniteProbability Ω)
    (s : Set V) (x : V → Ω) :
    μ.assignmentMass (fun v : s => x v.val) *
      μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val) = μ.assignmentMass x :=
  Fintype.prod_subtype_mul_prod_subtype (· ∈ s) (fun v => μ.weight (x v))

/-- Summing coordinates outside a specified vertex subset contributes mass one. -/
theorem sum_assignmentMass_restrict (μ : FiniteProbability Ω)
    (s : Set V) (f : (s → Ω) → ℝ) :
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
      ∑ y : s → Ω, μ.assignmentMass y * f y := by
  classical
  calc
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
        ∑ p : (s → Ω) × ((sᶜ : Set V) → Ω),
          (μ.assignmentMass p.1 * f p.1) * μ.assignmentMass p.2 := by
      apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Ω))
      intro x
      change μ.assignmentMass x * f (fun v : s => x v.val) =
        (μ.assignmentMass (fun v : s => x v.val) * f (fun v : s => x v.val)) *
          μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val)
      rw [← μ.assignmentMass_subtype_mul_compl s x]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hsum : (∑ y : (sᶜ : Set V) → Ω, μ.assignmentMass y) = 1 := by
        convert! (μ.sum_assignmentMass (V := (sᶜ : Set V))) using 1
        apply Finset.sum_congr (by ext y; simp)
        intro y _
        rfl
      simp only [← Finset.mul_sum, hsum, mul_one]

end FiniteProbability

/-- The edge product is unchanged by restricting assignments to a set containing the support. -/
theorem edgeProduct_induce_of_support_subset [Fintype V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (K : SymmetricKernel Ω) (x : V → Ω) :
    (∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e) =
      ∏ e ∈ H.edgeFinset, K.edgeValue x e := by
  classical
  rw [← SimpleGraph.map_edgeFinset_induce_of_support_subset hs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Removing any isolated vertices leaves the finite kernel density unchanged. -/
theorem finiteDensity_induce_of_support_subset [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce s) μ K = finiteDensity H μ K := by
  classical
  calc
    finiteDensity (H.induce s) μ K =
        ∑ x : V → Ω, μ.assignmentMass x *
          ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e := by
      unfold finiteDensity
      calc
        _ = ∑ y : s → Ω, μ.assignmentMass y *
            ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e := by
          apply Finset.sum_congr (by ext y; simp)
          intro y _
          rfl
        _ = _ :=
          (μ.sum_assignmentMass_restrict s
            (fun y => ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e)).symm
    _ = finiteDensity H μ K := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      rw [edgeProduct_induce_of_support_subset H hs K x]

/-- Deleting all isolated vertices preserves finite kernel density, including for an empty graph. -/
theorem finiteDensity_induce_support [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce H.support) μ K = finiteDensity H μ K := by
  refine Eq.trans ?_ (finiteDensity_induce_of_support_subset H Set.Subset.rfl μ K)
  exact congrArg (fun i : Fintype H.support =>
    @finiteDensity Ω H.support _ i (H.induce H.support) μ K) (Subsingleton.elim _ _)

/-- Restricting to a vertex set containing the support preserves the number of edges. -/
theorem ncard_edges_induce_of_support_subset [Finite V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s) :
    (H.induce s).edgeSet.ncard = H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
    (SimpleGraph.card_edgeFinset_induce_of_support_subset hs)

/-- Deleting all isolated vertices preserves the number of edges. -/
theorem ncard_edges_induce_support [Finite V] (H : SimpleGraph V) :
    (H.induce H.support).edgeSet.ncard = H.edgeSet.ncard :=
  ncard_edges_induce_of_support_subset H Set.Subset.rfl

/-- Each vertex in the graph support accounts for at least one in the degree sum. -/
theorem ncard_support_le_twice_ncard_edges [Finite V] (H : SimpleGraph V) :
    H.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  calc
    H.support.ncard = ∑ _v ∈ H.support.toFinset, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    _ ≤ ∑ v ∈ H.support.toFinset, H.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (H.degree_pos_iff_mem_support v).mpr (Set.mem_toFinset.mp hv)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_support_eq_twice_card_edges
    _ = 2 * H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      rfl

/-- The induced graph on the support has at most twice as many vertices as the original has edges. -/
theorem card_vertices_induce_support_le [Fintype V] (H : SimpleGraph V) :
    Fintype.card H.support ≤ 2 * H.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_support_le_twice_ncard_edges H

end KNRSKernels
