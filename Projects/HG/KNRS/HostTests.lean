import Projects.HG.KNRS.EdgeTests

/-! # Finite host tests as uniform kernel inequalities -/

namespace HG.KNRS
open KNRSKernels KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] (H : SimpleGraph V) (G : SimpleGraph U)

def adjKernel : SymmetricKernel U where
  val := adj G
  symm x y := by simp only [adj, SimpleGraph.adj_comm]

omit [Fintype U] in
theorem adjKernel_nonneg (x y : U) : 0 ≤ adjKernel G x y := by
  change 0 ≤ adj G x y
  unfold adj
  split <;> norm_num

omit [Fintype U] in
theorem adj_product (f : V → U) :
    (∏ e ∈ H.edgeFinset, (adjKernel G).edgeValue f e) =
      if (∀ u v, H.Adj u v → G.Adj (f u) (f v)) then 1 else 0 := by
  split
  next hf =>
    apply prod_eq_one
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact if_pos (hf u v (SimpleGraph.mem_edgeFinset.mp he))
  next hf =>
    push Not at hf
    obtain ⟨u,v,hu,hv⟩ := hf
    exact prod_eq_zero (SimpleGraph.mem_edgeFinset.mpr (show s(u,v) ∈ H.edgeSet from hu))
      (show adj G (f u) (f v) = 0 from if_neg hv)

variable [Nonempty U]

theorem adj_density :
    finiteDensity H FiniteProbability.uniform (adjKernel G) = homDensity H G := by
  rw [homDensity,homCount_eq_sum]
  simp only [finiteDensity,adj_product,FiniteProbability.assignmentMass,
    FiniteProbability.uniform_weight,prod_const,card_univ,Nat.card_eq_fintype_card,
    ← mul_sum,inv_pow,div_eq_mul_inv]
  rw [mul_comm]

theorem adj_mean :
    FiniteProbability.uniform.mean (adjKernel G) = homDensity singleEdge G := by
  have he : ∑ x, ∑ y, adj G x y = 2 * (G.edgeSet.ncard : ℝ) := by
    simp only [adj_row,Set.ncard_eq_toFinset_card',Set.toFinset_card,← Nat.cast_sum]
    simp only [SimpleGraph.card_neighborSet_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
    simp [SimpleGraph.edgeFinset]
  rw [singleEdge_density, ← he]
  simp only [FiniteProbability.mean,FiniteProbability.uniform_weight,adjKernel,← mul_sum]
  ring

theorem sidorenko_of_kernels (h : ∀ (X : Type) [Fintype X] (μ : FiniteProbability X)
    (K : SymmetricKernel X), (∀ x y, 0 ≤ K x y) →
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K) : Sidorenko H := by
  intro X fi ne W
  rw [← adj_mean,← adj_density]
  exact h X _ _ (adjKernel_nonneg W)

end
end HG.KNRS
