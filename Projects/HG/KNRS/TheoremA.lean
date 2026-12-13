import Projects.HG.KNRS.OddFields
import Projects.HG.KNRS.GramTransfer

/-! # Theorem A of Counterexamples to the KNRS Conjecture (13 December 2026)

The graph is the fixed, unweighted subdivision H(3,4,5) of the tetrahedron.
The same p and the same strict deficit work at every scale and order cutoff.
-/

namespace HG.KNRS.Tetra
open KNRSCounts

theorem theoremA :
    Fintype.card Node = 22 ∧ graph.edgeSet.ncard = 24 ∧ graph.IsBipartite ∧
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit graph p ∧
      ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
        ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
          N < Fintype.card U ∧
          (∀ S : Set U, δ * Fintype.card U ≤ S.ncard →
            p * (S.ncard : ℝ)^2 ≤ 2 * ((G.induce S).edgeSet.ncard : ℝ)) ∧
          (∀ x, ((G.neighborSet x).ncard : ℝ) ∈
            Set.Icc ((p-δ)*Fintype.card U) ((p+δ)*Fintype.card U)) ∧
          homDensity graph G < p^24 - ε := by
  obtain ⟨p,ε,hp,hε,hg,hw⟩ := strict_kernel.strong_transfer
  refine ⟨order,size,bipartite,p,ε,hp,hε,hg,?_⟩
  unfold StrongWitnesses at hw
  rw [size] at hw
  exact hw

theorem simultaneous_failure : ¬Bound graph false ∧ ¬Bound graph true ∧
    ¬Sidorenko graph ∧ ¬DNNBound graph := by
  have h := strict_kernel.counterexample
  exact ⟨h.refutes false,h.refutes true,h.not_sidorenko,strict_kernel.not_dnn⟩

theorem refutes_KNRS_and_regular_KNRS : ¬OrdinaryConjecture ∧ ¬RegularConjecture :=
  strict_kernel.refutes_both

end HG.KNRS.Tetra
