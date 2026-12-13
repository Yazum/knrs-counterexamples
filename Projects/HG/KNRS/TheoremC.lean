import Projects.HG.KNRS.RankSparse
import Projects.HG.KNRS.SparseCount
import Projects.HG.KNRS.CliqueDensity

/-! # Theorem C. Three separate minimum cycle ranks, without a connectedness assumption -/

namespace HG.KNRS
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {H : SimpleGraph V}

namespace Paths

theorem network_count (H : SimpleGraph V) {X : Type} [Fintype X] (μ : FiniteProbability X)
    (P : SymmetricKernel X) : count μ P (network H) = finiteDensity H μ P := by
  rw [(listed H).density]
  unfold count average
  apply sum_congr rfl
  intro f _
  rw [weight,network,Multiset.map_map]
  rfl

end Paths

theorem low_rank_positive (hb : H.IsBipartite) (hr : cycleRank H ≤ 2) :
    PositiveTest H := by
  obtain ⟨c⟩ := hb
  have hv : Paths.Valid (Paths.network H) c := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp he
    have hne := c.valid ((listed H).adj i)
    exact ⟨one_pos,iff_of_false (by decide : ¬Even (1:ℕ)) hne⟩
  intro X fx nx μ K h
  rw [← Paths.network_count]
  exact Paths.sparse_count h (Paths.rank_sparse H hr) hv

theorem low_rank_sidorenko (hb : H.IsBipartite) (hr : cycleRank H ≤ 2) : Sidorenko H :=
  (low_rank_positive hb hr).sidorenko

omit [Fintype V] in
theorem Sidorenko.knrs (h : Sidorenko H) (b : Bool) : Bound H b := by
  intro p ε hp he
  refine ⟨1,one_pos,?_⟩
  intro U fu nu G hl _
  exact (sub_le_self _ he.1.le).trans ((pow_le_pow_left₀ hp.1.le (hl.edge_lower le_rfl) _).trans
    (h U G))

def failureRanks (property : ∀ {V : Type}, SimpleGraph V → Prop) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
    H.IsBipartite ∧ cycleRank H = n ∧ ¬property H}

theorem least_three (property : ∀ {V : Type}, SimpleGraph V → Prop)
    (hl : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.IsBipartite → cycleRank G ≤ 2 → property G)
    (hf : ¬property (@Tetra.Family.graph Tetra.Family.exampleA)) :
    IsLeast (failureRanks property) 3 := by
  constructor
  · letI := Tetra.Family.exampleA
    exact ⟨Tetra.Family.Node,inferInstance,Tetra.Family.graph,Tetra.Family.two_colours ⟨6,rfl⟩,
      Tetra.Family.rank_three,hf⟩
  · rintro n ⟨U,fu,G,hb,rfl,hg⟩
    exact le_of_not_gt fun hr => hg (hl G hb (by omega))

theorem theoremC :
    IsLeast (failureRanks (fun H => Bound H false)) 3 ∧
    IsLeast (failureRanks (fun H => Bound H true)) 3 ∧
    IsLeast (failureRanks (fun H => Sidorenko H)) 3 := by
  letI := Tetra.Family.exampleA
  obtain ⟨ho,hr,hs,_⟩ := Tetra.Family.failures Tetra.Family.example_ok
  exact ⟨least_three _ (fun _ hb hr => (low_rank_sidorenko hb hr).knrs _) ho,
    least_three _ (fun _ hb hr => (low_rank_sidorenko hb hr).knrs _) hr,
    least_three _ (fun _ hb hr => low_rank_sidorenko hb hr) hs⟩

end
end HG.KNRS
