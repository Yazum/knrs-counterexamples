import Projects.HG.KNRS.Decomposition
import Projects.HG.KNRS.TheoremD

/-! # The necessary treewidth condition after Theorem D -/

namespace HG.KNRS
variable {V : Type} {R : SimpleGraph V}

/-- A tree decomposition with all bags of size at most three. -/
def TreewidthAtMostTwo (R : SimpleGraph V) := Nonempty (Width.Decomposition R Set.univ)

theorem treewidth_of_exclusion [Finite V] (h : ¬Tetra.HasK4Minor R) : TreewidthAtMostTwo R :=
  Width.decompose R Set.univ (by rintro ⟨m,_⟩; exact h ⟨m⟩)

/-- In particular, any one of the three properties on every bipartite subdivision
forces treewidth at most two. The choice of property can even vary by subdivision. -/
theorem necessary_treewidth [Fintype V] (h :
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      Subdivision R G (fun k => 1 ≤ k) → G.IsBipartite →
      Bound G false ∨ Bound G true ∨ Sidorenko G) : TreewidthAtMostTwo R :=
  treewidth_of_exclusion (necessary_minor_exclusion h)

end HG.KNRS
