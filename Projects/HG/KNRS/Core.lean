import Projects.HG.KNRS.EvenSplit
import Projects.HG.KNRS.DoublePaths
import Projects.HG.KNRS.RankSparse

/-! # A topological tetrahedron and its complementary edges in a finite graph -/

namespace HG.KNRS.Tetra
open SimpleGraph Ends Finset
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V}

structure Core (R : SimpleGraph V) where
  r : Link → ℕ
  j : Vert Corner r ↪ V
  adj : ∀ s, R.Adj (j ((Family.frame.split r).a s)) (j ((Family.frame.split r).b s))

namespace Core
variable (C : Core R)

def covered (s : Part C.r) : Sym2 V := Sym2.map C.j ((Family.frame.split C.r).pair s)

theorem covered_inj : Function.Injective C.covered :=
  (Sym2.map.injective C.j.injective).comp (Family.frame_simple.split C.r).unique

abbrev Extra := {z : R.edgeSet // z.val ∉ Set.range C.covered}
abbrev Labels := Part C.r ⊕ C.Extra

def indexed : Ends V C.Labels where
  a := Sum.elim (C.j ∘ (Family.frame.split C.r).a) (fun e => (listing R).a e.val)
  b := Sum.elim (C.j ∘ (Family.frame.split C.r).b) (fun e => (listing R).b e.val)

theorem pair_left (s : Part C.r) : C.indexed.pair (.inl s) = C.covered s := rfl
theorem pair_right (e : C.Extra) : C.indexed.pair (.inr e) = e.val.val :=
  listing_pair R e.val

theorem indexed_adj (s : C.Labels) : R.Adj (C.indexed.a s) (C.indexed.b s) := by
  rcases s with s|e
  · exact C.adj s
  · exact (listed R).adj e.val

theorem presents : C.indexed.Presents R := by
  refine ⟨⟨fun s => (C.indexed_adj s).ne,?_⟩,?_⟩
  · rintro (s|e) (t|f) he
    · exact congrArg Sum.inl (C.covered_inj he)
    · exact (f.property ⟨s,he.trans (C.pair_right f)⟩).elim
    · exact (e.property ⟨t,he.symm.trans (C.pair_right e)⟩).elim
    · rw [pair_right,pair_right] at he
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext he))
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact C.indexed_adj i
  · intro hz
    by_cases he : z ∈ Set.range C.covered
    · obtain ⟨i,rfl⟩ := he
      exact ⟨.inl i,rfl⟩
    exact ⟨.inr ⟨⟨z,hz⟩,he⟩,C.pair_right _⟩

end Core
end
end HG.KNRS.Tetra
