import Projects.HG.KNRS.Flatten

/-! # The graph isomorphism behind repeated subdivision -/

namespace HG.KNRS.Ends
open SimpleGraph
variable {V E : Type} (A : Ends V E) (r d t : E → ℕ)

variable {r d t} [Fintype V] [Fintype E]

theorem flatten_bij (ht : ProductLengths r d t) :
    Function.Bijective (A.flatten r d t) :=
  (Fintype.bijective_iff_surjective_and_card _).mpr ⟨A.flatten_surj ht, twice_card ht⟩

theorem flatten_range (ht : ProductLengths r d t) (z : Sym2 (Twice (V := V) r d)) :
    Sym2.map (A.flatten r d t) z ∈ Set.range (A.split t).pair ↔
      z ∈ Set.range ((A.split r).split (repeatOn r d)).pair := by
  constructor
  · rintro ⟨⟨e,k⟩,hk⟩
    obtain ⟨i,j,h⟩ := unpack ht e k
    exact ⟨⟨⟨e,i⟩,j⟩,Sym2.map.injective (A.flatten_bij ht).1
      ((A.flatten_pair ht e i j k h).trans hk)⟩
  · rintro ⟨⟨⟨e,i⟩,j⟩,rfl⟩
    exact ⟨⟨e,⟨_,pack ht e i j⟩⟩,(A.flatten_pair ht e i j _ rfl).symm⟩

noncomputable def flattenIso (ht : ProductLengths r d t) :
    ((A.split r).split (repeatOn r d)).graph ≃g (A.split t).graph where
  toEquiv := Equiv.ofBijective _ (A.flatten_bij ht)
  map_rel_iff' := by
    intro u v
    change (A.split t).graph.Adj (A.flatten r d t u) (A.flatten r d t v) ↔
      ((A.split r).split (repeatOn r d)).graph.Adj u v
    rw [graph,graph,fromEdgeSet_adj,fromEdgeSet_adj,← Sym2.map_mk,A.flatten_range ht,
      (A.flatten_bij ht).1.ne_iff]

end HG.KNRS.Ends
