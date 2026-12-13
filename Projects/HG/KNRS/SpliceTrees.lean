import Projects.HG.KNRS.Within
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Two trees joined by an edge -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {u : V} {w : W}

def splice (G : SimpleGraph V) (H : SimpleGraph W) (u : V) (w : W) :=
  G.sum H ⊔ SimpleGraph.edge (.inl u) (.inr w)

theorem edge_bound [Finite V] [Finite W] :
    (splice G H u w).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard + 1 := by
  let f := Sym2.map (Sum.inl : V → V ⊕ W)
  let g := Sym2.map (Sum.inr : W → V ⊕ W)
  have hu : (G.sum H).edgeSet ⊆ f '' G.edgeSet ∪ g '' H.edgeSet := by
    rintro ⟨a,c⟩ ha
    rcases a with a|b <;> rcases c with c|d
    · exact Or.inl ⟨s(a,c),ha,rfl⟩
    · change (G.sum H).Adj (.inl a) (.inr d) at ha
      simp at ha
    · change (G.sum H).Adj (.inr b) (.inl c) at ha
      simp at ha
    · exact Or.inr ⟨s(b,d),ha,rfl⟩
  have h : (G.sum H).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard :=
    (Set.ncard_le_ncard hu).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_image_le (by toFinite_tac)) (Set.ncard_image_le (by toFinite_tac))))
  rw [splice,edgeSet_sup,edgeSet_edge]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add h
    ((Set.ncard_le_ncard Set.diff_subset).trans (by simp)))

theorem tree_splice [Finite V] [Finite W] (hg : G.IsTree) (hh : H.IsTree) :
    (splice G H u w).IsTree := by
  have hc : (splice G H u w).Connected := hg.connected.sum_sup_edge hh.connected
  refine isTree_iff_connected_and_card.mpr
    ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_sum,← (isTree_iff_connected_and_card.mp hg).2,
    ← (isTree_iff_connected_and_card.mp hh).2]
  have h := edge_bound (G := G) (H := H) (u := u) (w := w)
  simp only [Nat.card_coe_set_eq] at *
  omega

theorem across {A : Set (V ⊕ W)}
    (hl : JoinedIn G {i | Sum.inl i ∈ A}) (hr : JoinedIn H {j | Sum.inr j ∈ A})
    (hb : ∀ i j, Sum.inl i ∈ A → Sum.inr j ∈ A → Sum.inl u ∈ A ∧ Sum.inr w ∈ A) :
    JoinedIn (splice G H u w) A := by
  let l : G →g splice G H u w := ⟨Sum.inl,fun ha => Or.inl ha⟩
  let r : H →g splice G H u w := ⟨Sum.inr,fun ha => Or.inl ha⟩
  have ll (a b : V) (ha : Sum.inl a ∈ A) (hb : Sum.inl b ∈ A) :
      Within (splice G H u w) A (.inl a) (.inl b) :=
    (joined_iff.mp hl a ha b hb).map l (fun _ he => he)
  have rr (a b : W) (ha : Sum.inr a ∈ A) (hb : Sum.inr b ∈ A) :
      Within (splice G H u w) A (.inr a) (.inr b) :=
    (joined_iff.mp hr a ha b hb).map r (fun _ he => he)
  have lr (a : V) (b : W) (ha : Sum.inl a ∈ A) (hc : Sum.inr b ∈ A) :
      Within (splice G H u w) A (.inl a) (.inr b) := by
    obtain ⟨hu,hw⟩ := hb a b ha hc
    exact ((ll _ _ ha hu).trans (Within.edge hu hw (by simp [splice,SimpleGraph.edge]))).trans
      (rr _ _ hw hc)
  apply joined_iff.mpr
  rintro (a|a) ha (b|b) hc
  · exact ll a b ha hc
  · exact lr a b ha hc
  · exact (lr b a hc ha).symm
  · exact rr a b ha hc

end
end HG.KNRS.Width
