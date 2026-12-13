import Projects.HG.KNRS.Within

/-! # Small vertex separators and the boundary of a component -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {L D : Set V}

structure Split (R : SimpleGraph V) (S L T : Set V) : Prop where
  cover : L ∪ T = S
  left : (L \ T).Nonempty
  right : (T \ L).Nonempty
  apart : ∀ x ∈ L \ T, ∀ y ∈ T \ L, ¬R.Adj x y

theorem Split.swap (h : Split R S L T) : Split R S T L :=
  ⟨(Set.union_comm T L).trans h.cover,h.right,h.left,
    fun _ hx _ hy ha => h.apart _ hy _ hx ha.symm⟩

theorem Split.sub (h : Split R S L T) : L ⊂ S := by
  obtain ⟨v,hv,hv'⟩ := h.right
  rw [← h.cover]
  exact ⟨Set.subset_union_left,fun h' => hv' (h' (Or.inr hv))⟩

def border (R : SimpleGraph V) (S D : Set V) :=
  {y | y ∈ S ∧ y ∉ D ∧ ∃ x ∈ D, R.Adj x y}

theorem boundary (hd : D ⊆ S) (hne : D.Nonempty)
    (hx : x ∈ S) (ho : x ∉ D) (hb : x ∉ border R S D) :
    Split R S (S \ D) (D ∪ border R S D) ∧ (S \ D) ∩ (D ∪ border R S D) = border R S D := by
  have h : ∀ y ∈ border R S D, y ∈ S \ D := fun _ hy => ⟨hy.1,hy.2.1⟩
  refine ⟨⟨?_,⟨x,⟨hx,ho⟩,fun g => g.elim ho hb⟩,?_,?_⟩,?_⟩
  · ext y
    exact ⟨fun hy => hy.elim And.left (fun g => g.elim (fun h' => hd h')
      (fun h' => (h _ h').1)),fun hy => (em (y ∈ D)).elim
        (fun g => Or.inr (Or.inl g)) (fun g => Or.inl ⟨hy,g⟩)⟩
  · obtain ⟨w,hw⟩ := hne
    exact ⟨w,Or.inl hw,fun g => g.2 hw⟩
  · intro u hu v hv ha
    have hv' : v ∈ D := hv.1.resolve_right (fun hvb => hv.2 (h v hvb))
    exact hu.2 (Or.inr ⟨hu.1.1,hu.1.2,v,hv',ha.symm⟩)
  · exact Set.Subset.antisymm (fun _ hy => hy.2.resolve_left hy.1.2)
      (fun _ hy => ⟨h _ hy,Or.inr hy⟩)

theorem border_region :
    border R S (region R (S \ U) x) ⊆ U := by
  rintro v ⟨hv,hv',w,hw,ha⟩
  exact Classical.byContradiction fun hn => hv' (region_closed hw ⟨hv,hn⟩ ha)

def Uncut (R : SimpleGraph V) (S : Set V) :=
  ∀ L T, Split R S L T → 2 < (L ∩ T).ncard

theorem Uncut.large (h : Uncut R S) (hd : D ⊆ S) (hne : D.Nonempty)
    (hx : x ∈ S) (ho : x ∉ D) (hb : x ∉ border R S D) :
    2 < (border R S D).ncard := by
  obtain ⟨hs,he⟩ := boundary hd hne hx ho hb
  exact he ▸ h _ _ hs

variable [Finite V]

theorem Uncut.after_delete (h : Uncut R S) (hu : U.ncard ≤ 2) : JoinedIn R (S \ U) := by
  apply joined_iff.mpr
  intro a ha b hb
  by_contra hn
  have hi : region R (S \ U) a ⊆ S := fun _ hw => (region_subset hw).1
  exact (h.large hi ⟨a,Within.refl ha⟩ hb.1 hn (fun g => hb.2 (border_region g))).not_ge
    ((Set.ncard_le_ncard border_region).trans hu)

theorem Uncut.neighbours (h : Uncut R S) (hs : 3 < S.ncard) (hx : x ∈ S) :
    2 < (border R S {x}).ncard := by
  by_contra! hl
  have hi : S ⊆ insert x (border R S {x}) := by
    intro y hy
    by_cases he : y = x
    · exact Or.inl he
    refine Or.inr (Classical.byContradiction fun hb => ?_)
    exact (h.large (Set.singleton_subset_iff.mpr hx) ⟨x,rfl⟩ hy he hb).not_ge hl
  have : S.ncard ≤ (border R S {x}).ncard + 1 :=
    (Set.ncard_le_ncard hi).trans (Set.ncard_insert_le _ _)
  omega

end
end HG.KNRS.Width
