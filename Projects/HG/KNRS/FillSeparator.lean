import Projects.HG.KNRS.Separator
import Projects.HG.KNRS.MinorLift

/-! # Filling the separator of a least-order split -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {L C D : Set V}

def fill (R : SimpleGraph V) (C : Set V) : SimpleGraph V where
  Adj u v := R.Adj u v ∨ u ∈ C ∧ v ∈ C ∧ u ≠ v
  symm := by
    rintro u v (h|⟨a,b,c⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨b,a,c.symm⟩
  loopless := ⟨by rintro u (h|⟨_,_,h⟩); exact h.ne rfl; exact h rfl⟩

structure LeastSplit (R : SimpleGraph V) (S L T : Set V) : Prop extends Split R S L T where
  small : (L ∩ T).ncard ≤ 2
  least : ∀ A B, Split R S A B → (L ∩ T).ncard ≤ (A ∩ B).ncard

theorem least_split (h : ¬Uncut R S) : ∃ L T, LeastSplit R S L T := by
  unfold Uncut at h
  push Not at h
  obtain ⟨A,B,hs,hn⟩ := h
  have he : ∃ n : ℕ, ∃ L T, Split R S L T ∧ (L ∩ T).ncard = n :=
    ⟨_,A,B,hs,rfl⟩
  obtain ⟨L,T,hl,heq⟩ := Nat.find_spec he
  have le (U W : Set V) (h' : Split R S U W) : (L ∩ T).ncard ≤ (U ∩ W).ncard :=
    heq.le.trans (Nat.find_min' he ⟨U,W,h',rfl⟩)
  exact ⟨L,T,hl,(le A B hs).trans hn,le⟩

theorem LeastSplit.turn (h : LeastSplit R S L T) : LeastSplit R S T L := by
  exact ⟨h.toSplit.swap,by rw [Set.inter_comm]; exact h.small,
    fun A B ha => by rw [Set.inter_comm T L]; exact h.least A B ha⟩

variable [Finite V]

theorem LeastSplit.full (h : LeastSplit R S L T) (hx : x ∈ T \ L)
    (he : D = region R (T \ L) x) : border R S D = L ∩ T := by
  subst D
  let D := region R (T \ L) x
  have hd : D ⊆ T \ L := region_subset
  have sub : border R S D ⊆ L ∩ T := by
    rintro v ⟨hv,ho,u,hu,ha⟩
    have hv' : v ∈ L ∪ T := h.cover.symm ▸ hv
    have hvL : v ∈ L := by
      by_contra hn
      exact ho (region_closed hu ⟨hv'.resolve_left hn,hn⟩ ha)
    exact ⟨hvL,Classical.byContradiction fun hn =>
      h.apart v ⟨hvL,hn⟩ u (hd hu) ha.symm⟩
  obtain ⟨v,hv,hv'⟩ := h.left
  obtain ⟨hs,hi⟩ := boundary (hd := show D ⊆ S from fun _ hu => h.toSplit.swap.sub.1 (hd hu).1)
    ⟨x,Within.refl hx⟩ (h.sub.1 hv) (fun g => (hd g).2 hv)
    (show v ∉ border R S D from fun g => hv' (sub g).2)
  exact Set.eq_of_subset_of_ncard_le sub (hi ▸ h.least _ _ hs)

theorem pivot (h : C.ncard ≤ 2) (p : V) (hp : C.Nonempty → p ∈ C)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : x = p ∨ y = p := by
  by_contra! hn
  exact ((Set.two_lt_ncard (by toFinite_tac)).mpr
    ⟨x,hx,y,hy,p,hp ⟨x,hx⟩,hne,hn.1,hn.2⟩).not_ge h

omit [Finite V] in
theorem attach (hc : JoinedIn R D) (hx : x ∈ border R S D) : JoinedIn R (insert x D) := by
  obtain ⟨u,hu,ha⟩ := hx.2.2
  have go (v : V) (hv : v ∈ insert x D) : Within R (insert x D) u v := by
    rcases hv with rfl|h
    · exact Within.edge (Or.inr hu) (Or.inl rfl) ha
    · exact (joined_iff.mp hc u hu v h).mono (Set.subset_insert _ _)
  exact joined_iff.mpr fun a ha b hb => (go a ha).symm.trans (go b hb)

theorem LeastSplit.lift (h : LeastSplit R S L T) (hm : MinorOn (fill R (L ∩ T)) L) :
    MinorOn R S := by
  obtain ⟨t,ht⟩ := h.right
  let D := region R (T \ L) t
  have hd : D ⊆ T \ L := region_subset
  have hb : border R S D = L ∩ T := h.full ht rfl
  obtain ⟨p,hp,hp'⟩ : ∃ p, ((L ∩ T).Nonempty → p ∈ L ∩ T) ∧ (p ∈ L → p ∈ T) := by
    by_cases he : (L ∩ T).Nonempty
    · exact ⟨he.choose,fun _ => he.choose_spec,fun _ => he.choose_spec.2⟩
    · exact ⟨t,fun g => (he g).elim,fun _ => ht.1⟩
  let f := fun u => insert u {w | u = p ∧ w ∈ D}
  have sub (u : V) (hu : u ∈ L ∩ T) : u ∈ border R S D := hb.symm ▸ hu
  have hit (u : V) (hu : u ∈ L ∩ T) : Touch R (f p) (f u) := by
    obtain ⟨w,hw,ha⟩ := (sub u hu).2.2
    exact ⟨w,Or.inr ⟨rfl,hw⟩,u,Or.inl rfl,ha⟩
  refine Expansion.lift (F := fill R (L ∩ T))
    ⟨f,fun _ _ => Or.inl rfl,?_,?_,?_,?_⟩ hm
  · rintro x hx z (rfl|⟨_,hz⟩)
    · exact h.sub.1 hx
    · exact h.toSplit.swap.sub.1 (hd hz).1
  · rintro x hx y hy z (h₁|⟨h₁,hz⟩) (h₂|⟨h₂,hw⟩)
    · exact h₁.symm.trans h₂
    · exact ((hd hw).2 (h₁.symm ▸ hx)).elim
    · exact ((hd hz).2 (h₂.symm ▸ hy)).elim
    · exact h₁.trans h₂.symm
  · intro x hx
    by_cases he : x = p
    · subst x
      simpa [f] using attach (region_joined ht) (sub p ⟨hx,hp' hx⟩)
    · simpa [f,he] using (joined_singleton (R := R) x)
  · rintro u _ v _ (ha|⟨hu,hv,hn⟩)
    · exact ⟨u,Or.inl rfl,v,Or.inl rfl,ha⟩
    · rcases pivot h.small p hp hu hv hn with rfl|rfl
      · exact hit v hv
      · exact (hit u hu).symm

end
end HG.KNRS.Width
