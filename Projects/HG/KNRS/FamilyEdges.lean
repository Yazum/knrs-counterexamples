import Projects.HG.KNRS.Layout

/-! # Unique, loopless steps of the matching subdivision -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph

def pos (e : Link) : Node → ℕ
  | .inl v => if v = tail e then 0 else length e
  | .inr ⟨_,i⟩ => i.val + 1

theorem src_pos (s : Step) : pos s.1 (src s) = s.2.val := by
  obtain ⟨e,j⟩ := s
  change Fin (internal e + 1) at j
  cases j using Fin.cases with
  | zero => simp [src,pos]
  | succ i => rw [src_succ]; rfl

theorem dst_pos (s : Step) : pos s.1 (dst s) = s.2.val + 1 := by
  obtain ⟨e,j⟩ := s
  change Fin (internal e + 1) at j
  cases j using Fin.lastCases with
  | last =>
    change pos e (dst (lastStep e)) = internal e + 1
    rw [dst_last,pos,if_neg (port_distinct e).symm]
    rfl
  | cast i => rw [dst_cast]; rfl

theorem ends_ne (s : Step) : src s ≠ dst s := by
  intro he
  have h := src_pos s
  rw [he,dst_pos] at h
  omega

theorem src_inner (s : Step) (e : Link) (i : Fin (internal e)) :
    src s = inner e i ↔ s = ⟨e,i.succ⟩ := by
  constructor
  · obtain ⟨f,j⟩ := s
    change Fin (internal f + 1) at j
    cases j using Fin.cases with
    | zero => intro h; cases h
    | succ k =>
      rw [src_succ]
      intro h
      cases h
      rfl
  · rintro rfl; exact src_succ e i

theorem dst_inner (s : Step) (e : Link) (i : Fin (internal e)) :
    dst s = inner e i ↔ s = ⟨e,i.castSucc⟩ := by
  constructor
  · obtain ⟨f,j⟩ := s
    change Fin (internal f + 1) at j
    cases j using Fin.lastCases with
    | last =>
      change dst (lastStep f) = _ → _
      rw [dst_last]
      intro h; cases h
    | cast k =>
      rw [dst_cast]
      intro h
      cases h
      rfl
  · rintro rfl; exact dst_cast e i

def edge (s : Step) : Sym2 Node := s(src s, dst s)
def graph := fromEdgeSet (Set.range edge)

theorem edges : graph.edgeSet = Set.range edge := by
  rw [graph, edgeSet_fromEdgeSet]
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  obtain ⟨s,rfl⟩ := h
  exact fun he => ends_ne s (Sym2.mk_isDiag_iff.mp he)

theorem touches_inner (s : Step) : ∃ i, inner s.1 i ∈ edge s := by
  obtain ⟨e,j⟩ := s
  change Fin (internal e + 1) at j
  cases j using Fin.cases with
  | zero => exact ⟨initial e,Sym2.mem_iff.mpr (Or.inr (dst_first e).symm)⟩
  | succ i => exact ⟨i,Sym2.mem_iff.mpr (Or.inl (src_succ e i).symm)⟩

theorem edge_owner {s t : Step} (h : edge s = edge t) : s.1 = t.1 := by
  obtain ⟨i,hi⟩ := touches_inner s
  rw [h] at hi
  rcases Sym2.mem_iff.mp hi with ha|ha
  · exact (congrArg Sigma.fst ((src_inner t _ _).mp ha.symm)).symm
  · exact (congrArg Sigma.fst ((dst_inner t _ _).mp ha.symm)).symm

theorem edge_injective : Function.Injective edge := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have he : e = f := edge_owner h
  subst f
  have h₁ := src_pos ⟨e,i⟩
  have h₂ := dst_pos ⟨e,i⟩
  rcases Sym2.eq_iff.mp h with ⟨hs,_⟩|⟨hs,ht⟩
  · rw [hs] at h₁
    exact congrArg (Sigma.mk e) (Fin.ext (h₁.symm.trans (src_pos ⟨e,j⟩)))
  · rw [hs] at h₁
    rw [ht] at h₂
    have h₃ := src_pos ⟨e,j⟩
    have h₄ := dst_pos ⟨e,j⟩
    have ha : j.val + 1 = i.val := h₄.symm.trans h₁
    have hb : j.val = i.val + 1 := h₃.symm.trans h₂
    omega

theorem size : graph.edgeSet.ncard = 2*girthParam := by
  rw [edges,Set.ncard_range_of_injective edge_injective,Nat.card_eq_fintype_card,steps]


open scoped Classical in
theorem edge_prod {M : Type*} [CommMonoid M] (f : Sym2 Node → M) :
    ∏ z ∈ graph.edgeFinset, f z = ∏ s : Step, f (edge s) := by
  symm
  apply Finset.prod_bij (fun s _ => edge s)
  · exact fun s _ => mem_edgeFinset.mpr (by rw [edges]; exact ⟨s,rfl⟩)
  · exact fun _ _ _ _ h => edge_injective h
  · intro b hb
    rw [mem_edgeFinset, edges] at hb
    obtain ⟨s,rfl⟩ := hb
    exact ⟨s,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

end HG.KNRS.Tetra.Family
