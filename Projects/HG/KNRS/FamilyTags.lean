import Projects.HG.KNRS.FamilyPaths

/-! # Which columns can be shared by two endpoint types? -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open scoped Classical
noncomputable section
variable {F : Type} [Field F]

def incident (a : Atom F) (t : Tag F) := a = left t ∨ a = right t
def common (a b : Atom F) (t : Tag F) := incident a t ∧ incident b t

theorem common_joins {a b : Atom F} {t : Tag F} (h : common a b t) (hn : a ≠ b) :
    joins a b t := by
  rcases h with ⟨ha|ha,hb|hb⟩
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

theorem joins_common {a b : Atom F} {t : Tag F} (h : joins a b t) : common a b t := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨Or.inl ha,Or.inr hb⟩
  · exact ⟨Or.inr ha,Or.inl hb⟩

theorem common_allowed {a b : Atom F} {t : Tag F} (h : common a b t) : allowed a b :=
  or_iff_not_imp_left.mpr fun hn => ⟨t,common_joins h hn⟩

def level : Atom F → ℕ
  | .inl _ => 0
  | .inr ⟨_,j⟩ => j.val+1

theorem level_next (t : Tag F) : level (right t) = level (left t) + 1 := by
  rcases t with ⟨x,i⟩|⟨w,j⟩ <;> rfl

theorem identifies {t u : Tag F} (ha : left t = left u) (hb : right t = right u) : t = u := by
  rcases t with ⟨x,i⟩|⟨w,j⟩ <;> rcases u with ⟨y,k⟩|⟨z,l⟩
  · have h : x = y := Sum.inl.inj ha
    subst y
    have he : port x.1 i = port x.1 k := congrArg (fun a => (readWire i a).1) hb
    have hi := congrArg hue he
    rw [port_hue,port_hue] at hi
    rw [hi]
  · cases ha
  · cases ha
  · have hw : w = z := congrArg (readWire 0) ha
    subst z
    have hj : j.val+1 = l.val+1 := congrArg level ha
    have h : j = l := Fin.ext (by omega)
    rw [h]

theorem no_reverse {t u : Tag F} (ha : left t = right u) (hb : right t = left u) : False := by
  have h := level_next t
  rw [ha,hb,level_next] at h
  omega

theorem off_unique {a b : Atom F} (hn : a ≠ b) {t u : Tag F}
    (ht : common a b t) (hu : common a b u) : t = u := by
  rcases common_joins ht hn with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases common_joins hu hn with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact identifies (ha.symm.trans hc) (hb.symm.trans hd)
  · exact (no_reverse (ha.symm.trans hc) (hb.symm.trans hd)).elim
  · exact (no_reverse (hb.symm.trans hd) (ha.symm.trans hc)).elim
  · exact identifies (hb.symm.trans hd) (ha.symm.trans hc)

theorem inner_owner (a : Atom F) (ha : kind a ≠ none) (t : Tag F) (ht : incident a t)
    (i : Hue) : owner t = (readWire i a).1 := by
  rcases ht with rfl | rfl <;> rcases t with ⟨x,j⟩ | ⟨w,k⟩
  · exact (ha rfl).elim
  all_goals rfl

theorem common_owner {a b : Atom F} {t : Tag F} (ht : common a b t) (i : Hue)
    (ha : serves i (kind a)) (hb : serves i (kind b)) (hi : kind a ≠ none ∨ kind b ≠ none) :
    owner t = (readWire i a).1 := by
  rcases hi with h|h
  · exact inner_owner _ h t ht.1 i
  · rw [allowed_read i (common_allowed ht) ha hb]
    exact inner_owner _ h t ht.2 i


abbrev both (a b : Atom F) := {t : Tag F // common a b t}

theorem distinct_count {a b : Atom F} (h : allowed a b) (hne : a ≠ b) :
    Nat.card (both a b) = 1 := by
  obtain ⟨t,ht⟩ := h.resolve_left hne
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨t, joins_common ht⟩, fun u => Subtype.ext (off_unique hne u.property (joins_common ht))⟩

def central : Class → Prop
  | none => False
  | some ⟨i,j⟩ => 2*(j.val+1)+1 = L.len i

theorem not_both_central (t : Tag F) :
    ¬ (central (kind (left t)) ∧ central (kind (right t))) := by
  rcases t with ⟨x,i⟩|⟨w,j⟩
  · exact fun h => h.1
  · change ¬(2*(j.val+1)+1 = L.len (hue w.1) ∧ 2*(j.val+1+1)+1 = L.len (hue w.1))
    omega

theorem same_kind (e : Link) (i : Fin (length e))
    (h : cls (src ⟨e,i⟩) = cls (dst ⟨e,i⟩)) : central (cls (src ⟨e,i⟩)) := by
  rcases step_shape e i with ⟨ha,j,hb,_⟩|⟨ha,j,hb,_⟩|⟨j,k,ha,hb,hk⟩
  · rw [ha,hb] at h
    exact (layer_ne e j h.symm).elim
  · rw [ha,hb] at h
    exact (layer_ne e j h).elim
  · rw [ha,hb] at h
    have he : (depth e j).val = (depth e k).val := congrArg index h
    rw [ha]
    change 2*((depth e j).val+1)+1 = L.len (hue e)
    have hj := j.isLt
    have hk' := k.isLt
    simp only [depth,internal] at *
    omega

end
end HG.KNRS.Tetra.Family
