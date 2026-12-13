import Projects.HG.KNRS.Assembly

/-! # Common incident tags in the two-space construction -/

namespace HG.KNRS.Tetra
open Finset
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

theorem identifies {t u : Tag F} (ha : left t = left u) (hb : right t = right u) : t = u := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y
  · have h : x = y := Sum.inl.inj ha
    subst y
    have he : port x.1 i = port x.1 j :=
      congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hb))
    have hi := congrArg hue he
    rw [port_hue,port_hue] at hi
    rw [hi]
  · cases ha
  · cases ha
  · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj hb))

theorem no_reverse {t u : Tag F} (ha : left t = right u) (hb : right t = left u) : False := by
  rcases t with ⟨x,i⟩|x <;> rcases u with ⟨y,j⟩|y <;> first | cases ha | cases hb

theorem off_unique {a b : Atom F} (hn : a ≠ b) {t u : Tag F}
    (ht : common a b t) (hu : common a b u) : t = u := by
  rcases common_joins ht hn with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases common_joins hu hn with ⟨hc,hd⟩ | ⟨hc,hd⟩
  · exact identifies (ha.symm.trans hc) (hb.symm.trans hd)
  · exact (no_reverse (ha.symm.trans hc) (hb.symm.trans hd)).elim
  · exact (no_reverse (hb.symm.trans hd) (ha.symm.trans hc)).elim
  · exact identifies (hb.symm.trans hd) (ha.symm.trans hc)

theorem deep_incident (w : Tube F) (t : Tag F) : incident (deep w) t ↔ t = .inr w := by
  rcases t with ⟨x,i⟩|z <;> simp [incident,deep,left,right,near,core,eq_comm]

theorem near_incident (w : Wire F) (hw : hue w.1 = 0) (t : Tag F) :
    incident (near w) t ↔ ∃ x : Spin F, t = .inl (x,0) ∧ outlet x 0 = w := by
  rcases t with ⟨x,i⟩|z
  · constructor
    · intro h
      have he : outlet x i = w := (Sum.inl.inj (Sum.inr.inj
        (h.resolve_left (by intro hh; cases hh)))).symm
      have hi : i = 0 := (port_hue x.1 i).symm.trans ((congrArg (fun z : Wire F => hue z.1) he).trans hw)
      subst i
      exact ⟨x,rfl,he⟩
    · rintro ⟨y,h,hy⟩
      rw [h,← hy]
      exact Or.inr rfl
  · constructor
    · intro h
      have he : w = wireOf z := Sum.inl.inj (Sum.inr.inj
        (h.resolve_right (by intro hh; cases hh)))
      exact (z.1.property ((congrArg (fun z : Wire F => hue z.1) he).symm.trans hw)).elim
    · rintro ⟨y,h,_⟩
      cases h

theorem inner_owner (a : Atom F) (ha : kind a ≠ 0) (t : Tag F) (ht : incident a t)
    (i : Hue) : owner t = (readWire i a).1 := by
  rcases ht with rfl | rfl <;> rcases t with ⟨x,j⟩ | w
  · exact (ha rfl).elim
  all_goals rfl

theorem common_owner {a b : Atom F} {t : Tag F} (ht : common a b t) (i : Hue)
    (ha : serves i (kind a)) (hb : serves i (kind b)) (hi : kind a ≠ 0 ∨ kind b ≠ 0) :
    owner t = (readWire i a).1 := by
  rcases hi with h|h
  · exact inner_owner _ h t ht.1 i
  · rw [allowed_read i (common_allowed ht) ha hb]
    exact inner_owner _ h t ht.2 i

end
end HG.KNRS.Tetra
