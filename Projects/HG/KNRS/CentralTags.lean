import Projects.HG.KNRS.Tags

/-! # The equal-type step is counted with its full multiplicity -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F]

abbrev both (a b : Atom F) := {t : Tag F // common a b t}

theorem distinct_count {a b : Atom F} (h : allowed a b) (hne : a ≠ b) :
    Nat.card (both a b) = 1 := by
  obtain ⟨t,ht⟩ := h.resolve_left hne
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨t, joins_common ht⟩, fun u => Subtype.ext (off_unique hne u.property (joins_common ht))⟩

theorem deep_count (w : Tube F) : Nat.card (both (deep w) (deep w)) = 1 := by
  have h := (deep_incident w (.inr w)).mpr rfl
  exact Nat.card_eq_one_iff_exists.mpr
    ⟨⟨.inr w,h,h⟩,fun u => Subtype.ext ((deep_incident w _).mp u.property.1)⟩

def spinAt (w : Wire F) (b : Bool × F) : Spin F :=
  if b.1 then (tail w.1,w.2,b.2) else (head w.1,-w.2,b.2)

theorem tail_zero (e : Link) (h : hue e = 0) :
    port (tail e) 0 = e ∧ outgoing (tail e) 0 = true := by
  rw [← h]
  simp [outgoing,port_tail]

theorem head_zero (e : Link) (h : hue e = 0) :
    port (head e) 0 = e ∧ outgoing (head e) 0 = false := by
  rw [← h]
  simp [outgoing,port_head,port_distinct]

theorem spin_outlet (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) :
    outlet (spinAt w b) 0 = w := by
  rcases b with ⟨_|_,y⟩ <;>
    simp [outlet,spinAt,label,current,(head_zero _ hw).1,(head_zero _ hw).2,
      (tail_zero _ hw).1,(tail_zero _ hw).2]

theorem spin_exists (w : Wire F) (hw : hue w.1 = 0) (x : Spin F) (h : outlet x 0 = w) :
    ∃ b, spinAt w b = x := by
  have he : port x.1 0 = w.1 := congrArg Prod.fst h
  have hx : label x.1 x.2 0 = w.2 := congrArg Prod.snd h
  rcases port_ends x.1 0 with ha|ha <;> rw [he] at ha
  · rw [ha,label,(tail_zero _ hw).2] at hx
    have hc : x.2.1 = w.2 := hx
    exact ⟨(true,x.2.2),Prod.ext ha.symm (Prod.ext hc.symm rfl)⟩
  · rw [ha,label,(head_zero _ hw).2] at hx
    have hc : -x.2.1 = w.2 := hx
    exact ⟨(false,x.2.2),Prod.ext ha.symm (Prod.ext (neg_eq_iff_eq_neg.mpr hc.symm) rfl)⟩

theorem spin_inj (w : Wire F) : Function.Injective (spinAt w) := by
  rintro ⟨_|_,a⟩ ⟨_|_,b⟩ <;>
    simp [spinAt,port_distinct w.1,(port_distinct w.1).symm]

def nearTag (w : Wire F) (hw : hue w.1 = 0) (b : Bool × F) : both (near w) (near w) :=
  let t : Tag F := .inl (spinAt w b,0)
  let h := (near_incident w hw t).mpr ⟨_,rfl,spin_outlet _ hw b⟩
  ⟨t,h,h⟩

theorem near_bijective (w : Wire F) (hw : hue w.1 = 0) : Function.Bijective (nearTag w hw) := by
  constructor
  · intro a b he
    exact spin_inj w (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he)))
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl,hx⟩ := (near_incident w hw t).mp ht.1
    obtain ⟨b,rfl⟩ := spin_exists w hw x hx
    exact ⟨b,rfl⟩

theorem near_count [Fintype F] (w : Wire F) (hw : hue w.1 = 0) :
    Nat.card (both (near w) (near w)) = 2 * Fintype.card F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (near_bijective w hw)),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_bool]

theorem same_kind : ∀ (e : Link) (i : Fin (length e)),
    cls (src ⟨e,i⟩) = cls (dst ⟨e,i⟩) →
      cls (src ⟨e,i⟩) = 1 ∨ cls (src ⟨e,i⟩) = 5 := by decide +kernel

theorem same_count [Fintype F] (a : Atom F) (ha : kind a = 1 ∨ kind a = 5) :
    Nat.card (both a a) = if kind a = 1 then 2 * Fintype.card F else 1 := by
  have ho : ∀ i, (outerClass i = 1 ∨ outerClass i = 5) → i = 0 := by decide
  have hd : ∀ i, i ≠ 0 → deepClass i ≠ 1 := by decide
  rcases a with x|w|w
  · change (0 : Class) = 1 ∨ (0 : Class) = 5 at ha
    exact (by decide : ¬ ((0 : Class) = 1 ∨ (0 : Class) = 5)) ha |>.elim
  · have hw := ho (hue w.1) ha
    change _ = if outerClass (hue w.1) = 1 then _ else _
    rw [hw,if_pos (by decide)]
    exact near_count w hw
  · change _ = if deepClass (hue w.1.val) = 1 then _ else _
    rw [if_neg (hd _ w.1.property)]
    exact deep_count w

def multiplicity (F : Type) [Fintype F] (s : Step) :=
  if cls (src s) = cls (dst s) ∧ cls (src s) = 1 then 2 * Fintype.card F else 1

theorem Good.count [Fintype F] {f : Node → Atom F} (h : Good f) (s : Step) :
    Nat.card (both (f (src s)) (f (dst s))) = multiplicity F s := by
  unfold multiplicity
  have hs := h.1 (src s)
  have ht := h.1 (dst s)
  by_cases he : f (src s) = f (dst s)
  · have hc := hs.symm.trans ((congrArg kind he).trans ht)
    have hk := same_kind s.1 s.2 hc
    rw [← he,same_count _ (hs.symm ▸ hk),hs]
    simp [hc]
  · rw [distinct_count (h.2 s) he]
    obtain ⟨t,hw⟩ := (h.2 s).resolve_left he
    have hc : cls (src s) ≠ cls (dst s) := by
      rw [← hs,← ht]
      rcases hw with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
      · exact different t
      · exact (different t).symm
    simp [hc]

end
end HG.KNRS.Tetra
