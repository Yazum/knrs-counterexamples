import Projects.HG.KNRS.FamilyTags
import Projects.HG.KNRS.PortSpin

/-! # Lemma 8.1: the exact multiplicity of a middle step -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open scoped Classical
noncomputable section
variable {F : Type} [Field F]

theorem near_incident (w : Wire F) (hw : height (hue w.1) = 1) (t : Tag F) :
    incident (near w) t ↔ ∃ x : Spin F, t = .inl (x,hue w.1) ∧ outlet x (hue w.1) = w := by
  rcases t with ⟨x,i⟩|⟨z,j⟩
  · constructor
    · intro h
      have he : outlet x i = w := congrArg (readWire i)
        (h.resolve_left (by intro hh; cases hh)).symm
      have hi : i = hue w.1 :=
        (port_hue x.1 i).symm.trans (congrArg (fun z : Wire F => hue z.1) he)
      subst i
      exact ⟨x,rfl,he⟩
    · rintro ⟨y,h,hy⟩
      rw [h]
      right
      exact congrArg near hy.symm
  · constructor
    · intro h
      have he : w = z := h.elim (fun he => congrArg (readWire 0) he)
        (fun he => congrArg (readWire 0) he)
      subst z
      have := j.isLt
      omega
    · rintro ⟨x,h,_⟩
      cases h

def nearTag (w : Wire F) (hw : height (hue w.1) = 1) (b : Bool × F) : both (near w) (near w) :=
  let t : Tag F := .inl (spinAt w b,hue w.1)
  let h := (near_incident w hw t).mpr ⟨_,rfl,spin_outlet _ b⟩
  ⟨t,h,h⟩

theorem near_bijective (w : Wire F) (hw : height (hue w.1) = 1) : Function.Bijective (nearTag w hw) := by
  constructor
  · intro a b he
    exact spin_inj w (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val he)))
  · rintro ⟨t,ht⟩
    obtain ⟨x,rfl,hx⟩ := (near_incident w hw t).mp ht.1
    obtain ⟨b,rfl⟩ := spin_exists w x hx
    exact ⟨b,rfl⟩

theorem near_count [Fintype F] (w : Wire F) (hw : height (hue w.1) = 1) :
    Nat.card (both (near w) (near w)) = 2 * Fintype.card F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (near_bijective w hw)),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_bool]

theorem deep_count (w : Wire F) (j : Slots w.1) (hj : j.val ≠ 0)
    (ht : j.val + 1 = height (hue w.1)) :
    Nat.card (both (alongWire w j) (alongWire w j)) = 1 := by
  let i : Fin (height (hue w.1)-1) := ⟨j.val-1,by omega⟩
  let t : Tag F := .inr ⟨w,i⟩
  have he : alongWire w j = right t := by
    apply congrArg (alongWire w)
    apply Fin.ext
    change j.val = j.val-1+1
    omega
  refine Nat.card_eq_one_iff_exists.mpr
    ⟨⟨t,Or.inr he,Or.inr he⟩,fun u => Subtype.ext ?_⟩
  obtain ⟨u,hu⟩ := u
  change u = t
  rcases u with ⟨x,h⟩|⟨z,l⟩
  · have hh := congrArg level (hu.1.resolve_left (by intro hf; cases hf))
    change j.val+1 = 1 at hh
    omega
  · have hz : w = z := hu.1.elim (fun e => congrArg (readWire 0) e)
      (fun e => congrArg (readWire 0) e)
    subst z
    have hl := l.isLt
    rcases hu.1 with h|h
    · have hh : j.val + 1 = l.val + 1 := congrArg level h
      omega
    · have hh : j.val + 1 = l.val + 1 + 1 := congrArg level h
      have hx : l = i := Fin.ext (by dsimp [i]; omega)
      rw [hx]

theorem same_count [Fintype F] (a : Atom F) (ha : central (kind a)) :
    Nat.card (both a a) = if index (kind a) = 0 then 2 * Fintype.card F else 1 := by
  rcases a with x|⟨w,j⟩
  · exact False.elim ha
  · change 2*(j.val+1)+1 = L.len (hue w.1) at ha
    change Nat.card (both (alongWire w j) (alongWire w j)) =
        if j.val = 0 then 2 * Fintype.card F else 1
    have ht : j.val+1 = height (hue w.1) := by unfold height; omega
    split
    · rename_i h
      have hj : j = ⟨0,height_pos _⟩ := Fin.ext h
      rw [hj]
      exact near_count w (by omega)
    · exact deep_count _ _ (by assumption) ht

def multiplicity (F : Type) [Fintype F] (s : Step) :=
  if cls (src s) = cls (dst s) ∧ index (cls (src s)) = 0 then 2 * Fintype.card F else 1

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
end HG.KNRS.Tetra.Family
