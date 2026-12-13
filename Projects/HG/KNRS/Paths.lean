import Projects.HG.KNRS.Types

/-! # What is carried along each path -/

namespace HG.KNRS.Tetra
open Finset

theorem step_shape : ∀ (e : Link) (i : Fin (length e)),
    (src ⟨e,i⟩ = .inl (tail e) ∧
      ∃ j, dst ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (dst ⟨e,i⟩ = .inl (head e) ∧
      ∃ j, src ⟨e,i⟩ = inner e j ∧ layer e j = outerClass (hue e)) ∨
    (∃ j k, src ⟨e,i⟩ = inner e j ∧ dst ⟨e,i⟩ = inner e k) := by
  decide +kernel

theorem serves_inner (e : Link) (j : Fin (internal e)) : serves (hue e) (cls (inner e j)) := by
  right
  change atHue (layer e j) = hue e
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h,(outer_props _).2.1]
  · rw [h,(deep_props _).2.1]

theorem serves_step (s : Step) :
    serves (hue s.1) (cls (src s)) ∧ serves (hue s.1) (cls (dst s)) := by
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨h,j,k,_⟩|⟨h,j,k,_⟩|⟨j,l,h,k⟩
  · rw [h,k]
    exact ⟨Or.inl rfl, serves_inner _ _⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, Or.inl rfl⟩
  · rw [h,k]
    exact ⟨serves_inner _ _, serves_inner _ _⟩

theorem layer_ne_zero (e : Link) (j : Fin (internal e)) : layer e j ≠ 0 := by
  rcases layer_props e j with h|⟨_,h⟩
  · rw [h]
    exact (outer_props _).1
  · rw [h]
    exact (deep_props _).1

theorem src0 (e : Link) : src ⟨e,(0 : Fin (internal e+1))⟩ = .inl (tail e) := rfl

theorem src_succ (e : Link) (i : Fin (internal e)) : src ⟨e,i.succ⟩ = inner e i := by
  simp [src,Fin.cons_succ]
theorem dst_cast (e : Link) (i : Fin (internal e)) : dst ⟨e,i.castSucc⟩ = inner e i := by
  simp [dst,Fin.snoc_castSucc]
theorem dst_last (e : Link) : dst ⟨e,Fin.last (internal e)⟩ = .inl (head e) := by
  simp [dst,Fin.snoc_last]

theorem constant_path {Y : Type} (e : Link) (g : Node → Y)
    (h : ∀ i : Fin (length e), g (src ⟨e,i⟩) = g (dst ⟨e,i⟩)) :
    g (.inl (tail e)) = g (.inl (head e)) ∧
    ∀ j : Fin (internal e), g (inner e j) = g (.inl (tail e)) := by
  have go : ∀ i : Fin (internal e + 1), g (src ⟨e,i⟩) = g (.inl (tail e)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [src0]
    | succ i ih => rw [src_succ, ← dst_cast, ← h, ih]
  constructor
  · exact (go _).symm.trans ((h (Fin.last (internal e))).trans (congrArg g (dst_last e)))
  · intro j
    rw [← src_succ, go]

variable {F : Type} [Field F]

def Pinned (f : Node → Atom F) := ∀ x, kind (f x) = cls x

def Good (f : Node → Atom F) : Prop := Pinned f ∧ ∀ s, allowed (f (src s)) (f (dst s))

theorem Good.read {f : Node → Atom F} (h : Good f) (e : Link) :
    readWire (hue e) (f (.inl (tail e))) = readWire (hue e) (f (.inl (head e))) ∧
    ∀ j, readWire (hue e) (f (inner e j)) = readWire (hue e) (f (.inl (tail e))) := by
  apply constant_path e (fun v => readWire (hue e) (f v))
  intro i
  apply allowed_read _ (h.2 ⟨e,i⟩)
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).1
  · rw [h.1]
    exact (serves_step ⟨e,i⟩).2

omit [Field F] in
theorem kind_place {e : Link} (w : Wire F) (hw : hue w.1 = hue e) (i : Fin (internal e)) :
    kind (place (layer e i) w) = layer e i := by
  rcases layer_props e i with h | ⟨hne,h⟩
  · rw [h,← hw,place_outer]
    rfl
  · have hh : hue w.1 ≠ 0 := hw ▸ hne
    let z : Tube F := (⟨w.1,hh⟩,w.2)
    rw [h,← hw]
    exact congrArg kind (place_deep z)

theorem allowed_layers {e : Link} (w : Wire F) (hw : hue w.1 = hue e)
    (i j : Fin (internal e)) : allowed (place (layer e i) w) (place (layer e j) w) := by
  by_cases hh : hue w.1 = 0
  · simp only [place,hh,ne_eq,not_true_eq_false,false_and,↓reduceDIte]
    exact Or.inl rfl
  let t : Tag F := .inr (⟨w.1,hh⟩,w.2)
  have he (k : Fin (internal e)) :
      place (layer e k) w = left t ∨ place (layer e k) w = right t := by
    rcases layer_props e k with h | ⟨_,h⟩
    · left
      rw [h,← hw,place_outer]
      rfl
    · right
      rw [h,← hw]
      exact place_deep (⟨w.1,hh⟩,w.2)
  rcases he i with hi|hi <;> rcases he j with hj|hj
  · exact Or.inl (hi.trans hj.symm)
  · exact Or.inr ⟨t,Or.inl ⟨hi,hj⟩⟩
  · exact Or.inr ⟨t,Or.inr ⟨hi,hj⟩⟩
  · exact Or.inl (hi.trans hj.symm)

end HG.KNRS.Tetra
