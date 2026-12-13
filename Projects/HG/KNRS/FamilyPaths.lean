import Projects.HG.KNRS.FamilyTypes
import Projects.HG.KNRS.Assembly

/-! # Unique extension of the junction data along every path -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

theorem serves_inner (e : Link) (j : Fin (internal e)) : serves (hue e) (cls (inner e j)) := rfl

theorem serves_step (s : Step) :
    serves (hue s.1) (cls (src s)) ∧ serves (hue s.1) (cls (dst s)) := by
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨h,j,k,_⟩|⟨h,j,k,_⟩|⟨j,l,h,k,_⟩
  · rw [h,k]
    exact ⟨trivial,serves_inner _ _⟩
  · rw [h,k]
    exact ⟨serves_inner _ _,trivial⟩
  · rw [h,k]
    exact ⟨serves_inner _ _,serves_inner _ _⟩

theorem constant_path {Y : Type} (e : Link) (g : Node → Y)
    (h : ∀ i : Fin (length e), g (src ⟨e,i⟩) = g (dst ⟨e,i⟩)) :
    g (.inl (tail e)) = g (.inl (head e)) ∧
    ∀ j : Fin (internal e), g (inner e j) = g (.inl (tail e)) := by
  have go : ∀ i : Fin (internal e + 1), g (src ⟨e,i⟩) = g (.inl (tail e)) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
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

theorem allowed_next (w : Wire F) (a b : Slots w.1) (h : b.val = a.val+1) :
    allowed (alongWire w a) (alongWire w b) := by
  have hb : b.val < height (hue w.1) := b.isLt
  let j : Fin (height (hue w.1)-1) := ⟨a.val,by omega⟩
  refine Or.inr ⟨.inr ⟨w,j⟩,Or.inl ⟨rfl,?_⟩⟩
  exact congrArg (alongWire w) (Fin.ext h)

theorem allowed_layers {e : Link} (w : Wire F) (hw : hue w.1 = hue e)
    (i j : Fin (internal e)) (hij : j.val = i.val+1) :
    allowed (place (layer e i) w) (place (layer e j) w) := by
  rw [place_layer w hw,place_layer w hw]
  have h : (depth e i).val = (depth e j).val ∨
      (depth e j).val = (depth e i).val + 1 ∨ (depth e i).val = (depth e j).val + 1 := by
    simp only [depth]
    omega
  rcases h with h|h|h
  · exact Or.inl (congrArg (alongWire w) (Fin.ext h))
  · exact allowed_next w _ _ h
  · exact allowed_symm (allowed_next w _ _ h)

def assemble (r : Corner → Corner) (z : Currents F) : Node → Atom F
  | .inl v => core (pin r z v)
  | .inr ⟨e,i⟩ => place (layer e i) (along r z e)

theorem pinned_assemble (r : Corner → Corner) (z : Currents F) : Pinned (assemble r z) := by
  rintro (v | ⟨e,i⟩)
  · rfl
  · exact kind_place _ (along_hue r z e) i

theorem good_assemble {r : Corner → Corner} {z : Currents F}
    (hr : roles r) (hz : compatible r z) : Good (assemble r z) := by
  refine ⟨pinned_assemble r z,?_⟩
  rintro ⟨e,i⟩
  have ho (j : Fin (internal e)) (hj : layer e j = outerClass (hue e)) :
      assemble r z (inner e j) = near (along r z e) := by
    change place (layer e j) _ = _
    rw [hj,← along_hue r z e]
    exact place_outer _
  rcases step_shape e i with ⟨h,j,h',hj⟩|⟨h,j,h',hj⟩|⟨j,k,h,h',hk⟩
  · rw [h,h',ho j hj]
    exact Or.inr ⟨.inl (pin r z (tail e),hue e),Or.inl ⟨rfl,rfl⟩⟩
  · have he : along r z e = outlet (pin r z (head e)) (hue e) :=
      Prod.ext (hr e) (hz e)
    rw [h,h',ho j hj,he]
    exact Or.inr ⟨.inl (pin r z (head e),hue e),Or.inr ⟨rfl,rfl⟩⟩
  · rw [h,h']
    exact allowed_layers _ (along_hue r z e) _ _ hk

theorem Good.recover {f : Node → Atom F} (h : Good f) :
    ∃ (r : Corner → Corner) (z : Currents F), roles r ∧ compatible r z ∧ f = assemble r z := by
  have hc (v : Corner) : ∃ x, f (.inl v) = core x := (core_iff _).mp (h.1 _)
  choose x hx using hc
  let r (v : Corner) := (x v).1
  let z (v : Corner) := (x v).2
  have he (e : Link) : outlet (x (tail e)) (hue e) = outlet (x (head e)) (hue e) := by
    have he := (h.read e).1
    rw [hx,hx] at he
    exact he
  refine ⟨r,z,fun e => congrArg Prod.fst (he e),fun e => congrArg Prod.snd (he e),?_⟩
  funext u
  rcases u with v|⟨e,i⟩
  · exact hx v
  · have hi : kind (f (inner e i)) = layer e i := h.1 _
    have hw := (h.read e).2 i
    rw [hx] at hw
    change f (inner e i) = place (layer e i) (along r z e)
    have hk := restore (hue e) (f (inner e i)) (hi ▸ layer_ne e i)
    rw [hi,hw] at hk
    exact hk.symm

theorem assemble_inj {r r' : Corner → Corner} {z z' : Currents F}
    (h : assemble r z = assemble r' z') : r = r' ∧ z = z' := by
  have he (v : Corner) : pin r z v = pin r' z' v :=
    Sum.inl.inj (congrFun h (.inl v))
  exact ⟨funext fun v => congrArg Prod.fst (he v),funext fun v => congrArg Prod.snd (he v)⟩

def liveMap (u : Live F) : Node → Atom F := assemble (translate u.1) (freeFlow u.2)
def foldMap (u : Fold F) : Node → Atom F := assemble (fun _ => u.1) (fun _ => u.2)

theorem live_good (u : Live F) : Good (liveMap u) :=
  good_assemble (translation_roles _) ((translation_iff _ _).mpr (free_directed _))
theorem fold_good (u : Fold F) : Good (foldMap u) :=
  good_assemble (fun _ => rfl) (fun _ => rfl)

theorem live_inj : Function.Injective (liveMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  have he := congrFun hr 0
  rw [translate_zero,translate_zero] at he
  exact Prod.ext he (congrArg (fun z : Currents F => ((z 0).1,(z 0).2,(z 1).2)) hz)

theorem fold_inj : Function.Injective (foldMap (F := F)) := by
  intro u v h
  obtain ⟨hr,hz⟩ := assemble_inj h
  exact Prod.ext (congrFun hr 0) (congrFun hz 0)

theorem live_ne_fold (u : Live F) (v : Fold F) : liveMap u ≠ foldMap v := by
  intro h
  have he := (assemble_inj h).1
  exact translate_ne u.1 ((congrFun he 0).trans (congrFun he 1).symm)

theorem good_iff (h2 : (2:F) ≠ 0) (f : Node → Atom F) :
    Good f ↔ (∃ u, f = liveMap u) ∨ (∃ v, f = foldMap v) := by
  constructor
  · intro h
    obtain ⟨r,z,hr,hz,rfl⟩ := h.recover
    rcases roles_dichotomy hr with he | he
    · left
      rw [he] at hz ⊢
      have ht := directed_unique ((translation_iff _ _).mp hz)
      exact ⟨(r 0,(z 0).1,(z 0).2,(z 1).2),congrArg (assemble _) ht.symm⟩
    · right
      rw [he] at hz ⊢
      have ht := folded_unique h2 ((constant_iff _ _).mp hz)
      exact ⟨(r 0,z 0),congrArg (assemble _) ht.symm⟩
  · rintro (⟨u,rfl⟩ | ⟨v,rfl⟩)
    · exact live_good u
    · exact fold_good v

end HG.KNRS.Tetra.Family
