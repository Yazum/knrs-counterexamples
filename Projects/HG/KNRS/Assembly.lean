import Projects.HG.KNRS.Paths

/-! # Recovering an admissible class-preserving map from its corners -/

namespace HG.KNRS.Tetra
open Finset

variable {F : Type} [Field F]

def pin (r : Corner → Corner) (z : Currents F) (v : Corner) : Spin F := (r v,z v)

def along (r : Corner → Corner) (z : Currents F) (e : Link) :=
  outlet (pin r z (tail e)) (hue e)

theorem along_hue (r : Corner → Corner) (z : Currents F) (e : Link) :
    hue (along r z e).1 = hue e := port_hue _ _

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
  rcases step_shape e i with ⟨h,j,h',hj⟩|⟨h,j,h',hj⟩|⟨j,k,h,h'⟩
  · rw [h,h',ho j hj]
    exact Or.inr ⟨.inl (pin r z (tail e),hue e),Or.inl ⟨rfl,rfl⟩⟩
  · have he : along r z e = outlet (pin r z (head e)) (hue e) :=
      Prod.ext (hr e) (hz e)
    rw [h,h',ho j hj,he]
    exact Or.inr ⟨.inl (pin r z (head e),hue e),Or.inr ⟨rfl,rfl⟩⟩
  · rw [h,h']
    exact allowed_layers _ (along_hue r z e) _ _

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
    have hk := restore (hue e) (f (inner e i)) (hi ▸ layer_ne_zero e i)
    rw [hi,hw] at hk
    exact hk.symm

theorem assemble_inj {r r' : Corner → Corner} {z z' : Currents F}
    (h : assemble r z = assemble r' z') : r = r' ∧ z = z' := by
  have he (v : Corner) : pin r z v = pin r' z' v :=
    Sum.inl.inj (congrFun h (.inl v))
  exact ⟨funext fun v => congrArg Prod.fst (he v),funext fun v => congrArg Prod.snd (he v)⟩

abbrev Live (F : Type) := Corner × F × F × F
abbrev Fold (F : Type) := Corner × F × F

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

end HG.KNRS.Tetra
