import Projects.HG.KNRS.CentralTags

/-! # One negative corner incidence, including after a role translation -/

namespace HG.KNRS.Tetra
open Finset
open scoped Classical
noncomputable section

def sign (b : Bool) : ℝ := if b then -1 else 1
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

def marked {F : Type} (a : Atom F) (i : Hue) : Bool :=
  match a with
  | .inl x => decide (x.1 = 0 ∧ i = 0)
  | .inr _ => false

def markAt (b : Corner) (x : Node) (i : Hue) : Bool :=
  match x with
  | .inl v => decide (translate b v = 0 ∧ i = 0)
  | .inr _ => false

def stepMark (b : Corner) (s : Step) : Bool :=
  xor (markAt b (src s) (hue s.1)) (markAt b (dst s) (hue s.1))

set_option maxHeartbeats 2000000 in
theorem single_mark : ∀ b : Corner, ∃ s : Step, ∀ t : Step,
    stepMark b t = true ↔ t = s := by decide +kernel

theorem product_mark (b : Corner) : ∏ s, sign (stepMark b s) = -1 := by
  obtain ⟨s,hs⟩ := single_mark b
  simp [sign,hs]

theorem no_two_cores : ∀ e : Link, ∀ j : Fin (length e),
    cls (src ⟨e,j⟩) ≠ 0 ∨ cls (dst ⟨e,j⟩) ≠ 0 := by decide +kernel

variable {F : Type} [Field F]

theorem Good.edge_owner {f : Node → Atom F} (h : Good f) (s : Step) {t : Tag F}
    (ht : common (f (src s)) (f (dst s)) t) :
    owner t = (readWire (hue s.1) (f (.inl (tail s.1)))).1 := by
  have he := common_owner ht (hue s.1)
    (by rw [h.1]; exact (serves_step s).1) (by rw [h.1]; exact (serves_step s).2)
    (by rw [h.1,h.1]; exact no_two_cores s.1 s.2)
  rw [he]
  obtain ⟨e,i⟩ := s
  rcases step_shape e i with ⟨ha,_⟩|⟨_,j,ha,_⟩|⟨j,_,ha,_⟩
  · rw [ha]
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)
  · rw [ha]
    exact congrArg Prod.fst ((h.read e).2 j)

theorem live_owner (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    owner t = move u.1 s.1 := (live_good u).edge_owner s ht

theorem mark_live (u : Live F) (x : Node) (i : Hue) :
    marked (liveMap u x) i = markAt u.1 x i := by
  rcases x with v|⟨e,j⟩
  · rfl
  · change marked (place (layer e j) (along _ _ e)) i = false
    unfold place
    split <;> rfl

def pole (a : Atom F) (t : Tag F) := marked a (hue (owner t))

theorem sign_pair (b c : Bool) : sign b * sign c = sign (xor b c) := by
  cases b <;> cases c <;> norm_num [sign]

theorem live_pair (u : Live F) (s : Step) {t : Tag F}
    (ht : common (liveMap u (src s)) (liveMap u (dst s)) t) :
    sign (pole (liveMap u (src s)) t) * sign (pole (liveMap u (dst s)) t) =
      sign (stepMark u.1 s) := by
  simp only [pole, live_owner u s ht, move_hue,mark_live,sign_pair,stepMark]

end
end HG.KNRS.Tetra
