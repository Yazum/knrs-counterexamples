import Projects.HG.KNRS.Refinement
import Mathlib.Tactic.FinCases

/-! # The role dichotomy for the corner labels

Number the corners by the two-bit numbers and use the three nonzero XOR
differences as colours. The index of a face is the corner it omits.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Hue := Fin 3
def hue : Link → Hue := ![0,0,1,1,2,2]
def port : Corner → Hue → Link :=
  ![![0,2,4], ![0,3,5], ![1,2,5], ![1,3,4]]
def translate : Corner → Corner → Corner :=
  ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]]
def move (b : Corner) (e : Link) := port (translate b (tail e)) (hue e)
def dual : Link → Link := ![1,0,3,2,5,4]

def outgoing (v : Corner) (i : Hue) : Bool := decide (tail (port v i) = v)

theorem port_hue : ∀ v i, hue (port v i) = i := by decide
theorem port_tail : ∀ e, port (tail e) (hue e) = e := by decide
theorem port_head : ∀ e, port (head e) (hue e) = e := by decide
theorem port_ends : ∀ v i, v = tail (port v i) ∨ v = head (port v i) := by decide
theorem port_distinct : ∀ e, tail e ≠ head e := by decide
theorem port_sign : ∀ v w i, port v i = port w i →
    (outgoing v i = outgoing w i ↔ v = w) := by decide +kernel

theorem translate_zero : ∀ b, translate b 0 = b := by decide
theorem translate_inv : ∀ b v, translate b (translate b v) = v := by decide
theorem translate_ne : ∀ b, translate b 0 ≠ translate b 1 := by decide
theorem move_head : ∀ b e, port (translate b (head e)) (hue e) = move b e := by decide
theorem move_inv : ∀ b e, move b (move b e) = e := by decide
theorem move_hue : ∀ b e, hue (move b e) = hue e := by decide
theorem move_dual : ∀ b e, dual (move b e) = move b (dual e) := by decide
theorem move_ends : ∀ b e,
    (translate b (tail e) = tail (move b e) ∧ translate b (head e) = head (move b e)) ∨
    (translate b (tail e) = head (move b e) ∧ translate b (head e) = tail (move b e)) := by
  decide +kernel

def roles (r : Corner → Corner) : Prop :=
  ∀ e, port (r (tail e)) (hue e) = port (r (head e)) (hue e)

theorem translation_roles (b : Corner) : roles (translate b) :=
  fun e => (move_head b e).symm

theorem translation_change (b : Corner) (e : Link) :
    translate b (tail e) ≠ translate b (head e) := by
  intro h
  have he := congrArg (translate b) h
  rw [translate_inv,translate_inv] at he
  exact port_distinct e he

set_option maxHeartbeats 2500000 in
theorem roles_dichotomy {r : Corner → Corner} (h : roles r) :
    r = translate (r 0) ∨ r = fun _ => r 0 := by
  have key : ∀ a b c d : Corner,
      (∀ e, port (![a,b,c,d] (tail e)) (hue e) = port (![a,b,c,d] (head e)) (hue e)) →
      (∀ v : Corner, ![a,b,c,d] v = translate a v) ∨ (∀ v : Corner, ![a,b,c,d] v = a) := by
    decide +kernel
  have hr : ![r 0,r 1,r 2,r 3] = r := by
    funext i
    fin_cases i <;> rfl
  have hk := key (r 0) (r 1) (r 2) (r 3)
  rw [hr] at hk
  exact (hk h).imp (fun h₁ => funext h₁) (fun h₂ => funext h₂)

def roleEquiv (b : Corner) : Corner ≃ Corner :=
  ⟨translate b,translate b,translate_inv b,translate_inv b⟩
def linkEquiv (b : Corner) : Link ≃ Link :=
  ⟨move b,move b,move_inv b,move_inv b⟩

end HG.KNRS.Tetra
