import Projects.HG.KNRS.Roles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Oriented conservation and the two ranks of the flow constraints

The three outward currents at a corner are x,y,-x-y. A translation makes
the two outward currents opposite at every link. A constant role makes
them equal. Explicit inverse charts exhibit the dimensions three and two.
-/

namespace HG.KNRS.Tetra
open Finset

abbrev Currents (F : Type) := Corner → F × F
variable {F : Type} [Field F]

def current (c : F × F) : Hue → F := ![c.1,c.2,-c.1-c.2]

theorem balanced (c : F × F) : ∑ i, current c i = 0 := by
  simp [current, Fin.sum_univ_succ]

def label (r : Corner) (c : F × F) (i : Hue) : F :=
  if outgoing r i then current c i else -current c i

theorem balance_label (r : Corner) (c : F × F) :
    ∑ i, (if outgoing r i then label r c i else -label r c i) = 0 := by
  refine Eq.trans ?_ (balanced c)
  apply sum_congr rfl
  intro i _
  unfold label
  split <;> simp

def compatible (r : Corner → Corner) (z : Currents F) : Prop :=
  ∀ e, label (r (tail e)) (z (tail e)) (hue e) = label (r (head e)) (z (head e)) (hue e)

def directed (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = -current (z (head e)) (hue e)
def folded (z : Currents F) : Prop :=
  ∀ e, current (z (tail e)) (hue e) = current (z (head e)) (hue e)

theorem translation_iff (b : Corner) (z : Currents F) :
    compatible (translate b) z ↔ directed z := by
  unfold compatible directed
  apply forall_congr'
  intro e
  have hn := mt (port_sign _ _ _ (translation_roles b e)).mp (translation_change b e)
  unfold label
  cases ha : outgoing (translate b (tail e)) (hue e) <;>
    cases hc : outgoing (translate b (head e)) (hue e) <;>
    simp [ha,hc,neg_eq_iff_eq_neg] at hn ⊢

theorem constant_iff (b : Corner) (z : Currents F) :
    compatible (fun _ => b) z ↔ folded z := by
  unfold compatible folded
  apply forall_congr'
  intro e
  unfold label
  split <;> simp

def freeFlow (a : F × F × F) : Currents F :=
  let x := a.1
  let y := a.2.1
  let z := a.2.2
  ![(x,y),(-x,z),(x+y-z,-y),(-x-y+z,-z)]

theorem free_directed (a : F × F × F) : directed (freeFlow a) := by
  intro e
  fin_cases e <;> simp [freeFlow,current,tail,head,hue] <;> ring

theorem directed_unique {z : Currents F} (h : directed z) :
    freeFlow ((z 0).1,(z 0).2,(z 1).2) = z := by
  have h0 : (z 0).1 = -(z 1).1 := h 0
  have h1 : (z 2).1 = -(z 3).1 := h 1
  have h2 : (z 0).2 = -(z 2).2 := h 2
  have h3 : (z 1).2 = -(z 3).2 := h 3
  have h4 : -(z 0).1 - (z 0).2 = -(-(z 3).1 - (z 3).2) := h 4
  have ha : -(z 0).1 = (z 1).1 := neg_eq_iff_eq_neg.mpr h0
  have hb : -(z 0).2 = (z 2).2 := neg_eq_iff_eq_neg.mpr h2
  have hc : -(z 1).2 = (z 3).2 := neg_eq_iff_eq_neg.mpr h3
  have hd : -(z 0).1 - (z 0).2 + (z 1).2 = (z 3).1 := by linear_combination h4 + h3
  have he : (z 0).1 + (z 0).2 - (z 1).2 = (z 2).1 := by linear_combination -hd - h1
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext ha rfl
  · exact Prod.ext he hb
  · exact Prod.ext hd hc

theorem folded_unique (h2 : (2:F) ≠ 0) {z : Currents F} (h : folded z) :
    (fun _ : Corner => z 0) = z := by
  have f0 : (z 0).1 = (z 1).1 := h 0
  have f1 : (z 2).1 = (z 3).1 := h 1
  have f2 : (z 0).2 = (z 2).2 := h 2
  have f3 : (z 1).2 = (z 3).2 := h 3
  have f4 : -(z 0).1 - (z 0).2 = -(z 3).1 - (z 3).2 := h 4
  have f5 : -(z 1).1 - (z 1).2 = -(z 2).1 - (z 2).2 := h 5
  have hx : (z 0).1 = (z 2).1 := by
    apply mul_left_cancel₀ h2
    linear_combination f0 - f1 - f2 - f3 - f4 - f5
  have hy : (z 0).2 = (z 1).2 := by linear_combination -f0 + hx + f5 + f2
  funext v
  fin_cases v
  · rfl
  · exact Prod.ext f0 hy
  · exact Prod.ext hx f2
  · exact Prod.ext (hx.trans f1) (hy.trans f3)

def directedEquiv (b : Corner) : (F × F × F) ≃ {z : Currents F // compatible (translate b) z} where
  toFun a := ⟨freeFlow a, (translation_iff _ _).mpr (free_directed a)⟩
  invFun z := ((z.val 0).1,(z.val 0).2,(z.val 1).2)
  left_inv _ := rfl
  right_inv z := Subtype.ext (directed_unique ((translation_iff _ _).mp z.property))

def foldedEquiv (h2 : (2:F) ≠ 0) (b : Corner) :
    (F × F) ≃ {z : Currents F // compatible (fun _ => b) z} where
  toFun a := ⟨fun _ => a,fun _ => rfl⟩
  invFun z := z.val 0
  left_inv _ := rfl
  right_inv z := Subtype.ext (folded_unique h2 ((constant_iff _ _).mp z.property))

theorem directed_count [Fintype F] (b : Corner) :
    Nat.card {z : Currents F // compatible (translate b) z} = Fintype.card F ^ 3 := by
  rw [← Nat.card_congr (directedEquiv b),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_prod]
  ring

theorem folded_count [Fintype F] (h2 : (2:F) ≠ 0) (b : Corner) :
    Nat.card {z : Currents F // compatible (fun _ => b) z} = Fintype.card F ^ 2 := by
  rw [← Nat.card_congr (foldedEquiv h2 b),Nat.card_eq_fintype_card,Fintype.card_prod,sq]

end HG.KNRS.Tetra
