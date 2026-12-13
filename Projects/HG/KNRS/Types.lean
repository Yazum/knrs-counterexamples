import Projects.HG.KNRS.Conservation
import Mathlib.Data.Fintype.Prod

/-! # Port types, folded half-path positions and edge tags -/

namespace HG.KNRS.Tetra
open Finset

abbrev Long := {e : Link // hue e ≠ 0}
abbrev Spin (F : Type) := Corner × F × F
abbrev Wire (F : Type) := Link × F
abbrev Tube (F : Type) := Long × F
abbrev Atom (F : Type) := Spin F ⊕ Wire F ⊕ Tube F
abbrev Tag (F : Type) := (Spin F × Hue) ⊕ Tube F

variable {F : Type}

def outerClass : Hue → Class := ![1,2,4]
def deepClass : Hue → Class := ![1,3,5]

def core (x : Spin F) : Atom F := .inl x
def near (w : Wire F) : Atom F := .inr (.inl w)
def deep (w : Tube F) : Atom F := .inr (.inr w)
def wireOf (w : Tube F) : Wire F := (w.1.val,w.2)

def kind : Atom F → Class
  | .inl _ => 0
  | .inr (.inl w) => outerClass (hue w.1)
  | .inr (.inr w) => deepClass (hue w.1.val)

def isDeep (c : Class) : Bool := decide (c = 3 ∨ c = 5)
def atHue : Class → Hue := ![0,0,1,1,2,2]
def serves (i : Hue) (c : Class) : Prop := c = 0 ∨ atHue c = i

theorem outer_props : ∀ i, outerClass i ≠ 0 ∧ atHue (outerClass i) = i ∧
    isDeep (outerClass i) = false := by decide
theorem deep_props : ∀ i, deepClass i ≠ 0 ∧ atHue (deepClass i) = i ∧
    (i ≠ 0 → isDeep (deepClass i) = true ∧ deepClass i ≠ outerClass i) := by decide

theorem layer_props : ∀ e, ∀ j : Fin (internal e), layer e j = outerClass (hue e) ∨
    (hue e ≠ 0 ∧ layer e j = deepClass (hue e)) := by decide +kernel

theorem core_iff (a : Atom F) : kind a = 0 ↔ ∃ x, a = core x := by
  rcases a with x | w | w
  · exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  · exact iff_of_false (outer_props _).1 (by simp [core])
  · exact iff_of_false (deep_props _).1 (by simp [core])

def place (c : Class) (w : Wire F) : Atom F :=
  if h : hue w.1 ≠ 0 ∧ isDeep c = true then deep (⟨w.1,h.1⟩,w.2) else near w

theorem place_outer (w : Wire F) : place (outerClass (hue w.1)) w = near w := by
  simp [place,(outer_props _).2.2]

theorem place_deep (w : Tube F) :
    place (deepClass (hue w.1.val)) (wireOf w) = deep w := by
  simp [place,wireOf,w.1.property,((deep_props _).2.2 w.1.property).1]

variable [Field F]

def outlet (x : Spin F) (i : Hue) : Wire F := (port x.1 i, label x.1 x.2 i)
def readWire (i : Hue) : Atom F → Wire F
  | .inl x => outlet x i
  | .inr (.inl w) => w
  | .inr (.inr w) => wireOf w

theorem read_place (i : Hue) (c : Class) (w : Wire F) : readWire i (place c w) = w := by
  unfold place
  split <;> rfl

theorem restore (i : Hue) (a : Atom F) (ha : kind a ≠ 0) :
    place (kind a) (readWire i a) = a := by
  rcases a with x | w | w
  · exact (ha rfl).elim
  · exact place_outer w
  · exact place_deep w

def left : Tag F → Atom F
  | .inl t => core t.1
  | .inr w => near (wireOf w)
def right : Tag F → Atom F
  | .inl t => near (outlet t.1 t.2)
  | .inr w => deep w
def owner : Tag F → Link
  | .inl t => port t.1.1 t.2
  | .inr w => w.1.val

def joins (a b : Atom F) (t : Tag F) : Prop :=
  (a = left t ∧ b = right t) ∨ (a = right t ∧ b = left t)

def allowed (a b : Atom F) := a = b ∨ ∃ t, joins a b t

theorem allowed_symm {a b : Atom F} (h : allowed a b) : allowed b a := by
  rcases h with h|⟨t,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨t,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

theorem different (t : Tag F) : kind (left t) ≠ kind (right t) := by
  rcases t with ⟨x,i⟩|w
  · exact (outer_props _).1.symm
  · exact ((deep_props _).2.2 w.1.property).2.symm

theorem tag_reads (i : Hue) (t : Tag F) (hl : serves i (kind (left t)))
    (hr : serves i (kind (right t))) :
    readWire i (left t) = readWire i (right t) ∧
      (readWire i (left t)).1 = owner t := by
  rcases t with ⟨x,j⟩|w
  · change serves i (outerClass (hue (port x.1 j))) at hr
    rw [port_hue] at hr
    have he : j = i := (outer_props j).2.1.symm.trans (hr.resolve_left (outer_props j).1)
    subst j
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem allowed_read {a b : Atom F} (i : Hue) (h : allowed a b)
    (ha : serves i (kind a)) (hb : serves i (kind b)) : readWire i a = readWire i b := by
  rcases h with rfl|⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rfl
  · exact (tag_reads i t ha hb).1
  · exact (tag_reads i t hb ha).1.symm

end HG.KNRS.Tetra
