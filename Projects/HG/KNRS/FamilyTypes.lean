import Projects.HG.KNRS.JunctionClasses
import Projects.HG.KNRS.Types

/-! # Junction types, interior wires and the column types of the factor -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

abbrev Slots (e : Link) := Fin (height (hue e))
abbrev Inside (F : Type) := Σ w : Wire F, Slots w.1
abbrev Adjacent (F : Type) := Σ w : Wire F, Fin (height (hue w.1) - 1)
abbrev Atom (F : Type) := Spin F ⊕ Inside F
abbrev Tag (F : Type) := (Spin F × Hue) ⊕ Adjacent F

variable {F : Type}

def core (x : Spin F) : Atom F := .inl x
def alongWire (w : Wire F) (j : Slots w.1) : Atom F := .inr ⟨w,j⟩
def near (w : Wire F) := alongWire w ⟨0,height_pos _⟩

def kind : Atom F → Class
  | .inl _ => none
  | .inr ⟨w,j⟩ => some ⟨hue w.1,j⟩

def serves (i : Hue) : Class → Prop
  | none => True
  | some ⟨j,_⟩ => j = i

theorem core_iff (a : Atom F) : kind a = none ↔ ∃ x, a = core x := by
  rcases a with x|⟨w,j⟩ <;> simp [kind,core]

def index : Class → ℕ
  | none => 0
  | some ⟨_,j⟩ => j.val

def pick (c : Class) (e : Link) : Slots e :=
  if h : index c < height (hue e) then ⟨index c,h⟩ else ⟨0,height_pos _⟩

def place (c : Class) (w : Wire F) : Atom F := alongWire w (pick c w.1)

theorem place_outer (w : Wire F) : place (outerClass (hue w.1)) w = near w := by
  simp [place,outerClass,pick,index,height_pos,near]

theorem place_layer {e : Link} (w : Wire F) (hw : hue w.1 = hue e) (j : Fin (internal e)) :
    place (layer e j) w = alongWire w ⟨(depth e j).val,by rw [hw]; exact (depth e j).isLt⟩ := by
  have h : (depth e j).val < height (hue w.1) := hw.symm ▸ (depth e j).isLt
  simp [place,layer,pick,index,h]

theorem kind_place {e : Link} (w : Wire F) (hw : hue w.1 = hue e) (j : Fin (internal e)) :
    kind (place (layer e j) w) = layer e j := by
  rw [place_layer w hw]
  simp [alongWire,kind,layer,hw]
  have aux {i j : Hue} (h : i = j) (a : Fin (height i)) (b : Fin (height j))
      (hab : a.val = b.val) : HEq a b := by
    subst j
    exact heq_of_eq (Fin.ext hab)
  exact aux hw _ _ rfl

variable [Field F]

def readWire (i : Hue) : Atom F → Wire F
  | .inl x => outlet x i
  | .inr ⟨w,_⟩ => w

theorem read_place (i : Hue) (c : Class) (w : Wire F) : readWire i (place c w) = w := rfl

theorem restore (i : Hue) (a : Atom F) (ha : kind a ≠ none) :
    place (kind a) (readWire i a) = a := by
  rcases a with x|⟨w,j⟩
  · exact (ha rfl).elim
  · simp [kind,place,readWire,pick,index,j.isLt,alongWire]

def nextPair (w : Wire F) (j : Fin (height (hue w.1)-1)) : Slots w.1 × Slots w.1 :=
  (⟨j.val,by omega⟩,⟨j.val+1,by omega⟩)

def left : Tag F → Atom F
  | .inl t => core t.1
  | .inr ⟨w,j⟩ => alongWire w (nextPair w j).1
def right : Tag F → Atom F
  | .inl t => near (outlet t.1 t.2)
  | .inr ⟨w,j⟩ => alongWire w (nextPair w j).2
def owner : Tag F → Link
  | .inl t => port t.1.1 t.2
  | .inr ⟨w,_⟩ => w.1

def joins (a b : Atom F) (t : Tag F) : Prop :=
  (a = left t ∧ b = right t) ∨ (a = right t ∧ b = left t)

def allowed (a b : Atom F) := a = b ∨ ∃ t, joins a b t

theorem allowed_symm {a b : Atom F} (h : allowed a b) : allowed b a := by
  rcases h with h|⟨t,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨t,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

theorem different (t : Tag F) : kind (left t) ≠ kind (right t) := by
  rcases t with ⟨x,i⟩|⟨w,j⟩
  · exact nofun
  · intro h
    have he : j.val = j.val+1 := congrArg index h
    omega

theorem tag_reads (i : Hue) (t : Tag F) (_hl : serves i (kind (left t)))
    (hr : serves i (kind (right t))) :
    readWire i (left t) = readWire i (right t) ∧
      (readWire i (left t)).1 = owner t := by
  rcases t with ⟨x,j⟩|⟨w,j⟩
  · change hue (port x.1 j) = i at hr
    rw [port_hue] at hr
    subst j
    exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem allowed_read {a b : Atom F} (i : Hue) (h : allowed a b)
    (ha : serves i (kind a)) (hb : serves i (kind b)) : readWire i a = readWire i b := by
  rcases h with rfl|⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · rfl
  · exact (tag_reads i t ha hb).1
  · exact (tag_reads i t hb ha).1.symm

end HG.KNRS.Tetra.Family
