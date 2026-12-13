import Projects.HG.KNRS.Position
import Projects.HG.KNRS.FormStage

/-! # Families of pinned triples of a fixed pattern -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
structure Batch (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (p : Profile) (X : Type) where
  a : X → Sym K V
  b : X → Sym K V
  c : X → Sym K V
  inj : ∀ x y, a x = a y → b x = b y → c x = c y → x = y
  pat : ∀ x, pattern (a x) (b x) (c x) = p

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)

abbrev R (x : X) := rad (L.a x)
abbrev S (x : X) := rad (L.b x)
abbrev T (x : X) := rad (L.c x)
abbrev U (x : X) := core (L.R x) (L.S x) (L.T x)
abbrev H (x : X) := hull (L.R x) (L.S x) (L.T x)
abbrev P (x : X) := L.S x ⊓ L.T x
abbrev Q (x : X) := L.T x ⊓ L.R x
abbrev J (x : X) := L.R x ⊓ L.S x

def rot : Batch K V p.rot X where
  a := L.b
  b := L.c
  c := L.a
  inj x y h₁ h₂ h₃ := L.inj x y h₃ h₁ h₂
  pat x := (pattern_rotate _ _ _).trans (congrArg Profile.rot (L.pat x))

def restrict (f : X → Prop) : Batch K V p {x // f x} where
  a x := L.a x.val
  b x := L.b x.val
  c x := L.c x.val
  inj x y ha hb hc := Subtype.ext (L.inj x.val y.val ha hb hc)
  pat x := L.pat x.val

theorem position (x : X) : Position p (L.R x) (L.S x) (L.T x) := by
  have h := position_of_pattern (L.a x) (L.b x) (L.c x)
  rw [L.pat] at h
  exact h

variable [Fintype K] [Fintype V] [Finite X]
local notation "D" => finrank K V
local notation "q" => Fintype.card K

theorem forms (h₁ : ∀ x y, L.R x = L.R y) (h₂ : ∀ x y, L.S x = L.S y)
    (h₃ : ∀ x y, L.T x = L.T y) :
    AtMost q X (2*D) (p.formExp D) :=
  fixed_radicals L.a L.b L.c L.inj L.pat h₁ h₂ h₃

theorem after_pairs (hs : ∀ x y, L.H x = L.H y)
    (h₁ : ∀ x y, L.P x = L.P y) (h₂ : ∀ x y, L.Q x = L.Q y)
    (h₃ : ∀ x y, L.J x = L.J y) :
    AtMost q X (5*D) (p.lastExp + p.formExp D) := by
  rw [show 5*D = 3*D+2*D by omega]
  apply position_last L.R L.S L.T L.position hs h₁ h₂ h₃
  intro x
  exact (L.restrict (fun y => L.R y = L.R x ∧ L.S y = L.S x ∧ L.T y = L.T x)).forms
    (fun y z => y.property.1.trans z.property.1.symm)
    (fun y z => y.property.2.1.trans z.property.2.1.symm)
    (fun y z => y.property.2.2.trans z.property.2.2.symm)

theorem after_hull (hu : ∀ x y, L.U x = L.U y) (hs : ∀ x y, L.H x = L.H y) :
    AtMost q X (8*D) (p.pairExp + (p.lastExp + p.formExp D)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.P x ∧ L.P x ≤ L.H o ∧ finrank K (L.P x) = p.bc := by
      rw [hu o x,hs o x]
      exact ⟨le_inf (inf_le_left.trans inf_le_right) inf_le_right,
        inf_le_right.trans le_sup_right,(L.position x).dim_bc⟩
    have h₂ (x : X) : L.U o ≤ L.Q x ∧ L.Q x ≤ L.H o ∧ finrank K (L.Q x) = p.ca := by
      rw [hu o x,hs o x]
      exact ⟨le_inf inf_le_right (inf_le_left.trans inf_le_left),
        inf_le_left.trans le_sup_right,(L.position x).dim_ca⟩
    have h₃ (x : X) : L.U o ≤ L.J x ∧ L.J x ≤ L.H o ∧ finrank K (L.J x) = p.ab := by
      rw [hu o x,hs o x]
      exact ⟨inf_le_left,inf_le_left.trans (le_sup_left.trans le_sup_left),(L.position x).dim_ab⟩
    have he (x : X) := (L.restrict (fun y => L.P y = L.P x ∧ L.Q y = L.Q x ∧
      L.J y = L.J x)).after_pairs (fun y z => hs y.val z.val)
        (fun y z => y.property.1.trans z.property.1.symm)
        (fun y z => y.property.2.1.trans z.property.2.1.symm)
        (fun y z => y.property.2.2.trans z.property.2.2.symm)
    have hf := choose_three _ _ _ _ L.P L.Q L.J h₁ h₂ h₃ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    have hH : finrank K (L.H o) = p.spanDim := (L.position o).hull_dim
    rw [hU,hH,show 3*D+5*D = 8*D by omega] at hf
    exact hf

end Batch
end Four
end
end HG.KNRS.Tetra
