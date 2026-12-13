import Projects.HG.KNRS.FixedPattern

/-! # A joint count with one freely chosen inverse form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

def Profile.countExp (p : Profile) (D : ℕ) : ℝ :=
  p.positionExp D + p.formExp D

def Profile.best (p : Profile) (D : ℕ) : ℝ :=
  min (p.countExp D) (min (p.rot.countExp D) (p.rot.rot.countExp D))

namespace Batch
variable {p : Profile} {X : Type} (L : Batch K V p X)
variable [Fintype K] [Fintype V] [Finite X]
local notation "D" => finrank K V
local notation "q" => Fintype.card K

theorem after_core (hu : ∀ x y, L.U x = L.U y) :
    AtMost q X (9*D) (spaceExp p.u p.spanDim D +
      (p.pairExp + (p.lastExp + p.formExp D))) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    have h₁ (x : X) : L.U o ≤ L.H x ∧ L.H x ≤ ⊤ ∧ finrank K (L.H x) = p.spanDim := by
      rw [hu o x]
      exact ⟨inf_le_right.trans le_sup_right,le_top,(L.position x).hull_dim⟩
    have he (x : X) := (L.restrict (fun y => L.H y = L.H x)).after_hull
      (fun y z => hu y.val z.val) (fun y z => y.property.trans z.property.symm)
    have hf := choose_space _ _ L.H h₁ he
    have hU : finrank K (L.U o) = p.u := (L.position o).core_dim
    rw [hU,finrank_top,show D+8*D = 9*D by omega] at hf
    exact hf

include L in
theorem upper : AtMost q X (10*D) (p.countExp D) := by
  have h₁ (x : X) : ⊥ ≤ L.U x ∧ L.U x ≤ ⊤ ∧ finrank K (L.U x) = p.u :=
    ⟨bot_le,le_top,(L.position x).core_dim⟩
  have he (x : X) := (L.restrict (fun y => L.U y = L.U x)).after_core
    (fun y z => y.property.trans z.property.symm)
  have hf := choose_space _ _ L.U h₁ he
  rw [finrank_bot,finrank_top,show D+9*D = 10*D by omega] at hf
  simpa only [Profile.countExp,Profile.positionExp,add_assoc] using hf

include L in
theorem best_upper : AtMost q X (10*D) (p.best D) := by
  unfold Profile.best
  rcases le_total (p.rot.countExp D) (p.rot.rot.countExp D) with h|h
  · rw [min_eq_left h]
    rcases le_total (p.countExp D) (p.rot.countExp D) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.upper
  · rw [min_eq_right h]
    rcases le_total (p.countExp D) (p.rot.rot.countExp D) with h'|h'
    · rw [min_eq_left h']; exact L.upper
    · rw [min_eq_right h']; exact L.rot.rot.upper

end Batch
end Four
end
end HG.KNRS.Tetra
