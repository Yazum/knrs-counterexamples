import Projects.HG.KNRS.FourProfile

/-! # Four-point pattern counts after the three radicals have been chosen -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {p : Profile}

theorem fixed_radicals (A B C : X → Sym K V)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    (hp : ∀ x, pattern (A x) (B x) (C x) = p)
    (ha : ∀ x y, rad (A x) = rad (A y)) (hb : ∀ x y, rad (B x) = rad (B y))
    (hc : ∀ x y, rad (C x) = rad (C y)) :
    AtMost (Fintype.card K) X (2 * finrank K V) (p.formExp (finrank K V)) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let a (x : X) : AtRad (rad (A o)) := ⟨A x,ha x o⟩
    let b (x : X) : AtRad (rad (B o)) := ⟨B x,hb x o⟩
    let c (x : X) : AtRad (rad (C o)) := ⟨C x,hc x o⟩
    have h1 (x : X) : p.t₃ ≤ (b x).excess (a x) := by
      change _ ≤ nullity (B x-A x) - finrank K ↥(rad (B o) ⊓ rad (A o))
      rw [hb o x,ha o x,← hp x]
      exact (excess_comm (A x) (B x)).le
    have h2 (x : X) : p.t₂ ≤ (c x).excess (a x) := by
      change _ ≤ nullity (C x-A x) - finrank K ↥(rad (C o) ⊓ rad (A o))
      rw [hc o x,ha o x,← hp x]
      exact le_rfl
    have hu := AtRad.triple_bound a b c (fun x y h₁ h₂ h₃ =>
      hi x y (congrArg Subtype.val h₁) (congrArg Subtype.val h₂) (congrArg Subtype.val h₃))
      h1 h2
    refine AtMost.mono Fintype.one_lt_card hu ?_ ?_
    · rw [← hp o,two_mul]
      exact Nat.add_le_add (excess_dim _ _) (excess_dim _ _)
    · rw [← hp o]
      simp only [AtRad.allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
      exact le_rfl

end Four
end
end HG.KNRS.Tetra
