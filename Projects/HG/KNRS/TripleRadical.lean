import Projects.HG.KNRS.InverseCount
import Projects.HG.KNRS.FactorCount

/-! # Two independent rank constraints once one form is fixed -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable [Fintype K] [Fintype V] {X : Type} [Finite X] {R S T : Submodule K V}

def allowance (R : Submodule K V) (s : ℕ) : ℝ :=
  (tri (finrank K V-finrank K R) : ℝ) - tri s

theorem triple_bound (A : X → AtRad R) (B : X → AtRad S) (C : X → AtRad T)
    (hi : ∀ x y, A x = A y → B x = B y → C x = C y → x = y)
    {s t : ℕ} (hb : ∀ x, s ≤ (B x).excess (A x)) (hc : ∀ x, t ≤ (C x).excess (A x)) :
    AtMost (Fintype.card K) X (s+t) (allowance R 0 + (allowance S s + allowance T t)) := by
  have hp : 1 < Fintype.card K := Fintype.one_lt_card
  have ha : AtMost (Fintype.card K) (AtRad R) 0 (allowance R 0) := by
    rw [allowance,show tri 0 = 0 by decide,Nat.cast_zero,sub_zero]
    exact free_bound R
  rw [← Nat.zero_add (s+t)]
  apply AtMost.split hp A ha
  intro x
  let Y := {y // A y = A x}
  let b (y : Y) : {b : AtRad S // s ≤ b.excess (A x)} :=
    ⟨B y.val,by have hh := hb y.val; rw [y.property] at hh; exact hh⟩
  let c (y : Y) : {c : AtRad T // t ≤ c.excess (A x)} :=
    ⟨C y.val,by have hh := hc y.val; rw [y.property] at hh; exact hh⟩
  apply AtMost.pair hp b c (relative_bound (A x) s S) (relative_bound (A x) t T)
  intro y z h₁ h₂
  have he₁ := congrArg Subtype.val h₁
  have he₂ := congrArg Subtype.val h₂
  exact Subtype.ext (hi _ _ (y.property.trans z.property.symm) he₁ he₂)

end AtRad
end
end HG.KNRS.Tetra
