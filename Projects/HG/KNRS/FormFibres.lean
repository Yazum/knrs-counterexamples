import Projects.HG.KNRS.Pullback
import Projects.HG.KNRS.Planes

/-! # Uniform fibres of restriction of symmetric forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def shiftFibre (f : X →+ Y) (hf : Function.Surjective f) (y z : Y) :
    {x // f x = y} ≃ {x // f x = z} :=
  let a := (hf (z-y)).choose
  have ha : f a = z-y := (hf (z-y)).choose_spec
  { toFun x := ⟨x.val + a, by rw [map_add,x.property,ha]; abel⟩
    invFun x := ⟨x.val - a, by rw [map_sub,x.property,ha]; abel⟩
    left_inv x := Subtype.ext (add_sub_cancel_right _ _)
    right_inv x := Subtype.ext (sub_add_cancel _ _) }

theorem onto_card [Finite X] [Finite Y] (f : X →+ Y) (hf : Function.Surjective f) (y : Y) :
    Nat.card Y * Nat.card {x // f x = y} = Nat.card X :=
  (fibre_card_eq f (fun z => Nat.card_congr (shiftFibre f hf z y))).symm

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype K] [Fintype V] [Fintype W]

theorem restriction_count {f : W →ₗ[K] V} (hf : Function.Injective f)
    (C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B = C} = (Fintype.card K)^tri (finrank K V) := by
  rw [← card_sym,← card_sym,onto_card _ (pull_onto hf)]

theorem affine_count {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B - A = C} = (Fintype.card K)^tri (finrank K V) := by
  simp only [sub_eq_iff_eq_add]
  exact restriction_count hf _

end
end HG.KNRS.Tetra
