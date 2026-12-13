import Projects.HG.KNRS.Counting

/-! # A nullity condition after restriction to any fixed subspace -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtMost
variable [Fintype K] [Fintype V] {W : Type} [AddCommGroup W] [Module K W] [Fintype W]

theorem partial_form {s : ℕ} (hs : s ≤ finrank K W) :
    AtMost (Fintype.card K) {B : Sym K W // s ≤ nullity B} s
      ((tri (finrank K W) : ℝ) - tri s) := by
  rw [AtMost,budget,Real.rpow_sub (by positivity),Real.rpow_natCast,Real.rpow_natCast,
    le_div_iff₀ (pow_pos (margin_pos Fintype.one_lt_card) _),le_div_iff₀ (by positivity)]
  exact nullity_bound hs

theorem fixed_pull {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    AtMost (Fintype.card K) {B : Sym K V // pull f B - A = C} 0
      ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
  rw [AtMost,budget,pow_zero,div_one,Real.rpow_sub (by positivity),Real.rpow_natCast,
    Real.rpow_natCast,le_div_iff₀ (by positivity),mul_comm]
  exact le_of_eq (by exact_mod_cast affine_count hf A C)

theorem affine {f : W →ₗ[K] V} (hf : Function.Injective f) (A : Sym K W)
    {s : ℕ} (hs : s ≤ finrank K W) {X : Type} [Finite X] {g : X → Sym K V}
    (hg : Function.Injective g) (ht : ∀ x, s ≤ nullity (pull f (g x) - A)) :
    AtMost (Fintype.card K) X s ((tri (finrank K V) : ℝ) - tri s) := by
  let d (x : X) : {B : Sym K W // s ≤ nullity B} := ⟨pull f (g x)-A,ht x⟩
  have h (C : {B : Sym K W // s ≤ nullity B}) :
      AtMost (Fintype.card K) {x // d x = C} 0 ((tri (finrank K V) : ℝ) - tri (finrank K W)) := by
    let e (x : {x // d x = C}) : {B : Sym K V // pull f B - A = C.val} :=
      ⟨g x.val,congrArg Subtype.val x.property⟩
    refine inj e ?_ (fixed_pull hf _ _)
    intro x y he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (hg he')
  have hn := fibres Fintype.one_lt_card d (partial_form hs) h
  rw [Nat.add_zero,show (tri (finrank K W) : ℝ) - tri s +
    ((tri (finrank K V) : ℝ) - tri (finrank K W)) = tri (finrank K V) - (tri s : ℝ) by ring] at hn
  exact hn

end AtMost
end
end HG.KNRS.Tetra
