import Projects.HG.KNRS.SymmetricCoordinates

/-! # Symmetric forms on quotients and subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type} [AddCommGroup W] [Module K W]

def pull (f : V →ₗ[K] W) : Sym K W →+ Sym K V where
  toFun B := asSym (B.val.compl₁₂ f f) ⟨fun x y => (symmetric B).eq (f x) (f y)⟩
  map_zero' := by apply sym_ext; intros; rfl
  map_add' := by intros; apply sym_ext; intros; rfl

@[simp] theorem pull_eval (f : V →ₗ[K] W) (B : Sym K W) (x y : V) :
    (pull f B).val x y = B.val (f x) (f y) := rfl

theorem swap (B : Sym K V) (x y : V) : B.val x y = B.val y x :=
  (symmetric B).eq x y

theorem pull_cancel {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    (B : Sym K W) : pull g (pull f B) = B := by
  have he (x : W) : f (g x) = x := DFunLike.congr_fun h x
  apply sym_ext
  intro x y
  simp only [pull_eval,he]

theorem pull_onto {f : V →ₗ[K] W} (hf : Function.Injective f) :
    Function.Surjective (pull f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact fun B => ⟨pull g B,pull_cancel hg B⟩

theorem pull_ker (f : V →ₗ[K] W) (B : Sym K W) :
    LinearMap.ker f ≤ LinearMap.ker (pull f B).val := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  simp [hx]

theorem pull_recover {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    {B : Sym K V} (hb : LinearMap.ker f ≤ LinearMap.ker B.val) :
    pull f (pull g B) = B := by
  have he (x : V) : B.val (g (f x)) = B.val x := by
    have hh : g (f x) - x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun h (f x)
    have hz := hb hh
    rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  apply sym_ext
  intro x y
  rw [pull_eval,pull_eval,he,swap B x,he,swap]

def supportedEquiv (A : Submodule K V) :
    Sym K (V ⧸ A) ≃ {B : Sym K V // A ≤ LinearMap.ker B.val} := by
  let h := A.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.mkQ_surjective)
  let g := h.choose
  have hg : A.mkQ.comp g = LinearMap.id := h.choose_spec
  exact {
    toFun := fun B => ⟨pull A.mkQ B,by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B⟩
    invFun := fun B => pull g B.val
    left_inv := pull_cancel hg
    right_inv := fun B => Subtype.ext (pull_recover hg (by rw [Submodule.ker_mkQ]; exact B.property)) }

theorem supported_count [Finite V] [Fintype K] (A : Submodule K V) :
    Nat.card {B : Sym K V // A ≤ LinearMap.ker B.val} =
      (Fintype.card K) ^ tri (finrank K V - finrank K A) := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← Nat.card_congr (supportedEquiv A),card_sym,he]

end
end HG.KNRS.Tetra
