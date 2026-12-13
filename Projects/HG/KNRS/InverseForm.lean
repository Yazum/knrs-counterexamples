import Projects.HG.KNRS.RadicalDistribution

/-! # A symmetric form encoded by its radical and its inverse form

The ambient matrix chart suffices. For fixed radical R the inverse is an
ordinary symmetric form on the annihilator of R. Keeping the space fixed
makes it possible to count joint restrictions without transport of bases.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev AtRad (R : Submodule K V) := {B : Sym K V // LinearMap.ker B.val = R}

theorem range_eq_annihilator [FiniteDimensional K V] (B : Sym K V) :
    LinearMap.range B.val = (LinearMap.ker B.val).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    rw [swap,LinearMap.mem_ker.mp hy]
    rfl
  · have h1 := rk_nullity B
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B.val)
    unfold rk at h1
    exact Nat.add_right_cancel ((h1.trans h2.symm).trans (Nat.add_comm _ _))

namespace AtRad

variable {R : Submodule K V} [FiniteDimensional K V]

theorem full_range (B : AtRad R) :
    LinearMap.range B.val.val = R.dualAnnihilator := by
  rw [range_eq_annihilator,B.property]

def onto (B : AtRad R) : V →ₗ[K] R.dualAnnihilator :=
  B.val.val.codRestrict _ fun x => by
    rw [← full_range B]
    exact ⟨x,rfl⟩

theorem onto_surjective (B : AtRad R) : Function.Surjective (onto B) := by
  intro f
  have hf : f.val ∈ LinearMap.range B.val.val := (full_range B).symm.le f.property
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,Subtype.ext hx⟩

omit [FiniteDimensional K V] in
theorem exists_section {W : Type} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) : ∃ g : W →ₗ[K] V, f.comp g = LinearMap.id :=
  f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)

def sectionMap (B : AtRad R) : R.dualAnnihilator →ₗ[K] V :=
  (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose

theorem section_spec (B : AtRad R) (f : R.dualAnnihilator) :
    B.val.val (sectionMap B f) = f.val := by
  have he : (onto B).comp (sectionMap B) = LinearMap.id :=
    (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose_spec
  have h : onto B (sectionMap B f) = f := DFunLike.congr_fun he f
  exact congrArg Subtype.val h

def inverseForm (B : AtRad R) : Sym K R.dualAnnihilator := pull (sectionMap B) B.val

theorem inverse_apply (B : AtRad R) (f g : R.dualAnnihilator) :
    (inverseForm B).val f g = f.val (sectionMap B g) := by
  rw [inverseForm,pull_eval,section_spec]

theorem inverse_image (B : AtRad R) (x : V) (f : R.dualAnnihilator) :
    (inverseForm B).val (onto B x) f = f.val x := by
  rw [inverse_apply]
  change B.val.val x (sectionMap B f) = _
  rw [swap,section_spec]

theorem image_of_inverse {B : AtRad R} {x : V} {g : R.dualAnnihilator}
    (h : ∀ f : R.dualAnnihilator, (inverseForm B).val g f = f.val x) :
    g = onto B x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have he := h (onto B y)
  rw [swap,inverse_image] at he
  exact he.trans (swap B.val y x)

theorem inverse_injective : Function.Injective (inverseForm (R := R)) := by
  intro B C he
  apply Subtype.ext
  apply sym_ext
  intro x y
  have h : onto B x = onto C x := by
    apply image_of_inverse
    intro f
    rw [← he,inverse_image]
  exact DFunLike.congr_fun (congrArg Subtype.val h) y

end AtRad
end
end HG.KNRS.Tetra
