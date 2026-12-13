import Projects.HG.KNRS.InverseForm

/-! # How a small rank of a difference restricts the two inverse forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [FiniteDimensional K V]

abbrev Common (R S : Submodule K V) := (R ⊔ S).dualAnnihilator

def fstIn (R S : Submodule K V) : Common R S →ₗ[K] R.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_left)

def sndIn (R S : Submodule K V) : Common R S →ₗ[K] S.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_right)

def sharedDiff (B : AtRad R) (C : AtRad S) : Sym K (Common R S) :=
  pull (fstIn R S) B.inverseForm - pull (sndIn R S) C.inverseForm

abbrev agreement (B : AtRad R) (C : AtRad S) := LinearMap.ker (B.val - C.val).val

omit [FiniteDimensional K V] in
theorem agree_iff (B : AtRad R) (C : AtRad S) (x : V) :
    x ∈ agreement B C ↔ B.val.val x = C.val.val x := by
  change B.val.val x - C.val.val x = 0 ↔ _
  exact sub_eq_zero

omit [FiniteDimensional K V] in
theorem shared_radical (B : AtRad R) (C : AtRad S) : R ⊓ S ≤ agreement B C := by
  intro x hx
  rw [agree_iff]
  have hb : x ∈ LinearMap.ker B.val.val := B.property.symm.le hx.1
  have hc : x ∈ LinearMap.ker C.val.val := C.property.symm.le hx.2
  exact (LinearMap.mem_ker.mp hb).trans (LinearMap.mem_ker.mp hc).symm

def sharedImage (B : AtRad R) (C : AtRad S) : agreement B C →ₗ[K] Common R S :=
  LinearMap.codRestrict _ (LinearMap.comp B.val.val (agreement B C).subtype) fun x => by
    rw [Common,Submodule.dualAnnihilator_sup_eq]
    change B.val.val x.val ∈ R.dualAnnihilator ⊓ S.dualAnnihilator
    refine ⟨(B.onto x).property,?_⟩
    rw [(agree_iff B C _).mp x.property]
    exact (C.onto x).property

theorem sharedImage_ker (B : AtRad R) (C : AtRad S) :
    LinearMap.ker (B.sharedImage C) = (R ⊓ S).comap (agreement B C).subtype := by
  rw [sharedImage,LinearMap.ker_codRestrict,LinearMap.ker_comp]
  ext x
  rw [Submodule.mem_comap,Submodule.mem_comap,Submodule.mem_inf]
  have hb (v : V) : v ∈ R ↔ B.val.val v = 0 := by rw [← LinearMap.mem_ker,B.property]
  have hc (v : V) : v ∈ S ↔ C.val.val v = 0 := by rw [← LinearMap.mem_ker,C.property]
  rw [hb,hc]
  change B.val.val x.val = 0 ↔ B.val.val x.val = 0 ∧ C.val.val x.val = 0
  rw [(agree_iff B C _).mp x.property,and_self]

theorem sharedImage_range (B : AtRad R) (C : AtRad S) :
    LinearMap.range (B.sharedImage C) ≤ LinearMap.ker (B.sharedDiff C).val := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro f
  let z := B.sharedImage C x
  have hb : fstIn R S z = B.onto x := Subtype.ext rfl
  have hc : sndIn R S z = C.onto x := Subtype.ext ((agree_iff B C _).mp x.property)
  change B.inverseForm.val (fstIn R S z) (fstIn R S f) -
    C.inverseForm.val (sndIn R S z) (sndIn R S f) = 0
  rw [hb,hc,inverse_image,inverse_image,sub_eq_zero]
  rfl

theorem difference_dim (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) = finrank K (LinearMap.range (B.sharedImage C)) + finrank K ↥(R ⊓ S) := by
  have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(B.agreement C)) (V₂ := ↥(Common R S)) (B.sharedImage C)
  rw [sharedImage_ker,(Submodule.comapSubtypeEquivOfLe (B.shared_radical C)).finrank_eq] at he
  exact he.symm

theorem difference_cost (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) - finrank K ↥(R ⊓ S) ≤ nullity (B.sharedDiff C) := by
  rw [difference_dim,Nat.add_sub_cancel]
  exact Submodule.finrank_mono (B.sharedImage_range C)

end AtRad
end
end HG.KNRS.Tetra
