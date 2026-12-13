import Projects.HG.KNRS.FourierTransition
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # The frequency space of symmetric bilinear forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def symmetricSpace (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    AddSubgroup (LinearMap.BilinForm K V) where
  carrier := {B | B.IsSymm}
  zero_mem' := LinearMap.isSymm_zero
  add_mem' := fun h g => LinearMap.IsSymm.add h g
  neg_mem' := by
    intro B h
    change B.IsSymm at h
    refine ⟨fun x y => ?_⟩
    change - (B x y) = - (B y x)
    exact congrArg Neg.neg (show B x y = B y x from h.eq x y)

abbrev Sym (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  ↥(symmetricSpace K V)

theorem symmetric (B : Sym K V) : B.val.IsSymm := B.property

instance instSymFintype [Fintype V] [Fintype K] : Fintype (Sym K V) :=
  Fintype.ofInjective (fun B : Sym K V => fun x y => B.val x y) (by
    intro A B he
    exact Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y =>
      congrFun (congrFun he x) y))

def rk (B : Sym K V) := finrank K (LinearMap.range B.val)

@[simp] theorem rk_neg (B : Sym K V) : rk (-B) = rk B := by
  change finrank K (LinearMap.range (-B.val)) = _
  rw [LinearMap.range_neg]
  rfl

theorem rk_nullity [FiniteDimensional K V] (B : Sym K V) :
    rk B + finrank K (LinearMap.ker B.val) = finrank K V :=
  B.val.finrank_range_add_finrank_ker

@[simp] theorem rk_zero_iff [FiniteDimensional K V] (B : Sym K V) :
    rk B = 0 ↔ B = 0 := by
  rw [rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable {ι : Type} [Fintype ι] {b : Basis ι K V} {B : Sym K V}

theorem diagonal_coord (hb : B.val.IsOrthoᵢ b) (x : V) (i : ι) :
    B.val x (b i) = b.equivFun x i * B.val (b i) (b i) := by
  conv => lhs; rw [← b.sum_equivFun x]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single i]
  · rw [LinearMap.map_smul₂, smul_eq_mul]
  · intro j _ hj
    rw [LinearMap.map_smul₂, show B.val (b j) (b i) = 0 from hb hj, smul_zero]
  · simp

theorem diagonal_form (hb : B.val.IsOrthoᵢ b) (x : V) :
    B.val x x = ∑ i, B.val (b i) (b i) * (b.equivFun x i)^2 := by
  calc
    _ = B.val x (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, diagonal_coord hb, smul_eq_mul]
      ring

theorem diagonal_ker (hb : B.val.IsOrthoᵢ b) (x : V) :
    x ∈ LinearMap.ker B.val ↔ ∀ i, b.equivFun x i * B.val (b i) (b i) = 0 := by
  simp_rw [← diagonal_coord hb, LinearMap.mem_ker]
  exact ⟨fun h i => by rw [h]; rfl, fun h => b.ext h⟩

end
end HG.KNRS.Tetra
