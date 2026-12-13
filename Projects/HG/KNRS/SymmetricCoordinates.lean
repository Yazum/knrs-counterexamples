import Projects.HG.KNRS.SymmetricSpace
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Independent coefficients of a symmetric form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def tri (n : ℕ) := (n+1).choose 2

theorem twice_tri (n : ℕ) : 2 * tri n = n * (n+1) := by
  rw [tri,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (n+1)]
  have he := Nat.even_mul_succ_self n
  exact Nat.mul_div_cancel' he.two_dvd

@[ext] theorem sym_ext {A B : Sym K V} (h : ∀ x y, A.val x y = B.val x y) : A = B :=
  Subtype.ext (LinearMap.ext fun x => LinearMap.ext (h x))

variable {ι : Type} [Fintype ι] (b : Basis ι K V)

def formCoordinates (A : Sym K V) : Sym2 ι → K :=
  Sym2.lift ⟨fun i j => A.val (b i) (b j), fun i j => (symmetric A).eq (b i) (b j)⟩

omit [Fintype ι] in
theorem coordinates_value (A : Sym K V) (i j : ι) :
    formCoordinates b A s(i,j) = A.val (b i) (b j) := rfl

def unpack (f : Sym2 ι → K) : LinearMap.BilinForm K V :=
  Matrix.toBilin b (Matrix.of fun i j => f s(i,j))

theorem unpack_apply (f : Sym2 ι → K) (i j : ι) :
    unpack b f (b i) (b j) = f s(i,j) := by
  rw [unpack,← LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_toBilin]
  rfl

theorem unpack_symm (f : Sym2 ι → K) : (unpack b f).IsSymm := by
  have he : unpack b f = (unpack b f).flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change unpack b f (b i) (b j) = unpack b f (b j) (b i)
    rw [unpack_apply,unpack_apply,Sym2.eq_swap]
  exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩

def asSym (B : LinearMap.BilinForm K V) (h : B.IsSymm) : Sym K V :=
  ⟨B,⟨fun x y => h.eq x y⟩⟩

def symEquiv : Sym K V ≃ (Sym2 ι → K) where
  toFun := formCoordinates b
  invFun f := asSym (unpack b f) (unpack_symm b f)
  left_inv A := by
    refine Subtype.ext (b.ext fun i => b.ext fun j => ?_)
    exact unpack_apply b (formCoordinates b A) i j
  right_inv f := by
    funext e
    induction e using Sym2.ind with
    | _ i j => exact unpack_apply b f i j

theorem card_sym [Finite V] [Fintype K] :
    Nat.card (Sym K V) = (Fintype.card K)^tri (finrank K V) := by
  rw [Nat.card_congr (symEquiv (Module.finBasis K V)),Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Sym2.card,Fintype.card_fin,tri]

end
end HG.KNRS.Tetra
