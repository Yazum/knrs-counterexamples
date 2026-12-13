import Projects.HG.KNRS.TripleRadical

/-! # A pinned four-point pattern in the symmetric matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Profile where
  u : ℕ
  spanDim : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  bc : ℕ
  ca : ℕ
  ab : ℕ
  t₁ : ℕ
  t₂ : ℕ
  t₃ : ℕ
  deriving DecidableEq

def Profile.rot (p : Profile) : Profile :=
  ⟨p.u,p.spanDim,p.b,p.c,p.a,p.ca,p.ab,p.bc,p.t₂,p.t₃,p.t₁⟩

abbrev rad (A : Sym K V) := LinearMap.ker A.val

abbrev core (R S T : Submodule K V) := R ⊓ S ⊓ T
abbrev hull (R S T : Submodule K V) := R ⊔ S ⊔ T

def excess (A B : Sym K V) := nullity (A-B) - finrank K ↥(rad A ⊓ rad B)

def pattern (A B C : Sym K V) : Profile :=
  ⟨finrank K (core (rad A) (rad B) (rad C)),finrank K (hull (rad A) (rad B) (rad C)),
    nullity A,nullity B,nullity C,finrank K ↥(rad B ⊓ rad C),finrank K ↥(rad C ⊓ rad A),
    finrank K ↥(rad A ⊓ rad B),excess B C,excess C A,excess A B⟩

theorem pattern_rotate (A B C : Sym K V) : pattern B C A = (pattern A B C).rot := by
  unfold pattern Profile.rot
  rw [show core (rad B) (rad C) (rad A) = core (rad A) (rad B) (rad C) by unfold core; ac_rfl,
    show hull (rad B) (rad C) (rad A) = hull (rad A) (rad B) (rad C) by unfold hull; ac_rfl]

theorem nullity_comm (A B : Sym K V) : nullity (A-B) = nullity (B-A) := by
  rw [← neg_sub B A]
  change finrank K (LinearMap.ker (-(B-A).val)) = _
  rw [LinearMap.ker_neg]
  rfl

theorem excess_comm (A B : Sym K V) : excess A B = excess B A := by
  rw [excess,excess,nullity_comm A B,inf_comm]

variable [Fintype V]

theorem excess_sum (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊓ rad B) = nullity (A-B) :=
  AtRad.excess_add (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩

theorem excess_cap (A B : Sym K V) :
    excess A B + finrank K ↥(rad A ⊔ rad B) ≤ finrank K V := by
  have h := AtRad.excess_le (R := rad A) (S := rad B) ⟨A,rfl⟩ ⟨B,rfl⟩
  rw [add_comm]
  exact (Nat.add_le_add_left h _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq (rad A ⊔ rad B))

theorem excess_dim (A B : Sym K V) : excess A B ≤ finrank K V :=
  (Nat.le_add_right _ _).trans (excess_cap A B)

def Profile.formExp (p : Profile) (D : ℕ) : ℝ :=
  tri (D-p.a) + (((tri (D-p.b) : ℝ) - tri p.t₃) +
    ((tri (D-p.c) : ℝ) - tri p.t₂))

end Four
end
end HG.KNRS.Tetra
