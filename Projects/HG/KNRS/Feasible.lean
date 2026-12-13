import Projects.HG.KNRS.Position

/-! # Dimension constraints in the pinned matrix chart -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Feasible (p : Profile) (D : ℕ) : Prop where
  core_bc : p.u ≤ p.bc
  core_ca : p.u ≤ p.ca
  core_ab : p.u ≤ p.ab
  hull_le : p.spanDim ≤ D
  balance : p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u
  sum_bc : p.b + p.c ≤ p.spanDim + p.bc
  sum_ca : p.c + p.a ≤ p.spanDim + p.ca
  sum_ab : p.a + p.b ≤ p.spanDim + p.ab
  cap_bc : p.t₁ + p.b + p.c ≤ D + p.bc
  cap_ca : p.t₂ + p.c + p.a ≤ D + p.ca
  cap_ab : p.t₃ + p.a + p.b ≤ D + p.ab

variable {R S T : Submodule K V} {p : Profile} [FiniteDimensional K V]

theorem Position.sum_bc (h : Position p R S T) : p.b + p.c ≤ p.spanDim + p.bc := by
  rw [← h.dim_b,← h.dim_c,← h.hull_dim,← h.dim_bc,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono
    (sup_le (le_sup_right.trans le_sup_left) le_sup_right)) le_rfl

theorem Position.balance (h : Position p R S T) :
    p.spanDim + p.ab + p.bc + p.ca ≤ p.a + p.b + p.c + p.u := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq R (S ⊔ T)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have hh : R ⊔ (S ⊔ T) = hull R S T := (sup_assoc _ _ _).symm
  have hc : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  have hl : (T ⊓ R) ⊔ (R ⊓ S) ≤ R ⊓ (S ⊔ T) :=
    sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_right))
      (le_inf inf_le_left (inf_le_right.trans le_sup_left))
  have h4 := Submodule.finrank_mono hl
  rw [h.dim_bc,h.dim_b,h.dim_c] at h1
  rw [hh,h.hull_dim,h.dim_a] at h2
  rw [hc,h.core_dim,h.dim_ca,h.dim_ab] at h3
  omega

omit [FiniteDimensional K V] in
theorem pair_cap [Fintype V] (A B : Sym K V) :
    excess A B + nullity A + nullity B ≤ finrank K V + finrank K ↥(rad A ⊓ rad B) := by
  have h1 := excess_cap A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rad A) (rad B)
  unfold nullity
  unfold rad at *
  omega

omit [FiniteDimensional K V] in
theorem pattern_feasible [Fintype V] (A B C : Sym K V) :
    Feasible (pattern A B C) (finrank K V) := by
  have h := position_of_pattern A B C
  exact ⟨Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_left)),
    Submodule.finrank_mono inf_le_left,(hull (rad A) (rad B) (rad C)).finrank_le,
    h.balance,h.sum_bc,h.rot.sum_bc,h.rot.rot.sum_bc,pair_cap B C,pair_cap C A,pair_cap A B⟩

end Four
end
end HG.KNRS.Tetra
