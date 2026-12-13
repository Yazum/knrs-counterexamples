import Projects.HG.KNRS.FourProfile
import Projects.HG.KNRS.SubspaceChoices

/-! # Subspace choices for the three radicals and their intersections -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Four

structure Position (p : Profile) (R S T : Submodule K V) : Prop where
  core_dim : finrank K (core R S T) = p.u
  hull_dim : finrank K (hull R S T) = p.spanDim
  dim_a : finrank K R = p.a
  dim_b : finrank K S = p.b
  dim_c : finrank K T = p.c
  dim_bc : finrank K ↥(S ⊓ T) = p.bc
  dim_ca : finrank K ↥(T ⊓ R) = p.ca
  dim_ab : finrank K ↥(R ⊓ S) = p.ab

theorem position_of_pattern (A B C : Sym K V) :
    Position (pattern A B C) (rad A) (rad B) (rad C) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {R S T : Submodule K V} {p : Profile}

theorem Position.rot (h : Position p R S T) : Position p.rot S T R := by
  refine ⟨?_,?_,h.dim_b,h.dim_c,h.dim_a,h.dim_ca,h.dim_ab,h.dim_bc⟩
  · rw [show core S T R = core R S T by unfold core; ac_rfl]
    exact h.core_dim
  · rw [show hull S T R = hull R S T by unfold hull; ac_rfl]
    exact h.hull_dim

theorem Position.pair_dim [FiniteDimensional K V] (h : Position p R S T) :
    finrank K ↥((T ⊓ R) ⊔ (R ⊓ S)) = p.ca + p.ab - p.u := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) (R ⊓ S)
  have h0 : (T ⊓ R) ⊓ (R ⊓ S) = core R S T := by
    rw [← inf_assoc,inf_assoc T R R,inf_idem]
    unfold core
    ac_rfl
  rw [h0,h.core_dim,h.dim_ca,h.dim_ab] at he
  exact Nat.eq_sub_of_add_eq he

def Profile.lastExp (p : Profile) : ℝ :=
  spaceExp (p.ca+p.ab-p.u) p.a p.spanDim + spaceExp (p.ab+p.bc-p.u) p.b p.spanDim +
    spaceExp (p.bc+p.ca-p.u) p.c p.spanDim

def Profile.pairExp (p : Profile) : ℝ :=
  spaceExp p.u p.bc p.spanDim + spaceExp p.u p.ca p.spanDim + spaceExp p.u p.ab p.spanDim

def Profile.positionExp (p : Profile) (D : ℕ) : ℝ :=
  spaceExp 0 p.u D + (spaceExp p.u p.spanDim D + (p.pairExp + p.lastExp))

variable [Fintype V] [Fintype K] {X : Type} [Finite X] {e : ℝ} {n : ℕ}

theorem position_last (A B C : X → Submodule K V)
    (hp : ∀ x, Position p (A x) (B x) (C x))
    (hs : ∀ x y, hull (A x) (B x) (C x) = hull (A y) (B y) (C y))
    (hbc : ∀ x y, B x ⊓ C x = B y ⊓ C y)
    (hca : ∀ x y, C x ⊓ A x = C y ⊓ A y)
    (hab : ∀ x y, A x ⊓ B x = A y ⊓ B y)
    (endBound : ∀ x, AtMost (Fintype.card K)
      {y // A y = A x ∧ B y = B x ∧ C y = C x} n e) :
    AtMost (Fintype.card K) X (3 * finrank K V + n) (p.lastExp + e) := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact AtMost.empty Fintype.one_lt_card
  | inr h =>
    obtain ⟨o⟩ := h
    let L := hull (A o) (B o) (C o)
    let U := B o ⊓ C o
    let V' := C o ⊓ A o
    let W := A o ⊓ B o
    have ha (x : X) : V' ⊔ W ≤ A x ∧ A x ≤ L ∧ finrank K (A x) = p.a := by
      unfold V' W L
      rw [hca o x,hab o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_left.trans le_sup_left,(hp x).dim_a⟩
    have hb (x : X) : W ⊔ U ≤ B x ∧ B x ≤ L ∧ finrank K (B x) = p.b := by
      unfold W U L
      rw [hab o x,hbc o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right.trans le_sup_left,(hp x).dim_b⟩
    have hc (x : X) : U ⊔ V' ≤ C x ∧ C x ≤ L ∧ finrank K (C x) = p.c := by
      unfold U V' L
      rw [hbc o x,hca o x,hs o x]
      exact ⟨sup_le inf_le_right inf_le_left,le_sup_right,(hp x).dim_c⟩
    have hu := choose_three _ _ _ _ A B C ha hb hc endBound
    unfold U V' W L at hu
    rw [(hp o).pair_dim,(hp o).rot.pair_dim,(hp o).rot.rot.pair_dim,(hp o).hull_dim] at hu
    exact hu

end Four
end
end HG.KNRS.Tetra
