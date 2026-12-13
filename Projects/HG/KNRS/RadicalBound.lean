import Projects.HG.KNRS.FormFibres

/-! # The radical cost, with the leading constant retained -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem small_plane {s : ℕ} (A : Submodule K V) (hs : s ≤ finrank K A) :
    ∃ S : Planes K V s, S.val ≤ A := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hs
  have hg := hf.map' A.subtype (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  refine ⟨framePlane ⟨_,hg⟩,Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)⟩
  intro i
  exact (f i).property

def nullity (B : Sym K V) := finrank K (LinearMap.ker B.val)

theorem tri_split {s n : ℕ} (hs : s ≤ n) :
    s*(n-s) + tri (n-s) + tri s = tri n := by
  have he := twice_tri n
  have hf := twice_tri (n-s)
  have hg := twice_tri s
  have hu : n*(n+1) = (n-s)*(n-s+1) + s*(s+1) + 2*(s*(n-s)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hs]
    ring
  omega

variable [Fintype K] [Fintype V]

theorem nullity_plane_bound (s : ℕ) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) ≤
      Nat.card (Planes K V s) * (Fintype.card K : ℝ) ^ tri (finrank K V-s) := by
  let S (B : {B : Sym K V // s ≤ nullity B}) :=
    (small_plane (LinearMap.ker B.val.val) B.property).choose
  apply fibre_card_le S
  intro T
  let F (B : {B // S B = T}) : {B : Sym K V // T.val ≤ LinearMap.ker B.val} :=
    ⟨B.val.val, by
      refine le_trans (le_of_eq (congrArg Subtype.val B.property.symm)) ?_
      exact (small_plane (LinearMap.ker B.val.val.val) B.val.property).choose_spec⟩
  have hF : Function.Injective F := by
    intro a b he
    have hu := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hu)
  have h := Nat.card_le_card_of_injective F hF
  rw [supported_count T.val,T.property] at h
  exact_mod_cast h

theorem nullity_bound {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  have hm := pow_nonneg (margin_pos (Fintype.one_lt_card (α := K))).le s
  have h := mul_le_mul_of_nonneg_right (nullity_plane_bound (K := K) (V := V) s) hm
  rw [mul_right_comm (Nat.card (Planes K V s) : ℝ)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (planes_upper s) (by positivity))
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (Fintype.card K : ℝ)^tri s)).trans ?_
  rw [← pow_add,← pow_add,tri_split hs]

end
end HG.KNRS.Tetra
