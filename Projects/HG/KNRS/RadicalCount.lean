import Projects.HG.KNRS.RadicalBound

/-! # Nonsingular forms and a prescribed radical -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def nonsingMargin (q : ℕ) : ℝ := 1 - ((q:ℝ)-1)⁻¹

theorem nonsingMargin_nonneg {q : ℕ} (h : 1 < q) : 0 ≤ nonsingMargin q := by
  have ht : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q from h)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))

variable [Fintype K] [Fintype V]

omit [Fintype K] in
theorem nullity_eq_zero (B : Sym K V) : nullity B = 0 ↔ LinearMap.ker B.val = ⊥ :=
  Submodule.finrank_eq_zero

theorem singular_bound :
    (Nat.card {B : Sym K V // 1 ≤ nullity B} : ℝ) * ((Fintype.card K : ℝ)-1) ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  by_cases h : 1 ≤ finrank K V
  · have he := nullity_bound h
    have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
    rw [show tri 1 = 1 by decide, pow_one,pow_one,mul_assoc,margin,sub_mul,one_mul,
      inv_mul_cancel₀ hq] at he
    exact he
  · haveI : IsEmpty {B : Sym K V // 1 ≤ nullity B} := by
      constructor
      intro B
      exact h (B.property.trans (LinearMap.ker B.val.val).finrank_le)
    simp

theorem nonsing_lower :
    (Fintype.card K : ℝ)^tri (finrank K V) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // ¬ 1 ≤ nullity B} := by
  let bad (B : Sym K V) := 1 ≤ nullity B
  have hcard : Nat.card {B : Sym K V // ¬bad B} + Nat.card {B : Sym K V // bad B} =
      Nat.card (Sym K V) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have he := congrArg (Nat.cast (R := ℝ)) hcard
  rw [Nat.cast_add,card_sym,Nat.cast_pow] at he
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hb := (le_div_iff₀ (sub_pos.mpr hq)).mpr (singular_bound (K := K) (V := V))
  rw [nonsingMargin,mul_sub,mul_one,← div_eq_mul_inv]
  unfold bad at he
  linarith

omit [Fintype V] [Fintype K] in
theorem quotient_radical (A : Submodule K V) (B : Sym K (V ⧸ A))
    (h : LinearMap.ker B.val = ⊥) :
    LinearMap.ker (pull A.mkQ B).val = A := by
  refine le_antisymm ?_ (by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B)
  intro x hx
  have he : A.mkQ x ∈ LinearMap.ker B.val := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := A.mkQ_surjective y
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) z
  rw [h,Submodule.mem_bot] at he
  exact (Submodule.Quotient.mk_eq_zero A).mp he

theorem fixed_radical_lower (A : Submodule K V) :
    (Fintype.card K : ℝ)^tri (finrank K V-finrank K A) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // LinearMap.ker B.val = A} := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  letI : Fintype (V ⧸ A) := Fintype.ofFinite _
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← he]
  refine nonsing_lower.trans ?_
  let f (B : {B : Sym K (V ⧸ A) // ¬ 1 ≤ nullity B}) :
      {B : Sym K V // LinearMap.ker B.val = A} :=
    ⟨pull A.mkQ B.val,quotient_radical A B.val ((nullity_eq_zero B.val).mp
      (Nat.eq_zero_of_not_pos B.property))⟩
  apply Nat.cast_le.mpr
  refine Nat.card_le_card_of_injective f ?_
  intro B C h
  have hu := congrArg Subtype.val h
  exact Subtype.ext ((supportedEquiv A).injective (Subtype.ext hu))

end
end HG.KNRS.Tetra
