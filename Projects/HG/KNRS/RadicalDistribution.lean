import Projects.HG.KNRS.RadicalCount

/-! # Dimension of the radical of a uniform symmetric form, Lemma 5.1(i) -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_ge {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, R ≤ (Nat.card {x // f x = b} : ℝ)) :
    Nat.card β * R ≤ (Nat.card α : ℝ) := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  simpa only [nsmul_eq_mul,sum_const,card_univ,Nat.card_eq_fintype_card (α := β)] using
    (sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ))
      (fun b _ => h b))

variable [Fintype K] [Fintype V]

theorem nullity_exact_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^tri (finrank K V) * margin (Fintype.card K)^s *
      nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // nullity B = s} * (Fintype.card K : ℝ)^tri s := by
  let rad (B : {B : Sym K V // nullity B = s}) : Planes K V s :=
    ⟨LinearMap.ker B.val.val,B.property⟩
  have hf (A : Planes K V s) : (Fintype.card K : ℝ)^tri (finrank K V-s) *
      nonsingMargin (Fintype.card K) ≤ Nat.card {B // rad B = A} := by
    have hl := fixed_radical_lower A.val
    rw [A.property] at hl
    refine hl.trans (Nat.cast_le.mpr ?_)
    let f (B : {B : Sym K V // LinearMap.ker B.val = A.val}) : {B // rad B = A} :=
      ⟨⟨B.val,by rw [nullity,B.property,A.property]⟩,Subtype.ext B.property⟩
    refine Nat.card_le_card_of_injective f ?_
    intro a b h
    have he := congrArg (fun B : {B // rad B = A} => B.val.val) h
    exact Subtype.ext he
  have hu := fibre_card_ge rad hf
  have hw := (mul_le_mul_of_nonneg_right (planes_lower hs) (mul_nonneg
    (by positivity : (0:ℝ) ≤ (Fintype.card K : ℝ)^tri (finrank K V-s))
    (nonsingMargin_nonneg Fintype.one_lt_card))).trans hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [← tri_split hs,pow_add,pow_add]
  ring

theorem nullity_exact_upper {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // nullity B = s} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  refine le_trans ?_ (nullity_bound hs)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (margin_pos Fintype.one_lt_card).le _)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun B => ⟨B.val,B.property.ge⟩) (fun _ _ h => by have he := congrArg Subtype.val h; exact Subtype.ext he))

theorem rank_count {k : ℕ} (hk : k ≤ finrank K V) :
    (Nat.card {B : Sym K V // rk B = k} : ℝ) * margin (Fintype.card K)^(finrank K V-k) ≤
      (Fintype.card K : ℝ)^(finrank K V*k) := by
  let s := finrank K V - k
  have he : (fun B : Sym K V => rk B = k) = (fun B => nullity B = s) := by
    funext B
    have h := rk_nullity B
    unfold nullity s
    exact propext (by omega)
  have hs : s ≤ finrank K V := Nat.sub_le _ _
  have h := nullity_exact_upper hs
  rw [← tri_split hs,pow_add] at h
  change (Nat.card (Subtype (fun B : Sym K V => rk B = k)) : ℝ) * _ ≤ _
  rw [he]
  refine (le_of_mul_le_mul_right h (by positivity)).trans ?_
  apply pow_le_pow_right₀ (by exact_mod_cast Fintype.one_lt_card.le)
  have h1 : finrank K V-s = k := by unfold s; omega
  have h2 : finrank K V = s+k := by omega
  have h3 := twice_tri k
  rw [h1,h2,add_mul]
  have h4 : k ≤ k*k := Nat.le_mul_self _
  rw [mul_add,mul_one] at h3
  omega

end
end HG.KNRS.Tetra
