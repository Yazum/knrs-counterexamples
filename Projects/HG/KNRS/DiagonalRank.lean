import Projects.HG.KNRS.SymmetricSpace

/-! # Counting nonzero entries of an orthogonal diagonal -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V] {ι : Type} [Fintype ι]
  {b : Basis ι K V} {B : Sym K V}

theorem coordinate_count (a : ι → K) :
    (∑ x : ι → K, if ∀ i, x i * a i = 0 then 1 else 0 : ℕ) =
      Fintype.card K ^ #{i | a i = 0} := by
  have h (i : ι) : (∑ x : K, if x * a i = 0 then 1 else 0 : ℕ) =
      if a i = 0 then Fintype.card K else 1 := by
    by_cases hi : a i = 0 <;> simp [mul_eq_zero,hi]
  calc
    _ = ∏ i : ι, ∑ x : K, if x * a i = 0 then (1:ℕ) else 0 := by
      rw [Fintype.prod_sum (fun i x => if x * a i = 0 then (1:ℕ) else 0)]
      simp only [prod_boole,mem_univ,forall_const]
    _ = _ := by simp_rw [h]; rw [← prod_filter,prod_const]

theorem diagonal_nullity (hb : B.val.IsOrthoᵢ b) :
    finrank K (LinearMap.ker B.val) = #{i | B.val (b i) (b i) = 0} := by
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := K))
  letI : Fintype (LinearMap.ker B.val) := Fintype.ofFinite _
  calc
    _ = Fintype.card (LinearMap.ker B.val) := Module.card_eq_pow_finrank.symm
    _ = ∑ x : V, if x ∈ LinearMap.ker B.val then (1:ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
      exact Fintype.card_subtype (fun x => x ∈ LinearMap.ker B.val)
    _ = ∑ x : ι → K, if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0 := by
      rw [← Equiv.sum_comp b.equivFun.toEquiv
        (fun x => if ∀ i, x i * B.val (b i) (b i) = 0 then (1:ℕ) else 0)]
      simp only [diagonal_ker hb,LinearEquiv.coe_toEquiv]
      apply sum_congr rfl
      intro x _
      split <;> simp_all only
    _ = _ := coordinate_count (fun i => B.val (b i) (b i))

theorem diagonal_rank (hb : B.val.IsOrthoᵢ b) :
    #{i | B.val (b i) (b i) ≠ 0} = rk B := by
  have h := rk_nullity B
  rw [diagonal_nullity hb, finrank_eq_card_basis b] at h
  have ht := card_filter_add_card_filter_not (s := univ) (fun i => B.val (b i) (b i) = 0)
  rw [card_univ] at ht
  exact Nat.add_left_cancel (ht.trans ((Nat.add_comm _ _).trans h).symm)

end
end HG.KNRS.Tetra
