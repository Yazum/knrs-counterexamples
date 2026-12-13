import Projects.HG.KNRS.DiagonalRank
import Projects.HG.KNRS.ScalarSums
import Projects.HG.KNRS.DrawLaw

/-! # Signed quadratic increments on the dual of the symmetric frequency space

Use two independent uniform vectors for each pair. The first pair can be
twisted by a nonsquare. This gives the required sign in every rank, without
a congruence restriction modulo four on the odd characteristic.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

structure Phase (K : Type) [Field K] [Fintype K] where
  odd : (2 : K) ≠ 0
  ψ : AddChar K ℂ
  nontrivial : ψ ≠ 0
  u : K
  twist : quadraticChar K u = -1

omit [Fintype K] in
theorem phase_sum {ι : Type} (s : Finset ι) (f : ι → K) (ψ : AddChar K ℂ) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

namespace Phase

theorem exists_of_odd (h2 : (2 : K) ≠ 0) : Nonempty (Phase K) := by
  have hK : ringChar K ≠ 2 := by
    intro h
    have hz := CharP.cast_eq_zero K (ringChar K)
    rw [h, Nat.cast_ofNat] at hz
    exact h2 hz
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one hK
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := K))
  exact ⟨h2,ψ,fun h => hψ (by rw [h]; rfl),u,hu⟩

variable (φ : Phase K)

def scale (σ : Bool) : K := if σ then -φ.u else -1

theorem scalar (σ : Bool) (a : K) :
    quadSum φ.ψ a * quadSum φ.ψ (a * φ.scale σ) =
      (Fintype.card K : ℂ)^2 *
        (if a ≠ 0 then (sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹ else 1) := by
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases ha : a = 0
  · simp [ha,quadSum,pow_two]
  rw [if_pos ha]
  cases σ
  · simp only [scale,Bool.false_eq_true,if_false,mul_neg_one,sign,Complex.ofReal_one,
      opposite_product φ.odd φ.ψ φ.nontrivial ha]
    field_simp
  · have hK : ringChar K ≠ 2 := fun h => φ.odd
      (by simpa only [h,Nat.cast_ofNat] using CharP.cast_eq_zero K (ringChar K))
    rw [show a * φ.scale true = -a * φ.u by simp [scale],
      twisted_product φ.odd hK φ.ψ φ.nontrivial φ.twist ha]
    simp only [sign,if_true,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp

theorem factor {ι : Type} [Fintype ι] (B : Sym K V) {b : Basis ι K V}
    (hb : B.val.IsOrthoᵢ b) (c : K) :
    (∑ x : V, φ.ψ (B.val x x * c)) = ∏ i, quadSum φ.ψ (B.val (b i) (b i) * c) := by
  unfold quadSum
  rw [Fintype.prod_sum (fun i x => φ.ψ (B.val (b i) (b i) * c * x^2))]
  refine Fintype.sum_equiv b.equivFun.toEquiv _ _ ?_
  intro x
  rw [diagonal_form hb, sum_mul, phase_sum]
  apply prod_congr rfl
  intro i _
  rw [mul_right_comm,LinearEquiv.coe_toEquiv]

def pair (σ : Bool) (z : V × V) : Spatial (Sym K V) where
  toFun B := φ.ψ (B.val z.1 z.1 + B.val z.2 z.2 * φ.scale σ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro A B
    rw [← AddChar.map_add_eq_mul]
    apply congrArg φ.ψ
    simp only [AddSubgroup.coe_add,LinearMap.add_apply]
    ring

theorem pair_coef (σ : Bool) (B : Sym K V) :
    coef (drawLaw (φ.pair σ)) B =
      ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
  letI : Invertible (2:K) := invertibleOfNonzero φ.odd
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (symmetric B)
  have h1 := φ.factor B hb 1
  simp only [mul_one] at h1
  have he : (∑ z : V × V, φ.pair σ z B) =
      (Fintype.card V : ℂ)^2 * ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
    rw [Fintype.sum_prod_type]
    simp only [pair,AddChar.coe_mk,AddChar.map_add_eq_mul,← mul_sum,← sum_mul]
    rw [h1, φ.factor B hb,← prod_mul_distrib]
    simp_rw [φ.scalar]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← prod_filter,
      prod_const,diagonal_rank hb,Module.card_eq_pow_finrank (K := K) (V := V),
      Nat.cast_pow,← pow_mul,← pow_mul,mul_comm 2]
  rw [drawLaw_coef,he,Fintype.card_prod,Nat.cast_mul,← pow_two,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)),one_mul]

end Phase
end
end HG.KNRS.Tetra
