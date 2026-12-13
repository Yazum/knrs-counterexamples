import Projects.HG.KNRS.FourierTransition
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # A pair of scalar quadratic sums, for either sign

Pair the phases with their negatives, so no choice of square root or sign
of a Gauss sum is needed. A nonsquare twist reverses precisely one factor.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

def quadSum (ψ : AddChar K ℂ) (a : K) := ∑ x : K, ψ (a * x^2)

theorem square_fibres (hK : ringChar K ≠ 2) (f : K → ℂ) :
    (∑ x : K, f (x^2)) = ∑ z, ((quadraticChar K z : ℂ) + 1) * f z := by
  calc
    _ = ∑ x : K, ∑ z, if x^2 = z then f z else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      congr 1
      have h := congrArg (fun n : ℤ => (n:ℂ)) (quadraticChar_card_sqrts hK z)
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one,Set.toFinset_setOf] using h

theorem scaled_cancel (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {a : K} (ha : a ≠ 0) :
    ∑ x, ψ (a*x) = 0 := by
  rw [show (∑ x, ψ (a*x)) = ∑ x, ψ x from
    Equiv.sum_comp (Equiv.mulLeft₀ a ha) ψ,AddChar.sum_eq_ite,if_neg hψ]

theorem nonsquare_twist (hK : ringChar K ≠ 2) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {u : K} (hu : quadraticChar K u = -1) {a : K} (ha : a ≠ 0) :
    quadSum ψ (a*u) = -quadSum ψ a := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have h := square_fibres hK (fun z => ψ (a*u*z))
  have k := square_fibres hK (fun z => ψ (a*z))
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ u hu0)
    (fun z => ((quadraticChar K z : ℂ) + 1) * ψ (a*z))] at k
  apply eq_neg_of_add_eq_zero_left
  unfold quadSum
  rw [h,k,← sum_add_distrib]
  calc
    _ = ∑ z, (2:ℂ) * ψ (a*u*z) := by
      apply sum_congr rfl
      intro z _
      change _ + (((quadraticChar K (u*z)) : ℂ) + 1) * ψ (a*(u*z)) = _
      rw [map_mul (quadraticChar K) u z,hu,Int.cast_mul,Int.cast_neg,Int.cast_one,← mul_assoc a u z]
      ring
    _ = 0 := by rw [← mul_sum,scaled_cancel ψ hψ (mul_ne_zero ha hu0),mul_zero]

def plusMinus (h2 : (2:K) ≠ 0) : (K × K) ≃ (K × K) where
  toFun x := (x.1+x.2,x.1-x.2)
  invFun x := ((x.1+x.2)/2,(x.1-x.2)/2)
  left_inv x := by ext <;> dsimp <;> field_simp <;> ring
  right_inv x := by ext <;> dsimp <;> field_simp <;> ring

theorem opposite_product (h2 : (2:K) ≠ 0) (ψ : AddChar K ℂ) (hψ : ψ ≠ 0)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a) = Fintype.card K := by
  let f (z : K × K) := ψ (a*z.1*z.2)
  have he : quadSum ψ a * quadSum ψ (-a) = ∑ p, f p := by
    rw [← Equiv.sum_comp (plusMinus h2) f,Fintype.sum_prod_type]
    unfold quadSum
    rw [Fintype.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [← AddChar.map_add_eq_mul]
    change ψ _ = ψ (a*(x+y)*(x-y))
    congr 1
    ring
  rw [he,Fintype.sum_prod_type,sum_eq_single (0:K)]
  · simp [f]
  · intro x _ hx
    exact scaled_cancel ψ hψ (mul_ne_zero ha hx)
  · simp

theorem twisted_product (h2 : (2:K) ≠ 0) (hK : ringChar K ≠ 2)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 0) {u : K} (hu : quadraticChar K u = -1)
    {a : K} (ha : a ≠ 0) :
    quadSum ψ a * quadSum ψ (-a*u) = -(Fintype.card K : ℂ) := by
  rw [nonsquare_twist hK ψ hψ hu (neg_ne_zero.mpr ha), mul_neg,
    opposite_product h2 ψ hψ ha]

end
end HG.KNRS.Tetra
