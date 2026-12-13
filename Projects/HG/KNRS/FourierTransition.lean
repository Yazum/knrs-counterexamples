import Projects.HG.KNRS.HalfKernels
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The random increment construction on the character group

Working on the dual of the frequency group avoids any choice of a basis
for a symmetric form. The Fourier transform here is the expectation of
evaluation at a frequency, with the positive sign in the exponent.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

abbrev Spatial (M : Type) [AddCommGroup M] := AddChar M ℂ
abbrev Law (M : Type) [AddCommGroup M] [Fintype M] := FiniteProbability (Spatial M)

def coef (μ : Law M) (m : M) := ∑ x, (μ.weight x : ℂ) * x m

theorem coef_uniform (m : M) : coef uniform m = if m = 0 then 1 else 0 := by
  simp only [coef,uniform_weight,AddChar.card_eq, ← mul_sum, AddChar.sum_apply_eq_ite,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · exact mul_zero _

def transition (μ : Law M) (x y : Spatial M) := Fintype.card M * μ.weight (y-x)

theorem weighted_transition (μ : Law M) (x y : Spatial M) :
    uniform.weight y * transition μ x y = μ.weight (y-x) := by
  rw [transition,uniform_weight,AddChar.card_eq,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card M : ℝ) ≠ 0),one_mul]

theorem uniform_transition (x y : Spatial M) : transition uniform x y = 1 := by
  rw [transition,uniform_weight,AddChar.card_eq]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem transition_normalized (μ : Law M) : BiMarkov uniform uniform (transition μ) := by
  constructor
  · exact fun x y => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg _)
  · intro x
    simp_rw [weighted_transition]
    exact ((Equiv.subRight x).sum_comp μ.weight).trans μ.total
  · intro y
    have he (x : Spatial M) : uniform.weight x * transition μ x y = μ.weight (y-x) :=
      weighted_transition μ x y
    simp_rw [he]
    exact ((Equiv.subLeft y).sum_comp μ.weight).trans μ.total

theorem transition_eigen (μ : Law M) (y : Spatial M) (m : M) :
    ∑ z, (uniform.weight z : ℂ) * (transition μ y z : ℂ) * z m = coef μ m * y m := by
  simp only [← Complex.ofReal_mul,weighted_transition]
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun z => (μ.weight (z-y) : ℂ) * z m)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,AddChar.add_apply,coef,sum_mul,mul_assoc]

theorem transition_fourier (μ : Law M) (x z : Spatial M) :
    (transition μ x z : ℂ) = ∑ m, coef μ m * (x m * z (-m)) := by
  simp only [coef,sum_mul]
  rw [sum_comm]
  have he (y : Spatial M) : (∑ m, (μ.weight y : ℂ) * y m * (x m * z (-m))) =
      (μ.weight y : ℂ) * (if y = z-x then (Fintype.card M : ℂ) else 0) := by
    have hi : (y+x-z = 0) ↔ y = z-x := by rw [sub_eq_zero,eq_sub_iff_add_eq]
    calc
      _ = (μ.weight y : ℂ) * ∑ m, (y+x-z) m := by
        simp only [mul_sum,AddChar.sub_apply,AddChar.add_apply,mul_assoc]
      _ = _ := by simp only [AddChar.sum_eq_ite,hi]
  simp_rw [he]
  simp [transition,mul_comm]

theorem overlap_fourier (μ ν : Law M) (x y : Spatial M) :
    (overlap uniform (transition μ) (transition ν) x y : ℂ) =
      ∑ m, coef μ m * coef ν (-m) * (x m * y (-m)) := by
  simp only [overlap,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [transition_fourier μ x, sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  calc
    _ = (coef μ m * x m) *
        ∑ z, (uniform.weight z : ℂ) * (transition ν y z : ℂ) * z (-m) := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by rw [transition_eigen]; ring

def walkLaw (μ : Bool → Law M) : Setting → Law M
  | none => uniform
  | some σ => μ σ

def walkHalf (μ : Bool → Law M) : Half (Spatial M) where
  μ := uniform
  k σ := transition (walkLaw μ σ)
  off := uniform_transition
  normalized _ := transition_normalized _

end
end HG.KNRS.Tetra
