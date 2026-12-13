import Projects.HG.KNRS.FourierTransition

/-! # Uniform finite draws on a character group -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {M X Y : Type} [AddCommGroup M] [Fintype M]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def drawLaw (f : X → Spatial M) : Law M where
  weight z := (Fintype.card X : ℝ)⁻¹ * ∑ x, if f x = z then (1:ℝ) else 0
  nonneg _ := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by split <;> simp)
  total := by
    rw [← mul_sum,sum_comm]
    simp [Fintype.card_ne_zero]

theorem drawLaw_coef (f : X → Spatial M) (m : M) :
    coef (drawLaw f) m = (Fintype.card X : ℂ)⁻¹ * ∑ x, f x m := by
  simp only [coef,drawLaw,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum,apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_zero,Complex.ofReal_one,
    mul_assoc,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem drawLaw_add (f : X → Spatial M) (g : Y → Spatial M) (m : M) :
    coef (drawLaw (fun p : X × Y => f p.1 + g p.2)) m =
      coef (drawLaw f) m * coef (drawLaw g) m := by
  simp only [drawLaw_coef,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
    Fintype.sum_prod_type,AddChar.add_apply,← mul_sum,← sum_mul]
  ring

theorem drawLaw_replicate (f : X → Spatial M) (m : M) (n : ℕ) :
    coef (drawLaw (fun xs : Fin n → X => ∑ i, f (xs i))) m =
      coef (drawLaw f) m ^ n := by
  simp only [drawLaw_coef,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,
    AddChar.sum_apply, mul_pow]
  congr 1
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => f x m),prod_const,card_univ,
    Fintype.card_fin]

end
end HG.KNRS.Tetra
