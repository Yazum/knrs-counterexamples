import Projects.HG.KNRS.QuadraticPair
import Projects.HG.KNRS.FourierTest

/-! # Fourier coefficients of the two half layers, including inactive steps -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

namespace Phase
variable (φ : Phase K)

def law (n : ℕ) (σ : Bool) : Law (Sym K V) :=
  drawLaw fun z : (V × V) × (Fin n → V × V) =>
    φ.pair σ z.1 + ∑ i, φ.pair false (z.2 i)

theorem law_coef (n : ℕ) (σ : Bool) (B : Sym K V) :
    coef (φ.law n σ) B =
      (sign σ : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  rw [law, drawLaw_add (φ.pair σ) (fun xs : Fin n → V × V => ∑ i, φ.pair false (xs i)),
    drawLaw_replicate, pair_coef, pair_coef, show sign false = 1 from rfl,
    Complex.ofReal_one, one_mul, mul_pow, pow_mul, pow_right_comm _ (rk B) n, pow_succ,
    mul_pow]
  ring

theorem walk_coef (n : ℕ) (d : Setting) (B : Sym K V) :
    coef (walkLaw (φ.law n) d) B =
      (signal d : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  cases d with
  | none =>
    by_cases h : B = 0
    · rw [(rk_zero_iff B).mpr h]; simp [walkLaw,coef_uniform,h]
    · simp [walkLaw,coef_uniform,h,signal,zero_pow (show rk B ≠ 0 from mt (rk_zero_iff B).mp h)]
  | some σ => exact φ.law_coef n σ B

theorem spectrum_rank (n : ℕ) (d : PairState) (B : Sym K V) :
    spectrum (φ.law n) d B =
      ((pairSignal d ^ rk B * ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk B) : ℝ) : ℂ) := by
  simp only [spectrum,walk_coef,rk_neg,pairSignal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast,mul_pow, mul_assoc 2, pow_mul _ 2, pow_right_comm _ 2]
  ring

theorem test_rank (n : ℕ) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w =
      ∑ p : Potentials (Sym K V), ∏ s : Step,
        pairSignal (w s) ^ rk (oriented p s.1) *
          ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk (oriented p s.1)) := by
  apply Complex.ofReal_injective
  rw [test_pinned,Complex.ofReal_sum]
  simp only [spectrum_rank,Complex.ofReal_prod]

end Phase
end
end HG.KNRS.Tetra
