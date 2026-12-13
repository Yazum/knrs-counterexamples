import Projects.HG.KNRS.ProductCharacters
import Projects.HG.KNRS.SpectrumMass

/-! # Entrywise frequency bounds after mixing over both switches and the tag -/

namespace HG.KNRS.Tetra.Family
open Finset KNRSKernels Module
open scoped Classical
noncomputable section

variable [cfg : Layout] {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
variable {M : Type} [AddCommGroup M] [Fintype M] (μ : Bool → Law M)

def symbol (m : Link → M) (a b : Atom F) : ℂ :=
  ∑ u, (edgeWeight P ρ a b u : ℂ) * ∏ γ, spectrum μ (word u γ) (m γ)

theorem assembled_fourier :
    (waves μ).HasExpansion (assembled (walkHalf μ) P ρ F) (symbol P ρ μ) := by
  intro a b x y
  rw [assembled_apply,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,tensor_fourier,mul_sum,symbol,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] (φ : Phase K) (n : ℕ)

def bound (n : ℕ) (m : Link → Sym K V) : ℝ :=
  ∏ γ, ((Fintype.card K:ℝ)⁻¹)^(2*(n+1)*rk (m γ))

omit cfg in
theorem bound_zero : bound (K := K) (V := V) n 0 = 1 := by
  simp [bound,(rk_zero_iff (0 : Sym K V)).mpr rfl]

omit cfg in
theorem spectrum_zero (d : PairState) : spectrum (φ.law (V := V) n) d 0 = 1 := by
  rw [Phase.spectrum_rank,(rk_zero_iff _).mpr rfl]
  simp

omit cfg in
theorem spectrum_bound (d : PairState) (m : Sym K V) :
    ‖spectrum (φ.law n) d m‖ ≤ ((Fintype.card K:ℝ)⁻¹)^(2*(n+1)*rk m) := by
  rw [Phase.spectrum_rank,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((Fintype.card K:ℝ)⁻¹)^(2*(n+1)*rk m)),abs_pow]
  apply mul_le_of_le_one_left (by positivity)
  apply pow_le_one₀ (abs_nonneg _)
  rw [pairSignal,abs_mul]
  exact mul_le_one₀ (signal_le _) (abs_nonneg _) (signal_le _)

theorem symbol_bound (hρ : 0 ≤ ρ) :
    Waves.Bounded (symbol (F := F) P ρ (φ.law (V := V) n)) (bound n) := by
  constructor
  · intro a b
    simp only [symbol,Pi.zero_apply,spectrum_zero,prod_const_one,mul_one,← Complex.ofReal_sum,
      edge_total,Complex.ofReal_one]
  · intro m a b
    refine (norm_sum_le _ _).trans ?_
    have he : ∑ u, edgeWeight P ρ a b u * bound n m = bound n m := by
      rw [← sum_mul,edge_total,one_mul]
    refine le_trans ?_ he.le
    apply sum_le_sum
    intro u _
    have hp := edgeWeight_nonneg P hρ a b u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,norm_prod]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun _ _ => spectrum_bound φ n _ _)) hp

omit cfg in
theorem mass_power {s : ℕ} (hs : finrank K V < 2*(n+1)*s) :
    ∑ m : Link → Sym K V, bound n m ^ s ≤
      (1+excessMass (finrank K V) (Fintype.card K))^6 := by
  let r := 2*(n+1)*s
  let a (m : Sym K V) := ((Fintype.card K:ℝ)⁻¹)^(r*rk m)
  have he (m : Link → Sym K V) : bound n m ^ s = ∏ γ, a (m γ) := by
    rw [bound,← prod_pow]
    apply prod_congr rfl
    intro γ _
    rw [← pow_mul,Nat.mul_right_comm]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : Link => a),prod_const,card_univ,
    show Fintype.card Link = 6 by rfl]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (spectrum_mass hs) _

end
end HG.KNRS.Tetra.Family
