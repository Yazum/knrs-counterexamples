import Projects.HG.KNRS.Labelled

/-! # A uniform bound for the change in density when requiring distinct images -/

namespace HG.KNRS
open KNRSCounts
noncomputable section

theorem collision (n k : ℕ) :
    ((n:ℝ)^k - n.descFactorial k)*n ≤ (k:ℝ)^2 * (n:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
    have h₁ : (n:ℝ) - ↑(n-k) ≤ k := by
      have ht : n ≤ n-k+k := by omega
      exact sub_le_iff_le_add'.mpr (by exact_mod_cast ht)
    have h₂ : (n.descFactorial k:ℝ) ≤ (n:ℝ)^k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (n.descFactorial k))
    have h₄ : (k:ℝ)^2+ k ≤ (k+1:ℝ)^2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₄ (by positivity))
    apply le_trans (b := ((k:ℝ)^2*(n:ℝ)^k + k*(n:ℝ)^k)*n)
    · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith only [ih,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
    · exact le_of_eq (by ring)

variable {V W : Type} [Fintype V] [Fintype W] [Nonempty W]

theorem injective_error (H : SimpleGraph V) (G : SimpleGraph W) :
    |homDensity H G - injectiveHomDensity H G| ≤
      (Fintype.card V : ℝ)^2 / Fintype.card W := by
  obtain ⟨h₀,h₁⟩ := homDensity_sub_injective_bounds H G
  rw [abs_of_nonneg h₀]
  apply h₁.trans
  rw [embeddingFraction,Fintype.card_embedding_eq]
  have h : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  conv_lhs => lhs; rw [← div_self (pow_pos h (Fintype.card V)).ne']
  rw [← sub_div,div_le_div_iff₀ (pow_pos h _) h]
  exact collision _ _

end
end HG.KNRS
