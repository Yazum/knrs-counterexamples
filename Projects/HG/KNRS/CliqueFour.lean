import Projects.HG.KNRS.CliqueRows

/-! # Complete the four-point inequality by conditioning on two endpoints -/

namespace HG.KNRS.Clique
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (K : SymmetricKernel X)

def common (x y z : X) := K x z * K y z

def four := ∑ x, ∑ y, μ.weight x * μ.weight y * K x y *
  μ.bilinear K (common K x y) (common K x y)

theorem flag_exchange :
    (∑ x, ∑ y, μ.weight x * μ.weight y * K x y *
      (∑ z, μ.weight z * common K x y z * row μ K z)) = flagged μ K := by
  simp only [mul_sum,flagged,FiniteProbability.bilinear]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [common,K.symm x z,K.symm y z]
  ring

theorem four_lower (hn : ∀ x y, 0 ≤ K x y) (h : μ.IsPSD K) :
    μ.mean K ^ 6 ≤ four μ K := by
  have ht := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ =>
    mul_le_mul_of_nonneg_left (tangent μ K h (common K x y) (μ.mean K ^ 2))
      (mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (hn x y))))
  have he (x y : X) (a : ℝ) : μ.weight x * μ.weight y * K x y * (2 * μ.mean K ^ 2 * a) =
      2 * μ.mean K ^ 2 * (μ.weight x * μ.weight y * K x y * a) := by ring
  simp only [mul_sub,sum_sub_distrib,he,← mul_sum,← sum_mul,flag_exchange] at ht
  change _ - μ.mean K * _ ≤ four μ K at ht
  linarith [mul_le_mul_of_nonneg_left (flagged_lower μ K hn h) (sq_nonneg (μ.mean K))]

theorem cons_sum {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    ∑ x, f x = ∑ a : X, ∑ b : Fin n → X, f (Fin.cons a b) := by
  let e := Fin.consEquiv (n := n) (fun _ => X)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

theorem four_sum (f : (Fin 4 → X) → ℝ) :
    ∑ x, f x = ∑ a : X, ∑ b : X, ∑ c : X, ∑ d : X, f ![a,b,c,d] := by
  simp only [cons_sum, Fintype.sum_unique]
  rfl

end
end HG.KNRS.Clique
