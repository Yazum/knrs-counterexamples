import Projects.HG.KNRS.CompletelyPositive

/-! # The K₄ inequality for nonnegative PSD kernels, including zero mean

Apply the PSD inequality to f minus a constant, first to the degree,
then to one row, finally to a product of two rows.
-/

namespace HG.KNRS.Clique
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (K : SymmetricKernel X)

def row (x : X) := ∑ y, μ.weight y * K x y

theorem sum_row : ∑ x, μ.weight x * row μ K x = μ.mean K := by
  simp only [row,FiniteProbability.mean,mul_sum,mul_assoc]

theorem row_nonneg (h : ∀ x y, 0 ≤ K x y) (x : X) : 0 ≤ row μ K x :=
  sum_nonneg fun y _ => mul_nonneg (μ.nonneg y) (h x y)

theorem mean_sq (f : X → ℝ) :
    (∑ x, μ.weight x * f x)^2 ≤ ∑ x, μ.weight x * f x ^ 2 := by
  set m := ∑ x, μ.weight x * f x
  have h : 0 ≤ ∑ x, μ.weight x * (f x - m)^2 :=
    sum_nonneg fun x _ => mul_nonneg (μ.nonneg _) (sq_nonneg _)
  have he (x : X) : μ.weight x * (f x - m)^2 =
      μ.weight x * f x ^ 2 - 2*m*(μ.weight x * f x) + m^2*μ.weight x := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,μ.total] at h
  linarith

theorem against_one (f : X → ℝ) :
    μ.bilinear K f (fun _ => 1) = ∑ x, μ.weight x * f x * row μ K x := by
  simp only [FiniteProbability.bilinear,mul_one,row,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem tangent (h : μ.IsPSD K) (f : X → ℝ) (c : ℝ) :
    2*c*(∑ x, μ.weight x * f x * row μ K x) - c^2 * μ.mean K ≤ μ.bilinear K f f := by
  have hp := (μ.isPSD_iff_bilinear_nonneg K).mp h (fun x => f x - c)
  rw [μ.bilinear_sub_const_left,μ.bilinear_sub_const_right,μ.bilinear_sub_const_right,
    μ.bilinear_symm K (fun _ => 1) f,against_one,against_one] at hp
  simp only [mul_one,sum_row] at hp
  linarith

theorem row_energy (hn : ∀ x y, 0 ≤ K x y) (h : μ.IsPSD K) :
    μ.mean K ^ 3 ≤ μ.bilinear K (row μ K) (row μ K) := by
  have he := mean_sq μ (row μ K)
  rw [sum_row] at he
  have ht := tangent μ K h (row μ K) (μ.mean K)
  simp only [mul_assoc,← sq] at ht
  linarith [mul_le_mul_of_nonneg_left he (μ.mean_nonneg K hn)]

def flagged := ∑ x, μ.weight x * row μ K x * μ.bilinear K (K x) (K x)

theorem reweight :
    (∑ x, μ.weight x * row μ K x * ∑ y, μ.weight y * K x y * row μ K y) =
    μ.bilinear K (row μ K) (row μ K) := by
  simp only [mul_sum,FiniteProbability.bilinear]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem flagged_lower (hn : ∀ x y, 0 ≤ K x y) (h : μ.IsPSD K) :
    μ.mean K ^ 4 ≤ flagged μ K := by
  have ht := sum_le_sum (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (tangent μ K h (K x) (μ.mean K))
      (mul_nonneg (μ.nonneg x) (row_nonneg μ K hn x)))
  simp only [mul_sub, sum_sub_distrib] at ht
  have he (x : X) : μ.weight x * row μ K x * (2 * μ.mean K *
      (∑ y, μ.weight y * K x y * row μ K y)) =
      2 * μ.mean K * (μ.weight x * row μ K x * (∑ y, μ.weight y * K x y * row μ K y)) := by ring
  simp only [he,← mul_sum,← sum_mul,reweight,sum_row] at ht
  unfold flagged
  linarith [mul_le_mul_of_nonneg_left (row_energy μ K hn h) (μ.mean_nonneg K hn)]

end
end HG.KNRS.Clique
