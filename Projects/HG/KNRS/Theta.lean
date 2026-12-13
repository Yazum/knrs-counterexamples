import Projects.HG.KNRS.PositivePowers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The theta inequality: a nonnegative expected log for each longer path -/

namespace HG.KNRS
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {μ : FiniteProbability X}
  {P : SymmetricKernel X} (h : PositiveMarkov μ P)
local notation "W" => kernelPower μ P
include h

namespace PositiveMarkov

omit h [Nonempty X] in
theorem log_mean (w g : X → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (hg : ∀ x, 0 < g x) {m : ℝ} (hm : 0 < m) (he : ∑ x, w x * g x = m) :
    ∑ x, w x * Real.log (g x) ≤ Real.log m := by
  calc
    _ ≤ ∑ x, w x * (g x / m - 1 + Real.log m) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hg x) hm)
      rw [Real.log_div (hg x).ne' hm.ne'] at hlog
      linarith
    _ = _ := by
      simp only [mul_add,mul_sub,mul_one,← mul_div_assoc,sum_add_distrib,
        sum_sub_distrib,← sum_div,← sum_mul,he,ht,div_self hm.ne']
      ring

omit h [Nonempty X] in
theorem log_entropy (μ : FiniteProbability X) (f : X → ℝ)
    (hf : ∀ x, 0 < f x) (ht : ∑ x, μ.weight x * f x = 1) :
    0 ≤ ∑ x, μ.weight x * f x * Real.log (f x) := by
  calc
    0 = ∑ x, (μ.weight x * f x - μ.weight x) := by rw [sum_sub_distrib,ht,μ.total,sub_self]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (hf x))
      rw [Real.log_inv] at hl
      have hh := mul_le_mul_of_nonneg_left hl (hf x).le
      rw [mul_sub,mul_inv_cancel₀ (hf x).ne',mul_one] at hh
      rw [mul_assoc,← mul_sub_one]
      exact mul_le_mul_of_nonneg_left (by linarith) (μ.nonneg x)

theorem expected_log (x : X) (a j : ℕ) (ha : 0 < a) :
    0 ≤ ∑ y, μ.weight y * W a x y * Real.log (W (a+2*j) x y) := by
  have he (y : X) : ∑ z, μ.weight z * W j y z * W (a+j) x z = W (a+2*j) x y := by
    rw [show a+2*j = (a+j)+j by omega,h.power_add (a+j) j,compose]
    exact sum_congr rfl fun z _ => by rw [h.power_symm j y z]; ring
  have hg := h.power_pos (a+j) (by omega) x
  apply (log_entropy μ (W (a+j) x) hg (h.power_row (a+j) x)).trans
  calc
    _ = ∑ y, μ.weight y * W a x y *
        (∑ z, μ.weight z * W j y z * Real.log (W (a+j) x z)) := by
      simp only [mul_sum]
      rw [sum_comm (s := univ) (f := fun y z => μ.weight y * W a x y *
        (μ.weight z * W j y z * Real.log (W (a+j) x z)))]
      apply sum_congr rfl
      intro z _
      conv_lhs =>
        lhs
        rhs
        rw [h.power_add]
      simp only [compose,mul_sum,sum_mul]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (μ.nonneg _) (h.power_nonneg _ _ _))
      exact log_mean (fun z => μ.weight z * W j y z) (W (a+j) x)
        (fun z => mul_nonneg (μ.nonneg z) (h.power_nonneg _ _ _)) (h.power_row j y)
        hg (h.power_pos _ (by omega) _ _) (he y)

theorem theta (x : X) (a j k : ℕ) (ha : 0 < a) :
    1 ≤ ∑ y, μ.weight y * (W a x y * W (a+2*j) x y * W (a+2*k) x y) := by
  calc
    1 ≤ ∑ y, (μ.weight y * W a x y + μ.weight y * W a x y * Real.log (W (a+2*j) x y) +
        μ.weight y * W a x y * Real.log (W (a+2*k) x y)) := by
      rw [sum_add_distrib,sum_add_distrib,h.power_row]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (h.expected_log x a j ha))
        (h.expected_log x a k ha)
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      have hj := h.power_pos (a+2*j) (by omega) x y
      have hk := h.power_pos (a+2*k) (by omega) x y
      have hl := Real.log_le_sub_one_of_pos (mul_pos hj hk)
      rw [Real.log_mul hj.ne' hk.ne'] at hl
      linarith [mul_le_mul_of_nonneg_left hl
        (mul_nonneg (μ.nonneg y) (h.power_nonneg a x y))]

end PositiveMarkov
end
end HG.KNRS
