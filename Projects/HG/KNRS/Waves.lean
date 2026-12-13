import Projects.HG.KNRS.GramSequence

/-! # Composing kernels whose spatial frequencies are diagonal

The weights on the types need not be uniform. For each nonzero frequency
we need only the entrywise bound on its matrix of type coefficients.
-/

namespace HG.KNRS
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup M]

structure Waves (ν : FiniteProbability Y) (M : Type) [AddCommGroup M] where
  χ : M → Y → ℂ
  trivial : ∀ y, χ 0 y = 1
  unit : ∀ m y, ‖χ m y‖ = 1
  orth : ∀ m n, ∑ y, (ν.weight y : ℂ) * (χ (-m) y * χ n y) = if m = n then 1 else 0

namespace Waves
variable {ν : FiniteProbability Y} (W : Waves ν M)

def HasExpansion (K : X × Y → X × Y → ℝ) (A : M → X → X → ℂ) :=
  ∀ a b x y, (K (a,x) (b,y) : ℂ) = ∑ m, A m a b * (W.χ m x * W.χ (-m) y)

def multiply (μ : FiniteProbability X) (A B : M → X → X → ℂ) (m : M) (a b : X) :=
  ∑ c, (μ.weight c : ℂ) * (A m a c * B m c b)

variable {W} {K L : X × Y → X × Y → ℝ} {A B : M → X → X → ℂ}

omit [Fintype X] in
theorem HasExpansion.integrate (hK : W.HasExpansion K A) (hL : W.HasExpansion L B)
    (a b c : X) (x y : Y) :
    ∑ z, (ν.weight z : ℂ) * (K (a,x) (c,z) * (L (c,z) (b,y) : ℂ)) =
      ∑ m, A m a c * B m c b * (W.χ m x * W.χ (-m) y) := by
  simp_rw [hK a c x,hL c b]
  simp_rw [Fintype.sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  have he (n : M) :
      (∑ z, (ν.weight z : ℂ) *
        (A m a c * (W.χ m x * W.χ (-m) z) * (B n c b * (W.χ n z * W.χ (-n) y)))) =
        A m a c * B n c b * (W.χ m x * W.χ (-n) y) * (if m = n then 1 else 0) := by
    rw [← W.orth,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [he]

theorem HasExpansion.comp (hK : W.HasExpansion K A) (hL : W.HasExpansion L B)
    (μ : FiniteProbability X) :
    W.HasExpansion (compose (μ.prod ν) K L) (multiply μ A B) := by
  intro a b x y
  simp only [compose,Fintype.sum_prod_type,Complex.ofReal_sum,Complex.ofReal_mul,
    FiniteProbability.prod_weight,mul_assoc]
  simp_rw [← mul_sum,hK.integrate hL a b _ x y]
  simp only [mul_sum,multiply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  exact sum_congr rfl fun _ _ => by ring

def Bounded (A : M → X → X → ℂ) (r : M → ℝ) :=
  (∀ a b, A 0 a b = 1) ∧ ∀ m a b, ‖A m a b‖ ≤ r m

omit [Fintype M] in
theorem Bounded.comp {r t : M → ℝ} (h : Bounded A r) (g : Bounded B t)
    (μ : FiniteProbability X) : Bounded (multiply μ A B) (fun m => r m * t m) := by
  constructor
  · intro a b
    simp only [multiply,h.1,g.1,mul_one,← Complex.ofReal_sum,μ.total,Complex.ofReal_one]
  · intro m a b
    refine (norm_sum_le _ _).trans ?_
    have he : ∑ c, μ.weight c * (r m * t m) = r m * t m := by rw [← sum_mul,μ.total,one_mul]
    refine le_trans ?_ he.le
    apply sum_le_sum
    intro c _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (μ.nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h.2 m a c) (g.2 m c b)
      (norm_nonneg _) ((norm_nonneg _).trans (h.2 m a c))) (μ.nonneg _)

theorem HasExpansion.power {r : M → ℝ} (h : W.HasExpansion K A) (hb : Bounded A r)
    (μ : FiniteProbability X) (s : ℕ) (hs : 0 < s) :
    ∃ B, W.HasExpansion (kernelPower (μ.prod ν) K s) B ∧ Bounded B (fun m => r m ^ s) := by
  cases s with
  | zero => omega
  | succ n =>
    clear hs
    induction n with
    | zero => exact ⟨A,h,by simpa only [Nat.zero_add,pow_one] using hb⟩
    | succ n ih =>
      obtain ⟨B,hB,hb'⟩ := ih
      refine ⟨_,h.comp hB μ,?_⟩
      simpa only [pow_succ' _ (n+1)] using hb.comp hb' μ

omit [Fintype X] in
theorem HasExpansion.deviation {r : M → ℝ} (h : W.HasExpansion K A) (hb : Bounded A r)
    (hr : r 0 = 1) (a b : X) (x y : Y) :
    |K (a,x) (b,y) - 1| ≤ (∑ m, r m) - 1 := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,h]
  rw [← add_sum_erase _ _ (mem_univ (0 : M)),hb.1,neg_zero,W.trivial,W.trivial,
    one_mul,one_mul,add_sub_cancel_left]
  rw [← add_sum_erase _ r (mem_univ (0 : M)),hr,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul,norm_mul,W.unit,W.unit,mul_one,mul_one]
  exact hb.2 _ _ _

end Waves
end
end HG.KNRS
