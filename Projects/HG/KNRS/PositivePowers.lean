import Projects.HG.KNRS.PositiveTest
import Projects.HG.KNRS.PathPower
import Projects.HG.KNRS.CliqueRows

/-! # Positive symmetric Markov powers, including zero as the identity -/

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
theorem compose_assoc (μ : FiniteProbability X) (A B C : X → X → ℝ) (x y : X) :
    compose μ (compose μ A B) C x y = compose μ A (compose μ B C) x y := by
  simp only [compose,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Nonempty X] in
theorem power_zero (A : X → X → ℝ) (x y : X) :
    compose μ (W 0) A x y = A x y := by
  rw [compose,sum_eq_single x]
  · simp [kernelPower,(h.mass x).ne']
  · intro z _ hz
    simp [kernelPower,hz.symm]
  · simp

omit [Nonempty X] in
theorem zero_right (A : X → X → ℝ) (x y : X) :
    compose μ A (W 0) x y = A x y := by
  rw [compose,sum_eq_single y]
  · simp only [kernelPower,if_true]
    rw [mul_left_comm,mul_inv_cancel₀ (h.mass y).ne',mul_one]
  · intro z _ hz
    simp [kernelPower,hz]
  · simp

omit [Nonempty X] in
theorem power_succ (n : ℕ) : W (n+1) = compose μ P (W n) := by
  funext x y
  cases n
  · exact (h.zero_right P x y).symm
  · rfl

omit [Nonempty X] in
theorem power_add (m n : ℕ) : W (m+n) = compose μ (W m) (W n) := by
  induction m with
  | zero => rw [zero_add]; exact funext fun x => funext fun y => (h.power_zero _ x y).symm
  | succ m ih =>
    rw [Nat.succ_add,h.power_succ,h.power_succ m,ih]
    exact funext fun x => funext fun y => (compose_assoc _ _ _ _ x y).symm

omit [Nonempty X] in
theorem power_symm (n : ℕ) (x y : X) : W n x y = W n y x := by
  induction n generalizing x y with
  | zero =>
    by_cases he : x = y
    · rw [he]
    simp [kernelPower,he,Ne.symm he]
  | succ n ih =>
    conv_lhs => rw [h.power_add]
    conv_rhs => rw [h.power_succ]
    apply sum_congr rfl
    intro z _
    rw [ih x z,kernelPower,P.symm z y,mul_comm (W n z x)]

omit [Nonempty X] in
theorem power_row (n : ℕ) (x : X) : ∑ y, μ.weight y * W n x y = 1 := by
  induction n generalizing x with
  | zero =>
    rw [sum_eq_single x]
    · simp [kernelPower,(h.mass x).ne']
    · exact fun z _ hz => by simp [kernelPower,hz.symm]
    · simp
  | succ n ih =>
    rw [h.power_succ]
    simp only [compose,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ (h.row x)
    apply sum_congr rfl
    intro z _
    rw [← mul_one (μ.weight z * P x z), ← ih z, mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem power_pos (n : ℕ) (hn : 0 < n) (x y : X) : 0 < W n x y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact h.pos x y
    | succ n =>
      rw [h.power_succ,compose]
      exact sum_pos (fun z _ => mul_pos (h.mass z)
        (mul_pos (h.pos x z) (ih (Nat.succ_pos n) z y))) univ_nonempty

theorem power_nonneg (n : ℕ) (x y : X) : 0 ≤ W n x y := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [kernelPower]; split
    · exact inv_nonneg.mpr (μ.nonneg _)
    · exact le_rfl
  exact (h.power_pos n hn x y).le

omit [Nonempty X] in
theorem return_lower {n : ℕ} (he : Even n) (x : X) : 1 ≤ W n x x := by
  obtain ⟨k,rfl⟩ := he
  rw [h.power_add,compose]
  have hl := Clique.mean_sq μ (W k x)
  rw [h.power_row,one_pow] at hl
  exact hl.trans_eq (sum_congr rfl fun y _ => by rw [h.power_symm k y x,sq])

end PositiveMarkov
end
end HG.KNRS
