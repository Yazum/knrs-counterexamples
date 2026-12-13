import Support.Sampling.CommonMomentBounds

/-! # Exact finite independent Bernoulli weights for graphon sampling -/

open scoped BigOperators Classical

namespace KNRSCounts

noncomputable section

/-- Both endpoints are allowed: the Bernoulli law can have zero atom weights. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b = true then p else 1 - p

@[simp] theorem sum_bernoulliWeight (p : ℝ) : ∑ b, bernoulliWeight p b = 1 := by
  simp [bernoulliWeight]

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliWeight p b := by
  cases b <;> simp [bernoulliWeight] <;> linarith

theorem bernoulliWeight_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliWeight p b ≤ 1 := by
  cases b <;> simp [bernoulliWeight] <;> linarith

variable {E : Type*} [Fintype E]

def bernoulliProductWeight (p : E → ℝ) (b : E → Bool) : ℝ :=
  ∏ e, bernoulliWeight (p e) (b e)

@[simp] theorem sum_bernoulliProductWeight (p : E → ℝ) :
    ∑ b, bernoulliProductWeight p b = 1 := by
  unfold bernoulliProductWeight
  rw [← Fintype.prod_sum]
  simp only [sum_bernoulliWeight, Finset.prod_const_one]

theorem bernoulliProductWeight_nonneg {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    0 ≤ bernoulliProductWeight p b :=
  Finset.prod_nonneg (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))

theorem bernoulliProductWeight_le_one {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    bernoulliProductWeight p b ≤ 1 :=
  Finset.prod_le_one (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))
    (fun e _ => bernoulliWeight_le_one (hp0 e) (hp1 e) (b e))

/-- Exact factorization for arbitrary tests in the finite product law. -/
theorem bernoulliProduct_expect_product (p : E → ℝ) (f : E → Bool → ℝ) :
    finiteExpectation (bernoulliProductWeight p) (fun b => ∏ e, f e (b e)) =
      ∏ e, ∑ b, bernoulliWeight (p e) b * f e b := by
  unfold finiteExpectation bernoulliProductWeight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun e b => bernoulliWeight (p e) b * f e b)).symm

/-- The probability that all edges in a prescribed finite set are present. -/
theorem bernoulliProduct_all_true (p : E → ℝ) (s : Finset E) :
    finiteExpectation (bernoulliProductWeight p)
      (fun b => if ∀ e ∈ s, b e = true then 1 else 0) = ∏ e ∈ s, p e := by
  have hh := bernoulliProduct_expect_product p
    (fun e b => if e ∈ s then (if b = true then 1 else 0) else 1)
  have hl (b : E → Bool) :
      (∏ e, if e ∈ s then (if b e = true then (1 : ℝ) else 0) else 1) =
        if ∀ e ∈ s, b e = true then 1 else 0 := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_boole]
    split_ifs <;> rfl
  have hr (e : E) :
      (∑ b, bernoulliWeight (p e) b *
        (if e ∈ s then (if b = true then (1 : ℝ) else 0) else 1)) =
        if e ∈ s then p e else 1 := by
    by_cases he : e ∈ s <;> simp [bernoulliWeight, he]
  simp_rw [hl, hr] at hh
  simpa only [Finset.prod_ite_mem_eq] using hh

#print axioms sum_bernoulliProductWeight
#print axioms bernoulliProduct_all_true

end

end KNRSCounts
