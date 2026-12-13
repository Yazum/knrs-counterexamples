import Projects.HG.KNRS.Discrepancy

/-! # Simultaneous local density and regularity from a single discrepancy bound -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] {G : SimpleGraph U} {W : U → U → ℝ} {p q δ τ : ℝ}

def residual (G : SimpleGraph U) (W : U → U → ℝ) (x y : U) := adj G x y - W x y

def DenseBlocks (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ A : Finset U, q * (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, W x y

def ExactRows (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ x, ∑ y, W x y = q * Fintype.card U

theorem CutBound.local_of_dense (h : CutBound (residual G W) τ) (hd : DenseBlocks W q)
    (hp : p < q) (hδ : 0 < δ) (ht : τ ≤ (q-p)*δ^2) : Local G p δ := by
  intro S hS
  have hcut := (abs_le.mp (h S.toFinset S.toFinset)).1
  simp only [residual, sum_sub_distrib, adj_square] at hcut
  have hb := hd S.toFinset
  rw [← Set.ncard_eq_toFinset_card'] at hb
  have hx : τ * (Fintype.card U : ℝ)^2 ≤ (q-p)*(S.ncard : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS 2) (sub_nonneg.mpr hp.le)
  linarith

private theorem size_bound [Nonempty U] (A : Set U) (hδ : 0 < δ) (ht : τ ≤ δ^2/4)
    (h : (A.ncard : ℝ) * (δ/2 * Fintype.card U) ≤ τ * (Fintype.card U : ℝ)^2) :
    (A.ncard : ℝ) ≤ δ/2 * Fintype.card U := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ/2 * (Fintype.card U : ℝ))
  exact h.trans ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_of_eq (by ring)))

theorem CutBound.regular_of_rows [Nonempty U] (h : CutBound (residual G W) τ)
    (hr : ExactRows W q) (hp : p < q) (hq : q ≤ p + δ/2) (hδ : 0 < δ)
    (ht : τ ≤ δ^2/4) : NearlyRegular G p δ := by
  unfold ExactRows at hr
  let n : ℝ := Fintype.card U
  let d (x : U) : ℝ := (G.neighborSet x).ncard
  let A : Set U := {x | d x < (p-δ)*n}
  let B : Set U := {x | (p+δ)*n < d x}
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc (S : Set U) : |∑ x ∈ S.toFinset, (d x - q*n)| ≤ τ*n^2 := by
    simpa only [residual, sum_sub_distrib, adj_row, hr, d, n] using h S.toFinset univ
  have ha : (A.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound A hδ ht
    calc
      _ = ∑ _x ∈ A.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ A.toFinset, -(d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have ha' : d x < (p-δ)*n := (show x ∈ A from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show p-δ ≤ q-δ/2 by linarith) hn]
      _ ≤ τ*n^2 := by rw [sum_neg_distrib]; exact neg_le.mp (abs_le.mp (hc A)).1
  have hb : (B.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound B hδ ht
    calc
      _ = ∑ _x ∈ B.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ B.toFinset, (d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have hb' : (p+δ)*n < d x := (show x ∈ B from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show q+δ/2 ≤ p+δ by linarith) hn]
      _ ≤ τ*n^2 := (abs_le.mp (hc B)).2
  have hs : Exceptional G p δ ⊆ A ∪ B := by
    intro x hx
    change d x < (p-δ)*n ∨ (p+δ)*n < d x
    by_cases hl : (p-δ)*n ≤ d x
    · exact Or.inr (lt_of_not_ge fun hh => hx ⟨hl,hh⟩)
    · exact Or.inl (lt_of_not_ge hl)
  have hc' : ((Exceptional G p δ).ncard : ℝ) ≤ ((A.ncard + B.ncard : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((Set.ncard_le_ncard hs).trans (Set.ncard_union_le A B))
  rw [Nat.cast_add] at hc'
  change ((Exceptional G p δ).ncard : ℝ) ≤ δ*n
  linarith

end
end HG.KNRS
