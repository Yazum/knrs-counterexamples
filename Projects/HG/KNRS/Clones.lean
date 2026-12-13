import Projects.HG.KNRS.KernelWitness
import Projects.HG.KNRS.SamplingCriteria
import Support.Kernels.FiniteTensor

/-! # Equal blow-ups of uniform finite kernels -/

namespace HG.KNRS
open Finset KNRSKernels KNRSKernels.FiniteProbability
open scoped Classical
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p q : ℝ}

def clone (K : SymmetricKernel Ω) (T : Type) : SymmetricKernel (Ω × T) :=
  K.pullback Prod.fst

omit [Fintype Ω] [Nonempty Ω] in
@[simp] theorem clone_apply (K : SymmetricKernel Ω) (T : Type) (x y : Ω × T) :
    clone K T x y = K x.1 y.1 := rfl

theorem Deficit.clone_rows (h : Deficit H uniform K) (q : ℝ) (T : Type) [Fintype T] :
    ExactRows (clone (K.scale q) T).val q := by
  intro x
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm := h.markov x.1 (by rw [uniform_weight]; positivity)
  simp only [uniform_weight] at hm
  rw [← mul_sum, inv_mul_eq_div, div_eq_iff hn.ne', one_mul] at hm
  simp only [Fintype.sum_prod_type, clone_apply, SymmetricKernel.scale_apply, sum_const,
    card_univ,nsmul_eq_mul, ← mul_sum, hm, Fintype.card_prod, Nat.cast_mul]
  ring

theorem Deficit.clone_dense (h : Deficit H uniform K) (hq : 0 ≤ q) (T : Type) [Fintype T] :
    DenseBlocks (clone (K.scale q) T).val q := by
  intro A
  have hm := (uniform.isPSD_iff_posSemidef_of_positive K.centered
    (fun _ => by rw [uniform_weight]; positivity)).mp
      (uniform.isPSD_centered K h.psd h.markov)
  have hc := (hm.submatrix (fun x : A => x.val.1)).dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
    one_mul, mul_one, SymmetricKernel.centered_apply] at hc
  have hi : (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
    have he : (∑ x : A, ∑ y : A, K x.val.1 y.val.1) = ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
      conv_rhs => rw [← sum_coe_sort A]
      apply sum_congr rfl
      intro x _
      exact sum_coe_sort A (fun y => K x.val.1 y.1)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,he] at hc
    rw [sq]
    exact sub_nonneg.mp hc
  simpa only [clone_apply, SymmetricKernel.scale_apply, mul_sum] using
    mul_le_mul_of_nonneg_left hi hq

theorem Deficit.clone_range (h : Deficit H uniform K) (hp : Spare K p)
    (hq : 0 ≤ q) (hu : q ≤ 2*p) (T : Type) (x y : Ω × T) :
    clone (K.scale q) T x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hq (h.nonneg _ _),
    (mul_le_mul_of_nonneg_right hu (h.nonneg _ _)).trans (hp.2 _ _)⟩

private theorem prob_ext {U : Type} [Fintype U] {μ ν : FiniteProbability U}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem clone_density (H : SimpleGraph V) (K : SymmetricKernel Ω)
    (T : Type) [Fintype T] [Nonempty T] :
    finiteDensity H uniform (clone K T) = finiteDensity H uniform K := by
  have hp : (uniform : FiniteProbability (Ω × T)) = uniform.prod uniform := by
    apply prob_ext
    intro x
    simp [Fintype.card_prod, mul_comm]
  have hk : clone K T = K.tensor (.const 1) := by
    unfold clone SymmetricKernel.pullback SymmetricKernel.tensor
    congr 1
    funext x y
    simp
  rw [hp,hk,finiteDensity_tensor,finiteDensity_const,one_pow,mul_one]

end
end HG.KNRS
