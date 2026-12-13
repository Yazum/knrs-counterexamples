import Projects.HG.KNRS.CycleSampling

/-! # Simultaneous selection by adding a nonnegative penalty to the density -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

attribute [local instance high] edgeDecEq

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

theorem selection [Nonempty U] (h : Bounded W) (H : SimpleGraph V) {τ c : ℝ}
    (ht : 0 < τ) (hc : c ≤ 1)
    (hslack : 1 - embeddingFraction V U + 6 / τ^4 * (1 / (Fintype.card U : ℝ)) <
      c - finiteDensity H FiniteProbability.uniform W) :
    ∃ G : SimpleGraph U, CutBound (residual G W.val) τ ∧ homDensity H G < c := by
  let n : ℝ := Fintype.card U
  let r := τ^4 * n^4
  have hn : 0 < n := by unfold n; positivity
  have hr : 0 < r := by unfold r; positivity
  let Z (b : Bits U) := fourth (residual (graph b) W.val)
  let X (b : Bits U) := homDensity H (graph b)
  have he : finiteExpectation (law W) (fun b => X b + r⁻¹ * Z b) < c := by
    rw [finiteExpectation_add,finiteExpectation_const_mul]
    have hm : finiteExpectation (law W) Z ≤ 6 * n^3 := fourth_mean h
    have heq : r⁻¹ * (6*n^3) = 6 / τ^4 * (1/n) := by
      dsimp [r]
      field_simp
    refine (add_le_add (mean_hom h H) (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hr.le))).trans_lt ?_
    rw [heq]
    change 1 - embeddingFraction V U + 6 / τ^4 * (1 / n) < _ at hslack
    linarith
  have hex : ∃ b : Bits U, X b + r⁻¹ * Z b < c := by
    by_contra! hf
    have hle := finiteExpectation_mono (f := fun _ => c)
      (g := fun b => X b + r⁻¹ * Z b) h.nonneg hf
    rw [finiteExpectation_const _ (total W)] at hle
    exact he.not_ge hle
  obtain ⟨b,hb⟩ := hex
  have hz : 0 ≤ Z b := fourth_nonneg _
  have hx : 0 ≤ X b := homDensity_nonneg _ _
  refine ⟨graph b,cutBound_of_fourth ht.le ?_,?_⟩
  · have hu : r⁻¹ * Z b ≤ 1 := by linarith
    rw [inv_mul_eq_div, div_le_iff₀ hr,one_mul] at hu
    exact hu
  · change X b < c
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) hz]

end
end HG.KNRS.Sample
