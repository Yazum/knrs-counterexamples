import Projects.HG.KNRS.Regularization

/-! # It suffices to test strictly positive finite symmetric Markov kernels -/

namespace HG.KNRS
open KNRSKernels Filter Topology Finset
open scoped Classical
noncomputable section

variable {V X : Type} [Fintype V] [Fintype X] {H : SimpleGraph V}

structure PositiveMarkov (μ : FiniteProbability X) (P : SymmetricKernel X) : Prop where
  mass : ∀ x, 0 < μ.weight x
  pos : ∀ x y, 0 < P x y
  row : ∀ x, ∑ y, μ.weight y * P x y = 1

def PositiveTest (H : SimpleGraph V) : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (μ : FiniteProbability Y) (P : SymmetricKernel Y),
    PositiveMarkov μ P → 1 ≤ finiteDensity H μ P

namespace Regularization
def liftKernel (K : SymmetricKernel X) (c : ℝ) : SymmetricKernel X :=
  ⟨fun x y => K x y + c,fun x y => congrArg (· + c) (K.symm x y)⟩

omit [Fintype X] in
theorem lift_zero (K : SymmetricKernel X) : liftKernel K 0 = K := by
  cases K
  simp [liftKernel]

theorem lift_continuous (H : SimpleGraph V) (μ : FiniteProbability X) (K : SymmetricKernel X) :
    Continuous (fun c => finiteDensity H μ (liftKernel K c)) := by
  unfold finiteDensity
  apply continuous_finsetSum
  intro f _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro e _
  induction e using Sym2.inductionOn with
  | _ u v => exact continuous_const.add continuous_id

variable [Nonempty X]

theorem positive_transitive (h : PositiveTest H) (K : SymmetricKernel X)
    (hp : ∀ x y, 0 < K x y) (ht : K.IsTransitive) :
    FiniteProbability.uniform.mean K ^ H.edgeSet.ncard ≤
    finiteDensity H FiniteProbability.uniform K := by
  let μ : FiniteProbability X := FiniteProbability.uniform
  have hw (x : X) : 0 < μ.weight x := by simp [μ, FiniteProbability.uniform_weight]; positivity
  have hm : 0 < μ.mean K :=
    sum_pos (fun x _ => sum_pos (fun y _ =>
      mul_pos (mul_pos (hw x) (hw y)) (hp x y)) univ_nonempty) univ_nonempty
  have hs : PositiveMarkov μ (K.scale (μ.mean K)⁻¹) :=
    ⟨hw,fun x y => mul_pos (inv_pos.mpr hm) (hp x y),
      fun x => ht.normalize_isMarkov hm.ne' x (hw x).ne'⟩
  have hh := h X μ _ hs
  rw [finiteDensity_scale,inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos hm _),one_mul] at hh
  exact hh

theorem transitive (h : PositiveTest H) : TransitiveTest H := by
  intro Y fy ny K hn ht
  let μ : FiniteProbability Y := FiniteProbability.uniform
  have hl : Continuous (fun c => μ.mean (liftKernel K c) ^ H.edgeSet.ncard) := by
    unfold FiniteProbability.mean liftKernel
    fun_prop
  have hle : ∀ᶠ c in 𝓝[>] (0:ℝ), μ.mean (liftKernel K c) ^ H.edgeSet.ncard ≤
      finiteDensity H μ (liftKernel K c) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    apply positive_transitive h _ (fun x y => add_pos_of_nonneg_of_pos (hn x y) hc)
    intro x y
    obtain ⟨e,he,hk⟩ := ht x y
    exact ⟨e,he,fun a b => congrArg (· + c) (hk a b)⟩
  have h0 := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    ((lift_continuous H μ K).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto hle
  rw [lift_zero] at h0
  exact h0

end Regularization

theorem PositiveTest.sidorenko (h : PositiveTest H) : Sidorenko H :=
  Regularization.sidorenko (Regularization.transitive h)

end
end HG.KNRS
