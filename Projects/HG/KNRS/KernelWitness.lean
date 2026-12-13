import Projects.HG.KNRS.Statements
import Support.Kernels.Graphons
import Support.Kernels.FiniteIntervalRealization
import Support.Kernels.FiniteKernelPullback
import Support.Kernels.KernelCentered
import Support.Kernels.FiniteTestingEquivalence

/-! # From a strict finite Markov deficit to a regular locally dense graphon

The finite testing lemma lets us pass to uniform
weights. We keep a factor of two of spare range for the finite transfer.
-/

namespace HG.KNRS
open KNRSKernels MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] {H : SimpleGraph V}

structure Deficit (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  psd : μ.IsPSD K
  markov : μ.IsMarkov K
  strict : finiteDensity H μ K < 1

def StrictKernel (H : SimpleGraph V) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    Deficit H μ K

theorem StrictKernel.uniform (h : StrictKernel H) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (K : SymmetricKernel Ω),
      Deficit H FiniteProbability.uniform K := by
  obtain ⟨Ω,fi,μ,K,hK⟩ := h
  by_contra hf
  have ht : FiniteTransitiveTesting.{0} H := by
    intro T ft nt L hn hs hm _
    exact le_of_not_gt fun hl => hf ⟨T,ft,nt,L,hn,hs,hm,hl⟩
  exact hK.strict.not_ge (ht.psd.markov Ω μ K hK.nonneg hK.psd hK.markov)

def GraphonDeficit (H : SimpleGraph V) (p : ℝ) : Prop :=
  ∃ W : SymmetricKernel unitInterval, IsGraphon W ∧ KernelRegular volume W p ∧
    LocallyDense volume W p ∧ kernelDensity H volume W < p ^ H.edgeSet.ncard

def Spare (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  p ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ x y, 2 * p * K x y ≤ 1

variable {μ : FiniteProbability Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.spare (h : Deficit H μ K) : ∃ p, Spare K p := by
  let t := ∑ x, ∑ y, K x y
  have ht : 0 ≤ t := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h.nonneg x y
  have hd : 0 < 2 * (1+t) := by linarith
  refine ⟨1 / (2 * (1+t)), ⟨one_div_pos.mpr hd,(div_lt_iff₀ hd).mpr (by linarith)⟩,?_⟩
  intro x y
  have hx : K x y ≤ t :=
    (Finset.single_le_sum (fun i _ => h.nonneg x i) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => h.nonneg j i))
        (Finset.mem_univ x))
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith

theorem Deficit.graphon (h : Deficit H μ K) (hp : Spare K p) : GraphonDeficit H p := by
  letI : MeasurableSpace Ω := ⊤
  obtain ⟨f, hf⟩ := exists_measurePreserving_from_unitInterval μ
  let L := K.pullback f
  have hL : AdmissibleKernel volume L :=
    admissibleKernel_pullback_finite volume μ hf K h.nonneg h.psd
  have hM : KernelMarkov volume L := kernelMarkov_pullback_finite volume μ hf K h.markov
  let W := L.scale p
  have hW : IsGraphon W := by
    refine ⟨(memLp_kernel_scale volume L ∞ hL.bounded p).aestronglyMeasurable, ?_⟩
    filter_upwards with z
    change p * K (f z.1) (f z.2) ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg hp.1.1.le (h.nonneg _ _), by linarith [hp.2 (f z.1) (f z.2)]⟩
  refine ⟨W,hW,?_,?_,?_⟩
  · simpa only [mul_one] using (show KernelRegular volume L 1 from hM).scale p
  · apply LocallyDense_of_kernelPSD_subConst volume W p hW.bounded
    have heq : W.subConst p = L.centered.scale p := by
      dsimp only [W]
      cases L
      unfold SymmetricKernel.scale SymmetricKernel.subConst SymmetricKernel.centered
      congr 1
      funext x y
      ring
    rw [heq]
    exact kernelPSD_scale volume L.centered
      (kernelPSD_centered volume L hL.bounded hL.psd hM) p hp.1.1.le
  · have hd : kernelDensity H volume L = finiteDensity H μ K :=
      kernelDensity_pullback_finite H volume μ hf K
    rw [show W = L.scale p from rfl, kernelDensity_scale, hd]
    exact mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict

/-- The density target and deficit are fixed first. The small increase in
the sampling probability may then depend on the requested regularity. -/
theorem Deficit.slack (h : Deficit H μ K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ q : ℝ,
      p < q ∧ q ≤ p + δ/2 ∧ q ≤ 2*p ∧ finiteDensity H μ (K.scale q) < p^H.edgeSet.ncard - ε := by
  let m := H.edgeSet.ncard
  let a := finiteDensity H μ K
  have ha : 0 ≤ a := finiteDensity_nonneg H μ K h.nonneg
  have hlt : p^m * a < p^m := mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict
  have hu : p^m ≤ 1 := pow_le_one₀ hp.1.1.le hp.1.2.le
  let ε := (p^m - p^m*a)/2
  have hε : ε ∈ Set.Ioo (0:ℝ) 1 := by
    dsimp [ε]
    constructor <;> linarith [mul_nonneg (pow_pos hp.1.1 m).le ha]
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  have hc : Continuous (fun q : ℝ => q^m*a) := by fun_prop
  have he : ∀ᶠ q in 𝓝[>] p, q^m*a < p^m - ε :=
    (hc.continuousWithinAt (s := Set.Ioi p) (x := p)).eventually
      (gt_mem_nhds (show p^m*a < p^m - ε by dsimp [ε]; linarith))
  have h₁ : ∀ᶠ q in 𝓝[>] p, p < q := self_mem_nhdsWithin
  have h₂ : ∀ᶠ q in 𝓝[>] p, q < p+δ/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  have h₃ : ∀ᶠ q in 𝓝[>] p, q < 2*p :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [hp.1.1]))
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := (he.and (h₁.and (h₂.and h₃))).exists
  refine ⟨q,hq₁,hq₂.le,hq₃.le,?_⟩
  rw [finiteDensity_scale]
  exact hq

end
end HG.KNRS
