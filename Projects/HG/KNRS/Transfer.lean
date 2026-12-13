import Projects.HG.KNRS.LargeClones
import Projects.HG.KNRS.SampleSelection

/-! # From strict deficit to one pair of finite parameters for both conjectures -/

namespace HG.KNRS
open KNRSKernels KNRSKernels.FiniteProbability
  KNRSCounts
open scoped Classical
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.finite (h : Deficit H uniform K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, Witnesses H p ε := by
  obtain ⟨ε,hε,he⟩ := h.slack hp
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  obtain ⟨q,hpq,hq,hu,hc⟩ := he δ hδ
  let c := p^H.edgeSet.ncard - ε
  have hc1 : c ≤ 1 := (sub_le_self _ hε.1.le).trans (pow_le_one₀ hp.1.1.le hp.1.2.le)
  let τ := min ((q-p)*δ^2) (δ^2/4)
  have ht : 0 < τ := lt_min (mul_pos (sub_pos.mpr hpq) (sq_pos_of_pos hδ))
    (by positivity)
  obtain ⟨n,hn⟩ := large_clones V Ω (6 / τ^4) (sub_pos.mpr hc)
  let T := Fin (n+1)
  let W := clone (K.scale q) T
  have hq0 := (hp.1.1.trans hpq).le
  have hb : Sample.Bounded W := h.clone_range hp hq0 hu T
  have hslack : 1 - embeddingFraction V (Ω × T) +
      6 / τ^4 * (1 / (Fintype.card (Ω × T) : ℝ)) < c - finiteDensity H uniform W := by
    rw [show W = clone (K.scale q) T from rfl, clone_density]
    exact hn
  obtain ⟨G,hcut,hstrict⟩ := Sample.selection hb H ht hc1 hslack
  exact ⟨Ω × T,inferInstance,inferInstance,G,
    hcut.local_of_dense (h.clone_dense hq0 T) hpq hδ (min_le_left _ _),
    hcut.regular_of_rows (h.clone_rows q T) hpq hq hδ (min_le_right _ _),hstrict⟩

theorem StrictKernel.transfer (h : StrictKernel H) :
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit H p ∧ Witnesses H p ε := by
  obtain ⟨Ω,fi,ne,K,hK⟩ := h.uniform
  obtain ⟨p,hp⟩ := hK.spare
  obtain ⟨ε,hε,hf⟩ := hK.finite hp
  exact ⟨p,ε,hp.1,hε,hK.graphon hp,hf⟩

theorem StrictKernel.counterexample (h : StrictKernel H) : Counterexample H := by
  obtain ⟨p,ε,hp,hε,_,hG⟩ := h.transfer
  exact ⟨p,ε,hp,hε,hG⟩

theorem StrictKernel.refutes_both (h : StrictKernel H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture := h.counterexample.both

end
end HG.KNRS
