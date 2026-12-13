import Projects.HG.KNRS.FacePlacement

/-! # Propositions 4.2 and 6.2 along growing fields -/

namespace HG.KNRS.Tetra.Family
open Filter Topology Module
open scoped Classical
noncomputable section
variable [cfg : Layout] (h : Admissible)
  {I : Type} {l : Filter I}
  (K : I → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Fintype (V i)]
  (φ : ∀ i, Phase (K i)) {n : ℕ}
  (hd : ∀ i, finrank (K i) (V i) = ambient n) (h4 : 4 ≤ ambient n)
  (hn : (proportions h).threshold < (ambient n : ℝ))
  (hq : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop)

include hd h4 hn hq in
theorem fields (w : Step → PairState) :
    Tendsto (fun i => test (walkHalf ((φ i).law (V := V i) n)) w) l (𝓝 (faceProduct w)) := by
  have ht := Four.four_point K V hd h4 hn hq (pathMarker w)
  simp_rw [path_boundary] at ht
  simp_rw [test_four h _ n (hd _) w]
  exact ht

include hd h4 hn hq in
theorem uniform_faces {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ w, |test (walkHalf ((φ i).law (V := V i) n)) w - faceProduct w| < ε := by
  rw [Filter.eventually_all]
  intro w
  simpa only [Real.dist_eq] using
    Metric.tendsto_nhds.mp (fields h K V φ hd h4 hn hq w) ε hε

include hd h4 hn hq in
theorem field_mixtures (θ : ℝ) (μ : Step → Biased.Law) :
    Tendsto (fun i => Mixtures.integral θ μ (walkHalf ((φ i).law (V := V i) n))) l
      (𝓝 (1 + Mixtures.correction θ μ)) :=
  Mixtures.labels θ μ _ (fields h K V φ hd h4 hn hq)

end
end HG.KNRS.Tetra.Family
