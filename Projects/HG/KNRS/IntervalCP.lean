import Projects.HG.KNRS.GramSequence

/-! # The completely positive counterexample on the standard unit interval -/

namespace HG.KNRS
open KNRSKernels MeasureTheory
open scoped Classical ENNReal
noncomputable section

def UnitGram (P : SymmetricKernel unitInterval) : Prop :=
  ∃ B : unitInterval → unitInterval → ℝ,
    Measurable (fun z : unitInterval × unitInterval => B z.1 z.2) ∧
    (∃ C : ℝ, ∀ x z, B x z ∈ Set.Icc (0:ℝ) C) ∧
    (∀ x, ∫ z, B x z = 1) ∧ (∀ z, ∫ x, B x z = 1) ∧
    ∀ x y, P x y = ∫ z, B x z * B y z

theorem integrate_label {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : FiniteProbability X} {f : unitInterval → X}
    (hf : MeasurePreserving f volume μ.toMeasure) (g : X → ℝ) :
    (∫ x, g (f x)) = ∑ x, μ.weight x * g x := by
  have hm : AEStronglyMeasurable g (volume.map f) :=
    (measurable_of_finite _).aestronglyMeasurable
  have he := (integral_map hf.measurable.aemeasurable hm).symm
  rw [hf.map_eq,μ.integral_toMeasure] at he
  exact he

variable {V : Type} [Fintype V] {H : SimpleGraph V}

theorem StrictGram.on_interval (h : StrictGram H) :
    ∃ P : SymmetricKernel unitInterval, UnitGram P ∧ AdmissibleKernel volume P ∧
      KernelMarkov volume P ∧ kernelDensity H volume P < 1 := by
  obtain ⟨X,Y,fx,fy,μ,ν,B,_,_,hb,hl⟩ := h
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSpace Y := ⊤
  obtain ⟨f,hf⟩ := exists_measurePreserving_from_unitInterval μ
  obtain ⟨g,hg⟩ := exists_measurePreserving_from_unitInterval ν
  let K := gram ν B
  refine ⟨K.pullback f,?_,admissibleKernel_pullback_finite volume μ hf K
    hb.nonneg_gram (gram_psd _ _ _),kernelMarkov_pullback_finite volume μ hf K hb.markov_gram,?_⟩
  · refine ⟨fun x z => B (f x) (g z),?_,?_,?_,?_,?_⟩
    · exact (measurable_of_finite (fun p : X × Y => B p.1 p.2)).comp
        ((hf.measurable.comp measurable_fst).prodMk (hg.measurable.comp measurable_snd))
    · refine ⟨∑ x, ∑ y, B x y, fun x z => ⟨hb.nonneg _ _,?_⟩⟩
      exact (Finset.single_le_sum (fun y _ => hb.nonneg (f x) y) (Finset.mem_univ (g z))).trans
        (Finset.single_le_sum (fun w _ => Finset.sum_nonneg (fun y _ => hb.nonneg w y))
          (Finset.mem_univ (f x)))
    · exact fun x => (integrate_label hg (B (f x))).trans (hb.row _)
    · exact fun z => (integrate_label hf (fun i => B i (g z))).trans (hb.col _)
    · exact fun x y => (integrate_label hg (fun j => B (f x) j * B (f y) j)).symm
  · rw [kernelDensity_pullback_finite H volume μ hf K]
    exact hl

theorem StrictGram.refutes_interval_dnn (h : StrictGram H) :
    ∃ P : SymmetricKernel unitInterval, UnitGram P ∧ AdmissibleKernel volume P ∧
      KernelMarkov volume P ∧ kernelDensity H volume P < kernelMean volume P ^ H.edgeSet.ncard := by
  obtain ⟨P,hB,hP,hm,hl⟩ := h.on_interval
  exact ⟨P,hB,hP,hm,by rw [kernelMean_eq_one volume P hP.bounded hm,one_pow]; exact hl⟩

theorem Tetra.Family.interval_failure [L : Tetra.Family.Layout] (had : Tetra.Family.Admissible) :
    ∃ P : SymmetricKernel unitInterval, UnitGram P ∧ AdmissibleKernel volume P ∧
      KernelMarkov volume P ∧ kernelDensity Tetra.Family.graph volume P <
        kernelMean volume P ^ Tetra.Family.graph.edgeSet.ncard :=
  (Tetra.Family.strict_gram had).refutes_interval_dnn

end
end HG.KNRS
