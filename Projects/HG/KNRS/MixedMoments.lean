import Projects.HG.KNRS.CentredMoment
import Projects.HG.KNRS.TheoremB

/-! # Centred products for every nonempty edge subset on the same sequence -/

namespace HG.KNRS
open Filter Topology SimpleGraph
open scoped Classical
noncomputable section

theorem Factor.row_centred (A : Factor) (x : A.X) :
    ∑ y, A.μ.weight y * (A.P x y - 1) = 0 := by
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,P,
    A.normalized.markov_gram x (A.positive_left x).ne',A.μ.total,sub_self]

namespace Tetra.Family
variable [L : Layout]

theorem DensityLimits.mixed {A : ℕ → Factor} {η : ℝ} (h : DensityLimits A η)
    {H : SimpleGraph Node} (hs : H ≤ graph) (hne : H.edgeFinset.Nonempty) :
    Tendsto (fun i => (A i).centred H) atTop (𝓝 (if H = graph then -η else 0)) := by
  rcases hs.eq_or_lt with rfl|hlt
  · rw [if_pos rfl]
    exact h.centred
  rw [if_neg hlt.ne]
  have hp := h.2.2.1
  have hf : Tendsto (fun i => (A i).density H) atTop (𝓝 (1-(0:ℝ))) := by
    simpa only [sub_zero] using hp H hlt
  simpa only [neg_zero] using centred_limit hne hf (fun G hg => hp G (hg.trans hlt))

theorem joint_limits (h : Admissible) :
    ∃ η : ℝ, ∃ A : ℕ → Factor, DensityLimits A η ∧
      (∀ s : ℕ, girthParam < s → Tendsto (fun i => (A i).error s) atTop (𝓝 0)) ∧
      ∀ H : SimpleGraph Node, H ≤ graph → H.edgeFinset.Nonempty →
        Tendsto (fun i => (A i).centred H) atTop (𝓝 (if H = graph then -η else 0)) := by
  obtain ⟨η,A,hd,hs⟩ := theoremB h
  exact ⟨η,A,hd,hs,fun _ => hd.mixed⟩

end Tetra.Family
end
end HG.KNRS
