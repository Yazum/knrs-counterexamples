import Projects.HG.KNRS.TheoremA
import Mathlib.Data.Nat.Choose.Cast

/-! # The original labelled-copy question with relative error -/

namespace HG.KNRS
open Filter KNRSCounts
open scoped Classical Topology
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ : ℝ}

def PairLocal (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ∀ S : Set U, δ * Fintype.card U ≤ S.ncard →
    p * S.ncard.choose 2 ≤ ((G.induce S).edgeSet.ncard : ℝ)

theorem Local.pair (h : Local G p δ) (hp : 0 ≤ p) : PairLocal G p δ := by
  intro S hs
  rw [Nat.cast_choose_two]
  linarith [h S hs,show 0 ≤ p * S.ncard by positivity]

def labelled (H : SimpleGraph V) (G : SimpleGraph U) : ℝ :=
  ∑ f : V ↪ U, if ∀ x y, H.Adj x y → G.Adj (f x) (f y) then 1 else 0

theorem StrongWitnesses.labelled (h : StrongWitnesses H p ε) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (he : ε ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < δ) (N : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
      N < Fintype.card U ∧ PairLocal G p δ ∧ EveryDegree G p δ ∧
        HG.KNRS.labelled H G < (1-ε/2) * p^H.edgeSet.ncard * Fintype.card (V ↪ U) ∧
        HG.KNRS.labelled H G < (1-ε/2) * p^H.edgeSet.ncard *
          (Fintype.card U : ℝ)^Fintype.card V := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_embeddingFraction V).eventually
    (lt_mem_nhds (show 1-ε/2 < 1 by linarith [he.1])))
  obtain ⟨U,fi,ne,G,hn,hl,hr,ht⟩ := h δ hd (max M N)
  refine ⟨U,fi,ne,G,by omega,hl.pair hp.1.le,hr,?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card U ≠ 0 by omega)
  have ha : 1-ε/2 < embeddingFraction V U := by
    simpa only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk] using
      hM k (by omega)
  let c := (1-ε/2)*p^H.edgeSet.ncard
  have hc : 0 < c := mul_pos (by linarith [he.2]) (pow_pos hp.1 _)
  have hc1 : c ≤ 1 := mul_le_one₀ (by linarith [he.1]) (pow_nonneg hp.1.le _)
    (pow_le_one₀ hp.1.le hp.2.le)
  have ht' : injectiveHomDensity H G < c * embeddingFraction V U := by
    refine ((sub_nonneg.mp (homDensity_sub_injective_bounds H G).1).trans_lt ht).trans_le ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha.le hc.le)
    have hm := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.1.le hp.2.le
      (n := H.edgeSet.ncard)) he.1.le
    have hb := mul_le_mul_of_nonneg_left hc1 he.1.le
    dsimp [c] at *
    linarith
  have ht'' := ht'.trans_le (mul_le_of_le_one_right hc.le embeddingFraction_le_one)
  have hv : 0 < (Fintype.card U : ℝ)^Fintype.card V := by positivity
  rw [injectiveHomDensity,embeddingFraction,← mul_div_assoc,div_lt_div_iff_of_pos_right hv] at ht'
  rw [injectiveHomDensity,div_lt_iff₀ hv] at ht''
  exact ⟨ht',ht''⟩

def LabelledBound (H : SimpleGraph V) : Prop :=
  ∀ p ρ : ℝ, p ∈ Set.Ioo (0:ℝ) 1 → ρ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      N < Fintype.card U → PairLocal G p δ →
        (1-ρ) * p^H.edgeSet.ncard * (Fintype.card U : ℝ)^Fintype.card V ≤ labelled H G

def InjectionBound (H : SimpleGraph V) : Prop :=
  ∀ p ρ : ℝ, p ∈ Set.Ioo (0:ℝ) 1 → ρ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      N < Fintype.card U → PairLocal G p δ →
        (1-ρ) * p^H.edgeSet.ncard * Fintype.card (V ↪ U) ≤ labelled H G

theorem StrictKernel.not_labelled (h : StrictKernel H) :
    ¬LabelledBound H ∧ ¬InjectionBound H := by
  obtain ⟨p,ε,hp,he,_,hw⟩ := h.strong_transfer
  have hr : ε/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  constructor
  · intro hq
    obtain ⟨δ,hd,N,ht⟩ := hq p _ hp hr
    obtain ⟨U,fi,ne,G,hn,hl,_,_,hs⟩ := hw.labelled hp he hd N
    exact hs.not_ge (ht U G hn hl)
  · intro hq
    obtain ⟨δ,hd,N,ht⟩ := hq p _ hp hr
    obtain ⟨U,fi,ne,G,hn,hl,_,hs,_⟩ := hw.labelled hp he hd N
    exact hs.not_ge (ht U G hn hl)

theorem Tetra.original_question :
    ¬LabelledBound Tetra.graph ∧ ¬InjectionBound Tetra.graph :=
  Tetra.strict_kernel.not_labelled

end
end HG.KNRS
