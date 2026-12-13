import Projects.HG.KNRS.Pruning

/-! # Proposition 2.1 including arbitrarily large orders and every degree -/

namespace HG.KNRS
open KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ ρ : ℝ}

theorem Witnesses.strong (h : Witnesses H p ε) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (he : 0 < ε) : StrongWitnesses H p (ε/2) := by
  intro δ hd N
  obtain ⟨ρ,hr,hr1,hd',hn,ht⟩ := small_pruning (p ^ H.edgeSet.ncard) he hd N (Nat.card V)
  obtain ⟨U,fi,ne,G,hl,hreg,hw⟩ := h ρ hr
  let A := retained G p ρ
  have hU : (0:ℝ) < Fintype.card U := by positivity
  have hA : (Fintype.card U : ℝ)/2 ≤ Fintype.card A := by
    linarith [hreg.retained_size, mul_le_mul_of_nonneg_right hr1 hU.le]
  have hsize : N < Fintype.card A := by
    have ha : (2:ℝ)*N < Fintype.card U := by
      apply lt_of_mul_lt_mul_right _ hr.le
      rw [mul_comm (Fintype.card U : ℝ)]
      exact hn.trans_lt (hl.order hp.1)
    exact_mod_cast (show (N : ℝ) < Fintype.card A by linarith)
  letI : Nonempty A := Fintype.card_pos_iff.mp (Nat.zero_le N |>.trans_lt hsize)
  have ht' : ρ * Fintype.card U ≤ δ * Fintype.card A := by
    linarith [mul_le_mul_of_nonneg_left hA hd.le,
      mul_le_mul_of_nonneg_right hd' hU.le, mul_pos hr hU]
  refine ⟨A,inferInstance,inferInstance,G.induce A,hsize,hl.induce A ht',
    hreg.every hp hr1 hd' hr,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (1-ρ)^Nat.card V from pow_nonneg (by linarith) _)
  exact (induced_density H G hreg.retained_size (by linarith)).trans_lt (hw.trans ht)

omit [Fintype V] in
theorem StrongWitnesses.weak (h : StrongWitnesses H p ε) : Witnesses H p ε := by
  intro δ hd
  obtain ⟨U,fi,ne,G,_,hl,hdeg,hstrict⟩ := h δ hd 0
  refine ⟨U,fi,ne,G,hl,?_,hstrict⟩
  have he : Exceptional G p δ = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => hx (hdeg x)
  rw [NearlyRegular,he,Set.ncard_empty,Nat.cast_zero]
  positivity

theorem StrictKernel.strong_transfer (h : StrictKernel H) :
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit H p ∧ StrongWitnesses H p ε := by
  obtain ⟨p,ε,hp,he,hg,hw⟩ := h.transfer
  exact ⟨p,ε/2,hp,⟨by linarith [he.1],by linarith [he.2]⟩,hg,hw.strong hp he.1⟩

end
end HG.KNRS
