import Projects.HG.KNRS.Clones
import Projects.HG.KNRS.EdgeSampling

/-! # Vanishing errors on equal blow-ups -/

namespace HG.KNRS
open Filter KNRSCounts
open scoped Topology Classical
noncomputable section

theorem large_clones (V Ω : Type) [Fintype V] [Fintype Ω] [Nonempty Ω]
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 - embeddingFraction V (Ω × Fin (n+1)) +
      C * (1 / (Fintype.card (Ω × Fin (n+1)) : ℝ)) < η := by
  have h : Tendsto (fun n : ℕ => 1 - embeddingFraction V (Fin (n+1)) +
      C * (1 / ((n:ℝ) + 1))) atTop (𝓝 (1 - 1 + C * 0)) :=
    (tendsto_const_nhds.sub (tendsto_embeddingFraction V)).add
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show 1 - 1 + C * 0 < η by simpa)))
  let U := Ω × Fin (N+1)
  have hu : N+1 ≤ Fintype.card U := by
    rw [show Fintype.card U = Fintype.card Ω * (N+1) by
      rw [Fintype.card_prod,Fintype.card_fin]]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card U ≠ 0 by omega)
  have ht := hN k (by omega)
  refine ⟨N,?_⟩
  change 1 - embeddingFraction V U + C * (1 / (Fintype.card U : ℝ)) < η
  simpa only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk,
    Nat.cast_add, Nat.cast_one,Nat.succ_eq_add_one] using ht

end
end HG.KNRS
