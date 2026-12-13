import Projects.HG.KNRS.Transfer

/-! # Induced hosts: order, dense sets, degrees and homomorphisms -/

namespace HG.KNRS
open KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ ρ : ℝ}

theorem Local.order [Nonempty U] (h : Local G p ρ) (hp : 0 < p) :
    1 < ρ * Fintype.card U := by
  by_contra! hsmall
  obtain ⟨x⟩ := ‹Nonempty U›
  have hb := h {x} (by simpa using hsmall)
  rw [← adj_square] at hb
  simp only [Set.toFinset_singleton, sum_singleton, Set.ncard_singleton, Nat.cast_one,
    one_pow, mul_one] at hb
  simp [adj, hp.not_ge] at hb

theorem Local.induce (h : Local G p ρ) (A : Set U)
    (ha : ρ * Fintype.card U ≤ δ * Fintype.card A) :
    Local (G.induce A) p δ := by
  intro S hs
  have hn := Set.ncard_image_of_injective S (Subtype.val_injective (p := fun x => x ∈ A))
  have hS := h (Subtype.val '' S) (by rw [hn]; exact ha.trans hs)
  let e : ((G.induce A).induce S) ≃g (G.induce (Subtype.val '' S)) :=
    ⟨Equiv.Set.image Subtype.val S Subtype.val_injective, by intros; rfl⟩
  have he := Nat.card_congr e.mapEdgeSet
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at he
  rw [hn,← he] at hS
  exact hS

omit [Fintype U] in
theorem induced_neighbors (G : SimpleGraph U) (A : Set U) (x : A) :
    ((G.induce A).neighborSet x).ncard = (G.neighborSet x.val ∩ A).ncard := by
  rw [SimpleGraph.neighborSet_induce]
  exact Set.ncard_subtype (fun u => u ∈ A) (G.neighborSet x.val)

theorem induced_degree (G : SimpleGraph U) (A : Set U) (x : A) :
    ((G.neighborSet x.val).ncard : ℝ) - (Aᶜ.ncard : ℝ) ≤
      ((G.induce A).neighborSet x).ncard ∧
    (((G.induce A).neighborSet x).ncard : ℝ) ≤ (G.neighborSet x.val).ncard := by
  rw [induced_neighbors]
  refine ⟨sub_le_iff_le_add.mpr ?_, Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left)⟩
  have hs : G.neighborSet x.val ⊆ (G.neighborSet x.val ∩ A) ∪ Aᶜ := by
    intro y hy
    by_cases ha : y ∈ A
    · exact Or.inl ⟨hy,ha⟩
    · exact Or.inr ha
  exact_mod_cast (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)

theorem induced_count (H : SimpleGraph V) (G : SimpleGraph U) (A : Set U) :
    homCount H (G.induce A) ≤ homCount H G := by
  let f := (SimpleGraph.Embedding.induce (G := G) A).toHom
  refine Nat.card_le_card_of_injective (fun g => f.comp g) ?_
  intro a b he
  apply RelHom.ext
  intro x
  exact Subtype.ext (congrArg (fun g : H →g G => g x) he)

theorem induced_density [Nonempty U] {A : Set U} [Nonempty A] (H : SimpleGraph V)
    (G : SimpleGraph U) (ha : (1-ρ) * Fintype.card U ≤ (Fintype.card A : ℝ)) (hr : ρ ≤ 1) :
    homDensity H (G.induce A) * (1-ρ) ^ Nat.card V ≤ homDensity H G := by
  unfold homDensity
  rw [Nat.card_eq_fintype_card (α := U),Nat.card_eq_fintype_card (α := A),
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul (Nat.cast_le.mpr (induced_count H G A))
    (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) ha _)
    (pow_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) _) (by positivity)

end
end HG.KNRS
