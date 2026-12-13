import Projects.HG.KNRS.SubgraphLimits

/-! # Strictly positive masses and strict positivity of the limiting count -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset Filter Topology KNRSKernels
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] (P : Score) {ρ : ℝ}

theorem type_pos (ρ : ℝ) (x : Atom F) : (typeLaw P ρ).weight x > 0 :=
  div_pos (Real.exp_pos _) (normalizer_pos P ρ)

omit [Fintype F] in
theorem rate_lt (hρ : 0 < ρ) (a : Atom F) (t : Tag F) : rate P ρ a t < 1 := by
  unfold rate
  split
  · apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_pos_of_neg hρ
    unfold power
    linarith [diagonal_lt P (kind a),charge_nonneg P a t]
  · exact zero_lt_one

theorem edgeWeight_nonneg (hρ : 0 ≤ ρ) (a b : Atom F) (u : ChoicePair F) :
    0 ≤ edgeWeight P ρ a b u :=
  mul_nonneg (inv_nonneg.mpr tag_pos.le)
    (mul_nonneg (gate_nonneg _ _ (rate_range P hρ a _) _)
      (gate_nonneg _ _ (rate_range P hρ b _) _))

theorem edgeWeight_off_pos (hρ : 0 < ρ) (a b : Atom F) (t : Tag F) :
    0 < edgeWeight P ρ a b (t,none,none) :=
  mul_pos (inv_pos.mpr tag_pos)
    (mul_pos (sub_pos.mpr (rate_lt P hρ a t)) (sub_pos.mpr (rate_lt P hρ b t)))

omit cfg in
theorem signal_le (s : Setting) : |signal s| ≤ 1 := by
  cases s <;> simp [signal,sign_abs]

theorem face_nonneg (w : Step → PairState) : 0 ≤ faceProduct w := by
  apply prod_nonneg
  intro v _
  have ha : |facial w v| ≤ 1 := by
    rw [facial,abs_prod]
    apply prod_le_one (fun _ _ => abs_nonneg _)
    intro s _
    split
    · rw [pairSignal,abs_mul]
      exact mul_le_one₀ (signal_le _) (abs_nonneg _) (signal_le _)
    · simp
  linarith [(abs_le.mp ha).1]

theorem face_off : faceProduct (fun _ => (none,none)) = 1 := by
  apply prod_eq_one
  intro v _
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr (boundary_nonempty v)
  have hz : facial (fun _ => (none,none)) v = 0 :=
    prod_eq_zero (mem_univ (firstStep e)) (by simp [firstStep,he,pairSignal,signal])
  rw [hz,add_zero]

theorem limit_pos (hρ : 0 < ρ) : 0 < limitValue P ρ F := by
  rw [← projected_full]
  apply sum_pos _ univ_nonempty
  intro f _
  apply mul_pos (show 0 < (typeLaw P ρ).assignmentMass f from prod_pos fun _ _ => type_pos P ρ _)
  rw [← integrated_expansion]
  apply sum_pos'
  · intro u _
    exact mul_nonneg (prod_nonneg fun _ _ => edgeWeight_nonneg P hρ.le _ _ _)
      (prod_nonneg fun _ _ => face_nonneg _)
  · let t : Tag F := .inl ((0,0,0),0)
    let u : Step → ChoicePair F := fun _ => (t,none,none)
    refine ⟨u,mem_univ _,mul_pos (prod_pos fun _ _ => edgeWeight_off_pos P hρ _ _ _) ?_⟩
    apply prod_pos
    intro γ _
    have he : observed (active graph) u γ = fun _ => (none,none) := by
      funext s
      rw [observed,sampleWord,if_pos (active_full s)]
      rfl
    rw [he,face_off]
    exact one_pos

theorem main_pos (ρ : ℝ) (n i : ℕ) (x : Atom F × (Link → OddFields.Points (ambient n) i)) :
    0 < (mainLaw (familyHalf n i) P ρ).weight x := by
  refine mul_pos (type_pos P ρ x.1) ?_
  rw [Half.coords_weight]
  apply prod_pos
  intro γ _
  change 0 < FiniteProbability.uniform.weight (x.2 γ)
  rw [FiniteProbability.uniform_weight]
  positivity

theorem aux_pos (n i : ℕ) (y : Tag F × (Link → OddFields.Points (ambient n) i)) :
    0 < (auxLaw (familyHalf n i) F).weight y := by
  unfold auxLaw
  rw [FiniteProbability.prod_weight,FiniteProbability.uniform_weight,Half.coords_weight]
  apply mul_pos (inv_pos.mpr tag_pos)
  apply prod_pos
  intro γ _
  change 0 < FiniteProbability.uniform.weight (y.2 γ)
  rw [FiniteProbability.uniform_weight]
  positivity

end
end HG.KNRS.Tetra.Family
