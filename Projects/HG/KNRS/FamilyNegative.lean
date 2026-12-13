import Projects.HG.KNRS.FamilyDominance

/-! # Choosing the auxiliary prime, score and finite pinning strength -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open Filter
open scoped Topology

def relative (f : Node → Atom F) : ℝ :=
  Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) * leading P ρ f

theorem relative_good {f : Node → Atom F} (h : Good f) :
    relative P ρ f = leading P 0 f := by
  have hf : kind ∘ f = cls := funext h.1
  rw [relative,hf,sub_self,mul_zero,Real.exp_zero,one_mul]
  apply sum_congr rfl
  intro β _
  split
  · rfl
  apply prod_congr rfl
  intro s _
  unfold factor coupling
  apply sum_congr rfl
  intro k _
  rw [attenuation_pinned P ρ h.1,attenuation_pinned P 0 h.1]

theorem relative_bad (hp : Pins P) {f : Node → Atom F} (h : ¬ Good f) :
    Tendsto (fun r : ℝ => relative P r f) atTop (𝓝 0) := by
  by_cases hf : Pinned f
  · simp only [relative,leading_zero P _ hf h,mul_zero]
    exact tendsto_const_nhds
  have hn : kind ∘ f ≠ cls := fun he => hf (fun x => congrFun he x)
  let d := P.total (kind ∘ f) - P.total cls
  have hd : d < 0 := sub_neg.mpr (hp _ hn)
  let M := (2:ℝ)^24 * (Fintype.card (Tag F) : ℝ)^(2*girthParam)
  have he : Tendsto (fun r : ℝ => Real.exp (r*d)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg hd).mpr tendsto_id)
  have hl : Tendsto (fun r : ℝ => Real.exp (r*d)*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hl.neg) hl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    have hb : |relative P r f| ≤ Real.exp (r*d)*M := by
      rw [relative,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (all_bound P r f hr) (Real.exp_pos _).le
    exact (abs_le.mp hb).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (all_bound P r f hr)) (Real.exp_pos _).le

theorem relative_limit (hp : Pins P) :
    Tendsto (fun r : ℝ => ∑ f : Node → Atom F, relative P r f) atTop
      (𝓝 (∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val)) := by
  let S := ∑ f : {f : Node → Atom F // Good f}, leading P 0 f.val
  have hb : Tendsto (fun r : ℝ => ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum
      (univ : Finset {f : Node → Atom F // ¬ Good f}) (fun f _ => relative_bad P hp f.property)
  have ht : Tendsto (fun r : ℝ => S + ∑ f : {f : Node → Atom F // ¬ Good f},
      relative P r f.val) atTop (𝓝 S) := by simpa only [add_zero] using hb.const_add S
  apply ht.congr'
  filter_upwards with r
  rw [← Fintype.sum_subtype_add_sum_subtype Good (relative P r)]
  exact congrArg (· + _) (sum_congr rfl fun f _ => (relative_good P r f.property).symm)

theorem negative (hp : Pins P) (h2 : (2:F) ≠ 0) (hl : Large F) :
    ∃ r : ℝ, 0 < r ∧ ∑ f : Node → Atom F, relative P r f < 0 := by
  have ht := (relative_limit (F := F) P hp).eventually
    (gt_mem_nhds (dominance P 0 h2 hl le_rfl))
  exact ((eventually_gt_atTop 0).and ht).exists

theorem pinning_parameters (had : Admissible) :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ ∑ f : Node → Atom (ZMod p), relative L r f < 0 := by
  obtain ⟨p,hp,h2,hl⟩ := auxiliary_field
  obtain ⟨L,hL⟩ := pinning had
  exact ⟨p,hp,L,negative L hL h2 hl⟩

end
end HG.KNRS.Tetra.Family
