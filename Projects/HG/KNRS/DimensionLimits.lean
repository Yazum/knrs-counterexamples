import Projects.HG.KNRS.RadicalDistribution

/-! # Leading coefficients in the subspace and radical counts -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Filter Topology
variable {ι : Type} {l : Filter ι} {q : ι → ℕ}

theorem margin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => margin (q i)) l (𝓝 1) := by
  simpa only [Function.comp_def, sub_zero,margin] using
    (tendsto_inv_atTop_zero.comp h).const_sub 1

theorem nonsingMargin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => nonsingMargin (q i)) l (𝓝 1) := by
  have h' : Tendsto (fun i => (q i : ℝ)-1) l atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [h.eventually (eventually_ge_atTop (r+1))] with i hi
    linarith
  simpa only [Function.comp_def, sub_zero,nonsingMargin] using
    (tendsto_inv_atTop_zero.comp h').const_sub 1

theorem asymptotic_one {a b m : ι → ℝ} (hb : ∀ i, 0 < b i) (hm : ∀ i, 0 < m i)
    (ht : Tendsto m l (𝓝 1)) {c : ι → ℝ} (hc : Tendsto c l (𝓝 1))
    (lo : ∀ i, b i * c i ≤ a i) (hi : ∀ i, a i * m i ≤ b i) :
    Tendsto (fun i => a i / b i) l (𝓝 1) := by
  have ht' : Tendsto (fun i => (m i)⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using ht.inv₀ one_ne_zero
  refine hc.squeeze ht' (fun i => (le_div_iff₀ (hb i)).mpr ?_) (fun i => ?_)
  · rw [mul_comm]
    exact lo i
  · rw [← one_div,div_le_div_iff₀ (hb i) (hm i),one_mul]
    exact hi i

variable (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]

theorem planes_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card (Planes (F i) (W i) s) : ℝ) /
      (Fintype.card (F i) : ℝ)^(s*(finrank (F i) (W i)-s))) l (𝓝 1) := by
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    simpa only [one_pow] using (margin_limit h).pow s
  exact asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hm
    (fun i => planes_lower (hs i)) (fun i => planes_upper s)

theorem radical_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card {B : Sym (F i) (W i) // nullity B = s} : ℝ) *
      (Fintype.card (F i) : ℝ)^tri s / (Nat.card (Sym (F i) (W i)) : ℝ)) l (𝓝 1) := by
  simp only [card_sym,Nat.cast_pow]
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    simpa only [one_pow] using (margin_limit h).pow s
  have hc := hm.mul (nonsingMargin_limit h)
  rw [one_mul] at hc
  refine asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hc ?_ ?_
  · intro i
    rw [← mul_assoc]
    exact nullity_exact_lower (hs i)
  · intro i
    rw [mul_right_comm]
    exact nullity_exact_upper (hs i)

end
end HG.KNRS.Tetra
