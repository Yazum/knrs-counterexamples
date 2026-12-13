import Projects.HG.KNRS.PatternEnvelope

/-! # At most one leading pattern at each six-tuple of distances -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

namespace Four
variable {l : Weights} {D : ℕ} {p : Profile} {k : Distances}

theorem eligible.leading (h : eligible l D k p) (hd : l.threshold < D)
    (he : l.exponent D k ≤ p.best D) :
    p.best D = l.exponent D k ∧ ∃ r : Radii, k = radial r ∧ p = candidate D r := by
  let s := p.shape D
  have hs : s.size = D := h.1.size_eq
  have hp : s.data = p := h.1.data_eq
  have hv : s.Valid := h.1.valid
  have hb : s.Small := l.survivor hv (by rwa [hs]) (by rw [hs,hp,h.2.2]; exact he)
  obtain ⟨r,hk,hr⟩ := small_candidate hb
  rw [hp,hs,h.2.1] at hk
  rw [hp,hs] at hr
  refine ⟨le_antisymm ((min_le_left _ _).trans ?_) he,r,hk,hr⟩
  have hu : s.data.countExp s.size ≤ l.price s.data s.size := by
    rw [central_price l hb.1]
    linarith [central_gap hb.1,pairs_nonneg s.a,pairs_nonneg s.b,pairs_nonneg s.c,
      pairs_nonneg s.v]
  rwa [hp,hs,h.2.2] at hu

def leading (l : Weights) (D : ℕ) (k : Distances) (p : Profile) : ℝ :=
  if eligible l D k p ∧ l.exponent D k ≤ p.best D then 1 else 0

def expected (k : Distances) : ℝ := if ∃ r : Radii, k = radial r then 1 else 0

theorem leading_sum (hd : l.threshold < D) (k : Distances) :
    ∑ p : ↥(profiles D), leading l D k p.val ≤ expected k := by
  unfold leading expected
  split
  · rename_i h
    obtain ⟨r,rfl⟩ := h
    let P (p : ↥(profiles D)) := eligible l D (radial r) p.val ∧
      l.exponent D (radial r) ≤ p.val.best D
    have hu (p : ↥(profiles D)) (hp : P p) : p.val = candidate D r := by
      obtain ⟨_,s,hs,he⟩ := hp.1.leading hd hp.2
      rw [radial_inj hs]
      exact he
    rw [sum_boole]
    exact_mod_cast card_le_one.mpr (fun p hp q hq => Subtype.ext
      ((hu p (mem_filter.mp hp).2).trans (hu q (mem_filter.mp hq).2).symm))
  · rename_i h
    apply le_of_eq
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨hp,he⟩
    obtain ⟨_,r,hr,_⟩ := hp.leading hd he
    exact h ⟨r,hr⟩

open Filter Topology
variable {ι : Type} {f : Filter ι} {q : ι → ℕ}

theorem entry_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) (p : Profile) :
    Tendsto (fun i => entry l D k p (q i)) f (𝓝 (leading l D k p)) := by
  have hm : Tendsto (fun i => margin (q i)^(10*D)) f (𝓝 1) := by
    simpa only [one_pow] using (margin_limit hq).pow (10*D)
  by_cases h : eligible l D k p
  · by_cases he : l.exponent D k ≤ p.best D
    · have hb := (h.leading hd he).1
      simp only [entry,leading,h,true_and,budget,hb,sub_self,Real.rpow_zero,
        le_refl,if_true,one_div]
      simpa only [inv_one] using hm.inv₀ one_ne_zero
    · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr (lt_of_not_ge he))).comp hq
      simpa only [entry,leading,if_pos h,if_neg (show ¬(eligible l D k p ∧
        l.exponent D k ≤ p.best D) from fun hu => he hu.2),budget,Function.comp_def,
        neg_sub,zero_div] using ht.div hm one_ne_zero
  · simp only [entry,leading,h,false_and,if_false]
    exact tendsto_const_nhds

theorem cover_limit (hd : l.threshold < D)
    (hq : Tendsto (fun i => (q i : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => max (cover l D k (q i)) (expected k)) f (𝓝 (expected k)) := by
  have hl : Tendsto (fun i => cover l D k (q i)) f
      (𝓝 (∑ p : ↥(profiles D), leading l D k p.val)) :=
    tendsto_finsetSum _ fun p _ => entry_limit hd hq k p.val
  simpa only [max_eq_right (leading_sum hd k)] using
    hl.max (tendsto_const_nhds (x := expected k))

theorem weighted_limit (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]
    (hdim : ∀ i, Module.finrank (F i) (W i) = D) (hD : 4 ≤ D) (hd : l.threshold < D)
    (hq : Tendsto (fun i => (Fintype.card (F i) : ℝ)) f atTop) (k : Distances) :
    Tendsto (fun i => weighted (F i) (W i) l k) f (𝓝 (expected k)) := by
  have hlo := ((margin_limit hq).pow 8).const_mul (expected k)
  rw [one_pow,mul_one] at hlo
  refine hlo.squeeze (cover_limit hd hq k) (fun i => ?_) (fun i => ?_)
  · rw [expected]
    split
    · rename_i h
      obtain ⟨r,rfl⟩ := h
      rw [one_mul]
      exact weighted_lower l (by rwa [hdim]) r
    · rw [zero_mul,weighted]
      positivity
  · apply le_max_of_le_left
    rw [← hdim i]
    exact weighted_upper l k

end Four
end
end HG.KNRS.Tetra
