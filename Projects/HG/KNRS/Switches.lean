import Projects.HG.KNRS.Negative

/-! # A switch implements the constant part of each half-kernel -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

abbrev Setting := Option Bool
abbrev Switch := Option Draw

def signal : Setting → ℝ
  | none => 0
  | some σ => sign σ

def channel (e : Link) (d : Switch) (γ : Link) : Setting :=
  match d with
  | none => none
  | some u => if γ ∈ mask e u.1 then some (u.2 γ) else none

def amplitude (e : Link) (d : Switch) (s : Mask) := ∏ γ ∈ s, signal (channel e d γ)

theorem amplitude_some (e : Link) (d : Draw) (s : Mask) :
    amplitude e (some d) s = phi e s d := by
  apply prod_congr rfl
  intro γ _
  simp only [channel,active]
  split <;> rfl

theorem amplitude_none (e : Link) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    amplitude e none s * amplitude e none t = 0 := by
  by_cases hs : s = ∅
  · have ht : t ≠ ∅ := fun he => h ⟨hs,he⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
    exact mul_eq_zero_of_right _ (prod_eq_zero hi rfl)
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    exact mul_eq_zero_of_left (prod_eq_zero hi rfl) _

def gate (e : Link) (σ : Bool) (r : ℝ) : Switch → ℝ
  | none => 1-r
  | some d => r * drawWeight e σ d

theorem gate_total (e : Link) (σ : Bool) (r : ℝ) : ∑ d, gate e σ r d = 1 := by
  rw [Fintype.sum_option]
  simp only [gate,← mul_sum,draw_total,mul_one,sub_add_cancel]

theorem gate_nonneg (e : Link) (σ : Bool) {r : ℝ} (h : r ∈ Set.Icc (0:ℝ) 1) (d : Switch) :
    0 ≤ gate e σ r d := by
  cases d
  · exact sub_nonneg.mpr h.2
  · exact mul_nonneg h.1 (draw_nonneg _ _ _)

theorem gate_moment (e : Link) (σ : Bool) (r : ℝ) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    ∑ d, gate e σ r d * (amplitude e d s * amplitude e d t) = r * moment e σ s t := by
  rw [Fintype.sum_option,amplitude_none e h,mul_zero,zero_add]
  simp only [gate,amplitude_some,moment,mul_assoc,mul_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

abbrev ChoicePair (F : Type) := Tag F × Switch × Switch

def halfWeight (a : Atom F) (k : Tag F) : Switch → ℝ :=
  gate (owner k) (pole a k) (rate P ρ a k)

def edgeWeight (a b : Atom F) (u : ChoicePair F) :=
  (Fintype.card (Tag F) : ℝ)⁻¹ *
    (halfWeight P ρ a u.1 u.2.1 * halfWeight P ρ b u.1 u.2.2)

theorem tag_pos : 0 < (Fintype.card (Tag F) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inl ((0,0,0),0)⟩)

theorem edge_total (a b : Atom F) : ∑ u, edgeWeight P ρ a b u = 1 := by
  simp only [edgeWeight,Fintype.sum_prod_type,halfWeight,← mul_sum,gate_total,mul_one,
    sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel₀ (tag_pos (F := F)).ne'

def word (u : ChoicePair F) (γ : Link) : Setting × Setting :=
  (channel (owner u.1) u.2.1 γ,channel (owner u.1) u.2.2 γ)

def pairSignal (w : Setting × Setting) := signal w.1 * signal w.2
def maskValue (w : Link → Setting × Setting) (s : Mask) := ∏ γ ∈ s, pairSignal (w γ)

omit [Fintype F] [Field F] in
theorem word_value (u : ChoicePair F) (s : Mask) :
    maskValue (word u) s = amplitude (owner u.1) u.2.1 s * amplitude (owner u.1) u.2.2 s := by
  simp only [maskValue,pairSignal,word,prod_mul_distrib,amplitude]

def edgeMoment (a b : Atom F) (s t : Mask) := ∑ u, edgeWeight P ρ a b u *
    (maskValue (word u) s * maskValue (word u) t)

theorem edge_empty (a b : Atom F) : edgeMoment P ρ a b ∅ ∅ = 1 := by
  simp [edgeMoment,maskValue,edge_total]

theorem edge_raw (a b : Atom F) {s t : Mask} (h : ¬ (s = ∅ ∧ t = ∅)) :
    edgeMoment P ρ a b s t = (Fintype.card (Tag F) : ℝ)⁻¹ *
      ∑ k, rate P ρ a k * rate P ρ b k * overlapAt a b s t k := by
  rw [edgeMoment,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro k _
  let m (a : Atom F) (d : Switch) :=
    halfWeight P ρ a k d * (amplitude (owner k) d s * amplitude (owner k) d t)
  have he (a : Atom F) : ∑ d, m a d = rate P ρ a k * moment (owner k) (pole a k) s t :=
    gate_moment _ _ _ h
  calc
    _ = (Fintype.card (Tag F) : ℝ)⁻¹ * ((∑ d, m a d) * ∑ d, m b d) := by
      rw [Fintype.sum_prod_type,Fintype.sum_mul_sum,mul_sum]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [edgeWeight,word_value,m]
      ring
    _ = _ := by rw [he,he,overlapAt]; ring

end
end HG.KNRS.Tetra
