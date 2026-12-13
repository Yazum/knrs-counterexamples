import Projects.HG.KNRS.FamilyNegative
import Projects.HG.KNRS.Switches

/-! # Choosing a common column and two independent activation switches -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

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
end HG.KNRS.Tetra.Family
