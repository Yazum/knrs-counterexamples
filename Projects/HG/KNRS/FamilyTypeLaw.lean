import Projects.HG.KNRS.FamilyFaceMoments

/-! # Exact normalization of the type sum and strict inequality for the limiting law -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)
open KNRSKernels

def normalizer (F : Type) [Fintype F] :=
  ∑ a : Atom F, Real.exp (ρ * P.vertex (kind a))

theorem normalizer_pos : 0 < normalizer P ρ F := by
  unfold normalizer
  exact sum_pos (fun _ _ => Real.exp_pos _) (univ_nonempty)

def typeLaw : FiniteProbability (Atom F) where
  weight a := Real.exp (ρ * P.vertex (kind a)) / normalizer P ρ F
  nonneg _ := div_nonneg (Real.exp_pos _).le (normalizer_pos P ρ).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (normalizer_pos P ρ (F := F)).ne'

def commonScale (F : Type) [Fintype F] :=
  (normalizer P ρ F)⁻¹ ^ (2*girthParam-2) * (Fintype.card (Tag F) : ℝ)⁻¹ ^ (2*girthParam) *
    Real.exp (ρ * (P.total cls - ((2*girthParam:ℕ):ℝ) * topScore P))

theorem commonScale_pos : 0 < commonScale P ρ F := by
  unfold commonScale
  exact mul_pos (mul_pos (pow_pos (inv_pos.mpr (normalizer_pos P ρ)) _)
    (pow_pos (inv_pos.mpr tag_pos) _)) (Real.exp_pos _)

theorem scale_assignment (f : Node → Atom F) :
    (typeLaw P ρ).assignmentMass f * totalScale P ρ f =
      commonScale P ρ F * Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
  simp only [FiniteProbability.assignmentMass,typeLaw,div_eq_mul_inv,totalScale,mixScale,
    prod_mul_distrib,prod_const,card_univ,order,steps,← Real.exp_sum,← mul_sum,
    sum_sub_distrib,sum_const,nsmul_eq_mul,commonScale]
  let v := ∑ x, P.vertex (kind (f x))
  let m := ∑ s : Step, P.pair (kind (f (src s))) (kind (f (dst s)))
  have he : Real.exp (ρ * v) * Real.exp (ρ * (m - ((2*girthParam:ℕ):ℝ) * topScore P)) =
      Real.exp (ρ * (P.total cls - ((2*girthParam:ℕ):ℝ) * topScore P)) *
        Real.exp (ρ * (P.total (kind ∘ f) - P.total cls)) := by
    rw [← Real.exp_add,← Real.exp_add]
    change Real.exp _ = Real.exp (_ + ρ * (v+m - P.total cls))
    congr 1
    ring
  rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), ← he]
  ring

def limitValue (F : Type) [Field F] [Fintype F] : ℝ :=
  ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
    (∑ β : Pattern, ∏ s : Step, weightFactor P ρ f β s)

theorem limit_formula :
    limitValue P ρ F = 1 + commonScale P ρ F *
      ∑ f : Node → Atom F, relative P ρ f := by
  unfold limitValue
  simp only [face_sum,mul_add,mul_one,sum_add_distrib]
  rw [mul_sum]
  congr 1
  · unfold FiniteProbability.assignmentMass
    rw [← Fintype.prod_sum]
    simp only [FiniteProbability.total,prod_const_one]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc,scale_assignment,mul_assoc,relative]

theorem negative_limit (h : ∑ f : Node → Atom F, relative P ρ f < 0) :
    limitValue P ρ F < 1 := by
  rw [limit_formula]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (commonScale_pos P ρ) h)

theorem exists_negative_limit (had : Admissible) :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ L : Score, ∃ r : ℝ,
      0 < r ∧ limitValue L r (ZMod p) < 1 := by
  obtain ⟨p,hp,L,r,hr,h⟩ := pinning_parameters had
  exact ⟨p,hp,L,r,hr,negative_limit L r h⟩

end
end HG.KNRS.Tetra.Family
