import Projects.HG.KNRS.FaceMixtures

/-! # The unique nonconstant face pattern, allowing all incidence-preserving relabellings -/

namespace HG.KNRS.Tetra.Family
variable [cfg : Layout]
open Finset Filter Topology KNRSKernels Biased
open scoped Classical
noncomputable section

namespace Mixtures
variable (θ : ℝ) (μ : Step → Biased.Law)

variable (π : Equiv.Perm Link) (α : Equiv.Perm Corner) (f g : Step → Bool)

def Relabel := ∀ e, (α (sideA e) = sideA (π e) ∧ α (sideB e) = sideB (π e)) ∨
    (α (sideA e) = sideB (π e) ∧ α (sideB e) = sideA (π e))

def Placed := ∀ a : Step, (μ a).weight (some (π a.1,f a,g a)) = 1

theorem unique (hr : Relabel π α) (hp : Placed μ π f g)
    {β : Pattern} (hβ : allFaces β) (hn : term θ μ β ≠ 0) :
    β = boundary ∘ α := by
  let p : Pattern := β ∘ α.symm
  have hm : ∀ e, move 0 e = e := by decide +kernel
  have hv : ∀ v, translate 0 v = v := by decide +kernel
  have hs (e : Link) : p (sideA (π e)) ∪ p (sideB (π e)) =
      β (sideA e) ∪ β (sideB e) := by
    rcases hr e with ⟨h,k⟩|⟨h,k⟩
    · simp [p,← h,← k]
    · simp [p,← h,← k,union_comm]
  have fits : Fits 0 p := by
    intro u
    obtain ⟨e,rfl⟩ := π.surjective u
    rw [hs,hm]
    let a : Step := ⟨e,(0 : Fin (internal e+1))⟩
    have he := prod_ne_zero_iff.mp hn a (mem_univ a)
    rw [point θ _ _ (hp a),array,Biased.paired] at he
    exact Biased.support _ _ _ _ _ (mul_ne_zero_iff.mp he).1
  have hl : Linked p := by
    intro u
    obtain ⟨e,rfl⟩ := π.surjective u
    have h := linked θ μ hn e
    rcases hr e with ⟨a,b⟩|⟨a,b⟩
    · simpa [p,← a,← b] using h
    · simp only [p,Function.comp_apply,← a,← b,Equiv.symm_apply_apply]
      exact fun hd => (h hd.symm).symm
  have he := pattern_unique fits hl (fun h => (hβ (α.symm 0)).ne_empty (congrFun h 0))
  funext v
  simpa [p,target,hv] using congrFun he (α v)

set_option maxRecDepth 4096 in
theorem prescribed_value (hr : Relabel π α) (hp : Placed μ π f g) :
    correction θ μ = (∏ a, sign (f a) * sign (g a)) * (θ^2/4)^(2*girthParam) := by
  have sym (e : Link) (u : Bool) (s t : Mask) : entry θ e u s t = entry θ e u t s := by
    simp only [affine,moment_symm e _ s t]
  have h (a : Step) : average θ (μ a) (boundary (α (sideA a.1)))
      (boundary (α (sideB a.1))) = sign (f a) * sign (g a) * (θ^2/4) := by
    rw [point θ _ _ (hp a),array]
    rcases hr a.1 with ⟨i,j⟩|⟨i,j⟩
    · rw [i,j,prescribed]
    · rw [i,j,← prescribed θ (π a.1) (f a) (g a),Biased.paired,Biased.paired,
        sym _ (f a) _ _,sym _ (g a) (boundary (sideB (π a.1))) _]
  unfold correction
  rw [sum_eq_single (boundary ∘ α)]
  · have hβ : allFaces (boundary ∘ α) :=
      fun v => nonempty_iff_ne_empty.mpr (boundary_nonempty (α v))
    rw [if_pos hβ]
    simp only [term,Function.comp_apply,h,prod_mul_distrib,prod_const,card_univ,steps]
  · intro β hb hn
    split
    next hβ => exact not_ne_iff.mp fun hh => hn (unique θ μ π α f g hr hp hβ hh)
    · rfl
  · simp

theorem negative (hr : Relabel π α) (hp : Placed μ π f g)
    (h : (∏ a, sign (f a) * sign (g a)) = -1) :
    correction θ μ = -((θ^2/4)^(2*girthParam)) := by
  rw [prescribed_value θ μ π α f g hr hp,h,neg_one_mul]

end Mixtures
end
end HG.KNRS.Tetra.Family
