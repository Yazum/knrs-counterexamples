import Projects.HG.KNRS.PathPower
import Projects.HG.KNRS.CliqueDensity

/-! # Conditional path integration for a whole subdivision -/

namespace HG.KNRS.Ends
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {V E X : Type} [Fintype V] [Fintype E] [Fintype X] {r : E → ℕ} {A : Ends V E}
  (μ : FiniteProbability X) (K : SymmetricKernel X)

def contract (A : Ends V E) (r : E → ℕ) :=
  ∑ f : V → X, μ.assignmentMass f *
    ∏ e, kernelPower μ K (r e + 1) (f (A.a e)) (f (A.b e))

theorem integrate {G : SimpleGraph (Vert V r)} (h : (A.split r).Presents G) :
    finiteDensity G μ K = contract μ K A r := by
  letI : DecidableEq (Vert V r) := fun a b => Classical.propDecidable (a = b)
  rw [h.density,contract]
  trans ∑ p : (V → X) × (∀ e, Fin (r e) → X), μ.assignmentMass (combine r p.1 p.2) *
    ∏ s : Part r, K (combine r p.1 p.2 ((A.split r).a s)) (combine r p.1 p.2 ((A.split r).b s))
  · symm
    let e := splitVars r V X
    apply sum_bij (fun p _ => e.symm p)
    · exact fun _ _ => mem_univ _
    · exact fun _ _ _ _ hp => e.symm.injective hp
    · exact fun f _ => ⟨e f,mem_univ _,e.symm_apply_apply f⟩
    · intro p _
      have he : combine r p.1 p.2 = e.symm p := by
        funext x
        rcases x with v|⟨i,j⟩ <;> rfl
      rw [he]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  simp_rw [← integrate_chain]
  rw [Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro g _
  exact combine_chain μ K r A f g

theorem integrate_twice {G : SimpleGraph (Vert V r)} {F : SimpleGraph V}
    (h : (A.split r).Presents G) (hF : A.Presents F) (hr : ∀ e, r e = 1) :
    finiteDensity G μ K = finiteDensity F μ (gram μ K) := by
  rw [integrate μ K h,hF.density,contract]
  simp only [hr,one_add_one_eq_two,power_two_gram]

end
end HG.KNRS.Ends
