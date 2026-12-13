import Projects.HG.KNRS.PathIntegration
import Projects.HG.KNRS.SimpleSplit
import Support.Kernels.GraphIsomorphism

/-! # Subdivision densities on larger vertex sets, including extraneous isolated vertices -/

namespace HG.KNRS
open KNRSKernels Finset
open scoped Classical
noncomputable section

variable {V U E X : Type} [Fintype V] [Fintype U] [Fintype E] [Fintype X]
    (μ : FiniteProbability X) (K : SymmetricKernel X)

theorem integrate_range (s : Set V) (e : U ≃ s) (F : (U → X) → ℝ) :
    (∑ f : V → X, μ.assignmentMass f * F (fun i => f (e i))) =
    ∑ g : U → X, μ.assignmentMass g * F g := by
  let G (f : s → X) := F (f ∘ e)
  refine (μ.sum_assignmentMass_restrict s G).trans ?_
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl X))
  intro f
  exact congrArg (· * F (f ∘ e)) (μ.assignmentMass_comp_equiv e f).symm

theorem integrate_embedding (j : U ↪ V) (F : (U → X) → ℝ) :
    (∑ f : V → X, μ.assignmentMass f * F (f ∘ j)) =
    ∑ g : U → X, μ.assignmentMass g * F g :=
  integrate_range μ (Set.range j) (Equiv.ofInjective j j.injective) F

theorem Ends.Simple.split_density {A : Ends V E} (h : A.Simple) (r : E → ℕ) :
    finiteDensity (A.split r).graph μ K = Ends.contract μ K A r :=
  Ends.integrate _ _ (h.split r).presents

theorem power_nonnegative (hn : ∀ x y, 0 ≤ K x y) (n : ℕ) (x y : X) :
    0 ≤ kernelPower μ K (n+1) x y := by
  induction n generalizing x y with
  | zero => exact hn x y
  | succ n ih =>
    rw [kernelPower,compose]
    exact sum_nonneg fun z _ => mul_nonneg (μ.nonneg z) (mul_nonneg (hn x z) (ih z y))

end
end HG.KNRS
