import Projects.HG.KNRS.CliqueFour
import Projects.HG.KNRS.GramSequence
import Projects.HG.KNRS.Subdivision

/-! # Integrating along an unweighted path in a symmetric kernel -/

namespace HG.KNRS
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (K : SymmetricKernel X)

def chain {n : ℕ} (x y : X) (g : Fin n → X) : ℝ :=
  μ.assignmentMass g *
    ∏ i : Fin (n+1), K (Fin.cons (α := fun _ => X) x g i) (Fin.snoc (α := fun _ => X) g y i)

theorem chain_cons {n : ℕ} (x y z : X) (g : Fin n → X) :
    chain μ K x y (Fin.cons z g) = μ.weight z * (K x z * chain μ K z y g) := by
  simp only [chain, FiniteProbability.assignmentMass, ← Fin.cons_snoc_eq_snoc_cons,
    Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem integrate_chain (x y : X) (n : ℕ) :
    ∑ g : Fin n → X, chain μ K x y g = kernelPower μ K (n+1) x y := by
  induction n generalizing x with
  | zero =>
    rw [Fintype.sum_unique,kernelPower,chain,FiniteProbability.assignmentMass]
    simp only [univ_eq_empty,prod_empty,one_mul,Fin.prod_univ_succ,Fin.cons_zero,mul_one]
    rw [show (0 : Fin 1) = Fin.last 0 by rfl,Fin.snoc_last]
  | succ n ih =>
    rw [Clique.cons_sum,kernelPower,compose]
    simp only [chain_cons,← mul_sum,ih]

theorem power_two_gram (x y : X) : kernelPower μ K 2 x y = gram μ K x y := by
  rw [kernelPower,kernelPower,compose]
  exact sum_congr rfl fun z _ => by rw [K.symm z y]

namespace Ends
variable {V E : Type} [Fintype V] [Fintype E] (r : E → ℕ) (A : Ends V E)

def combine (f : V → X) (g : ∀ e, Fin (r e) → X) : Vert V r → X
  | .inl v => f v
  | .inr ⟨e,i⟩ => g e i

def splitVars (V X : Type) : (Vert V r → X) ≃ (V → X) × (∀ e, Fin (r e) → X) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun e (_ : Fin (r e)) => X)))

omit [Fintype V] [Fintype E] [Fintype X] in
theorem combine_left (f : V → X) (g : ∀ e, Fin (r e) → X) (e : E) (i : Fin (r e+1)) :
    combine r f g ((A.split r).a ⟨e,i⟩) = Fin.cons (α := fun _ => X) (f (A.a e)) (g e) i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [next,Fin.cons_succ]; rfl

omit [Fintype V] [Fintype E] [Fintype X] in
theorem combine_right (f : V → X) (g : ∀ e, Fin (r e) → X) (e : E) (i : Fin (r e+1)) :
    combine r f g ((A.split r).b ⟨e,i⟩) = Fin.snoc (α := fun _ => X) (g e) (f (A.b e)) i := by
  cases i using Fin.lastCases with
  | last => rw [finish,Fin.snoc_last]; rfl
  | cast j => rw [prev,Fin.snoc_castSucc]; rfl

theorem combine_chain (f : V → X) (g : ∀ e, Fin (r e) → X) :
    μ.assignmentMass (combine r f g) *
      ∏ s : Part r, K (combine r f g ((A.split r).a s)) (combine r f g ((A.split r).b s)) =
    μ.assignmentMass f * ∏ e, chain μ K (f (A.a e)) (f (A.b e)) (g e) := by
  simp only [chain,FiniteProbability.assignmentMass,Fintype.prod_sum_type,Fintype.prod_sigma,
    prod_mul_distrib,combine_left,combine_right,mul_assoc]
  rfl

end Ends
end
end HG.KNRS
