import Projects.HG.KNRS.Discrepancy
import Support.Kernels.FiniteSymmetries
import Support.Sampling.GraphonSampling
import Support.Sampling.InjectiveHomDensity

/-! # Independent edge sampling with specified, possibly unequal probabilities -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) edgeDecEq (U : Type) :
    DecidableEq (EdgeCoordinate U) := fun a b => Classical.propDecidable (a = b)

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

def prob (W : SymmetricKernel U) (e : EdgeCoordinate U) := W.edgeValue id e.val

def law (W : SymmetricKernel U) (b : Bits U) : ℝ := bernoulliProductWeight (prob W) b

@[simp] theorem total (W : SymmetricKernel U) : ∑ b, law W b = 1 :=
  sum_bernoulliProductWeight _

def Bounded (W : SymmetricKernel U) := ∀ x y, W x y ∈ Set.Icc (0:ℝ) 1

omit [Fintype U] [Fintype V] in
theorem Bounded.edge {W : SymmetricKernel U} (h : Bounded W) (f : V → U) (e : Sym2 V) :
    W.edgeValue f e ∈ Set.Icc (0:ℝ) 1 := by
  induction e using Sym2.inductionOn with
  | hf x y => exact h _ _

theorem Bounded.nonneg (h : Bounded W) (b : Bits U) : 0 ≤ law W b :=
  bernoulliProductWeight_nonneg (p := prob W) (fun e => (h.edge id e.val).1)
    (fun e => (h.edge id e.val).2) b

theorem assignment (W : SymmetricKernel U) (H : SimpleGraph V) (f : V ↪ U) :
    finiteExpectation (law W)
      (fun b => if ∀ x y, H.Adj x y → (graph b).Adj (f x) (f y) then 1 else 0) =
    ∏ e ∈ H.edgeFinset, W.edgeValue f e := by
  have he (e : Sym2 V) : W.edgeValue id (Sym2.map f e) = W.edgeValue f e := by
    induction e using Sym2.inductionOn with
    | hf x y => rfl
  simp_rw [hom_iff_all_required H f]
  unfold law
  rw [bernoulliProduct_all_true]
  simp only [requiredEdges, prod_map, prob, homEdgeEmbedding, Function.Embedding.coeFn_mk, he]
  exact prod_set_coe H.edgeSet

theorem mean_injective [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W := by
  let a (f : V → U) := ∏ e ∈ H.edgeFinset, W.edgeValue f e
  have h0 (f : V → U) : 0 ≤ a f := prod_nonneg fun e _ => (h.edge f e).1
  have h1 (f : V → U) : a f ≤ 1 :=
    prod_le_one (fun e _ => (h.edge f e).1) (fun e _ => (h.edge f e).2)
  have hb := (sum_assignment_sub_embedding_bounds a h0 h1).1
  have he : finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) =
      (∑ f : V ↪ U, a f) / (Fintype.card U : ℝ)^Fintype.card V := by
    unfold injectiveHomDensity
    simp_rw [div_eq_inv_mul]
    rw [finiteExpectation_const_mul,finiteExpectation_sum]
    simp only [assignment,a]
  rw [he]
  simp only [finiteDensity, FiniteProbability.assignmentMass,FiniteProbability.uniform_weight,
    prod_const,card_univ, ← mul_sum, ← inv_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hb) (by positivity)

theorem mean_hom [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => homDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W + (1 - embeddingFraction V U) := by
  calc
    _ ≤ finiteExpectation (law W) (fun b =>
        injectiveHomDensity H (graph b) + (1 - embeddingFraction V U)) := by
      apply finiteExpectation_mono h.nonneg
      intro b
      linarith [(homDensity_sub_injective_bounds H (graph b)).2]
    _ ≤ _ := by
      rw [finiteExpectation_add, finiteExpectation_const _ (total W)]
      exact add_le_add_left (mean_injective h H) _

end
end HG.KNRS.Sample
