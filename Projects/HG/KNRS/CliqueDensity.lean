import Projects.HG.KNRS.CliqueFour
import Projects.HG.KNRS.DoublePaths

/-! # K₄ counted as an undirected graph, and a Gram kernel's edge mean -/

namespace HG.KNRS
open KNRSKernels Finset
open scoped Classical
noncomputable section

variable {V E X : Type} [Fintype V] [Fintype E] [Fintype X] {G : SimpleGraph V}
  {A : Ends V E} (μ : FiniteProbability X) (K : SymmetricKernel X)

theorem Ends.Presents.density (h : A.Presents G) :
    finiteDensity G μ K =
      ∑ f : V → X, μ.assignmentMass f * ∏ e, K (f (A.a e)) (f (A.b e)) := by
  unfold finiteDensity
  apply sum_congr rfl
  intro f _
  congr 1
  symm
  apply prod_bij (fun e _ => A.pair e)
  · exact fun i _ => SimpleGraph.mem_edgeFinset.mpr (h.adj i)
  · exact fun _ _ _ _ he => h.unique he
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset,← h.covers] at hz
    obtain ⟨i,rfl⟩ := hz
    exact ⟨i,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

namespace Clique
open Tetra Tetra.Family

theorem four_density :
    finiteDensity (⊤ : SimpleGraph Corner) μ K = four μ K := by
  rw [frame_complete.density]
  have hs := four_sum (fun f : Fin 4 → X => μ.assignmentMass f * ∏ e, K (f (frame.a e)) (f (frame.b e)))
  refine Eq.trans ?_ (hs.trans ?_)
  · apply sum_congr _ (fun _ _ => rfl)
    ext
    simp
  simp only [four, FiniteProbability.bilinear, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [FiniteProbability.assignmentMass, Corner, Link, Fin.prod_univ_succ,
    Finset.univ_eq_empty,prod_empty]
  change μ.weight a * (μ.weight b * (μ.weight c * (μ.weight d * 1))) *
    (K a b * (K c d * (K a c * (K b d * (K a d * (K b c * 1)))))) = _
  simp only [common]
  ring

theorem clique_psd (hn : ∀ x y, 0 ≤ K x y) (h : μ.IsPSD K) :
    μ.mean K ^ 6 ≤ finiteDensity (⊤ : SimpleGraph Corner) μ K := by
  rw [four_density]
  exact four_lower μ K hn h

theorem gram_mean : μ.mean (gram μ K) = ∑ x, μ.weight x * row μ K x ^ 2 := by
  have he (J : SymmetricKernel X) :
      μ.mean J = μ.bilinear J (fun _ => 1) (fun _ => 1) := by
    simp only [FiniteProbability.mean,FiniteProbability.bilinear,mul_one]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [he,gram_energy]
  simp only [mul_one]
  apply sum_congr rfl
  intro z _
  simp only [row,fun x => K.symm x z]

theorem gram_lower : μ.mean K ^ 2 ≤ μ.mean (gram μ K) := by
  rw [gram_mean,← sum_row]
  exact mean_sq μ (row μ K)

end Clique
end
end HG.KNRS
