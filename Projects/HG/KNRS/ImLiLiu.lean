import Projects.HG.KNRS.HostTests
import Projects.HG.KNRS.PathIntegration

/-! # The same H(4,6,8) refutes Im–Li–Liu, Conjecture 4.1 -/

namespace HG.KNRS.Tetra.Family
open KNRSKernels Finset

theorem twiceK_inequality {X : Type} [Fintype X] (μ : FiniteProbability X)
    (K : SymmetricKernel X) (hn : ∀ x y, 0 ≤ K x y) :
    μ.mean K ^ (@graph twiceK).edgeSet.ncard ≤ finiteDensity (@graph twiceK) μ K := by
  rw [Ends.integrate_twice μ K (@family_simple twiceK) frame_complete (fun _ => rfl),
    @size twiceK]
  have hp (x y : X) : 0 ≤ gram μ K x y :=
    sum_nonneg fun z _ => mul_nonneg (μ.nonneg z) (mul_nonneg (hn _ _) (hn _ _))
  change μ.mean K ^ 12 ≤ _
  calc
    _ = (μ.mean K ^ 2)^6 := pow_mul _ 2 6
    _ ≤ μ.mean (gram μ K)^6 := pow_le_pow_left₀ (sq_nonneg _) (Clique.gram_lower μ K) _
    _ ≤ _ := Clique.clique_psd μ _ hp (gram_psd _ _ _)

theorem twiceK_sidorenko : Sidorenko (@graph twiceK) :=
  sidorenko_of_kernels _ (fun _ _ μ K => twiceK_inequality μ K)

theorem ill_negative :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.IsBipartite ∧ Sidorenko G ∧ Subdivision G H (fun n => 2 ≤ n ∧ n ≤ 4) ∧
        H.IsBipartite ∧ ¬Sidorenko H :=
  ⟨@Node twiceK,@Node doubled,inferInstance,inferInstance,@graph twiceK,@graph doubled,
    @two_colours twiceK ⟨3,rfl⟩,twiceK_sidorenko,ill_lengths,eighteen.2⟩

end HG.KNRS.Tetra.Family
