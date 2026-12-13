import Projects.HG.KNRS.PathAverage

/-! # Delete a leaf, integrate through a two-valent vertex, or discard a return -/

namespace HG.KNRS.Paths
open Finset
open scoped Classical
noncomputable section
variable {V : Type}

open KNRSKernels
variable {X : Type} [Fintype X] {μ : FiniteProbability X} {P : SymmetricKernel X}
local notation "W" => kernelPower μ P
variable (h : PositiveMarkov μ P) {G : Net V} {w : V} {e f : Arc V}
include h

theorem read_inc (he : e.hit w) (hne : e.u ≠ e.v) (g : V → X) (x : X) :
    Arc.eval μ P (Function.update g w x) e = W e.n (g (e.other w)) x := by
  rw [Arc.eval]
  rcases he with rfl|rfl
  · rw [Function.update_self, Function.update_of_ne hne.symm, h.power_symm]
    simp [Arc.other]
  rw [Function.update_self,Function.update_of_ne hne]
  simp [Arc.other, hne.symm]

variable [Fintype V]

theorem leaf (he : e.hit w) (hne : e.u ≠ e.v) (hg : ∀ i ∈ G, ¬i.hit w) :
    count μ P (e ::ₘ G) = count μ P G := by
  unfold count
  rw [resample μ _ w]
  congr 1
  funext g
  simp only [weight_cons,read_inc h he hne,independent μ P w hg,← mul_assoc,← sum_mul,
    h.power_row,one_mul]

theorem through (he : e.hit w) (hf : f.hit w) (hne : e.u ≠ e.v) (hnf : f.u ≠ f.v)
    (hg : ∀ i ∈ G, ¬i.hit w) :
    count μ P (e ::ₘ f ::ₘ G) = count μ P (joinArc w e f ::ₘ G) := by
  unfold count
  rw [resample μ _ w]
  congr 1
  funext g
  simp only [weight_cons,read_inc h he hne,read_inc h hf hnf,independent μ P w hg]
  rw [Arc.eval,joinArc]
  simp only [h.power_add e.n f.n,compose,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [h.power_symm f.n x (g (f.other w))]
  ring

variable [Nonempty X]

omit [Fintype V] in
theorem weight_nonneg (G : Net V) (g : V → X) : 0 ≤ weight μ P G g := by
  induction G using Multiset.induction_on with
  | empty => simp [weight]
  | cons e G ih =>
    rw [weight_cons]
    exact mul_nonneg (h.power_nonneg _ _ _) ih

theorem drop_return (he : e.u = e.v) {c : V → Fin 2} (hv : e.valid c) :
    count μ P G ≤ count μ P (e ::ₘ G) := by
  apply average_le
  intro g
  rw [weight_cons,Arc.eval,he]
  have hp := hv.2.mpr (congrArg c he)
  exact le_mul_of_one_le_left (weight_nonneg h _ _) (h.return_lower hp _)

end
end HG.KNRS.Paths
