import Projects.HG.KNRS.PositiveLimit
import Projects.HG.KNRS.GramTransfer
import Mathlib.Analysis.Normed.Group.Constructions

/-! # Finite positive probability spaces and a single sequence of Gram kernels -/

namespace HG.KNRS
open KNRSKernels Filter Topology
open scoped Classical
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V]

def compose (μ : FiniteProbability X) (K L : X → X → ℝ) (x y : X) :=
  ∑ z, μ.weight z * (K x z * L z y)

def kernelPower (μ : FiniteProbability X) (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => fun x y => if x = y then (μ.weight y)⁻¹ else 0
  | 1 => K
  | n+2 => compose μ K (kernelPower μ K (n+1))

structure Factor where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  μ : FiniteProbability X
  ν : FiniteProbability Y
  B : X → Y → ℝ
  positive_left : ∀ x, 0 < μ.weight x
  positive_right : ∀ y, 0 < ν.weight y
  normalized : BiMarkov μ ν B

attribute [instance] Factor.fx Factor.fy

namespace Factor
variable (A : Factor)

def P := gram A.ν A.B

def density (H : SimpleGraph V) := finiteDensity H A.μ A.P

def error (s : ℕ) : ℝ := ‖fun x y => kernelPower A.μ A.P s x y - 1‖

theorem error_le (s : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    A.error s ≤ c ↔ ∀ x y, |kernelPower A.μ A.P s x y - 1| ≤ c := by
  simp only [error,pi_norm_le_iff_of_nonneg hc,Real.norm_eq_abs]

theorem strict {H : SimpleGraph V} (h : A.density H < 1) : StrictGram H :=
  ⟨A.X,A.Y,A.fx,A.fy,A.μ,A.ν,A.B,A.positive_left,A.positive_right,A.normalized,h⟩

end Factor

namespace Tetra.Family
variable [cfg : Layout] {F : Type} [Field F] [Fintype F]

def sequence (F : Type) [Field F] [Fintype F] (P : Score) {ρ : ℝ} (hρ : 0 < ρ)
    (n i : ℕ) : Factor where
  X := Atom F × (Link → OddFields.Points (ambient n) i)
  Y := Tag F × (Link → OddFields.Points (ambient n) i)
  μ := mainLaw (familyHalf n i) P ρ
  ν := auxLaw (familyHalf n i) F
  B := block (sideKernel (familyHalf n i) P ρ)
  positive_left := main_pos P ρ n i
  positive_right := aux_pos n i
  normalized := assembled_normalized _ _ _ hρ.le

def DensityLimits (A : ℕ → Factor) (η : ℝ) : Prop :=
  η ∈ Set.Ioo (0:ℝ) 1 ∧
  Tendsto (fun j => (A j).density graph) atTop (𝓝 (1-η)) ∧
  (∀ H : SimpleGraph Node, H < graph →
    Tendsto (fun j => (A j).density H) atTop (𝓝 1)) ∧
  ∀ H : SimpleGraph Node, H < graph → ∀ S : Set Node, H.support ⊆ S →
    Tendsto (fun j => (A j).density (H.induce S)) atTop (𝓝 1)

theorem density_limits (had : Admissible) :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p), ∃ P : Score, ∃ ρ : ℝ, ∃ hρ : 0 < ρ,
    ∃ n : ℕ, ∃ η : ℝ, DensityLimits (sequence (ZMod p) P hρ n) η := by
  obtain ⟨p,hp,P,ρ,hρ,hn⟩ := exists_negative_limit had
  obtain ⟨n,ht⟩ := some_layer had
  have hl := limit_pos (F := ZMod p) P hρ
  refine ⟨p,hp,P,ρ,hρ,n,1-limitValue P ρ (ZMod p),⟨sub_pos.mpr hn,by linarith⟩,?_,?_,?_⟩
  · rw [sub_sub_cancel]
    exact full_limit (F := ZMod p) P ρ (familyHalf n) ht
  · exact fun _ h => proper_limit (F := ZMod p) P ρ (familyHalf n) ht h
  · exact fun _ h _ hs => proper_induced_limit (F := ZMod p) P ρ (familyHalf n) ht h hs

theorem strict_gram (had : Admissible) : StrictGram graph := by
  obtain ⟨p,hp,P,ρ,hρ,n,η,he,ht,_⟩ := density_limits had
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds (show 1-η < 1 by linarith [he.1]))).exists
  exact (sequence (ZMod p) P hρ n j).strict hj

theorem failures (had : Admissible) :
    ¬Bound graph false ∧ ¬Bound graph true ∧ ¬Sidorenko graph ∧ ¬DNNBound graph :=
  (strict_gram had).failures

end Tetra.Family
end
end HG.KNRS
