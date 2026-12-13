import Support.Sampling.FiniteGraphProfiles
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # The finite versions of the two KNRS conjectures

Bradač–Sudakov–Wigderson, arXiv:2406.12418, Definition 1.1 and
Conjectures 1.2 and 1.8. All regularity conditions are imposed on the host.
-/

namespace HG.KNRS
open SimpleGraph KNRSCounts
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U]

def Local (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ∀ S : Set U, δ * Fintype.card U ≤ S.ncard →
    p * (S.ncard : ℝ)^2 ≤ 2 * ((G.induce S).edgeSet.ncard : ℝ)

def Exceptional (G : SimpleGraph U) (p δ : ℝ) : Set U :=
  {x | ((G.neighborSet x).ncard : ℝ) ∉
    Set.Icc ((p-δ) * Fintype.card U) ((p+δ) * Fintype.card U)}

def NearlyRegular (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ((Exceptional G p δ).ncard : ℝ) ≤ δ * Fintype.card U

def Bound (H : SimpleGraph V) (reg : Bool) : Prop :=
  ∀ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 → ε ∈ Set.Ioo (0:ℝ) 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
      Local G p δ → (reg = true → NearlyRegular G p δ) →
      p^H.edgeSet.ncard - ε ≤ homDensity H G

def OrdinaryConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H false
def RegularConjecture : Prop := ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Bound H true

def Witnesses (H : SimpleGraph V) (p ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
    Local G p δ ∧ NearlyRegular G p δ ∧ homDensity H G < p^H.edgeSet.ncard - ε

def Counterexample (H : SimpleGraph V) : Prop :=
  ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧ Witnesses H p ε

omit [Fintype V] in
theorem Counterexample.refutes {H : SimpleGraph V} (h : Counterexample H) (reg : Bool) :
    ¬Bound H reg := by
  obtain ⟨p,ε,hp,he,hw⟩ := h
  intro hb
  obtain ⟨δ,hδ,hg⟩ := hb p ε hp he
  obtain ⟨U,fi,ne,G,hl,hr,hx⟩ := hw δ hδ
  exact hx.not_ge (hg U G hl (fun _ => hr))

theorem Counterexample.both {H : SimpleGraph V} (h : Counterexample H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture :=
  ⟨fun hc => h.refutes false (hc V H),fun hc => h.refutes true (hc V H)⟩

end
end HG.KNRS
