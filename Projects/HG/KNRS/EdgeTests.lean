import Projects.HG.KNRS.Transfer
import Projects.HG.KNRS.CompletelyPositive

/-! # The edge test and doubly nonnegative kernels -/

namespace HG.KNRS
open KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ ρ : ℝ}

open KNRSKernels

abbrev singleEdge : SimpleGraph Bool := ⊤

omit [Fintype U] in
def dartEquiv (G : SimpleGraph U) : (singleEdge →g G) ≃ G.Dart where
  toFun f := ⟨(f false, f true), f.map_adj (by simp [singleEdge])⟩
  invFun d := ⟨fun b => if b then d.snd else d.fst, by
    intro a b h
    cases a <;> cases b <;> simp_all [singleEdge, d.adj.symm]⟩
  left_inv f := by apply RelHom.ext; intro b; cases b <;> rfl
  right_inv _ := rfl

theorem singleEdge_density (G : SimpleGraph U) :
    homDensity singleEdge G =
      (2 * (G.edgeSet.ncard : ℝ)) / (Fintype.card U : ℝ)^2 := by
  have he := Nat.card_congr (dartEquiv G)
  rw [Nat.card_eq_fintype_card (α := G.Dart),G.dart_card_eq_twice_card_edges] at he
  rw [homDensity,homCount,he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  congr 3
  exact (Set.ncard_eq_toFinset_card' _).symm

theorem Local.edge_lower [Nonempty U] (hl : Local G p δ) (hd : δ ≤ 1) :
    p ≤ homDensity singleEdge G := by
  have h := hl Set.univ (by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    exact mul_le_of_le_one_left (by positivity) hd)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,← adj_square] at h
  have e : G.induce Set.univ ≃g G := ⟨Equiv.Set.univ _,by intros; rfl⟩
  have hf := Nat.card_congr e.mapEdgeSet
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hf
  rw [adj_square,hf] at h
  rw [singleEdge_density,le_div_iff₀ (by positivity)]
  exact h

def Sidorenko (H : SimpleGraph V) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (G : SimpleGraph U),
    homDensity singleEdge G ^ H.edgeSet.ncard ≤ homDensity H G

omit [Fintype V] in
theorem Counterexample.not_sidorenko (h : Counterexample H) : ¬Sidorenko H := by
  obtain ⟨p,ε,hp,he,hw⟩ := h
  obtain ⟨U,fi,ne,G,hl,_,hstrict⟩ := hw 1 one_pos
  intro hs
  have hu := (pow_le_pow_left₀ hp.1.le (hl.edge_lower le_rfl) H.edgeSet.ncard).trans (hs U G)
  linarith [he.1]

def DNNBound (H : SimpleGraph V) : Prop :=
  ∀ (X : Type) [Fintype X] (μ : FiniteProbability X) (K : SymmetricKernel X),
    (∀ x, 0 < μ.weight x) → (∀ x y, 0 ≤ K x y) → μ.IsPSD K →
      μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K

theorem StrictKernel.not_dnn (h : StrictKernel H) : ¬DNNBound H := by
  obtain ⟨X,fi,ne,K,hK⟩ := h.uniform
  intro hd
  have hb := hd X FiniteProbability.uniform K
    (by intro x; rw [FiniteProbability.uniform_weight]; positivity) hK.nonneg hK.psd
  rw [FiniteProbability.mean_eq_one _ _ hK.markov,one_pow] at hb
  exact hK.strict.not_ge hb

theorem BiMarkov.strict_kernel {X Y : Type} [Fintype X] [Fintype Y]
    {μ : FiniteProbability X} {ν : FiniteProbability Y} {B : X → Y → ℝ}
    (h : BiMarkov μ ν B) (hs : finiteDensity H μ (gram ν B) < 1) : StrictKernel H :=
  ⟨X,inferInstance,μ,gram ν B,h.nonneg_gram,gram_psd _ _ _,h.markov_gram,hs⟩

end
end HG.KNRS
