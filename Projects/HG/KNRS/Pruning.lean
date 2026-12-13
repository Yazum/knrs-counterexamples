import Projects.HG.KNRS.InducedHost

/-! # Removing exceptional vertices with uniform control of all parameters -/

namespace HG.KNRS
open KNRSCounts Finset
open scoped Classical
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
  {p ε δ ρ : ℝ}

def EveryDegree (G : SimpleGraph U) (p δ : ℝ) : Prop :=
  ∀ x, ((G.neighborSet x).ncard : ℝ) ∈
    Set.Icc ((p-δ) * Fintype.card U) ((p+δ) * Fintype.card U)

def StrongWitnesses (H : SimpleGraph V) (p ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : SimpleGraph U),
    N < Fintype.card U ∧ Local G p δ ∧ EveryDegree G p δ ∧
      homDensity H G < p^H.edgeSet.ncard - ε

def retained (G : SimpleGraph U) (p ρ : ℝ) := (Exceptional G p ρ)ᶜ

theorem retained_card (G : SimpleGraph U) (p ρ : ℝ) :
    (Fintype.card (retained G p ρ) : ℝ) + ((Exceptional G p ρ).ncard : ℝ) =
      Fintype.card U := by
  have h := Set.ncard_add_ncard_compl (Exceptional G p ρ)
  rw [← Nat.card_coe_set_eq (Exceptional G p ρ)ᶜ, Nat.card_eq_fintype_card (α := U),add_comm] at h
  rw [← Nat.card_eq_fintype_card (α := retained G p ρ),← Nat.cast_add]
  exact congrArg (Nat.cast (R := ℝ)) h

theorem NearlyRegular.retained_size (h : NearlyRegular G p ρ) :
    (1-ρ) * Fintype.card U ≤ (Fintype.card (retained G p ρ) : ℝ) := by
  unfold NearlyRegular at h
  linarith [retained_card G p ρ]

theorem NearlyRegular.every (h : NearlyRegular G p ρ) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    (hr : ρ ≤ 1/2) (hd : 4*ρ ≤ δ) (hr0 : 0 < ρ) :
    EveryDegree (G.induce (retained G p ρ)) p δ := by
  intro x
  let A := retained G p ρ
  have hx : x.val ∉ Exceptional G p ρ := x.property
  have hx' := not_not.mp (show ¬¬((G.neighborSet x.val).ncard : ℝ) ∈
    Set.Icc ((p-ρ)*Fintype.card U) ((p+ρ)*Fintype.card U) from hx)
  have h1 := retained_card G p ρ
  have h2 := h.retained_size
  have h3 := induced_degree G A x
  rw [show Aᶜ = Exceptional G p ρ from compl_compl _] at h3
  have hn : 0 ≤ (Fintype.card U : ℝ) := by positivity
  have ha : (Fintype.card U : ℝ)/2 ≤ Fintype.card A := by
    linarith [mul_le_mul_of_nonneg_right hr hn]
  have ht : 2*ρ*Fintype.card U ≤ δ*Fintype.card A := by
    nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (Fintype.card A)),
      mul_le_mul_of_nonneg_left ha hr0.le]
  have h4 : p * Fintype.card A ≤ p * Fintype.card U :=
    mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (Exceptional G p ρ).ncard]) hp.1.le
  have h5 : p * Fintype.card U ≤ p * Fintype.card A + ρ*Fintype.card U := by
    unfold NearlyRegular at h
    linarith [mul_le_mul_of_nonneg_right hp.2.le
      (Nat.cast_nonneg (α := ℝ) (Exceptional G p ρ).ncard), congrArg (p * ·) h1]
  unfold NearlyRegular at h
  constructor <;> linarith [hx'.1,hx'.2,h3.1,h3.2]

open Filter Topology

theorem small_pruning (a : ℝ) (he : 0 < ε) (hd : 0 < δ) (N k : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧ 4*ρ ≤ δ ∧ 2*N*ρ ≤ 1 ∧
      a-ε < (a-ε/2)*(1-ρ)^k := by
  have hlim : Continuous (fun r : ℝ => (a-ε/2)*(1-r)^k) := by fun_prop
  have h0 : ∀ᶠ r : ℝ in 𝓝[>] 0, a-ε < (a-ε/2)*(1-r)^k :=
    (hlim.continuousWithinAt (x := 0)).eventually (lt_mem_nhds (by simp; linarith))
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*N*r < 1 :=
    (show Continuous (fun r : ℝ => 2*N*r) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ/4 :=
    (gt_mem_nhds (show (0:ℝ) < δ/4 by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hk,hn,ht,hd'⟩ := (h2.and (h3.and (h1.and (h0.and h4)))).exists
  exact ⟨r,hr,hk.le,by linarith,hn.le,ht⟩

end
end HG.KNRS
