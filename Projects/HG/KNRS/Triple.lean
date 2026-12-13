import Projects.HG.KNRS.Eliminate
import Projects.HG.KNRS.NetworkReduction

/-! # The only nonempty reduced case of cycle rank at most two -/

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
variable [Nonempty X]

def three (μ : FiniteProbability X) (P : SymmetricKernel X) (x : X) (a b d : ℕ) :=
  ∑ y, μ.weight y * (kernelPower μ P a x y * kernelPower μ P b x y * kernelPower μ P d x y)

theorem shortest_first (x : X) {a b d : ℕ} (ha : 0 < a)
    (hb : a ≤ b) (hd : a ≤ d) (pb : Even a ↔ Even b) (pd : Even a ↔ Even d) :
    1 ≤ three μ P x a b d := by
  rw [Nat.even_iff,Nat.even_iff] at pb pd
  have eqb : b = a+2*((b-a)/2) := by omega
  have eqd : d = a+2*((d-a)/2) := by omega
  rw [eqb,eqd]
  exact h.theta x _ _ _ ha

theorem any_three (x : X) {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (pb : Even a ↔ Even b) (pd : Even a ↔ Even d) : 1 ≤ three μ P x a b d := by
  rcases (show (a ≤ b ∧ a ≤ d) ∨ (b ≤ a ∧ b ≤ d) ∨ (d ≤ a ∧ d ≤ b) by omega) with h₁|h₂|h₃
  · exact shortest_first h x ha h₁.1 h₁.2 pb pd
  · exact (shortest_first h x hb h₂.1 h₂.2 pb.symm (pb.symm.trans pd)).trans_eq
      (sum_congr rfl fun y _ => by ring)
  · exact (shortest_first h x hd h₃.1 h₃.2 pd.symm (pd.symm.trans pb)).trans_eq
      (sum_congr rfl fun y _ => by ring)

omit h [Nonempty X] [Fintype X] in
theorem parallel {a b : V} (he : e.inside {a,b}) (hd : e.u ≠ e.v) :
    e.hit b ∧ e.other b = a := by
  simp only [Arc.inside,mem_insert,mem_singleton] at he
  unfold Arc.hit Arc.other
  grind

variable [Fintype V]

theorem triple {i : Arc V} {c : V → Fin 2} (hv : Valid (e ::ₘ f ::ₘ i ::ₘ 0) c)
    (ho : OpenPaths (e ::ₘ f ::ₘ i ::ₘ 0))
    (ha : active (e ::ₘ f ::ₘ i ::ₘ 0) = {e.u,e.v}) :
    1 ≤ count μ P (e ::ₘ f ::ₘ i ::ₘ 0) := by
  have hp (j : Arc V) (hj : j ∈ e ::ₘ f ::ₘ i ::ₘ (0 : Net V)) :
      j.hit e.v ∧ j.other e.v = e.u ∧ j.u ≠ j.v ∧ 0 < j.n ∧
        (Even j.n ↔ c e.v = c e.u) := by
    have hi := endpoints hj
    rw [ha] at hi
    obtain ⟨hw,hh⟩ := parallel hi (ho j hj)
    have ht := Arc.valid_at hw (hv j hj)
    rw [hh] at ht
    exact ⟨hw,hh,ho j hj,ht⟩
  obtain ⟨he,h₁,hn,hm,hb⟩ := hp e (by simp)
  obtain ⟨hf,h₂,hn',hm',hb'⟩ := hp f (by simp)
  obtain ⟨hi,h₃,hn'',hm'',hb''⟩ := hp i (by simp)
  unfold count
  rw [resample μ _ e.v,← avg_one (V := V) μ]
  apply average_le
  intro g
  simp only [weight_cons,read_inc h he hn,read_inc h hf hn',read_inc h hi hn'',h₁,h₂,h₃]
  have hz : ∀ g : V → X, weight μ P 0 g = 1 := by simp [weight]
  simp only [hz,mul_one,← mul_assoc]
  exact (any_three h (g e.u) hm hm' hm'' (hb.trans hb'.symm) (hb.trans hb''.symm)).trans_eq
    (sum_congr rfl fun y _ => by ring)

end
end HG.KNRS.Paths
