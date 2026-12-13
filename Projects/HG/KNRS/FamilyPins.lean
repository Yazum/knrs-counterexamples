import Projects.HG.KNRS.FamilyScore
import Mathlib.Tactic.Positivity

/-! # Strict pinning of the stable classes

Combine each exact square loss with a sufficiently large multiple of the
previous score. The finite multiplier is explicit. We add no identity matrix.
-/

namespace HG.KNRS.Tetra.Family
variable [L : Layout]
open Finset
open scoped Classical
noncomputable section

def Score.combine (P Q : Score) (r : ℝ) (hr : 0 < r) : Score where
  vertex a := r * P.vertex a + Q.vertex a
  pair a b := r * P.pair a b + Q.pair a b
  symm a b := by rw [P.symm a b, Q.symm a b]
  diag a b := by linarith [mul_le_mul_of_nonneg_left (P.diag a b) hr.le, Q.diag a b]

theorem Score.combine_total (P Q : Score) (r : ℝ) (hr : 0 < r) (f : Node → Class) :
    (P.combine Q r hr).total f = r * P.total f + Q.total f := by
  simp only [total, combine, sum_add_distrib, ← mul_sum]
  ring

theorem priority (P Q : Score) :
    ∃ r : ℝ, 0 < r ∧ ∀ f, P.total f < P.total cls →
      r * P.total f + Q.total f < r * P.total cls + Q.total cls := by
  let cost (f : Node → Class) := (Q.total f - Q.total cls) / (P.total cls - P.total f)
  let r := 1 + ∑ f, |cost f|
  have h : 0 ≤ ∑ f, |cost f| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r, by dsimp [r]; linarith, ?_⟩
  intro f hf
  have hl : cost f ≤ ∑ g, |cost g| := (le_abs_self _).trans
    (single_le_sum (fun g _ => abs_nonneg (cost g)) (mem_univ f))
  have hk : cost f < r := by unfold r; linarith
  have ht := (div_lt_iff₀ (sub_pos.mpr hf)).mp hk
  linarith

def Refines (P : Score) (n : ℕ) : Prop :=
  ∀ f, (agrees n f → P.total f = P.total cls) ∧
    (¬ agrees n f → P.total f < P.total cls)

theorem Refines.next {P : Score} (i : Round) (hp : Refines P i.val) :
    ∃ R : Score, Refines R (i.val + 1) := by
  obtain ⟨r,hr,hprior⟩ := priority P (question i)
  refine ⟨P.combine (question i) r hr, ?_⟩
  intro f
  rw [Score.combine_total,Score.combine_total]
  constructor
  · intro h
    have h' : agrees i.val f := fun x j hj => h x j (by omega)
    have he (x : Node) : tally i (f x) = tally i (cls x) := h x i (by omega)
    have hq := question_loss i h'
    simp only [he,sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hq
    rw [(hp f).1 h',sub_eq_zero.mp hq]
  · intro hn
    by_cases h : agrees i.val f
    · rw [(hp f).1 h]
      exact add_lt_add_right (question_refines i h hn) _
    · exact hprior f ((hp f).2 h)

theorem exists_refining (n : ℕ) (hn : n ≤ girthParam+2) : ∃ P : Score, Refines P n := by
  induction n with
  | zero =>
    let P : Score := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => rfl,fun _ _ => by norm_num⟩
    refine ⟨P, ?_⟩
    intro f
    exact ⟨fun _ => rfl, fun h => (h (fun _ _ hi => by omega)).elim⟩
  | succ n ih =>
    obtain ⟨P,hp⟩ := ih (by omega)
    exact Refines.next (P := P) ⟨n,hn⟩ hp

def Pins (P : Score) := ∀ f, f ≠ cls → P.total f < P.total cls

theorem pinning (hl : Admissible) : ∃ P : Score, Pins P := by
  obtain ⟨P,hP⟩ := exists_refining (girthParam+2) le_rfl
  refine ⟨P, fun f hf => (hP f).2 ?_⟩
  intro h
  exact hf (funext fun x => tally_separates hl _ _ (fun i => h x i i.isLt))

end
end HG.KNRS.Tetra.Family
