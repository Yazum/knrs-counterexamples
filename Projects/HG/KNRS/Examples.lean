import Projects.HG.KNRS.GramSequence
import Projects.HG.KNRS.TwoColours

/-! # Corollary 1.1 and the explicit instances -/

namespace HG.KNRS.Tetra.Family
open Finset
variable [L : Layout]

open SimpleGraph

abbrev scaled (n : ℕ) (hn : 0 < n) : Layout where
  len i := n * L.len i
  long i := (L.long i).trans (Nat.le_mul_of_pos_left _ hn)

theorem scaled_param (n : ℕ) (hn : 0 < n) :
    @girthParam (scaled n hn) = n*girthParam := by
  change n*L.len 0+n*L.len 1+n*L.len 2=n*(L.len 0+L.len 1+L.len 2)
  rw [Nat.mul_add,Nat.mul_add]

theorem Admissible.scaled_ok (h : Admissible) (n : ℕ) (hn : 0 < n) :
    @Admissible (scaled n hn) := by
  refine @Admissible.mk (scaled n hn) ?_ ?_
  · exact fun _ _ he => h.distinct (Nat.eq_of_mul_eq_mul_left hn he)
  · intro i
    rw [scaled_param (L := L)]
    change 2*(n*L.len i) < _
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left (h.short i) hn

theorem corollary_one (h : Admissible) :
    ¬Bound graph false ∧ ¬Bound graph true ∧ ¬DNNBound graph ∧
      (Even girthParam → graph.IsBipartite ∧ ¬Sidorenko graph) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := failures h
  exact ⟨h₁,h₂,h₄,fun he => ⟨two_colours he,h₃⟩⟩

abbrev small : Layout := ⟨![2,3,4],by decide⟩
abbrev exampleA : Layout := ⟨![3,4,5],by decide⟩
abbrev doubled : Layout := ⟨![4,6,8],by decide⟩

omit L in
theorem small_ok : @Admissible small := by
  letI := small
  exact ⟨by intro i j; revert j i; decide, by decide⟩

omit L in
theorem example_ok : @Admissible exampleA := by
  letI := exampleA
  exact ⟨by intro i j; revert j i; decide, by decide⟩

omit L in
theorem doubled_ok : @Admissible doubled := by
  letI := doubled
  exact ⟨by intro i j; revert j i; decide, by decide⟩

omit L in
theorem sixteen :
    Fintype.card (@Node small) = 16 ∧ (@graph small).edgeSet.ncard = 18 ∧
    (@graph small).girth = 9 ∧ ¬(@graph small).IsBipartite ∧
    ¬Bound (@graph small) false ∧ ¬Bound (@graph small) true := by
  letI := small
  refine ⟨order (L := small),size (L := small),shortest small_ok,?_,
    (failures small_ok).1,(failures small_ok).2.1⟩
  rw [bipartite_iff, Nat.even_iff]
  decide

omit L in
theorem eighteen :
    (@graph doubled).girth = 18 ∧ (@graph doubled).IsBipartite ∧
      ¬Sidorenko (@graph doubled) := by
  letI := doubled
  exact ⟨shortest doubled_ok,two_colours ⟨9,rfl⟩,(failures doubled_ok).2.2.1⟩

abbrev multiple (n : ℕ) (hn : 0 < n) : Layout := @scaled exampleA n hn

omit L in
theorem multiples (n : ℕ) (hn : 0 < n) :
    (multiple n hn).len = ![3*n,4*n,5*n] ∧ (@graph (multiple n hn)).girth = 12*n ∧
    (@graph (multiple n hn)).IsBipartite ∧ ¬Bound (@graph (multiple n hn)) false ∧
    ¬Bound (@graph (multiple n hn)) true ∧ ¬Sidorenko (@graph (multiple n hn)) := by
  letI := multiple n hn
  have h := @Admissible.scaled_ok exampleA example_ok n hn
  have he : @girthParam (multiple n hn) = 12*n :=
    (scaled_param (L := exampleA) n hn).trans (mul_comm n 12)
  obtain ⟨h₁,h₂,h₃,_⟩ := failures h
  refine ⟨?_,(shortest h).trans he, two_colours ?_,h₁,h₂,h₃⟩
  · funext i
    fin_cases i <;> exact mul_comm n _
  · rw [he]
    exact Even.mul_right ⟨6,rfl⟩ _

omit L in
theorem unbounded_girth (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      N < H.girth ∧ H.IsBipartite ∧ cycleRank H = 3 ∧
      ¬Bound H false ∧ ¬Bound H true ∧ ¬Sidorenko H := by
  have hn := Nat.succ_pos N
  letI := multiple _ hn
  obtain ⟨_,hg,hb,hf⟩ := multiples _ hn
  exact ⟨_,inferInstance,@graph (multiple _ hn),by rw [hg]; omega,hb,rank_three,hf⟩

end HG.KNRS.Tetra.Family
