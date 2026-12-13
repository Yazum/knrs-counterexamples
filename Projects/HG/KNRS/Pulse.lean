import Projects.HG.KNRS.JunctionClasses

/-! # Reading the unordered pair of distances by successive neighbour questions

At an interior vertex, record the number of ends at distance k. A query
one round later counts these records at the two neighbours. The term
pointing back is visible in the previous record, except at a junction.
-/

namespace HG.KNRS.Tetra.Family

def hit (k a : ℕ) := if k = a then 1 else 0
def pulse (k a b : ℕ) := hit k a + hit k b
def toward (k a b : ℕ) := if a = 1 then hit k 0 else pulse k (a-1) (b+1)
def around (k a b : ℕ) := toward k a b + toward k b a

theorem pulse_swap (k a b : ℕ) : pulse k a b = pulse k b a := Nat.add_comm _ _
theorem around_swap (k a b : ℕ) : around k a b = around k b a := Nat.add_comm _ _

theorem toward_zero {a : ℕ} (ha : 0 < a) (b : ℕ) : toward 0 a b = hit 1 a := by
  simp only [toward,pulse,hit]
  split_ifs <;> omega

theorem around_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    around 0 a b = pulse 1 a b := by
  rw [around,toward_zero ha,toward_zero hb,pulse]

theorem toward_next {k a b : ℕ} (ha : 0 < a) :
    toward (k+1) a b = hit (k+2) a + (if a = 1 then 0 else hit k b) := by
  by_cases h : a = 1
  · simp [h,toward,hit]
  · have he : k+1 = a-1 ↔ k+2 = a := by omega
    simp [toward,h,pulse,hit,he]

theorem around_next {k a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    around (k+1) a b = pulse (k+2) a b +
      ((if a = 1 then 0 else hit k b) + (if b = 1 then 0 else hit k a)) := by
  rw [around,toward_next ha,toward_next hb,pulse]
  omega

theorem back_equal {a b c d k : ℕ} (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b)
    (hcd : c ≤ d) (h1 : pulse 1 a b = pulse 1 c d) (hk : pulse k a b = pulse k c d) :
    (if a = 1 then 0 else hit k b) + (if b = 1 then 0 else hit k a) =
      (if c = 1 then 0 else hit k d) + (if d = 1 then 0 else hit k c) := by
  have hs : (a = 1 ↔ c = 1) ∧ (b = 1 ↔ d = 1) := by
    unfold pulse hit at h1
    split_ifs at h1 <;> omega
  by_cases h : a = 1
  · rw [if_pos h,if_pos (hs.1.mp h),h,hs.1.mp h]
    simp only [hs.2]
  · have h' := mt hs.1.mpr h
    rw [if_neg h,if_neg h',if_neg (show b ≠ 1 by omega),if_neg (show d ≠ 1 by omega),
      add_comm,add_comm (hit k d)]
    exact hk

theorem recover_next {a b c d k : ℕ} (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b)
    (hcd : c ≤ d) (h : ∀ j ≤ k, pulse j a b = pulse j c d)
    (he : around k a b = around k c d) : pulse (k+1) a b = pulse (k+1) c d := by
  cases k with
  | zero =>
    rw [around_zero ha (ha.trans_le hab),around_zero hc (hc.trans_le hcd)] at he
    exact he
  | succ k =>
    rw [around_next ha (ha.trans_le hab),around_next hc (hc.trans_le hcd),
      back_equal ha hc hab hcd (h 1 (by omega)) (h k (by omega))] at he
    exact Nat.add_right_cancel he

theorem pulse_inj {a b c d N : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hb : b ≤ N)
    (hp : ∀ k ≤ N, pulse k a b = pulse k c d) : a = c ∧ b = d := by
  have he : a = c := by
    rcases lt_trichotomy a c with h|h|h
    · have := hp a (by omega)
      unfold pulse hit at this
      split_ifs at this <;> omega
    · exact h
    · have := hp c (by omega)
      unfold pulse hit at this
      split_ifs at this <;> omega
  subst c
  have h := Nat.add_left_cancel (hp b hb)
  unfold hit at h
  split_ifs at h <;> omega

end HG.KNRS.Tetra.Family
