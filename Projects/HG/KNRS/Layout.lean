import Projects.HG.KNRS.Roles
import Projects.HG.KNRS.TriangleWeights

/-! # A length for each matching of the tetrahedron

The underlying subdivision and incidence facts also work with equal lengths.
Distinctness and the strict triangles enter separately.
-/

namespace HG.KNRS.Tetra.Family
open Finset

class Layout where
  len : Hue → ℕ
  long : ∀ i, 2 ≤ len i

variable [L : Layout]

def girthParam := L.len 0 + L.len 1 + L.len 2

structure Admissible : Prop where
  distinct : Function.Injective L.len
  short : ∀ i, 2 * L.len i < girthParam

def internal (e : Link) := L.len (hue e) - 1
def length (e : Link) := internal e + 1
abbrev Node := Corner ⊕ Σ e : Link, Fin (internal e)
abbrev Step := Σ e : Link, Fin (length e)

theorem internal_pos (e : Link) : 0 < internal e := by
  unfold internal
  have := L.long (hue e)
  omega

theorem length_eq (e : Link) : length e = L.len (hue e) := by
  unfold length internal
  have := L.long (hue e)
  omega

theorem param_pos : 0 < girthParam := by
  unfold girthParam
  have := L.long 0
  omega

theorem len_le (i : Hue) : L.len i ≤ girthParam := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases h with rfl|rfl|rfl <;> unfold girthParam <;> omega

omit L in
theorem Admissible.of_lengths (a b c : ℕ)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a < b+c) (hb : b < a+c) (hc : c < a+b) :
    ∃ l : Layout, l.len = ![a,b,c] ∧ @Admissible l := by
  have hlo : ∀ i : Hue, 2 ≤ ![a,b,c] i := by
    intro i
    fin_cases i <;> simp <;> omega
  letI : Layout := ⟨![a,b,c],hlo⟩
  refine ⟨‹Layout›,rfl,?_,?_⟩
  · intro i j h
    change ![a,b,c] i = ![a,b,c] j at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · intro i
    change 2 * ![a,b,c] i < a+b+c
    fin_cases i <;> simp <;> omega

def inner (e : Link) (i : Fin (internal e)) : Node := .inr ⟨e,i⟩
def src (s : Step) : Node :=
  Fin.cons (α := fun _ => Node) (.inl (tail s.1)) (inner s.1) s.2
def dst (s : Step) : Node :=
  Fin.snoc (α := fun _ => Node) (inner s.1) (.inl (head s.1)) s.2

def firstStep (e : Link) : Step := ⟨e,(0 : Fin (internal e+1))⟩
def lastStep (e : Link) : Step := ⟨e,Fin.last (internal e)⟩

theorem src0 (e : Link) : src (firstStep e) = .inl (tail e) := rfl
theorem src_succ (e : Link) (i : Fin (internal e)) : src ⟨e,i.succ⟩ = inner e i := by
  simp [src,Fin.cons_succ]
theorem dst_cast (e : Link) (i : Fin (internal e)) : dst ⟨e,i.castSucc⟩ = inner e i := by
  simp [dst,Fin.snoc_castSucc]
theorem dst_last (e : Link) : dst (lastStep e) = .inl (head e) := by
  simp [dst,lastStep,Fin.snoc_last]

def initial (e : Link) : Fin (internal e) := ⟨0,internal_pos e⟩
def finalPos (e : Link) : Fin (internal e) :=
  ⟨internal e-1,Nat.sub_lt (internal_pos e) one_pos⟩

theorem dst_first (e : Link) : dst (firstStep e) = inner e (initial e) :=
  dst_cast e (initial e)

theorem src_last (e : Link) : src (lastStep e) = inner e (finalPos e) := by
  have he : Fin.last (internal e) = (finalPos e).succ := by
    ext
    simp only [Fin.val_last,Fin.val_succ,finalPos]
    have := internal_pos e
    omega
  rw [lastStep,he,src_succ]

theorem step_cases (s : Step) :
    s = firstStep s.1 ∨ s = lastStep s.1 ∨
    ∃ i j : Fin (internal s.1), s.2 = i.succ ∧ s.2 = j.castSucc ∧ j.val = i.val + 1 := by
  obtain ⟨e,i⟩ := s
  change Fin (internal e + 1) at i
  by_cases h : i.val = 0
  · exact Or.inl (congrArg (Sigma.mk e) (Fin.ext h))
  by_cases h' : i.val = internal e
  · exact Or.inr (Or.inl (congrArg (Sigma.mk e) (Fin.ext h')))
  refine Or.inr (Or.inr ⟨⟨i.val-1,by dsimp; omega⟩,⟨i.val,by dsimp; omega⟩,?_,rfl,?_⟩)
  · apply Fin.ext; simp; omega
  · dsimp; omega

theorem steps : Fintype.card Step = 2*girthParam := by
  simp only [Step, Fintype.card_sigma,Fintype.card_fin,length_eq]
  simp [Link,Fin.sum_univ_succ,hue,girthParam]
  omega

theorem order : Fintype.card Node = 2*girthParam-2 := by
  have h : ∑ e : Link, (internal e + 1) = 2*girthParam := by
    simpa only [Step,Fintype.card_sigma,Fintype.card_fin] using (steps (L := L))
  rw [sum_add_distrib,sum_const,card_univ,show Fintype.card Link = 6 by rfl,smul_eq_mul,mul_one] at h
  simp only [Node, Corner, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  omega

end HG.KNRS.Tetra.Family
