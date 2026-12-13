import Projects.HG.KNRS.Within

/-! # Splitting a path between two distinct contacts -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

def MinorOn (R : SimpleGraph V) (S : Set V) :=
  ∃ b : MinorModel R, ∀ i, b.bag i ⊆ S

def Touch (R : SimpleGraph V) (S T : Set V) :=
  ∃ x ∈ S, ∃ y ∈ T, R.Adj x y

theorem Touch.symm (h : Touch R S T) : Touch R T S := by
  obtain ⟨u,hu,v,hv,ha⟩ := h
  exact ⟨v,hv,u,hu,ha.symm⟩

theorem joined_singleton (x : V) : JoinedIn R {x} := by
  apply joined_iff.mpr
  intro a ha b hb
  rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
  exact Within.refl rfl

theorem four {A B C D : Set V}
    (a : A ⊆ S) (b : B ⊆ S) (c : C ⊆ S) (d : D ⊆ S)
    (ja : JoinedIn R A) (jb : JoinedIn R B) (jc : JoinedIn R C) (jd : JoinedIn R D)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (e : Touch R A B) (f : Touch R A C) (g : Touch R A D)
    (h : Touch R B C) (k : Touch R B D) (l : Touch R C D) :
    MinorOn R S := by
  have ha : A.Nonempty := ⟨e.choose,e.choose_spec.1⟩
  have hb : B.Nonempty := ⟨h.choose,h.choose_spec.1⟩
  have hc : C.Nonempty := ⟨l.choose,l.choose_spec.1⟩
  have hd : D.Nonempty := ⟨g.symm.choose,g.symm.choose_spec.1⟩
  refine ⟨⟨![A,B,C,D],?_,?_,?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  · intro i
    fin_cases i <;> first | exact ja | exact jb | exact jc | exact jd
  · intro i j v hi hj
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (Set.disjoint_left.mp ab hi hj)
      | exact False.elim (Set.disjoint_left.mp ac hi hj)
      | exact False.elim (Set.disjoint_left.mp ad hi hj)
      | exact False.elim (Set.disjoint_left.mp bc hi hj)
      | exact False.elim (Set.disjoint_left.mp bd hi hj)
      | exact False.elim (Set.disjoint_left.mp cd hi hj)
      | exact False.elim (Set.disjoint_left.mp ab hj hi)
      | exact False.elim (Set.disjoint_left.mp ac hj hi)
      | exact False.elim (Set.disjoint_left.mp ad hj hi)
      | exact False.elim (Set.disjoint_left.mp bc hj hi)
      | exact False.elim (Set.disjoint_left.mp bd hj hi)
      | exact False.elim (Set.disjoint_left.mp cd hj hi)
  · intro i j hn
    fin_cases i <;> fin_cases j <;> first
      | exact (hn rfl).elim
      | exact e | exact f | exact g | exact h | exact k | exact l
      | exact e.symm | exact f.symm | exact g.symm | exact h.symm | exact k.symm | exact l.symm
  · intro i
    fin_cases i <;> first | exact a | exact b | exact c | exact d

def segment (p : R.Walk x y) (i j : ℕ) :=
  {w | ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = w}

theorem segment_joined (p : R.Walk x y) {i j : ℕ} (hj : j ≤ p.length) :
    JoinedIn R (segment p i j) := by
  have go (k : ℕ) (hi : i ≤ k) (hk : k ≤ j) :
      Within R (segment p i j) (p.getVert i) (p.getVert k) := by
    induction k, hi using Nat.le_induction with
    | base => exact Within.refl ⟨i,le_rfl,hk,rfl⟩
    | succ k h ih =>
      exact (ih (by omega)).trans (Within.edge ⟨k,h,by omega,rfl⟩
        ⟨k+1,by omega,hk,rfl⟩ (p.adj_getVert_succ (by omega)))
  apply joined_iff.mpr
  rintro _ ⟨k,hk,hl,rfl⟩ _ ⟨n,hn,hm,rfl⟩
  exact (go k hk hl).symm.trans (go n hn hm)

theorem segment_sub (p : R.Walk x y) {i j : ℕ} :
    segment p i j ⊆ {u | u ∈ p.support} := by
  rintro _ ⟨k,_,_,rfl⟩
  exact p.getVert_mem_support k

theorem segment_disjoint {p : R.Walk x y} (hp : p.IsPath) {i : ℕ} (hi : i < p.length) :
    Disjoint (segment p 0 i) (segment p (i+1) p.length) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,_,hk,rfl⟩ ⟨l,hl,hh,he⟩
  have : l = k := hp.getVert_injOn hh (show k ≤ p.length by omega) he
  omega

end
end HG.KNRS.Width
