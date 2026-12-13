import Projects.HG.KNRS.SpliceTrees
import Projects.HG.KNRS.FillSeparator
import Projects.HG.KNRS.NoSeparator

/-! # Excluding a K₄ minor gives a tree decomposition of width at most two -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {L C : Set V}

/-- A finite tree of bags of size at most three, for the induced graph on S.
The bags containing a given vertex form a connected subtree. -/
structure Decomposition (R : SimpleGraph V) (S : Set V) where
  I : Type
  finite : Finite I
  tree : SimpleGraph I
  isTree : tree.IsTree
  bag : I → Set V
  sub : ∀ i, bag i ⊆ S
  size : ∀ i, (bag i).ncard ≤ 3
  cover : ∀ x ∈ S, ∃ i, x ∈ bag i
  edges : ∀ x ∈ S, ∀ y ∈ S, R.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i
  running : ∀ v, JoinedIn tree {i | v ∈ bag i}

theorem small (h : S.ncard ≤ 3) : Nonempty (Decomposition R S) := by
  refine ⟨⟨Unit,inferInstance,⊥,IsTree.of_subsingleton,fun _ => S,fun _ => Set.Subset.rfl,
    fun _ => h,fun _ hx => ⟨(),hx⟩,fun _ hx _ hy _ => ⟨(),hx,hy⟩,?_⟩⟩
  intro v
  apply joined_iff.mpr
  rintro ⟨⟩ hx ⟨⟩ _
  exact Within.refl hx

variable [Finite V]

theorem meeting (d : Decomposition (fill R C) L) (hc : C ⊆ L) (hs : C.ncard ≤ 2) :
    ∃ i, C ⊆ d.bag i := by
  by_cases he : C.Nonempty
  · rcases lt_or_eq_of_le hs with hl|hl
    · obtain ⟨x,hx⟩ := he
      obtain ⟨i,hi⟩ := d.cover x (hc hx)
      refine ⟨i,fun y hy => ?_⟩
      rwa [(Set.ncard_le_one (by toFinite_tac)).mp (show C.ncard ≤ 1 by omega) _ hy _ hx]
    obtain ⟨x,y,hn,he'⟩ := Set.ncard_eq_two.mp hl
    subst C
    have hx : x ∈ ({x,y} : Set V) := Or.inl rfl
    have hy : y ∈ ({x,y} : Set V) := Or.inr rfl
    obtain ⟨i,hi,hj⟩ := d.edges x (hc hx) y (hc hy) (Or.inr ⟨hx,hy,hn⟩)
    refine ⟨i,?_⟩
    rintro v (hv|hv)
    · exact (show v = x from hv).symm ▸ hi
    · exact (show v = y from hv).symm ▸ hj
  · obtain ⟨i⟩ := d.isTree.connected.nonempty
    exact ⟨i,fun x hx => (he ⟨x,hx⟩).elim⟩

theorem glue (h : LeastSplit R S L T) (d : Decomposition (fill R (L ∩ T)) L)
    (e : Decomposition (fill R (L ∩ T)) T) : Nonempty (Decomposition R S) := by
  letI := d.finite
  letI := e.finite
  obtain ⟨i,hi⟩ := meeting d Set.inter_subset_left h.small
  obtain ⟨j,hj⟩ := meeting e Set.inter_subset_right h.small
  refine ⟨⟨d.I ⊕ e.I,inferInstance,splice d.tree e.tree i j,tree_splice d.isTree e.isTree,
    Sum.elim d.bag e.bag,?_,?_,?_,?_,?_⟩⟩
  · rintro (k|k)
    · exact (d.sub k).trans h.sub.1
    · exact (e.sub k).trans h.toSplit.swap.sub.1
  · rintro (k|k)
    · exact d.size k
    · exact e.size k
  · intro x hx
    rw [← h.cover] at hx
    rcases hx with hx|hx
    · obtain ⟨k,hk⟩ := d.cover x hx
      exact ⟨.inl k,hk⟩
    · obtain ⟨k,hk⟩ := e.cover x hx
      exact ⟨.inr k,hk⟩
  · intro x hx y hy ha
    rw [← h.cover] at hx hy
    have hr : (x ∈ L ∧ y ∈ L) ∨ (x ∈ T ∧ y ∈ T) := by
      have h₁ : ¬ (x ∈ L ∧ x ∉ T ∧ y ∈ T ∧ y ∉ L) :=
        fun g => h.apart x ⟨g.1,g.2.1⟩ y g.2.2 ha
      have h₂ : ¬ (y ∈ L ∧ y ∉ T ∧ x ∈ T ∧ x ∉ L) :=
        fun g => h.apart y ⟨g.1,g.2.1⟩ x g.2.2 ha.symm
      simp only [Set.mem_union] at hx hy
      tauto
    rcases hr with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨k,hx',hy'⟩ := d.edges x a y b (Or.inl ha)
      exact ⟨.inl k,hx',hy'⟩
    · obtain ⟨k,hx',hy'⟩ := e.edges x a y b (Or.inl ha)
      exact ⟨.inr k,hx',hy'⟩
  · intro v
    apply across (d.running v) (e.running v)
    intro a b ha hb
    have hv : v ∈ L ∩ T := ⟨d.sub a ha,e.sub b hb⟩
    exact ⟨hi hv,hj hv⟩

theorem decompose (R : SimpleGraph V) (S : Set V) (h : ¬MinorOn R S) :
    Nonempty (Decomposition R S) := by
  by_cases hs : S.ncard ≤ 3
  · exact small hs
  have hc : ¬Uncut R S := fun g => h (g.minor (lt_of_not_ge hs))
  obtain ⟨L,T,hl⟩ := least_split hc
  obtain ⟨d⟩ := decompose (fill R (L ∩ T)) L (fun g => h (hl.lift g))
  obtain ⟨e⟩ := decompose (fill R (T ∩ L)) T (fun g => h (hl.turn.lift g))
  rw [Set.inter_comm T L] at e
  exact glue hl d e
termination_by S.ncard
decreasing_by
  · exact Set.ncard_lt_ncard hl.sub
  · exact Set.ncard_lt_ncard hl.toSplit.swap.sub

end
end HG.KNRS.Width
