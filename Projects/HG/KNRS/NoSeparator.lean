import Projects.HG.KNRS.Separator
import Projects.HG.KNRS.Segments

/-! # A K₄ minor in the absence of a small separator -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {a b c v : V} {D : Set V} {p : R.Walk a b}

theorem minor_path (hp : p.IsPath) (hv : v ∈ S) (ha : R.Adj v a) (hb : R.Adj v b)
    (hd : D ⊆ S) (hj : JoinedIn R D) (ho : v ∉ D)
    (hc : Touch R {v} D) (hf : ∀ u ∈ p.support, u ∈ S ∧ u ≠ v ∧ u ∉ D)
    {i j : ℕ} (h : i < j) (h' : j ≤ p.length)
    (hi : p.getVert i ∈ border R S D) (hj' : p.getVert j ∈ border R S D) :
    MinorOn R S := by
  have hil : i < p.length := h.trans_le h'
  have hh {u : V} {l k : ℕ} (hu : u ∈ segment p l k) := hf u (segment_sub p hu)
  obtain ⟨w,hw,he⟩ := hi.2.2
  obtain ⟨t,ht,hf'⟩ := hj'.2.2
  refine four (Set.singleton_subset_iff.mpr hv) hd
    (fun _ hx => (hh hx).1) (fun _ hx => (hh hx).1) (joined_singleton v) hj
    (segment_joined p (i := 0) hil.le) (segment_joined p (i := i+1) le_rfl)
    (Set.disjoint_singleton_left.mpr ho) ?_ ?_ ?_ ?_ (segment_disjoint hp hil)
    hc ?_ ?_ ?_ ?_ ?_
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (hh h₂).2.1 h₁
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (hh h₂).2.1 h₁
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (hh h₂).2.2 h₁
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => (hh h₂).2.2 h₁
  · exact ⟨v,rfl,a,⟨0,le_rfl,Nat.zero_le _,by simp⟩,ha⟩
  · exact ⟨v,rfl,b,⟨p.length,hil,le_rfl,p.getVert_length⟩,hb⟩
  · exact ⟨w,hw,_,⟨i,Nat.zero_le _,le_rfl,rfl⟩,he⟩
  · exact ⟨t,ht,_,⟨j,h,h',rfl⟩,hf'⟩
  · exact ⟨_,⟨i,Nat.zero_le _,le_rfl,rfl⟩,_,⟨i+1,le_rfl,hil,rfl⟩,p.adj_getVert_succ hil⟩

variable [Finite V]

theorem Uncut.contacts (h : Uncut R S) (hab : a ≠ b)
    (hf : ∀ u ∈ p.support, u ∈ S ∧ u ≠ v)
    (hc : c ∈ S \ insert v {u | u ∈ p.support})
    (he : D = region R (S \ insert v {u | u ∈ p.support}) c) :
    1 < (border R S D \ {v}).ncard := by
  subst D
  let D := region R (S \ insert v {u | u ∈ p.support}) c
  have hd : D ⊆ S := fun _ hw => (region_subset hw).1
  have hh (u : V) (hu : u ∈ p.support) : u ∉ D :=
    fun hu' => (region_subset hu').2 (Or.inr hu)
  by_contra! hs
  have hl : (border R S D).ncard ≤ 2 := by
    have hsub : border R S D ⊆ insert v (border R S D \ {v}) :=
      fun w hw => (em (w = v)).elim Or.inl (fun g => Or.inr ⟨hw,g⟩)
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hs 1))
  have all (u : V) (hu : u ∈ p.support) : u ∈ border R S D \ {v} := by
    refine ⟨?_,(hf u hu).2⟩
    exact Classical.byContradiction fun ho =>
      (h.large hd ⟨c,Within.refl hc⟩ (hf u hu).1 (hh u hu) ho).not_ge hl
  exact hab ((Set.ncard_le_one (by toFinite_tac)).mp hs _ (all _ p.start_mem_support) _
    (all _ p.end_mem_support))

theorem Uncut.minor (h : Uncut R S) (hs : 3 < S.ncard) : MinorOn R S := by
  obtain ⟨v,hv⟩ := (Set.ncard_pos (by toFinite_tac)).mp (show 0 < S.ncard by omega)
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ :=
    (Set.two_lt_ncard (by toFinite_tac)).mp (h.neighbours hs hv)
  have adj {u : V} (hu : u ∈ border R S {v}) : R.Adj v u := by
    obtain ⟨w,hw,hw'⟩ := hu.2.2
    rwa [Set.mem_singleton_iff.mp hw] at hw'
  have hl : ({v,c} : Set V).ncard ≤ 2 := (Set.ncard_insert_le v {c}).trans (by simp)
  obtain ⟨p,hp,hf⟩ := h.after_delete hl a ⟨ha.1,fun g => g.elim ha.2.1 hac⟩
    b ⟨hb.1,fun g => g.elim hb.2.1 hbc⟩
  let U := insert v {u | u ∈ p.support}
  let D := region R (S \ U) c
  have hc' : c ∈ S \ U := ⟨hc.1,fun g => g.elim hc.2.1
    (fun h' => (hf c h').2 (Or.inr rfl))⟩
  have hh (u : V) (hu : u ∈ p.support) : u ∈ S ∧ u ≠ v :=
    ⟨(hf u hu).1,fun he => (hf u hu).2 (Or.inl he)⟩
  obtain ⟨x,hx,y,hy,hxy⟩ :=
    (Set.one_lt_ncard (by toFinite_tac)).mp (h.contacts hab hh hc' (D := D) rfl)
  have go (i j : ℕ) (hi : i < j) (hj : j ≤ p.length)
      (e : p.getVert i ∈ border R S D) (f : p.getVert j ∈ border R S D) : MinorOn R S :=
    minor_path hp hv (adj ha) (adj hb) (fun _ hw => (region_subset hw).1)
      (region_joined hc') (fun h' => (region_subset h').2 (Or.inl rfl))
      ⟨v,rfl,c,Within.refl hc',adj hc⟩ (fun u hu => ⟨(hh u hu).1,(hh u hu).2,
        fun g => (region_subset g).2 (Or.inr hu)⟩) hi hj e f
  have get {u : V} (hu : u ∈ border R S D \ {v}) : u ∈ p.support :=
    (border_region hu.1).resolve_left hu.2
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (get hx)
  obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (get hy)
  rcases lt_or_gt_of_ne (show i ≠ j from fun he => hxy (congrArg _ he)) with hij|hij
  · exact go i j hij hj hx.1 hy.1
  · exact go j i hij hi hy.1 hx.1

end
end HG.KNRS.Width
