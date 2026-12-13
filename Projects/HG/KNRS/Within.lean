import Projects.HG.KNRS.BranchSets

/-! # Reachability with a prescribed vertex set -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

def Within (R : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ p : R.Walk x y, ∀ z ∈ p.support, z ∈ S

namespace Within
theorem refl (h : x ∈ S) : Within R S x x := ⟨.nil,by simp [h]⟩

theorem left (h : Within R S x y) : x ∈ S := by
  obtain ⟨p,hp⟩ := h
  exact hp _ p.start_mem_support

theorem right (h : Within R S x y) : y ∈ S := by
  obtain ⟨p,hp⟩ := h
  exact hp _ p.end_mem_support

theorem symm (h : Within R S x y) : Within R S y x := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,fun z hz => hp z (by simpa using hz)⟩

theorem trans (h : Within R S x y) (g : Within R S y z) : Within R S x z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.append q,fun w hw => ((Walk.mem_support_append_iff _ _).mp hw).elim (hp w) (hq w)⟩

theorem edge (hx : x ∈ S) (hy : y ∈ S) (h : R.Adj x y) : Within R S x y :=
  ⟨.cons h .nil,by simp [hx,hy]⟩

theorem mono (h : Within R S x y) (hst : S ⊆ T) : Within R T x y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun _ hz => hst (hp _ hz)⟩

theorem map {W : Type} {G : SimpleGraph W} {B : Set W} (h : Within R S x y)
    (f : R →g G) (hf : ∀ z ∈ S, f z ∈ B) : Within G B (f x) (f y) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.map f,?_⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact hf w (hp w hw)

theorem path (h : Within R S x y) :
    ∃ p : R.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ S := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.bypass,p.bypass_isPath,fun z hz => hp z (p.support_bypass_subset hz)⟩

theorem propagate (h : Within R S x y) {P : V → Prop} (hx : P x)
    (ht : ∀ u ∈ S, ∀ v ∈ S, R.Adj u v → P u → P v) : P y := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact hx
  | @cons u v w h p ih =>
    rw [Walk.support_cons] at hp
    have hg : ∀ z ∈ p.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    exact ih (ht u (hp _ List.mem_cons_self) v (hg _ p.start_mem_support) h hx) hg

end Within

theorem joined_iff : JoinedIn R S ↔ ∀ x ∈ S, ∀ y ∈ S, Within R S x y := by
  refine ⟨fun h x hx y hy => ?_,fun h x hx y hy => (h x hx y hy).path⟩
  obtain ⟨p,_,hp⟩ := h x hx y hy
  exact ⟨p,hp⟩

def region (R : SimpleGraph V) (S : Set V) (x : V) := {y | Within R S x y}

theorem region_subset : region R S x ⊆ S := fun _ h => Within.right h

theorem region_closed (hy : y ∈ region R S x) (hz : z ∈ S) (ha : R.Adj y z) :
    z ∈ region R S x := Within.trans hy (Within.edge (region_subset hy) hz ha)

theorem region_joined (hx : x ∈ S) : JoinedIn R (region R S x) := by
  have go (w : V) (hw : w ∈ region R S x) : Within R (region R S x) x w := by
    have hr : x ∈ region R S x := Within.refl hx
    exact Within.propagate hw (P := Within R (region R S x) x) (Within.refl hr)
      (fun _ _ _ hz ha hp => hp.trans (Within.edge hp.right (region_closed hp.right hz ha) ha))
  exact joined_iff.mpr fun y hy z hz => (go y hy).symm.trans (go z hz)

end
end HG.KNRS.Width
