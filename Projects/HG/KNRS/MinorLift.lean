import Projects.HG.KNRS.Segments

/-! # Expanding a minor model along disjoint connected fibres -/

namespace HG.KNRS.Width
open SimpleGraph Tetra
open scoped Classical
noncomputable section
variable {V : Type} {R : SimpleGraph V} {S T U : Set V} {x y z : V}

variable {F : SimpleGraph V} {L : Set V}

structure Expansion (F R : SimpleGraph V) (L S : Set V) where
  part : V → Set V
  base : ∀ x ∈ L, x ∈ part x
  sub : ∀ x ∈ L, part x ⊆ S
  unique : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ part x, z ∈ part y → x = y
  joined : ∀ x ∈ L, JoinedIn R (part x)
  touch : ∀ x ∈ L, ∀ y ∈ L, F.Adj x y → Touch R (part x) (part y)

namespace Expansion
variable (e : Expansion F R L S)

def expand (A : Set V) := {u | ∃ x ∈ A, u ∈ e.part x}

theorem inside {A : Set V} (hx : x ∈ A) : e.part x ⊆ e.expand A :=
  fun _ hz => ⟨x,hx,hz⟩

theorem to_base {A : Set V} (h : A ⊆ L) (hx : x ∈ A) (hz : z ∈ e.part x) :
    Within R (e.expand A) z x :=
  (joined_iff.mp (e.joined x (h hx)) z hz x (e.base x (h hx))).mono (e.inside hx)

theorem connected {A : Set V} (h : A ⊆ L) (hc : JoinedIn F A) :
    JoinedIn R (e.expand A) := by
  apply joined_iff.mpr
  rintro u ⟨a,ha,hu⟩ v ⟨b,hb,hv⟩
  refine (e.to_base h ha hu).trans (Within.trans ?_ (e.to_base h hb hv).symm)
  apply (joined_iff.mp hc a ha b hb).propagate (P := Within R (e.expand A) a)
    (Within.refl (e.inside ha (e.base a (h ha))))
  intro i hi j hj ha' hw
  obtain ⟨w,hw',t,ht,he⟩ := e.touch i (h hi) j (h hj) ha'
  exact ((hw.trans (e.to_base h hi hw').symm).trans
    (Within.edge (e.inside hi hw') (e.inside hj ht) he)).trans (e.to_base h hj ht)

theorem lift (E : Expansion F R L S) (hm : MinorOn F L) : MinorOn R S := by
  obtain ⟨m,hs⟩ := hm
  refine ⟨⟨fun i => E.expand (m.bag i),?_,fun i => E.connected (hs i) (m.joined i),
    ?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := m.inhabited i
    exact ⟨x,x,hx,E.base x (hs i hx)⟩
  · rintro i j w ⟨x,hx,hw⟩ ⟨y,hy,hw'⟩
    have he := E.unique x (hs i hx) y (hs j hy) w hw hw'
    subst y
    exact m.unique hx hy
  · intro i j hn
    obtain ⟨x,hx,y,hy,ha⟩ := m.adjacent i j hn
    obtain ⟨u,hu,v,hv,he⟩ := E.touch x (hs i hx) y (hs j hy) ha
    exact ⟨u,E.inside hx hu,v,E.inside hy hv,he⟩
  · rintro i _ ⟨x,hx,hw⟩
    exact E.sub x (hs i hx) hw
end Expansion

end
end HG.KNRS.Width
