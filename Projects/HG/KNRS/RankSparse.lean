import Projects.HG.KNRS.Network
import Projects.HG.KNRS.Subdivision

/-! # From cycle rank to the hereditary bound on internal edges

For a set S, count also the components of the original graph meeting S.
On enlarging S by a boundary vertex we gain an edge; with no boundary
we can add a vertex of a new component.
-/

namespace HG.KNRS
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} (H : SimpleGraph V)

def listing : Ends V H.edgeSet :=
  ⟨fun e => e.val.out.1, fun e => e.val.out.2⟩

theorem listing_pair (e : H.edgeSet) : (listing H).pair e = e.val := e.val.out_eq

theorem listed : (listing H).Presents H := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e
    have ha : (listing H).pair e ∈ H.edgeSet := by rw [listing_pair]; exact e.property
    exact ((H.mem_edgeSet).mp ha).ne
  · intro e f he
    rw [listing_pair,listing_pair] at he
    exact Subtype.ext he
  · ext z
    rw [Set.mem_range]
    simp only [listing_pair]
    exact ⟨by rintro ⟨e,rfl⟩; exact e.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩

namespace Paths
variable [Fintype V]

def withinSet (S : Finset V) : Finset H.edgeSet :=
  univ.filter (fun e => (listing H).a e ∈ S ∧ (listing H).b e ∈ S)

def touched (S : Finset V) := S.image H.connectedComponentMk

theorem inside_mono {S T : Finset V} (hs : S ⊆ T) :
    withinSet H S ⊆ withinSet H T :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,hs (mem_filter.mp he).2.1,hs (mem_filter.mp he).2.2⟩

theorem boundary {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) (he : H.Adj u v) :
    (withinSet H S).card < (withinSet H (insert v S)).card := by
  let e : H.edgeSet := ⟨s(u,v),he⟩
  have hp : (listing H).pair e = s(u,v) := listing_pair H e
  apply card_lt_card
  refine ⟨inside_mono H (subset_insert _ _),fun h => ?_⟩
  have ht : e ∈ withinSet H (insert v S) ∧ e ∉ withinSet H S := by
    rcases Sym2.eq_iff.mp hp with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [withinSet,ha,hb,hu,hv]
  exact ht.2 (h ht.1)

omit [Fintype V] in
theorem closed {S : Finset V} (hl : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S) {u v : V}
    (hr : H.Reachable u v) (hu : u ∈ S) : v ∈ S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hl _ hu _ h)

theorem rank_restrict (hr : cycleRank H ≤ 2) (S : Finset V) :
    (withinSet H S).card + (touched H S).card ≤ S.card + 2 := by
  refine Finset.strongDownwardInductionOn S (n := Fintype.card V) ?_ (card_le_univ _)
  intro T ih _
  by_cases hall : ∀ v, v ∈ T
  · have ht : T = univ := eq_univ_of_forall hall
    subst T
    have he : withinSet H univ = univ := by ext; simp [withinSet]
    have hc : (touched H univ).card ≤ Nat.card H.ConnectedComponent :=
      by
        have hh := Nat.card_le_card_of_injective (fun i : touched H univ => i.val) Subtype.val_injective
        rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
    rw [he,card_univ,card_univ]
    unfold cycleRank at hr
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α := V)] at hr
    omega
  by_cases hex : ∃ u ∈ T, ∃ v, v ∉ T ∧ H.Adj u v
  · obtain ⟨u,hu,v,hv,he⟩ := hex
    have hb := boundary H hu hv he
    have hh := ih (card_le_univ _) (ssubset_insert hv)
    have hc : (touched H T).card ≤ (touched H (insert v T)).card :=
      card_le_card (image_subset_image (subset_insert _ _))
    rw [card_insert_of_notMem hv] at hh
    omega
  push Not at hall hex
  obtain ⟨v,hv⟩ := hall
  have hclosed : ∀ u ∈ T, ∀ w, H.Adj u w → w ∈ T := by
    intro u hu w hw
    exact by_contra fun h => hex u hu w h hw
  have hnew : H.connectedComponentMk v ∉ touched H T := by
    intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact hv (closed H hclosed (ConnectedComponent.exact he) hu)
  have hh := ih (card_le_univ _) (ssubset_insert hv)
  have hc : touched H (insert v T) = insert (H.connectedComponentMk v) (touched H T) :=
    image_insert _ _ _
  rw [hc,card_insert_of_notMem hnew,card_insert_of_notMem hv] at hh
  have := card_le_card (inside_mono H (subset_insert v T))
  omega

def basic (e : H.edgeSet) : Arc V := ⟨(listing H).a e,(listing H).b e,1⟩
def network : Net V := (univ : Finset H.edgeSet).val.map (basic H)

theorem rank_sparse (hr : cycleRank H ≤ 2) : Sparse (network H) := by
  intro S
  have he : arcs (network H) S = (withinSet H S).card := by
    rw [arcs,network,Multiset.filter_map,Multiset.card_map]
    change (univ.filter (Arc.inside S ∘ basic H)).card = _
    exact congrArg Finset.card (by ext e; simp [withinSet,Arc.inside,basic])
  rw [he]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,withinSet]
  have hc : 0 < (touched H S).card := card_pos.mpr (h.image H.connectedComponentMk)
  have := rank_restrict H hr S
  omega

end Paths
end
end HG.KNRS
