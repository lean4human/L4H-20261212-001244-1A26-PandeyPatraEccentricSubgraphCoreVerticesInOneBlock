-- trureturing-ref: 656160e77b02188321c93f5185d01531455f6ba2
import Target
import D5.S3.Combinatorics.Graph.Eccentric.SubgraphCoreHull

open SimpleGraph Classical
open D5.S3.Combinatorics.Graph.Eccentric.SubgraphCoreHull
open D5.S3.Combinatorics.Graph.Eccentric.DePatraBridge (restrict)
variable {V : Type} {G : SimpleGraph V}

def family (G : SimpleGraph V) (x u : V) : Set G.Subgraph :=
  {K | K.Connected ∧ ({x,u} : Set V) ⊆ K.verts}

noncomputable def score (G : SimpleGraph V) (x : V) :=
  sInf (Set.range (fun u => (family G x u).ncard))

lemma avoid [Finite V] (hG : G.Connected) (x z u : V) (hx : x ≠ z)
    (hm : score G z ≤ score G x) (he : (family G z u).ncard = score G z) :
    ∃ p : G.Walk x u, z ∉ p.support := by
  by_contra no
  have sub : family G x u ⊆ family G z u := by
    rintro K ⟨hc,hs⟩
    have hu : u ∈ K.verts := hs (by simp)
    have walks := hc
    rw [Subgraph.connected_iff_forall_exists_walk_subgraph] at walks
    obtain ⟨p,hp⟩ := walks.2
      (hs (by simp : x ∈ ({x,u} : Set V))) hu
    have hz := hp.1 (show z ∈ p.toSubgraph.verts from
      (Walk.mem_verts_toSubgraph _).mpr (by by_contra hn; exact no ⟨p,hn⟩))
    exact ⟨hc,Set.insert_subset hz (Set.singleton_subset_iff.mpr hu)⟩
  obtain ⟨q,hq⟩ := hG.exists_isPath z u
  have miss : x ∉ q.support := by
    intro h
    let l := q.takeUntil x h
    let t := q.dropUntil x h
    have path : (l.append t).IsPath := by simpa only [l,t,Walk.take_spec] using hq
    have disj := ((Walk.isPath_append l t).mp path).2.2
    apply no
    refine ⟨t,fun hz => ?_⟩
    rcases (Walk.mem_support_iff t).mp hz with e | e
    · exact hx e.symm
    · exact disj l.start_mem_support e
  have strict : family G x u ⊂ family G z u := by
    refine ⟨sub,fun rev => ?_⟩
    have mem : q.toSubgraph ∈ family G z u :=
      ⟨q.toSubgraph_connected,Set.insert_subset ((Walk.mem_verts_toSubgraph _).mpr q.start_mem_support)
        (Set.singleton_subset_iff.mpr ((Walk.mem_verts_toSubgraph _).mpr q.end_mem_support))⟩
    exact miss ((Walk.mem_verts_toSubgraph _).mp ((rev mem).2 (by simp)))
  have le : score G x ≤ (family G x u).ncard := Nat.sInf_le ⟨u,rfl⟩
  exact (Set.ncard_lt_ncard strict).not_ge (he.le.trans (hm.trans le))

def noCut (K : G.Subgraph) :=
  K.Connected ∧ ∀ z : V, (restrict K ({z}ᶜ : Set V)).Preconnected

theorem result [Finite V] (hG : G.Connected) :
    ∃ B : G.Subgraph, Maximal noCut B ∧ {v | ∀ w, score G w ≤ score G v} ⊆ B.verts := by
  have : Nonempty V := hG.nonempty
  let S : Set V := {v | ∀ w, score G w ≤ score G v}
  have hs : S.Nonempty := by
    obtain ⟨v,_,hm⟩ := Set.Finite.exists_maximalFor (score G) Set.univ (Set.toFinite _) Set.univ_nonempty
    exact ⟨v,fun w => (le_total (score G w) (score G v)).elim id (hm (Set.mem_univ w))⟩
  have sep (z x y : V) (hx : x ≠ z) (hy : y ≠ z) (a : x ∈ S) (b : y ∈ S) :
      (G.induce ({z}ᶜ : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
    obtain ⟨u,he⟩ := Nat.sInf_mem (Set.range_nonempty (fun u => (family G z u).ncard))
    obtain ⟨p,hp⟩ := avoid hG x z u hx (a z) he
    obtain ⟨q,hq⟩ := avoid hG y z u hy (b z) he
    refine ⟨(p.append q.reverse).induce _ ?_⟩
    intro t ht
    change t ≠ z
    rintro rfl
    simp [Walk.mem_support_append_iff,hp,hq] at ht
  obtain ⟨H,hH,sub,del⟩ := exists_no_cut_cover hG S hs sep
  obtain ⟨B,leB,maxB⟩ := Finite.exists_le_maximal (show noCut H from ⟨hH,del⟩)
  exact ⟨B,maxB,sub.trans leB.1⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro V inst G hG
  exact result hG
