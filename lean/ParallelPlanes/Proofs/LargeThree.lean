-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LastCorner
public import ParallelPlanes.Proofs.FourMarks

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

theorem FanChain.large_three (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hs : HitsSides B K) (hb : illuminationNumber B ≤ 3) (hm : LowerMarks B K) :
    illuminationNumber K ≤ 16 := by
  by_cases h11 : LargeMark B K (1,1)
  · refine (hf.four_twelve hk h ?_).trans (by decide)
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact hm.1
    · exact hm.2.2
    · exact hm.2.1
    exact h11
  by_cases he : ∀ p ∈ B.extremePoints ℝ, (1,1) ∈ slice K p → (0,1) ∈ slice K p
  · exact (hf.edge_nine hk h hm hs he hb).trans (by decide)
  push Not at he
  obtain ⟨p,hp,h11',h01⟩ := he
  obtain ⟨i,_,_,rfl⟩ := hf.every_vertex 0 hp
  have hv : v (i+k) ∈ locus K (0,1) :=
    (hf.hard_column (mark_region h hm.2.2) i).resolve_left h01
  obtain ⟨q,hq,_⟩ := hf.mark_side (mark_region h hm.2.1) i
  have hc : Crosses K (fun z => z.1-z.2) :=
    ⟨⟨(v (i+k),0,1),hv,by norm_num⟩,⟨(q,1,0),hq,by norm_num⟩⟩
  obtain ⟨U,hU,hu⟩ := hf.nine_lower hk h hm
  obtain ⟨V,hV,hw⟩ := last_corner h hs hc h11
  have hl : IlluminatesSet K (U ∪ V) (B ×ˢ lowerTriangle) := by
    intro x hx
    obtain ⟨d,hd,hd'⟩ := hu x hx
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  have ht : IlluminatesSet K (U ∪ V) {x ∈ K | x.2 = (1,1)} := by
    intro x hx
    obtain ⟨d,hd,hd'⟩ := hw x hx
    exact ⟨d,Finset.mem_union_right _ hd,hd'⟩
  have hdis := fully_served h hl ht
  have hi (x) (hx : x ∈ unlit K (U ∪ V)) : Incident (slice K x.1) (1,1) :=
    fun hy => (Set.disjoint_left.mp hdis ⟨x,hx,rfl⟩ hy).elim
  refine (upper_rescue h hs hb hl hi 2 ?_).trans (by have := Finset.card_union_le U V; omega)
  intro G hg hsub hd
  by_contra! hn
  have hG : G ⊆ B := by
    intro w h'
    obtain ⟨x,hx,rfl⟩ := hsub h'
    exact (h.2 hx.1).1
  rcases hf.hard_column (R := G) ⟨hg,hG,hn⟩ i with hh|hh
  · exact Set.disjoint_left.mp hdis (hsub hh) h11'
  exact Set.disjoint_left.mp hd hh hv

theorem FanChain.large_mixed (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hs : HitsSides B K) (hm : Mixed B K) (hn : ¬ IsParallelotope B)
    (hl : LowerMarks B K) : illuminationNumber K ≤ 15 := by
  have hi := chord_incident h hm
  have hi' := extend_incident h hs (fun p hp =>
    ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)
  exact hf.triple_fifteen hk h hs (base_three h hn) hl (fun p hp => (hi' p hp).2)

end ParallelPlanes
