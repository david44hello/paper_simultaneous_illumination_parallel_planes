-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WeightedCount
public import ParallelPlanes.Proofs.MixedTight

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {U : Finset (Space 2)}

theorem upper_rescue (h : InSquare B K) (hs : HitsSides B K) (hb : illuminationNumber B ≤ 3)
    (hl : IlluminatesSet K U (B ×ˢ lowerTriangle))
    (hi : ∀ x ∈ unlit K U, Incident (slice K x.1) (1,1))
    (m : ℕ) (hcost : ∀ G : Set Plane, IsCompact G → G ⊆ Prod.fst '' unlit K U →
      Disjoint G (locus K (0,1)) → minLights B G ≤ m) :
    illuminationNumber K ≤ U.card+3+m := by
  let X := unlit K U
  have hk := h.1.2.1
  have hx : X ⊆ K := fun _ hx => hx.1
  have hh (x) (hx' : x ∈ X) : 1 < x.2.1+x.2.2 := by
    obtain ⟨hp,h1,h2⟩ := h.2 hx'.1
    exact lt_of_not_ge (fun hle => hx'.2 (hl x ⟨hp,h1.1,h2.1,hle⟩))
  have hf (x) (hx' : x ∈ X) : freePoint (slice K x.1) x.2 := by
    have h' := hh x hx'
    exact ⟨fun he => by rw [he] at h'; norm_num at h',
      fun he => by rw [he] at h'; norm_num at h',fun he => (h'.ne he.symm).elim⟩
  have hs' := extend_sides h hs
  obtain ⟨_,_,_,_,hw,hd⟩ := cardinal_tests h hs' hx (compact_unlit hk.isCompact) hf
  have hnormal (x) (hx' : x ∈ X) :=
    high_normal low_normal (slice_square h x.1) (hs' _ (h.2 hx'.1).1) (hi _ hx')
      (show x.2 ∈ slice K x.1 from hx'.1) (hf x hx') (hh x hx').le
  obtain ⟨V,hV,hv⟩ := tilt_list (X := {x ∈ X | goodW K x}) h.1.1 hk (fun _ hy => hy.1.1)
    hw h.1.1.isCompact Subset.rfl
  rw [minLights_body h.1.1] at hV
  let Y := unlit K (U ∪ V)
  have hY (x) (hy : x ∈ Y) : x ∈ X ∧ ¬ EastNormal (slice K x.1) x.2 := by
    have hx' : x ∈ X := by
      refine ⟨hy.1,?_⟩
      rintro ⟨d,hd',ht⟩
      exact hy.2 ⟨d,Finset.mem_union_left _ hd',ht⟩
    refine ⟨hx',fun he => ?_⟩
    obtain ⟨d,hd',ht⟩ := hv x ⟨hx',(hh x hx').le,he⟩ (h.2 hy.1).1
    exact hy.2 ⟨d,Finset.mem_union_right _ hd',ht⟩
  let G := Prod.fst '' Y
  have hg : IsCompact G := (compact_unlit hk.isCompact).image continuous_fst
  have hsub : G ⊆ B := by rintro _ ⟨x,hx',rfl⟩; exact (h.2 hx'.1).1
  have hm : minLights B G ≤ m := by
    apply hcost G hg (Set.image_mono (fun x hy => (hY x hy).1))
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hy,rfl⟩ hx'
    exact (hY x hy).2 ((hnormal x (hY x hy).1).2.2 hx')
  obtain ⟨W,hW,hw'⟩ := tilt_list (X := {x ∈ X | goodD K x}) h.1.1 hk (fun _ hy => hy.1.1)
    hd hg hsub
  rw [← minLights_body hk]
  refine (minLights_le_of_illuminatesSet (U := U ∪ V ∪ W) ?_).trans
    ((Finset.card_union_le _ _).trans (by have := Finset.card_union_le U V; omega))
  intro x hxx
  by_cases hy : ∃ d ∈ U ∪ V, Illuminates K d x
  · obtain ⟨d,hd',ht⟩ := hy
    exact ⟨d,Finset.mem_union_left _ hd',ht⟩
  have hy' : x ∈ Y := ⟨hxx,hy⟩
  obtain ⟨hx',hn⟩ := hY x hy'
  obtain ⟨d,hd',ht⟩ := hw' x ⟨hx',(hh x hx').le,(hnormal x hx').1.resolve_left hn⟩ ⟨x,hy',rfl⟩
  exact ⟨d,Finset.mem_union_right _ hd',ht⟩

theorem FanChain.triple_fifteen (hf : FanChain B k a v) (hk : 6 ≤ k) (h : InSquare B K)
    (hs : HitsSides B K) (hb : illuminationNumber B ≤ 3) (hm : LowerMarks B K)
    (hi : ∀ p ∈ B, Incident (slice K p) (1,1)) : illuminationNumber K ≤ 15 := by
  obtain ⟨U,hU,hu⟩ := hf.nine_lower hk h hm
  refine (upper_rescue h hs hb hu (fun x hx => hi _ (h.2 hx.1).1) 3 ?_).trans (by omega)
  intro G _ hsub _
  have hg : G ⊆ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := hsub hp
    exact (h.2 hx.1).1
  exact (minLights_mono h.1.1 Subset.rfl hg).trans (by rw [minLights_body h.1.1]; exact hb)

end ParallelPlanes
