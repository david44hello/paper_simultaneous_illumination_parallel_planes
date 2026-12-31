-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TriangleGap
public import ParallelPlanes.Proofs.LowerPatch

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

namespace FanChain

variable (hf : FanChain B k a v)
include hf

private theorem hex_arcs (hs : InSquare B K) (hc : EdgeContacts B K) (hk : k = 3) :
    ∃ i, Steer B K a i (i+1) ∧ Steer B K a (i+2) (i+3) := by
  subst k
  obtain ⟨i,hi⟩ := hf.first_arc hs hc
  rcases hf.opposite_arcs hs hc (i+2) with h4|h7
  · exact ⟨i+2,hi,h4⟩
  rcases hf.opposite_arcs hs hc (i+1) with h3|h6
  · exact ⟨i+7,h7,hf.steer_shift h3⟩
  exact ⟨i+6,h6,hf.steer_shift hi⟩

theorem half_arcs (hs : InSquare B K) (hc : EdgeContacts B K) (hk : 3 ≤ k) :
    ∃ i j l r, i+k ≤ r ∧ Steer B K a i j ∧ Steer B K a l r ∧
      (l = j ∨ (i < j ∧ l = j+1 ∧ l < r)) := by
  rcases hk.eq_or_lt with h3|h4
  · obtain ⟨i,h1,h2⟩ := hf.hex_arcs hs hc h3.symm
    exact ⟨i,i+1,i+2,i+3,by omega,h1,h2,.inr ⟨by omega,rfl,by omega⟩⟩
  obtain ⟨i,j,r,hr,h1,h2⟩ := hf.two_arcs hs hc h4
  exact ⟨i,j,j,r,hr,h1,h2,.inl rfl⟩

theorem triangle_six (h : InSquare B K) (hs : HitsSides B K) (hl : LowerMarks B K)
    (ho : ∀ c ∈ corners, HardOutside B K c) (hk : 3 ≤ k) :
    ∃ U : Finset (Space 2), U.card ≤ 6 ∧ ∃ u : Plane,
      ∀ x ∈ unlit K U, x.2.1 + x.2.2 ≤ 1 → Illuminates B u x.1 := by
  obtain ⟨i,j,l,r,hr,⟨u,hu,ru⟩,⟨w,hw,rw'⟩,hgap⟩ :=
    hf.half_arcs (extra_square h) (extra_contacts h hl ho) hk
  obtain ⟨U,hU,hlu⟩ := lower_signs h hu
  obtain ⟨V,hV,hlw⟩ := lower_signs h hw
  have hu' (m) (h1 : i < m) (h2 : m ≤ j) (x) (hx : x ∈ sideAt B (a m)) :
      LitTriangle K (U ∪ V) x := by
    intro z hz
    obtain ⟨d,hd,hd'⟩ := hlu x hx.1 (ru m h1 h2 x hx) z hz
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  have hw' (m) (h1 : l < m) (h2 : m ≤ r) (x) (hx : x ∈ sideAt B (a m)) :
      LitTriangle K (U ∪ V) x := by
    intro z hz
    obtain ⟨d,hd,hd'⟩ := hlw x hx.1 (rw' m h1 h2 x hx) z hz
    exact ⟨d,Finset.mem_union_right _ hd,hd'⟩
  have hall (m) (h1 : i < m) (h2 : m ≤ i+k) (x) (hx : x ∈ sideAt B (a m)) :
      LitTriangle K (U ∪ V) x := by
    by_cases h3 : m ≤ j
    · exact hu' m h1 h3 x hx
    by_cases h4 : l < m
    · exact hw' m h4 (h2.trans hr) x hx
    obtain ⟨h5,h6,h7⟩ := hgap.resolve_left (by omega)
    rw [show m=j+1 by omega] at hx
    exact triangle_gap h hs hl ho hf j (hu' _ h5 le_rfl _ (hf.left _))
      (hw' (j+1+1) (by omega) (by omega) _ (hf.right _)) x hx
  obtain ⟨b,hb⟩ := hf.remaining_direction i
  refine ⟨U ∪ V,(Finset.card_union_le _ _).trans (by omega),b,?_⟩
  intro x hx hx'
  obtain ⟨hp,h1,h2⟩ := h.2 hx.1
  exact hb _ hp (fun m hm hm' ht => hx.2 (hall m hm hm' _ ht _ ⟨h1.1,h2.1,hx'⟩))

end FanChain

/-- Theorem 1.7 in the case where the three corners of the lower
triangle have illumination cost at least three. -/
theorem three_lower (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hl : LowerMarks B K) : illuminationNumber K ≤ 16 := by
  by_contra! hg
  have hn : ¬ IsParallelotope B := fun hb => hg.not_ge (box_base h hs hb)
  obtain ⟨h1,h2⟩ := hard_diagonals h hs hi hn hg
  obtain ⟨k,a,v,hk,_,_,hf,_⟩ := odd_reduction h hs hi hg
  obtain ⟨U,hU,u,hu⟩ := hf.triangle_six h hs hl (h1.all_outside h2) hk
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.1.1
  have hb : illuminationNumber B ≤ 3 := by have := hiff.not.mpr hn; omega
  obtain ⟨p,hp⟩ := h2.first
  obtain ⟨q,hq⟩ := h2.second
  have hc : Crosses K (fun z => z.1+z.2-1) :=
    ⟨⟨(p,0,0),hp,by norm_num⟩,⟨(q,1,1),hq,by norm_num⟩⟩
  have := lower_patch h hs hi hc hb hu
  omega

end ParallelPlanes
