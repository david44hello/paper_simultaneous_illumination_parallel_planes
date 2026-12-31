-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanBoundary
public import ParallelPlanes.Proofs.FanLong
public import ParallelPlanes.Proofs.MixedPatch
public import ParallelPlanes.Proofs.RouteInterior
public import ParallelPlanes.Proofs.CoreSigns

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

namespace FanChain

variable (h : FanChain B k a v)
include h

theorem steer_shift {i j : ℕ} (hs : Steer B K a i j) : Steer B K a (i+2*k) (j+2*k) := by
  obtain ⟨u,hu,hall⟩ := hs
  refine ⟨u,hu,?_⟩
  intro m hm h' w hw
  have he : m = m-2*k+2*k := by omega
  rw [he,h.turn,fan_period] at hw
  exact hall (m-2*k) (by omega) (by omega) w hw

variable (hs : InSquare B K) (hc : EdgeContacts B K)
include hs hc

theorem first_arc : ∃ i, Steer B K a (i+2) (i+k) := by
  rcases h.opposite_arcs hs hc 0 with h0|h0
  · exact ⟨0,h0⟩
  exact ⟨0+k,h0⟩

theorem two_arcs (hk : 4 ≤ k) : ∃ i j l, i+k ≤ l ∧ Steer B K a i j ∧ Steer B K a j l := by
  obtain ⟨i,hi⟩ := h.first_arc hs hc
  by_cases he : k = 4
  · subst k
    rcases h.opposite_arcs hs hc (i+2) with h2|h6
    · exact ⟨i+2,i+4,i+6,by omega,hi,h2⟩
    exact ⟨i+8,i+10,i+12,by omega,h6,h.steer_shift hi⟩
  have hh := h.short_arc hs hc (i+k-2)
  rw [show i+k-2+2=i+k by omega] at hh
  exact ⟨i+2,i+k,i+k-2+k-1,by omega,hi,hh⟩

theorem three_arcs (hk : 8 ≤ k) :
    ∃ i j l r, i+2*k ≤ r ∧ Steer B K a i j ∧ Steer B K a j l ∧ Steer B K a l r := by
  obtain ⟨i,hi⟩ := h.first_arc hs hc
  have aux (j : ℕ) (hj : 2 ≤ j) : Steer B K a j (j+k-3) := by
    have hh := h.short_arc hs hc (j-2)
    rwa [show j-2+2=j by omega,show j-2+k-1=j+k-3 by omega] at hh
  exact ⟨i+2,i+k,i+k+k-3,i+k+k-3+k-3,by omega,hi,aux _ (by omega),aux _ (by omega)⟩

theorem arc_fourteen (hk : 4 ≤ k) (hh : HitsSides B K) (hm : Mixed B K) : illuminationNumber K ≤ 14 := by
  obtain ⟨i,j,l,hl,⟨u,hu,hr⟩,⟨w,hw,ht⟩⟩ := h.two_arcs hs hc hk
  obtain ⟨U,hU,hlu⟩ := core_signs hs hu
  obtain ⟨V,hV,hlw⟩ := core_signs hs hw
  obtain ⟨r,hr'⟩ := h.remaining_direction i
  refine (mixed_patch hs hh hm (h.core_cross hs hc) (U := U ∪ V) (u := r) ?_).trans
    (by have := Finset.card_union_le U V; omega)
  intro x hx
  apply hr' _ (hs.2 hx.1).1
  intro m h1 h2 hs'
  apply hx.2
  rcases le_or_gt m j with h3|h3
  · obtain ⟨d,hd,hd'⟩ := hlu x hx.1 (hr m h1 h3 x.1 hs')
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  obtain ⟨d,hd,hd'⟩ := hlw x hx.1 (ht m h3 (h2.trans hl) x.1 hs')
  exact ⟨d,Finset.mem_union_right _ hd,hd'⟩

theorem arc_twelve (hk : 8 ≤ k) : illuminationNumber K ≤ 12 := by
  obtain ⟨i,j,l,r,hr,⟨u,hu,ru⟩,⟨w,hw,rw'⟩,⟨z,hz,rz⟩⟩ := h.three_arcs hs hc hk
  let S : Finset Plane := {u,w,z}
  have cover (p) (hp : p ∈ frontier B) : ∃ d ∈ S, OnRoute (FullCore B K) d p := by
    obtain ⟨m,h1,h2,ht⟩ := h.boundary_side i hp
    rcases le_or_gt m j with h3|h3
    · exact ⟨u,by simp [S],ru m h1 h3 p ht⟩
    rcases le_or_gt m l with h4|h4
    · exact ⟨w,by simp [S],rw' m h3 h4 p ht⟩
    exact ⟨z,by simp [S],rz m h4 (h2.trans hr) p ht⟩
  have hall := route_interior h.body (core_convex hs) (h.core_pair hs hc hk) cover
  obtain ⟨U,hU,hlu⟩ := core_signs hs hu
  obtain ⟨V,hV,hlw⟩ := core_signs hs hw
  obtain ⟨W,hW,hlz⟩ := core_signs hs hz
  rw [← minLights_body hs.1.2.1]
  refine (minLights_le_of_illuminatesSet (U := U ∪ V ∪ W) ?_).trans
    (by have := Finset.card_union_le U V; have := Finset.card_union_le (U ∪ V) W; omega)
  intro x hx
  obtain ⟨d,hd,hroute⟩ := hall x.1 (hs.2 hx).1
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · obtain ⟨e,he,he'⟩ := hlu x hx hroute
    exact ⟨e,by simp [he],he'⟩
  · obtain ⟨e,he,he'⟩ := hlw x hx hroute
    exact ⟨e,by simp [he],he'⟩
  obtain ⟨e,he,he'⟩ := hlz x hx hroute
  exact ⟨e,by simp [he],he'⟩

end FanChain

end ParallelPlanes
