-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.BandNine
public import ParallelPlanes.Proofs.CrossNine

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

variable {T H : ℝ}

theorem band_four_signs {k m s b : ℝ} {A M N W : Set Z} (hm : Band M T H) (hn : InnerBand N b)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s)
    (ha' : UnitRange A) (hw' : UnitRange W)
    (hside : (0 < l ∧ r < 1) ∨ (0 < m ∧ s < 1)) : FourLists A M N W := by
  have hl : 0 ≤ l := (ha' _ ha.start).1
  have hr : r ≤ 1 := (ha' _ ha.stop).2
  have hm' : 0 ≤ m := (hw' _ hw.start).1
  have hs : s ≤ 1 := (hw' _ hw.stop).2
  have hd : (r < 1 ∧ 0 < m) ∨ (s < 1 ∧ 0 < l) := by
    have h1 := ha.deficit
    have h2 := hw.deficit
    rcases hside with ⟨h3,h4⟩|⟨h3,h4⟩
    · rcases hm'.eq_or_lt with he|hp
      · exact .inr ⟨by linarith,h3⟩
      · exact .inl ⟨h4,hp⟩
    · rcases hl.eq_or_lt with he|hp
      · exact .inl ⟨by linarith,h3⟩
      · exact .inr ⟨h4,hp⟩
  rcases hd with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact band_nine hm hn ha hw hl h1 h2 hs
  obtain ⟨U,V,hu,hv,hv',hu',hN'⟩ := band_nine hm hn hw ha hm' h1 h2 hr
  letI : DecidableEq Z := fun x y => Classical.propDecidable (x = y)
  exact ⟨V,U,by omega,hv',hv,by rwa [Finset.union_comm],by rwa [Finset.union_comm]⟩

theorem parallel_four {N : Set Plane} {x' y' c' d' : Plane} (hl : Linked A M N W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) = 0) : FourLists A M N W := by
  obtain ⟨hh,hN,hstr,hdom⟩ := hl
  obtain ⟨e,f,i,hc,hc',he,hf,hi,hwidth⟩ := parallel_charts_extra (N := N) hh ha hw hp (hdom x y g ha.first)
  obtain ⟨h,l,r,ha'⟩ := hc.cap le_rfl hh.left.body hh.left.nonbox
  obtain ⟨k,m,s,hw'⟩ := hc'.cap le_rfl hh.right.body hh.right.nonbox
  have hei := hc.eq.trans hc'.eq.symm
  obtain ⟨h0,h1,_⟩ := hc.mid
  rw [zero_add] at h1
  obtain ⟨T,H,hm,hs⟩ := parallel_band (hh.body.affine_image f)
    (fun h => hh.nonbox (rectangle_box hh.body f h)) h0 h1
    (fun z hz => ⟨(hf _ hz).1,(hf _ hz).2,hc.sides.2 z hz⟩) ha' hw'
    (chart_mix hh.mix e f i hc.eq hei)
  obtain ⟨j',b,hej,hj⟩ := inner_band hN hstr hc'.eq.symm hwidth hm hw'.origin hw'.endPt
  exact four_transfer e f j' i hc.eq (hc.eq.trans hej) hei (band_four_signs hm hj ha' hw' he hi
    (hs.imp (band_short_end hh.left hh.body hc he hm ha')
      (band_short_end hh.right hh.body hc' hi hm hw')))

/-- In two ordered intermediate sections, the second needs
at most two additional directions. -/
theorem four_sections {N : Set Plane} (hl : Linked A M N W) : FourLists A M N W := by
  obtain ⟨x,y,c,d,g,ha⟩ := hl.1.left.ob
  obtain ⟨x',y',c',d',j,hw⟩ := hl.1.right.ob
  by_cases h : j (d-c) = 0
  · exact parallel_four hl ha hw h
  exact cross_four (nonparallel_charts hl.1 ha hw h) hl.2.1

end ParallelPlanes
