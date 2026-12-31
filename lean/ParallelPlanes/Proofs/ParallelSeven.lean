-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CrossingEdges
public import ParallelPlanes.Proofs.ParallelCharts
public import ParallelPlanes.Proofs.ParallelMarks

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

variable {T H : ℝ}

theorem band_short_end (hh : HardEnd A M W) (hM : IsConvexBody M)
    (hc : LevelChart A M e f 1 0) (he : UnitRange (e '' A))
    (hm : Band (f '' M) T H) (ha : Cap (e '' A) 1 h l r) (hs : h < H) :
    0 < l ∧ r < 1 := by
  obtain ⟨p,hp⟩ := hm.tip
  have htop : ∀ z ∈ f '' M, z.2 ≤ (p,H).2 := fun z hz => (hm.limits _ hz).2.2.2
  have hmark := hc.mark hh.body hM ha hp htop
  simp only [zero_add] at hmark
  rcases hmark with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact (band_bottom ha hm h1 h2).elim
  constructor
  · apply lt_of_le_of_ne (show 0 ≤ l from (he _ ha.start).1)
    intro heq
    subst l
    have htip := band_left ha hm hp h1
    subst p
    apply hs.not_ge
    let m := -(LinearMap.fst ℝ ℝ ℝ)
    apply chart_height (k := 0) (b := 0) (w := 1) hh.wide hc.eq ha ha.origin
      (by simpa using ha.start) hp (by simpa using hm.right) m
    · intro hm0
      have h0 := LinearMap.congr_fun hm0 (1,0)
      norm_num [m] at h0
    · simp [m]
    · intro z hz
      simpa [m] using (he z hz).1
  · apply lt_of_le_of_ne (show r ≤ 1 from (he _ ha.stop).2)
    intro heq
    subst r
    have htip := band_right ha hm hp h2
    subst p
    apply hs.not_ge
    let m := LinearMap.fst ℝ ℝ ℝ
    apply chart_height (k := 0) (b := 1) (w := 0) hh.wide hc.eq ha ha.endPt
      (by simpa using ha.stop) hp (by simpa using hm.left) m
    · intro hm0
      have h0 := LinearMap.congr_fun hm0 (1,0)
      norm_num [m] at h0
    · simp [m]
    · intro z hz
      exact (he z hz).2

theorem band_signs {k m s : ℝ} {A M W : Set Z} (hm : Band M T H)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s)
    (ha' : UnitRange A) (hw' : UnitRange W)
    (hside : (0 < l ∧ r < 1) ∨ (0 < m ∧ s < 1)) : TwoLists A M W := by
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
  · exact band_seven hm ha hw hl h1 h2 hs
  obtain ⟨U,V,hu,hv,hv',hu'⟩ := band_seven hm hw ha hm' h1 h2 hr
  letI : DecidableEq Z := fun x y => Classical.propDecidable (x = y)
  exact ⟨V,U,by omega,hv',hv,by rwa [Finset.union_comm]⟩

theorem parallel_edges {x' y' c' d' : Plane} (hh : HardTriple A M W)
    (ha : Aligned A M x y c d g) (hw : Aligned W M x' y' c' d' j)
    (hp : j (d-c) = 0) : TwoLists A M W := by
  obtain ⟨e,f,i,hc,hc',he,hf,hi⟩ := parallel_charts hh ha hw hp
  obtain ⟨h,l,r,ha'⟩ := hc.cap le_rfl hh.left.body hh.left.nonbox
  obtain ⟨k,m,s,hw'⟩ := hc'.cap le_rfl hh.right.body hh.right.nonbox
  have hei := hc.eq.trans hc'.eq.symm
  obtain ⟨h0,h1,_⟩ := hc.mid
  rw [zero_add] at h1
  obtain ⟨T,H,hm,hs⟩ := parallel_band (hh.body.affine_image f)
    (fun h => hh.nonbox (rectangle_box hh.body f h)) h0 h1
    (fun z hz => ⟨(hf _ hz).1,(hf _ hz).2,hc.sides.2 z hz⟩) ha' hw'
    (chart_mix hh.mix e f i hc.eq hei)
  exact two_transfer e f i hc.eq hei (band_signs hm ha' hw' he hi
    (hs.imp (band_short_end hh.left hh.body hc he hm ha')
      (band_short_end hh.right hh.body hc' hi hm hw')))

theorem three_sections (A M W : Set Plane) (hh : HardTriple A M W) : TwoLists A M W := by
  obtain ⟨x,y,c,d,g,ha⟩ := hh.left.ob
  obtain ⟨x',y',c',d',j,hw⟩ := hh.right.ob
  by_cases h : j (d-c) = 0
  · exact parallel_edges hh ha hw h
  exact nonparallel_edges hh ha hw h

end ParallelPlanes
