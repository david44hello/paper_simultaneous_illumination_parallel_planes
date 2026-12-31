-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MirrorReady
public import ParallelPlanes.Proofs.MirrorTypes
public import ParallelPlanes.Proofs.SouthDown
public import ParallelPlanes.Proofs.SouthUp

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z}

theorem swap_ready {z d : Z} (hr : Ready (swapF F) (swapD z) d) :
    Ready F z (swapD d) := by
  have hm := ready_mirror mirror_swap hr
  have he : swapD ⁻¹' swapF F = F := rfl
  rw [he] at hm
  exact hm

private theorem west_of_top (h : GridFiber F) (hs : South F) (hp : ((0,1) : Z) ∈ F) :
    South (swapF F) := by
  intro y hy
  have hm := h.convex (hs 0 ⟨le_rfl,zero_le_one⟩) hp (sub_nonneg.mpr hy.2) hy.1
    (show 1-y+y = 1 by ring)
  change (0,y) ∈ F
  simpa [Prod.smul_mk,Prod.mk_add_mk] using hm

/-- All fibers containing the bottom side. If the top left corner is present
we can also use the left side. Otherwise compactness supplies the margin. -/
theorem adjacent_south (h : GridFiber F) (hs : South F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e ≤ δ → Works F (AdjacentRays e) := by
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ((0,1) ∈ F ∨ ∀ z ∈ F, 2*δ ≤ z.1+1-z.2) := by
    by_cases hp : (0,1) ∈ F
    · exact ⟨1,zero_lt_one,le_rfl,.inl hp⟩
    obtain ⟨p,hp',hm⟩ := h.compact.exists_isMinOn
      ⟨_,hs 0 ⟨le_rfl,zero_le_one⟩⟩ (show Continuous (fun z : Z => z.1+1-z.2) by fun_prop).continuousOn
    have hpos : 0 < p.1+1-p.2 := by
      have h1 := (h.sub hp').1.1
      have h2 := (h.sub hp').2.2
      by_contra! hle
      apply hp
      have heq : p = (0,1) := Prod.ext (by dsimp; linarith) (by dsimp; linarith)
      exact heq ▸ hp'
    refine ⟨min 1 ((p.1+1-p.2)/2),lt_min zero_lt_one (half_pos hpos),
      min_le_left _ _,.inr ?_⟩
    intro z hz
    have hle : p.1+1-p.2 ≤ z.1+1-z.2 := hm hz
    linarith [min_le_right (1 : ℝ) ((p.1+1-p.2)/2)]
  obtain ⟨δ,hδ,h1,hm⟩ := hmargin
  refine ⟨δ,hδ,?_⟩
  rintro e he he' ⟨x,y⟩ hz
  have he1 := he'.trans h1
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := h.sub hz
  rcases hy.eq_or_lt with h0|h0
  · subst y
    obtain ⟨t,ht,ht'⟩ := h.ver
    rcases hx'.eq_or_lt with h2|h2
    · exact ⟨(-1,1),by simp [AdjacentRays],
        south_up_left h.convex hs ht (ht' 1 ⟨zero_le_one,le_rfl⟩)
          ⟨by linarith,hx'⟩ zero_lt_one (by linarith [ht.1])⟩
    · exact ⟨(1,1),by simp [AdjacentRays],
        south_up_right h.convex hs ht (ht' 1 ⟨zero_le_one,le_rfl⟩) ⟨hx,h2⟩ zero_lt_one ht.2⟩
  by_cases hsum : x+y ≤ 1
  · exact ⟨(1,-1),by simp [AdjacentRays],south_down_right hs hx h0 zero_lt_one
      le_rfl (by simpa using hsum)⟩
  by_cases hx2 : e*y ≤ x
  · exact ⟨(-e,-1),by simp [AdjacentRays],south_down_left hs hx' h0 he he1 hx2⟩
  have heY : e*y ≤ e := by nlinarith
  rcases hm with ht|ht
  · have hy2 : e*x ≤ y := by nlinarith
    have hx0 : 0 < x := by linarith
    exact ⟨(-1,-e),by simp [AdjacentRays],swap_ready
      (south_down_left (west_of_top h hs ht) hy' hx0 he he1 hy2)⟩
  · have hxy : 2*δ ≤ x+1-y := ht (x,y) hz
    linarith

end ParallelPlanes
