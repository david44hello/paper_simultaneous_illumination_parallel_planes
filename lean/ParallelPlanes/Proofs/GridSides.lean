-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {F : Set Z}
theorem grid_sides (h : GridFiber F) : South F ∨ North F ∨ West F ∨ East F := by
  obtain ⟨a, ha, hside | hside⟩ := h.side
  · simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Or.inl hside
    · exact Or.inr (Or.inl hside)
  · simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl hside))
    · exact Or.inr (Or.inr (Or.inr hside))

theorem grid_south (h : GridFiber F) (hs : OnlyS F) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (t,1) ∈ F := by
  obtain ⟨_, _, hW, hE⟩ := hs
  obtain ⟨t, ht, htv⟩ := h.ver
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
    rw [← h0] at htv
    exact hW htv
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => by
    rw [h1] at htv
    exact hE htv
  exact ⟨t, ⟨ht0, ht1⟩, htv 1 ⟨zero_le_one, le_rfl⟩⟩

theorem grid_north (h : GridFiber F) (hs : OnlyN F) :
    ∃ q ∈ Ioo (0 : ℝ) 1, (q,0) ∈ F := by
  obtain ⟨_, _, hW, hE⟩ := hs
  obtain ⟨q, hq, hqv⟩ := h.ver
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 fun h0 => by
    rw [← h0] at hqv
    exact hW hqv
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 fun h1 => by
    rw [h1] at hqv
    exact hE hqv
  exact ⟨q, ⟨hq0, hq1⟩, hqv 0 ⟨le_rfl, zero_le_one⟩⟩

theorem grid_west (h : GridFiber F) (hs : OnlyW F) :
    ∃ w ∈ Ioo (0 : ℝ) 1, (1,w) ∈ F := by
  obtain ⟨_, _, hS, hN⟩ := hs
  obtain ⟨w, hw, hwh⟩ := h.hor
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 fun h0 => by
    rw [← h0] at hwh
    exact hS hwh
  have hw1 : w < 1 := lt_of_le_of_ne hw.2 fun h1 => by
    rw [h1] at hwh
    exact hN hwh
  exact ⟨w, ⟨hw0, hw1⟩, hwh 1 ⟨zero_le_one, le_rfl⟩⟩

theorem grid_slice {n : ℕ} {K : Set (Space n)} {H : Set (Euc n)} (hk : IsConvexBody K)
    (hc : Crossed H K) (hf : ∀ p ∈ H, FullSide (slice K p)) {p : Euc n} (hp : p ∈ H) :
    GridFiber (slice K p) := by
  obtain ⟨hsub, hhor, hver⟩ := hc p hp
  refine
    { compact := ?_
      convex := ?_
      sub := hsub
      hor := hhor
      ver := hver
      side := hf p hp }
  · have heq : slice K p = Prod.snd '' (K ∩ (({p} : Set (Euc n)) ×ˢ (univ : Set Z))) := by
      ext z
      constructor
      · intro hz
        exact ⟨(p, z), ⟨hz, mem_singleton p, mem_univ z⟩, rfl⟩
      · rintro ⟨⟨q, w⟩, ⟨hqw, hqp, _⟩, rfl⟩
        have hq : q = p := mem_singleton_iff.mp hqp
        subst hq
        exact hqw
    rw [heq]
    exact (hk.isCompact.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  · intro x hx y hy a b ha hb hab
    change (p, x) ∈ K at hx
    change (p, y) ∈ K at hy
    have hmem : a • (p, x) + b • (p, y) ∈ K := hk.convex hx hy ha hb hab
    have heq : a • (p, x) + b • (p, y) = (p, a • x + b • y) := by
      apply Prod.ext
      · show a • p + b • p = p
        rw [← add_smul, hab, one_smul]
      · rfl
    rw [heq] at hmem
    exact hmem

end ParallelPlanes
