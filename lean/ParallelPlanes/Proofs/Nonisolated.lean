-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TopFour
public import ParallelPlanes.Proofs.Exchange

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

theorem CounterSquare.no_bottom (h : CounterSquare B K)
    (h0 : LargeMark B K (0,0)) (h1 : LargeMark B K (1,0)) : False := by
  by_cases ha : LargeMark B K (0,1)
  · exact h.excess.not_ge (three_lower h.square h.sides h.incident ⟨h0,h1,ha⟩)
  by_cases hc : LargeMark B K (1,1)
  · have h' := h.reflect
    apply h'.excess.not_ge
    apply three_lower h'.square h'.sides h'.incident
    simp only [LowerMarks,mark_turnX,sub_zero,sub_self]
    exact ⟨h1,h0,hc⟩
  obtain ⟨k,a,v,hk,hodd,_,hf,_,_,hm⟩ := odd_reduction h.square h.sides h.incident h.excess
  have hn : ¬ IsParallelotope B := fun hb => h.excess.not_ge (box_base h.square h.sides hb)
  obtain ⟨hd,he⟩ := hard_diagonals h.square h.sides h.incident hn h.excess
  have floor' := floor_six h.square h.sides hf hk hodd
    ((hm _ (by simp [corners])).2 h0) ((hm _ (by simp [corners])).2 h1)
  have top' := top_four h.square h.sides h.incident hf hodd (hd.all_outside he) ha hc
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.square.1.1
  have hb : illuminationNumber B ≤ 3 := by have := hiff.not.mpr hn; omega
  exact h.excess.not_ge (steep_finish h.square h.sides h.incident hb floor' top')

/-- Theorem 1.7. Nonisolated corner contacts in the extreme fibers. -/
theorem nonisolated (h : InSquare B K) (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c) :
    illuminationNumber K ≤ 16 := by
  by_contra! hg
  have hh : CounterSquare B K := ⟨h,hs,hi,hg⟩
  have hn : ¬ IsParallelotope B := fun hb => hg.not_ge (box_base h hs hb)
  obtain ⟨hd,he⟩ := hard_diagonals h hs hi hn hg
  rcases hd.large with hx|hx <;> rcases he.large with hy|hy
  · exact hh.swap.no_bottom ((mark_swap _ _ _ _).mpr hy) ((mark_swap _ _ _ _).mpr hx)
  · apply hh.flip.no_bottom <;> simp only [mark_turnY,sub_zero] <;> assumption
  · exact hh.no_bottom hy hx
  apply hh.swap.flip.no_bottom <;> simp only [mark_turnY,mark_swap,sub_zero] <;> assumption

end ParallelPlanes
