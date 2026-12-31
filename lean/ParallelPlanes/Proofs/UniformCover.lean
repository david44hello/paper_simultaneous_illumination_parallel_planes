-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem uniform_cover {E : Type} [TopologicalSpace E] {S : Set E}
    (hs : IsCompact S) (R : E → ℝ → Prop)
    (h : ∀ x ∈ S, ∃ (U : Set E) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → R y t) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ t : ℝ, 0 < t → t < r → R x t := by
  choose U r ho hu hr hall using (fun x : S => h x x.2)
  have hcover : S ⊆ ⋃ x, U x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, hu _⟩
  obtain ⟨T,hT⟩ := hs.elim_finite_subcover U ho hcover
  have hmin (W : Finset S) : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ W, b ≤ r x := by
    induction W using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x W _ ih =>
      obtain ⟨b,hb,hle⟩ := ih
      refine ⟨min (r x) b, lt_min (hr x) hb, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hw
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle y hw)
  obtain ⟨b,hb,hbr⟩ := hmin T
  refine ⟨b,hb,?_⟩
  intro y hy t ht htb
  obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp (hT hy)
  exact hall x y hyx t ht (htb.trans_le (hbr x hx))

end ParallelPlanes
