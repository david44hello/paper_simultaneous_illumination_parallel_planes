-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem boundary_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (ha : IsConvexBody A) {x : E} (hx : x ∈ frontier A) :
    ∃ g, IsOutwardNormal A x g := by
  rw [ha.frontier_eq_sdiff] at hx
  obtain ⟨g,hg⟩ := geometric_hahn_banach_open_point ha.convex.interior isOpen_interior hx.2
  refine ⟨g.toLinearMap,hx.1,?_,?_⟩
  · intro he
    obtain ⟨y,hy⟩ := ha.interior_nonempty
    have hh : g.toLinearMap y < g.toLinearMap x := hg _ hy
    rw [he] at hh
    exact lt_irrefl _ hh
  have hh : interior A ⊆ {y | g y ≤ g x} := fun y hy => (hg y hy).le
  have hc := closure_minimal hh (isClosed_le g.continuous continuous_const)
  rw [ha.closure_interior_eq] at hc
  exact fun y hy => hc hy

theorem local_max_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x : E} (hx : x ∈ interior A) {g : E →ₗ[ℝ] ℝ} (hg : ∀ y ∈ A, g y ≤ g x) :
    ∀ y, g y = 0 := by
  have hh (u : E) : g u ≤ 0 := by
    by_cases hu : u = 0
    · rw [hu,map_zero]
    obtain ⟨_,r,hr,hm⟩ := illuminates_of_mem_interior hu hx
    have he := hg _ (interior_subset hm)
    rw [map_add,map_smul,smul_eq_mul] at he
    exact le_of_not_gt (fun h => by linarith [mul_pos hr h])
  intro y
  have h := hh (-y)
  rw [map_neg] at h
  exact le_antisymm (hh _) (by linarith)

end ParallelPlanes
