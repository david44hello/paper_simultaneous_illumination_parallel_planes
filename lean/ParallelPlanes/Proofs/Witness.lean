-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem test_single_square :
    ∃ C : Family 1, Bodies C ∧ simultaneous C = 4 := by
  refine ⟨fun _ => unitCube 2, fun _ => (witness_unitCube_isConvexBody 2).1, ?_⟩
  calc
    _ = illuminationNumber (unitCube 2) := by
      unfold simultaneous illuminationNumber minLights
      apply congrArg (fun S : Set ℕ => sInf S)
      apply Set.ext
      intro m
      constructor
      · rintro ⟨U, hU, h⟩
        exact ⟨U, hU, h 0⟩
      · rintro ⟨U, hU, h⟩
        exact ⟨U, hU, fun _ => h⟩
    _ = 4 := unitCube_illuminationNumber (d := 2) (by decide)

private theorem square_body : IsConvexBody square := by
  have hI : IsConvexBody (Icc (0 : ℝ) 1) := by
    refine ⟨convex_Icc _ _, isCompact_Icc, ?_⟩
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  exact hI.prod hI

private theorem square_incident (c : Z) : Incident square c := by
  intro hc
  have hy : c.2 ∈ Icc (0 : ℝ) 1 := hc.2
  by_cases h : c.1 = 0
  · refine ⟨(1, c.2), ⟨⟨zero_le_one, le_rfl⟩, hy⟩, ?_, Or.inr rfl⟩
    intro he
    have he' : (1 : ℝ) = c.1 := congrArg Prod.fst he
    exact one_ne_zero (he'.trans h)
  · refine ⟨(0, c.2), ⟨⟨le_rfl, zero_le_one⟩, hy⟩, ?_, Or.inr rfl⟩
    intro he
    have he' : (0 : ℝ) = c.1 := congrArg Prod.fst he
    exact h he'.symm

theorem test_product :
    ∃ (B : Set Plane) (K : Set (Space 2)), IsParallelotope B ∧ InSquare B K ∧ HitsSides B K ∧
      Mixed B K ∧ (∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c) ∧
      Crosses K (fun z => z.1 + z.2 - 1) ∧ Crosses K (fun z => z.1 - z.2) := by
  obtain ⟨hB, hpar⟩ := witness_unitCube_isConvexBody 2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : ((0, 0) : Z) ∈ square := ⟨h0, h0⟩
  have h01 : ((0, 1) : Z) ∈ square := ⟨h0, h1⟩
  have h10 : ((1, 0) : Z) ∈ square := ⟨h1, h0⟩
  have h11 : ((1, 1) : Z) ∈ square := ⟨h1, h1⟩
  have hs : ∀ p ∈ (unitCube 2).extremePoints ℝ,
      slice (unitCube 2 ×ˢ square) p = square := by
    intro p hp
    have hmem : p ∈ unitCube 2 :=
      hB.frontier_subset (hB.extremePoints_subset_frontier hp)
    apply Set.ext
    intro z
    change (p ∈ unitCube 2 ∧ z ∈ square) ↔ z ∈ square
    exact ⟨fun h => h.2, fun hz => ⟨hmem, hz⟩⟩
  obtain ⟨q, hq⟩ := hB.nonempty
  refine ⟨unitCube 2, unitCube 2 ×ˢ square, hpar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨hB, hB.prod square_body, ?_⟩, fun _ h => h⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · intro p hp
      exact ⟨(p, (0, 0)), ⟨hp, h00⟩, rfl⟩
  · intro p hp
    rw [hs p hp]
    exact ⟨⟨0, h00⟩, ⟨0, h10⟩, ⟨0, h00⟩, ⟨0, h01⟩⟩
  · intro p hp
    rw [hs p hp]
    exact Or.inl ⟨0, h0, fun x hx => ⟨hx, h0⟩⟩
  · intro p hp c _
    rw [hs p hp]
    exact square_incident c
  · exact ⟨⟨(q, (0, 0)), ⟨hq, h00⟩, by norm_num⟩,
      ⟨(q, (1, 1)), ⟨hq, h11⟩, by norm_num⟩⟩
  · exact ⟨⟨(q, (0, 1)), ⟨hq, h01⟩, by norm_num⟩,
      ⟨(q, (1, 0)), ⟨hq, h10⟩, by norm_num⟩⟩

end ParallelPlanes
