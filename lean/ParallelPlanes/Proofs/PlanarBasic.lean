-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem family_bound {t : ℕ} {C : Family t} (h : Bodies C) : simultaneous C ≤ 4*t := by
  have hU : ∀ i : Fin t, ∃ U : Finset Plane, U.card ≤ 4 ∧
      IlluminatesSet (C i) U (frontier (C i)) := by
    intro i
    obtain ⟨U, hcard, hill⟩ :=
      exists_minLights_attained (h i) (h i).frontier_subset
    refine ⟨U, ?_, hill⟩
    rw [hcard]
    exact (levi_planar_illumination (h i)).1
  choose U hcard hill using hU
  unfold simultaneous
  apply Nat.sInf_le
  refine ⟨Finset.univ.biUnion U, ?_, ?_⟩
  · calc
      (Finset.univ.biUnion U).card ≤ ∑ i, (U i).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, 4 := Finset.sum_le_sum fun i _ => hcard i
      _ = 4 * t := by simp [Nat.mul_comm]
  · intro i x hx
    obtain ⟨u, hu, hux⟩ := hill i x hx
    exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩, hux⟩

theorem planar_bound {t : ℕ} {C : Family t} (h : Bodies C) :
    simultaneous C ≤ planarNumber t ∧ planarNumber t ≤ 4*t := by
  let S := {m : ℕ | ∀ D : Family t, Bodies D → simultaneous D ≤ m}
  have h4 : 4 * t ∈ S := by
    intro D hD
    exact family_bound hD
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨4 * t, h4⟩
  exact ⟨hmin C h, Nat.sInf_le h4⟩

private lemma simultaneous_one (C : Family 1) :
    simultaneous C = illuminationNumber (C 0) := by
  unfold simultaneous illuminationNumber minLights
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro m
  constructor
  · rintro ⟨U, hcard, hU⟩
    exact ⟨U, hcard, hU 0⟩
  · rintro ⟨U, hcard, hU⟩
    refine ⟨U, hcard, ?_⟩
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hU

theorem planar_one : planarNumber 1 = 4 := by
  let C : Family 1 := fun _ => unitCube 2
  have hC : Bodies C := fun _ => (witness_unitCube_isConvexBody 2).1
  obtain ⟨hlower, hupper⟩ := planar_bound hC
  rw [simultaneous_one] at hlower
  change illuminationNumber (unitCube 2) ≤ planarNumber 1 at hlower
  rw [unitCube_illuminationNumber (d := 2) (by decide)] at hlower
  exact le_antisymm hupper hlower

end ParallelPlanes
