-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n}

def localPlane (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (K : Set (Euc (n+2))) (a : Euc (n+2)) :
    Set Plane := {z | a + (ι z : Euc (n+2)) ∈ K}

def planePoint (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (a : Euc (n+2)) (z : Plane) : Euc (n+2) :=
  a + (ι z : Euc (n+2))

def intoKer (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (z : Plane) : Euc (n+2) :=
  (ι z : Euc (n+2))

theorem plane_mem (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+2))}
    {p : Euc n} {a : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K p) (z : Plane) :
    P (planePoint ι a z) = p := by
  have hx : P a = p := ha.2
  rw [planePoint, map_add, hx, show P (ι z) = 0 from (ι z).property, add_zero]

theorem fiber_in_coordinates (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {K : Set (Euc (n+2))}
    {p : Euc n} {a : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K p) :
    planePoint ι a '' localPlane ι K a = fiber (r := 2) P K p := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hz, plane_mem ι ha z⟩
  · intro hx
    have hm : x - a ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker,map_sub, show P x = p from hx.2, show P a = p from ha.2, sub_self]
    let z := ι.symm ⟨x-a,hm⟩
    have hz : planePoint ι a z = x := by
      simp [planePoint,z]
    exact ⟨z, show planePoint ι a z ∈ K from hz.symm ▸ hx.1, hz⟩

end ParallelPlanes
