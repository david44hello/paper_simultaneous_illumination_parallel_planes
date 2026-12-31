-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PlaneVertices
public import ParallelPlanes.Proofs.ChartExist
public import ParallelPlanes.Proofs.AssignCost
public import ParallelPlanes.Proofs.PlanarUpper

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem six_chart {W M : Set Plane} (hW : IsConvexBody W) (hM : IsConvexBody M)
    (hh : 5 < simultaneous ![W,M]) :
    simultaneous ![W,M] = 6 ∧ TriangleChart M ∧ (M.extremePoints ℝ).Finite ∧
      (M.extremePoints ℝ).ncard = 3 := by
  let C : Family 2 := ![W,M]
  have hC : Bodies C := by
    intro i
    fin_cases i
    · exact hW
    · exact hM
  have hu : simultaneous C ≤ 6 := planar_upper (by decide) hC
  change 5 < simultaneous C at hh
  have he : simultaneous C = 6 := by omega
  obtain ⟨hf,hs⟩ := equality_vertices (by decide) hC he
  rw [Fin.sum_univ_two] at hs
  have h₀ := plane_vertices (hC 0) (hf 0)
  have h₁ := plane_vertices (hC 1) (hf 1)
  have hm : ((C 1).extremePoints ℝ).ncard = 3 := by omega
  exact ⟨he,chart_exist hM (hf 1) hm,hf 1,hm⟩

theorem three_from_chart (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {o : Euc (n+2)}
    (ho : o ∈ fiber (r := 2) P K p) (hf : ((localPlane ι K o).extremePoints ℝ).Finite)
    (he : ((localPlane ι K o).extremePoints ℝ).ncard = 3) :
    SiteCover P K {p} 3 := by
  have hs : atSites P K {p} ⊆ planePoint ι o '' (localPlane ι K o).extremePoints ℝ :=
    retain_extremes ι ho
  have hi := hf.image (planePoint ι o)
  exact site_increase (cover_marked h.2.1 (hi.subset hs))
    ((Set.ncard_le_ncard hs hi).trans ((Set.ncard_image_le hf).trans he.le))

end ParallelPlanes
