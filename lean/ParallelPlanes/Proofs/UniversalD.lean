-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PoleLift
public import ParallelPlanes.Proofs.PoleDiagonal
public import ParallelPlanes.Proofs.PoleCover
public import ParallelPlanes.Proofs.CrossedSides
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Three lights on the base, two on the missing corner locus and two
off the opposite locus. The diagonal bound then gives 6 + 2 + 3 + 4. -/
theorem universal_planar {B H : Set Plane} {K : Set (Space 2)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K)
    (hnp : ¬ IsParallelotope B) (he : Prod.fst '' K.extremePoints ℝ ⊆ H)
    (hfull : ∀ p ∈ H, FullSide (slice K p)) (hm : MissOpposite B H K) :
    illuminationNumber K ≤ 15 := by
  obtain ⟨f,c,hf,hcorner,hm⟩ := hm
  have heq := (extreme_product h hH hs he).1
  have hne : H.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty.mp hnot] at hd
    simpa using hd
  obtain ⟨hsides,hi,_⟩ := crossed_sides hne hc
  rw [heq] at hsides hi
  obtain ⟨hsq,hp⟩ := pole_lift (d := otherCorner c) (f := f) h hc he hcorner
    (fun p hp hpol => ⟨hm p hp hpol,side_other hcorner (hfull p hp) (hm p hp hpol)⟩)
  obtain ⟨p,ph,pmax⟩ := hH.exists_isMaxOn hne f.continuous_of_finiteDimensional.continuousOn
  have pol : Pole B f p := by
    left
    have hsub : B ⊆ {x | f x ≤ f p} := by
      rw [← heq]
      apply convexHull_min (fun q hq => pmax hq)
      intro x hx y hy a b ha hb hab
      change f x ≤ f p at hx
      change f y ≤ f p at hy
      change f (a • x + b • y) ≤ f p
      simp only [map_add,map_smul,smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
    exact fun q hq => hsub hq
  have cut := crossed_cut hcorner (hc p ph).2.1 (hc p ph).2.2 (hm p ph pol)
  have hdiag := corner_diagonal hsq hsides hi hcorner cut
  obtain ⟨hsmall,hout⟩ := pole_costs hsq hf hp
  have hsub : locus K (otherCorner c) ⊆ B :=
    fun q hq => (hsq.2 (show (q,otherCorner c) ∈ K from hq)).1
  have hl := minLights_mono h.1 Set.Subset.rfl hsub
  rw [minLights_body h.1] at hl
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.1
  have hne4 := hiff.not.mpr hnp
  unfold diagonalBudget at hdiag
  omega

end ParallelPlanes
