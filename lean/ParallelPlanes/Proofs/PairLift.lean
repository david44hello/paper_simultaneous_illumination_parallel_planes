-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.LiftGroup

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem pair_lift (h : FiniteProjection P K B) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a b : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K p) (hb : b ∈ fiber (r := 2) P K v)
    (hp : fiberDim (r := 2) P K p = 2) (hv : fiberDim (r := 2) P K v = 2)
    {u : Euc n} (hu : Illuminates B u p) (hw : Illuminates B u v)
    {D : Finset Plane} (hD : IlluminatesSet (localPlane ι K a) D (frontier (localPlane ι K a)))
    (hE : IlluminatesSet (localPlane ι K b) D (frontier (localPlane ι K b))) :
    SiteCover P K {p,v} D.card := by
  obtain ⟨w, hwu⟩ := h.1 u
  have hwp : Illuminates B (P w) p := by rw [hwu]; exact hu
  have hwv : Illuminates B (P w) v := by rw [hwu]; exact hw
  have hKa : IsConvexBody (localPlane ι K a) := plane_body ι h.2.1 ha hp
  have hKb : IsConvexBody (localPlane ι K b) := plane_body ι h.2.1 hb hv
  have hDa : IlluminatesSet (localPlane ι K a) D (localPlane ι K a) :=
    illuminates_of_illuminates_extremePoints hKa fun z hz =>
      hD z (hKa.extremePoints_subset_frontier hz)
  have hEb : IlluminatesSet (localPlane ι K b) D (localPlane ι K b) :=
    illuminates_of_illuminates_extremePoints hKb fun z hz =>
      hE z (hKb.extremePoints_subset_frontier hz)
  obtain ⟨r, hr, hfp⟩ := one_full h ι ha hp hwp hDa
  obtain ⟨s, hs, hfv⟩ := one_full h ι hb hv hwv hEb
  let t : ℝ := min r s / 2
  have hmin : 0 < min r s := lt_min hr hs
  have ht0 : 0 < t := half_pos hmin
  have htr : t < r := lt_of_lt_of_le (half_lt_self hmin) (min_le_left r s)
  have hts : t < s := lt_of_lt_of_le (half_lt_self hmin) (min_le_right r s)
  let f : Plane → Euc (n+2) := fun d => intoKer ι d + t • w
  refine ⟨D.image f, Finset.card_image_le, ?_⟩
  intro x hx hPx
  rcases hPx with hxp | hxv
  · obtain ⟨d, hd, hdx⟩ := hfp x ⟨extremePoints_subset hx, hxp⟩ t ht0 htr
    exact ⟨f d, Finset.mem_image_of_mem f hd, hdx⟩
  · obtain ⟨d, hd, hdx⟩ := hfv x ⟨extremePoints_subset hx, hxv⟩ t ht0 hts
    exact ⟨f d, Finset.mem_image_of_mem f hd, hdx⟩

end ParallelPlanes
