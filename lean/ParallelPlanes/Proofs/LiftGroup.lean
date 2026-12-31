-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Savings
public import ParallelPlanes.Proofs.Retain
public import ParallelPlanes.Proofs.Pack
public import ParallelPlanes.Proofs.PlanarBasic
public import ParallelPlanes.Proofs.LiftInterior
public import ParallelPlanes.Proofs.LiftNeighborhood
public import ParallelPlanes.Proofs.UniformCover
public import ParallelPlanes.Proofs.PlaneBody
public import ParallelPlanes.Proofs.FiniteUnion

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

/-- One lifted list, valid with any sufficiently small positive tilt, on a whole fiber. -/
theorem one_full (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {p : Euc n} {a : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K p) (hd : fiberDim (r := 2) P K p = 2)
    {w : Euc (n+2)} (hw : Illuminates B (P w) p) {U : Finset Plane}
    (hU : IlluminatesSet (localPlane ι K a) U (localPlane ι K a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ fiber (r := 2) P K p, ∀ t : ℝ, 0 < t → t < r →
      ∃ d ∈ U, Illuminates K (intoKer ι d + t • w) x := by
  let R (y : Plane) (t : ℝ) := ∃ d ∈ U, Illuminates K (intoKer ι d + t • w) (planePoint ι a y)
  have hc := (plane_body ι h.2.1 ha hd).isCompact
  have hinter : ∀ y ∈ interior (localPlane ι K a), Illuminates K w (planePoint ι a y) :=
    fun _ hy => lift_interior ι h ha hy hw
  have hnb : ∀ z ∈ localPlane ι K a, ∃ (V : Set Plane) (r : ℝ), IsOpen V ∧ z ∈ V ∧ 0 < r ∧
      ∀ y ∈ V, ∀ t : ℝ, 0 < t → t < r → R y t := by
    intro z hz
    obtain ⟨d,hd',hl⟩ := hU z hz
    obtain ⟨V,r,hv,hzv,hr,ht⟩ := lift_neighborhood ι h.2.1 hw.1 hinter hl
    exact ⟨V,r,hv,hzv,hr, fun y hy t ht' htr => ⟨d,hd',ht y hy t ht' htr⟩⟩
  obtain ⟨r,hr,ht⟩ := uniform_cover hc R hnb
  refine ⟨r,hr,?_⟩
  rw [← fiber_in_coordinates ι ha]
  rintro _ ⟨z,hz,rfl⟩
  exact ht z hz

/-- A group of planar fibers with a shared inward direction costs at most
their simultaneous illumination number. The same positive tilt is used for all. -/
theorem full_group_data (h : FiniteProjection P K B) (G : Finset (Euc n))
    (hsub : (G : Set (Euc n)) ⊆ sites P K 2) (hne : G.Nonempty)
    (hi : ∃ u, ∀ p ∈ G, Illuminates B u p) :
    ∃ C : Family G.card, Bodies C ∧ SiteCover P K G (simultaneous C) ∧
      ∃ f : Fin G.card → Plane → Euc (n+2), atSites P K G ⊆ ⋃ i, f i '' (C i).extremePoints ℝ := by
  obtain ⟨ι⟩ := kernel_plane h.1
  obtain ⟨u,hu⟩ := hi
  obtain ⟨w,rfl⟩ := h.1 u
  let e := G.equivFin.symm
  let p (i : Fin G.card) : Euc n := e i
  have hs (i : Fin G.card) := hsub (show p i ∈ (G : Set (Euc n)) from (e i).2)
  have hx (i : Fin G.card) : ∃ a, a ∈ fiber (r := 2) P K (p i) := by
    obtain ⟨a,ha,hpa⟩ := (hs i).1
    exact ⟨a,ha.1,hpa⟩
  choose a ha using hx
  let C : Family G.card := fun i => localPlane ι K (a i)
  have hc : Bodies C := fun i => plane_body ι h.2.1 (ha i) (hs i).2
  obtain ⟨D,hD,hl⟩ := simultaneous_attained hc
  have hd : ∀ i, IlluminatesSet (C i) D (C i) := fun i =>
    illuminates_of_illuminates_extremePoints (hc i)
      (fun z hz => hl i z ((hc i).extremePoints_subset_frontier hz))
  choose r hr ht using fun i => one_full h ι (ha i) (hs i).2 (hu _ (e i).2) (hd i)
  have hpos : 0 < G.card := Finset.card_pos.mpr hne
  haveI : Nonempty (Fin G.card) := ⟨⟨0,hpos⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let t := r j / 2
  let lift (d : Plane) := intoKer ι d + t • w
  refine ⟨C,hc,⟨D.image lift, Finset.card_image_le.trans hD.le, ?_⟩,fun i => planePoint ι (a i), ?_⟩
  intro x hx' hpx
  let i := e.symm ⟨P x,hpx⟩
  have heq : p i = P x := congrArg Subtype.val (e.apply_symm_apply ⟨P x,hpx⟩)
  have hxf : x ∈ fiber (r := 2) P K (p i) := ⟨hx'.1, heq.symm⟩
  obtain ⟨d,hd',hdx⟩ := ht i x hxf t (half_pos (hr j))
    ((half_lt_self (hr j)).trans_le (hj i (Finset.mem_univ _)))
  exact ⟨lift d,Finset.mem_image_of_mem _ hd',hdx⟩
  rintro x ⟨hx',hpx⟩
  let i := e.symm ⟨P x,hpx⟩
  have heq : p i = P x := congrArg Subtype.val (e.apply_symm_apply ⟨P x,hpx⟩)
  exact Set.mem_iUnion.mpr ⟨i, retain_extremes ι (ha i) ⟨hx',heq.symm⟩⟩

theorem full_group (h : FiniteProjection P K B) (G : Finset (Euc n))
    (hsub : (G : Set (Euc n)) ⊆ sites P K 2) (hne : G.Nonempty)
    (hi : ∃ u, ∀ p ∈ G, Illuminates B u p) :
    SiteCover P K G (planarNumber G.card) := by
  obtain ⟨C,hc,⟨U,hu,hl⟩,_⟩ := full_group_data h G hsub hne hi
  exact ⟨U,hu.trans (planar_bound hc).1,hl⟩

end ParallelPlanes
