-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Sliding
public import ParallelPlanes.Proofs.LiftGroup

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

private lemma nontrivial_euc {d : ℕ} (hd : 0 < d) : Nontrivial (Euc d) :=
  ⟨⟨cubeCorner (fun _ : Fin d => true), cubeCorner (fun _ : Fin d => false), by
    intro heq
    have h0 := congrFun (cubeCorner_injective d heq) ⟨0, hd⟩
    cases h0⟩⟩

theorem slide_ambient [NeZero n] (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {a o : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K v) (ho : o ∈ fiber (r := 2) P K p)
    (hp : p ∈ sites P K 2)
    {j : ℕ} (hm : Slides (localPlane ι K a) (localPlane ι K o) j) :
    SiteCover P K {v} j := by
  haveI : Nontrivial (Euc n) := nontrivial_euc (Nat.pos_of_ne_zero (NeZero.ne n))
  haveI : Nontrivial (Euc (n + 2)) := nontrivial_euc (Nat.succ_pos _)
  obtain ⟨U, hUcard, hUslide⟩ := hm
  obtain ⟨hB, hlocB⟩ := projection_body h
  obtain ⟨U₀, hU₀⟩ := exists_finset_illuminates_subset hB (singleton_subset_iff.mpr (hlocB hp.1))
  obtain ⟨u₀, _, hu₀⟩ := hU₀ p (mem_singleton p)
  obtain ⟨w, hwP⟩ := h.1 u₀
  have hw : Illuminates B (P w) p := by
    rw [hwP]
    exact hu₀
  have hshift : ∀ (y d : Plane) (t : ℝ),
      planePoint ι a y + (o - a + intoKer ι d + t • w) = planePoint ι o (y + d) + t • w := by
    intro y d t
    dsimp only [planePoint, intoKer]
    rw [map_add]
    simp
    abel
  have hA : IsCompact (localPlane ι K a) := by
    have hi : Isometry (planePoint ι a) := by
      apply Isometry.of_dist_eq
      intro x y
      unfold planePoint
      rw [dist_add_left]
      exact ι.isometry.dist_eq x y
    exact hi.isClosedEmbedding.isCompact_preimage h.2.1.isCompact
  obtain ⟨r, hr, hcov⟩ := uniform_cover hA
    (fun y t => ∃ d ∈ U, planePoint ι a y + (o - a + intoKer ι d + t • w) ∈ interior K)
    (by
      intro z hz
      obtain ⟨d, hdU, hzd⟩ := hUslide z hz
      have hlift : Illuminates K w (planePoint ι o (z + d)) := lift_interior ι h ho hzd hw
      obtain ⟨_, s, hs, hzs⟩ := hlift
      have hcont : Continuous (fun y : Plane => planePoint ι o (y + d) + s • w) :=
        (continuous_const.add (continuous_subtype_val.comp (ι.continuous.comp
          (continuous_id.add continuous_const)))).add continuous_const
      have hW₁ : IsOpen ((fun y : Plane => y + d) ⁻¹' interior (localPlane ι K o)) :=
        isOpen_interior.preimage (continuous_id.add continuous_const)
      have hW₂ : IsOpen ((fun y : Plane => planePoint ι o (y + d) + s • w) ⁻¹' interior K) :=
        isOpen_interior.preimage hcont
      refine ⟨((fun y : Plane => y + d) ⁻¹' interior (localPlane ι K o)) ∩
          ((fun y : Plane => planePoint ι o (y + d) + s • w) ⁻¹' interior K), s,
        hW₁.inter hW₂, ⟨hzd, hzs⟩, hs, ?_⟩
      intro y hy t ht0 hts
      refine ⟨d, hdU, ?_⟩
      rw [hshift y d t]
      have hy_mem : y + d ∈ localPlane ι K o := interior_subset (mem_preimage.mp hy.1)
      have hyK : planePoint ι o (y + d) ∈ K := hy_mem
      exact Illuminates.mono h.2.1.convex hyK hs (mem_preimage.mp hy.2) ht0 hts.le)
  let t : ℝ := r / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  refine ⟨U.image (fun d => o - a + intoKer ι d + t • w), Finset.card_image_le.trans hUcard, ?_⟩
  intro x hx_ext hPx
  have hxf : x ∈ fiber (r := 2) P K v := ⟨hx_ext.1, hPx⟩
  rw [← fiber_in_coordinates ι ha] at hxf
  obtain ⟨z, hz, hzx⟩ := hxf
  obtain ⟨d, hdU, hint⟩ := hcov z hz t ht0 htr
  rw [hzx] at hint
  refine ⟨o - a + intoKer ι d + t • w, Finset.mem_image_of_mem _ hdU, ?_, 1, zero_lt_one, ?_⟩
  · intro hu0
    rw [hu0, add_zero] at hint
    have hfr : x ∈ frontier K := h.2.1.extremePoints_subset_frontier hx_ext
    rw [h.2.1.frontier_eq_sdiff] at hfr
    exact hfr.2 hint
  · rw [one_smul]
    exact hint

end ParallelPlanes
