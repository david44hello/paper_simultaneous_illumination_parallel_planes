-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.TwoLists
public import ParallelPlanes.Proofs.LiftGroup

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem lift_lists (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {w : Euc n} {a b o : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K v) (hb : b ∈ fiber (r := 2) P K w)
    (ho : o ∈ fiber (r := 2) P K p)
    (hv : v ∈ sites P K 2) (hp : p ∈ sites P K 2) (hw : w ∈ sites P K 2)
    {u t : Euc n} (hu : Illuminates B u v ∧ Illuminates B u p)
    (ht : Illuminates B t w ∧ Illuminates B t p)
    (hs : TwoLists (localPlane ι K a) (localPlane ι K o) (localPlane ι K b)) :
    SiteCover P K {p,v,w} 7 := by
  obtain ⟨U, V, hcard, hU, hV, hUV⟩ := hs
  -- Lift the two base illuminating directions to ambient tilts.
  obtain ⟨u₀, hu₀⟩ := h.1 u
  obtain ⟨t₀, ht₀⟩ := h.1 t
  have huv : Illuminates B (P u₀) v := by rw [hu₀]; exact hu.1
  have hup : Illuminates B (P u₀) p := by rw [hu₀]; exact hu.2
  have htw : Illuminates B (P t₀) w := by rw [ht₀]; exact ht.1
  have htp : Illuminates B (P t₀) p := by rw [ht₀]; exact ht.2
  -- Cover the two end fibers uniformly for small positive tilts.
  obtain ⟨r₁, hr₁, hfib₁⟩ := one_full h ι ha hv.2 huv hU
  obtain ⟨r₂, hr₂, hfib₂⟩ := one_full h ι hb hw.2 htw hV
  -- Cover the middle fiber uniformly by combining local lifts with each end's tilt.
  have hM : IsConvexBody (localPlane ι K o) := plane_body ι h.2.1 ho hp.2
  have hint_u : ∀ y ∈ interior (localPlane ι K o), Illuminates K u₀ (planePoint ι o y) :=
    fun y hy => lift_interior ι h ho hy hup
  have hint_t : ∀ y ∈ interior (localPlane ι K o), Illuminates K t₀ (planePoint ι o y) :=
    fun y hy => lift_interior ι h ho hy htp
  obtain ⟨r₃, hr₃, hmid⟩ := uniform_cover hM.isCompact
    (fun y s => (∃ d ∈ U, Illuminates K (intoKer ι d + s • u₀) (planePoint ι o y)) ∨
      (∃ d ∈ V, Illuminates K (intoKer ι d + s • t₀) (planePoint ι o y)))
    (fun z hz => by
      obtain ⟨d, hd_mem, hd_ill⟩ := hUV z hz
      simp only [Finset.mem_union] at hd_mem
      rcases hd_mem with hdU | hdV
      · obtain ⟨W, r, hWopen, hzW, hr, hW⟩ :=
          lift_neighborhood ι h.2.1 huv.1 hint_u hd_ill
        exact ⟨W, r, hWopen, hzW, hr, fun y hy s hs0 hsr => Or.inl ⟨d, hdU, hW y hy s hs0 hsr⟩⟩
      · obtain ⟨W, r, hWopen, hzW, hr, hW⟩ :=
          lift_neighborhood ι h.2.1 htw.1 hint_t hd_ill
        exact ⟨W, r, hWopen, hzW, hr, fun y hy s hs0 hsr => Or.inr ⟨d, hdV, hW y hy s hs0 hsr⟩⟩)
  -- Choose a common positive tilt parameter strictly below all three thresholds.
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hr₁' : r ≤ r₁ := min_le_left _ _
  have hr₂' : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃' : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  let s : ℝ := r / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs₁ : s < r₁ := by dsimp only [s]; linarith
  have hs₂ : s < r₂ := by dsimp only [s]; linarith
  have hs₃ : s < r₃ := by dsimp only [s]; linarith
  let L : Finset (Euc (n+2)) :=
    U.image (fun d => intoKer ι d + s • u₀) ∪ V.image (fun d => intoKer ι d + s • t₀)
  refine ⟨L, ?_, ?_⟩
  · calc L.card
        ≤ (U.image (fun d => intoKer ι d + s • u₀)).card +
            (V.image (fun d => intoKer ι d + s • t₀)).card := Finset.card_union_le _ _
      _ ≤ U.card + V.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 7 := hcard
  · intro x hx hPx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hPx
    rcases hPx with hxp | hxv | hxw
    · have hx_img : x ∈ planePoint ι o '' localPlane ι K o := by
        rw [fiber_in_coordinates ι ho]
        exact ⟨hx.1, hxp⟩
      obtain ⟨y, hyM, hyx⟩ := hx_img
      rcases hmid y hyM s hs0 hs₃ with ⟨d, hdU, hd_ill⟩ | ⟨d, hdV, hd_ill⟩
      · exact ⟨intoKer ι d + s • u₀,
          Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d, hdU, rfl⟩)),
          by rw [← hyx]; exact hd_ill⟩
      · exact ⟨intoKer ι d + s • t₀,
          Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, hdV, rfl⟩)),
          by rw [← hyx]; exact hd_ill⟩
    · obtain ⟨d, hdU, hd_ill⟩ := hfib₁ x ⟨hx.1, hxv⟩ s hs0 hs₁
      exact ⟨intoKer ι d + s • u₀,
        Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d, hdU, rfl⟩)),
        hd_ill⟩
    · obtain ⟨d, hdV, hd_ill⟩ := hfib₂ x ⟨hx.1, hxw⟩ s hs0 hs₂
      exact ⟨intoKer ι d + s • t₀,
        Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d, hdV, rfl⟩)),
        hd_ill⟩

end ParallelPlanes
