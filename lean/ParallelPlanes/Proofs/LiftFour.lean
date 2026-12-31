-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.FourLists
public import ParallelPlanes.Proofs.LiftLists

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

/-- Unpacks membership in the union of two direction lists for an abstract normed space. -/
private lemma illuminatesSet_union_elim {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {U V : Finset E}
    (h : IlluminatesSet A (U ∪ V) A) :
    ∀ z ∈ A, (∃ d ∈ U, Illuminates A d z) ∨ (∃ d ∈ V, Illuminates A d z) := by
  intro z hz
  obtain ⟨d, hd, hdz⟩ := h z hz
  rcases Finset.mem_union.mp hd with hdU | hdV
  · exact Or.inl ⟨d, hdU, hdz⟩
  · exact Or.inr ⟨d, hdV, hdz⟩

/-- A combined lift of two planar direction lists tilted along two inward base directions
illuminates a whole full-dimensional fiber for all sufficiently small positive tilts. -/
private lemma two_full (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {o : Euc (n+2)}
    (ho : o ∈ fiber (r := 2) P K p) (hd : fiberDim (r := 2) P K p = 2)
    {w₁ w₂ : Euc (n+2)} (hw₁ : Illuminates B (P w₁) p) (hw₂ : Illuminates B (P w₂) p)
    {U V : Finset Plane}
    (hUV : ∀ z ∈ localPlane ι K o,
      (∃ d ∈ U, Illuminates (localPlane ι K o) d z) ∨
      (∃ d ∈ V, Illuminates (localPlane ι K o) d z)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ fiber (r := 2) P K p, ∀ s : ℝ, 0 < s → s < r →
      (∃ d ∈ U, Illuminates K (intoKer ι d + s • w₁) x) ∨
      (∃ d ∈ V, Illuminates K (intoKer ι d + s • w₂) x) := by
  have hcomp : IsCompact (localPlane ι K o) := (plane_body ι h.2.1 ho hd).isCompact
  have hint₁ : ∀ y ∈ interior (localPlane ι K o), Illuminates K w₁ (planePoint ι o y) :=
    fun y hy => lift_interior ι h ho hy hw₁
  have hint₂ : ∀ y ∈ interior (localPlane ι K o), Illuminates K w₂ (planePoint ι o y) :=
    fun y hy => lift_interior ι h ho hy hw₂
  obtain ⟨r, hr, hcov⟩ := uniform_cover hcomp
    (fun y s => (∃ d ∈ U, Illuminates K (intoKer ι d + s • w₁) (planePoint ι o y)) ∨
      (∃ d ∈ V, Illuminates K (intoKer ι d + s • w₂) (planePoint ι o y)))
    (fun z hz => by
      rcases hUV z hz with ⟨d, hdU, hdz⟩ | ⟨d, hdV, hdz⟩
      · obtain ⟨W, r₀, hW, hzW, hr₀, hfill⟩ := lift_neighborhood ι h.2.1 hw₁.1 hint₁ hdz
        exact ⟨W, r₀, hW, hzW, hr₀, fun y hy s hs0 hsr => Or.inl ⟨d, hdU, hfill y hy s hs0 hsr⟩⟩
      · obtain ⟨W, r₀, hW, hzW, hr₀, hfill⟩ := lift_neighborhood ι h.2.1 hw₂.1 hint₂ hdz
        exact ⟨W, r₀, hW, hzW, hr₀, fun y hy s hs0 hsr => Or.inr ⟨d, hdV, hfill y hy s hs0 hsr⟩⟩)
  refine ⟨r, hr, fun x hx s hs0 hsr => ?_⟩
  rw [← fiber_in_coordinates ι ho] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact hcov z hz s hs0 hsr

variable {w q : Euc n}
theorem lift_four (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {a b o c : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K v) (hb : b ∈ fiber (r := 2) P K w)
    (ho : o ∈ fiber (r := 2) P K p) (hc : c ∈ fiber (r := 2) P K q)
    (hv : v ∈ sites P K 2) (hp : p ∈ sites P K 2) (hw : w ∈ sites P K 2)
    (hq : q ∈ sites P K 2)
    {u t : Euc n} (hu : Illuminates B u v ∧ Illuminates B u p ∧ Illuminates B u q)
    (ht : Illuminates B t w ∧ Illuminates B t p ∧ Illuminates B t q)
    (hs : FourLists (localPlane ι K a) (localPlane ι K o) (localPlane ι K c) (localPlane ι K b)) :
    SiteCover P K {p,q,v,w} 9 := by
  obtain ⟨U, V, hcard, hA, hW, hM, hN⟩ := hs
  obtain ⟨w₁, hw₁⟩ := h.1 u
  obtain ⟨w₂, hw₂⟩ := h.1 t
  have huv : Illuminates B (P w₁) v := by rw [hw₁]; exact hu.1
  have hup : Illuminates B (P w₁) p := by rw [hw₁]; exact hu.2.1
  have huq : Illuminates B (P w₁) q := by rw [hw₁]; exact hu.2.2
  have htw : Illuminates B (P w₂) w := by rw [hw₂]; exact ht.1
  have htp : Illuminates B (P w₂) p := by rw [hw₂]; exact ht.2.1
  have htq : Illuminates B (P w₂) q := by rw [hw₂]; exact ht.2.2
  obtain ⟨r₁, hr₁, h₁⟩ := one_full h ι ha hv.2 huv hA
  obtain ⟨r₂, hr₂, h₂⟩ := one_full h ι hb hw.2 htw hW
  obtain ⟨r₃, hr₃, h₃⟩ := two_full h ι ho hp.2 hup htp (illuminatesSet_union_elim hM)
  obtain ⟨r₄, hr₄, h₄⟩ := two_full h ι hc hq.2 huq htq (illuminatesSet_union_elim hN)
  let m : ℝ := min (min r₁ r₂) (min r₃ r₄)
  have hm : 0 < m := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  let s : ℝ := m / 2
  have hs0 : 0 < s := half_pos hm
  have hsm : s < m := half_lt_self hm
  have hs1 : s < r₁ :=
    lt_of_lt_of_le hsm (le_trans (min_le_left (min r₁ r₂) (min r₃ r₄)) (min_le_left r₁ r₂))
  have hs2 : s < r₂ :=
    lt_of_lt_of_le hsm (le_trans (min_le_left (min r₁ r₂) (min r₃ r₄)) (min_le_right r₁ r₂))
  have hs3 : s < r₃ :=
    lt_of_lt_of_le hsm (le_trans (min_le_right (min r₁ r₂) (min r₃ r₄)) (min_le_left r₃ r₄))
  have hs4 : s < r₄ :=
    lt_of_lt_of_le hsm (le_trans (min_le_right (min r₁ r₂) (min r₃ r₄)) (min_le_right r₃ r₄))
  let f₁ : Plane → Euc (n+2) := fun d => intoKer ι d + s • w₁
  let f₂ : Plane → Euc (n+2) := fun d => intoKer ι d + s • w₂
  refine ⟨U.image f₁ ∪ V.image f₂, ?_, ?_⟩
  · calc (U.image f₁ ∪ V.image f₂).card
        ≤ (U.image f₁).card + (V.image f₂).card := Finset.card_union_le (U.image f₁) (V.image f₂)
      _ ≤ U.card + V.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 9 := hcard
  · intro x hx hPx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hPx
    rcases hPx with hP | hP | hP | hP
    · rcases h₃ x ⟨hx.1, hP⟩ s hs0 hs3 with ⟨d, hdU, hdK⟩ | ⟨d, hdV, hdK⟩
      · exact ⟨f₁ d, Finset.mem_union_left (V.image f₂) (Finset.mem_image_of_mem f₁ hdU), hdK⟩
      · exact ⟨f₂ d, Finset.mem_union_right (U.image f₁) (Finset.mem_image_of_mem f₂ hdV), hdK⟩
    · rcases h₄ x ⟨hx.1, hP⟩ s hs0 hs4 with ⟨d, hdU, hdK⟩ | ⟨d, hdV, hdK⟩
      · exact ⟨f₁ d, Finset.mem_union_left (V.image f₂) (Finset.mem_image_of_mem f₁ hdU), hdK⟩
      · exact ⟨f₂ d, Finset.mem_union_right (U.image f₁) (Finset.mem_image_of_mem f₂ hdV), hdK⟩
    · obtain ⟨d, hdU, hdK⟩ := h₁ x ⟨hx.1, hP⟩ s hs0 hs1
      exact ⟨f₁ d, Finset.mem_union_left (V.image f₂) (Finset.mem_image_of_mem f₁ hdU), hdK⟩
    · obtain ⟨d, hdV, hdK⟩ := h₂ x ⟨hx.1, hP⟩ s hs0 hs2
      exact ⟨f₂ d, Finset.mem_union_right (U.image f₁) (Finset.mem_image_of_mem f₂ hdV), hdK⟩

end ParallelPlanes
