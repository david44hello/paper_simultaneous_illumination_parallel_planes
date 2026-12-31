-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ColumnGap

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- An injective affine map preserves extreme points. -/
private lemma affine_extremes {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) (S : Set E) :
    (φ '' S).extremePoints ℝ = φ '' (S.extremePoints ℝ) := by
  ext y
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hext⟩
    refine ⟨x, ⟨hxS, fun a ha b hb hseg => ?_⟩, rfl⟩
    obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
    have hseg' : φ x ∈ openSegment ℝ (φ a) (φ b) := by
      refine ⟨t, s, ht, hs, hts, ?_⟩
      have ht1 : t = 1 - s := by linarith
      have haff := φ.apply_lineMap a b s
      have h1 : t • a + s • b = AffineMap.lineMap a b s := by
        rw [ht1, AffineMap.lineMap_apply_module]
      have h2 : t • φ a + s • φ b = AffineMap.lineMap (φ a) (φ b) s := by
        rw [ht1, AffineMap.lineMap_apply_module]
      rw [h2, ← haff, ← h1, hcomb]
    exact hφ (hext ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hseg')
  · rintro ⟨x, ⟨hxS, hext⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
    obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
    have ht1 : t = 1 - s := by linarith
    have h1 : t • a + s • b = AffineMap.lineMap a b s := by
      rw [ht1, AffineMap.lineMap_apply_module]
    have h2 : t • φ a + s • φ b = AffineMap.lineMap (φ a) (φ b) s := by
      rw [ht1, AffineMap.lineMap_apply_module]
    have hfx : φ (t • a + s • b) = φ x := by
      rw [h1, φ.apply_lineMap, ← h2, hcomb]
    have hx_eq := hφ hfx
    exact congrArg φ (hext ha hb ⟨t, s, ht, hs, hts, hx_eq⟩)

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}

theorem box_gap (h : FiniteProjection P K B) (hk : IsParallelotope K) :
    (locations P K).ncard ≤ 2^n ∨ 3*2^n ≤ 2*(locations P K).ncard := by
  obtain ⟨e,he⟩ := hk
  let L : Project n := P.comp e.linear.toLinearMap
  have hl : Function.Surjective L := h.1.comp e.linear.surjective
  let b := P (e 0)
  let V := subsetSums (fun i => L (standardColumn i))
  have hx : locations P K = (fun x => x + b) '' (V : Set (Euc n)) := by
    have ha : K.extremePoints ℝ = e '' (unitCube (n+2)).extremePoints ℝ := by
      rw [← he]
      exact affine_extremes e.toAffineMap e.injective _
    unfold locations
    rw [ha,Set.image_image,show (V : Set (Euc n)) = _ from (corner_sums L).symm,Set.image_image]
    apply congrArg (fun f => f '' (unitCube (n+2)).extremePoints ℝ)
    funext x
    have he' : e x = e.linear x + e 0 := by
      simpa using e.toAffineMap.map_vadd (0 : Euc (n+2)) x
    change P (e x) = P (e.linear x) + P (e 0)
    rw [he',map_add]
  have hc : (locations P K).ncard = V.card := by
    rw [hx,← Finset.coe_image,Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (show Function.Injective (fun x : Euc n => x + b)
        from fun _ _ heq => add_right_cancel heq)]
  rw [hc]
  exact column_gap _ (span_columns L hl)

end ParallelPlanes
