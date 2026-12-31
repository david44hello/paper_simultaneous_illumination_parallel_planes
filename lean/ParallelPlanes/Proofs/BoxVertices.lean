-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.FiberTiltBridge
public import HadwigerChromatic.Core.Parallelotope

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

private lemma affineEquiv_map_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) {a b : ℝ} (hab : a + b = 1) (x y : E) :
    e (a • x + b • y) = a • e x + b • e y := by
  have ha : a = 1 - b := by linarith
  have h1 : a • x + b • y = (b • (y - x)) +ᵥ x := by
    rw [vadd_eq_add, ha, sub_smul, one_smul, smul_sub]
    abel
  have h2 : e y = e.linear (y - x) + e x := by
    have hy : y = (y - x) +ᵥ x := by
      rw [vadd_eq_add]
      abel
    conv_lhs => rw [hy]
    rw [e.map_vadd, vadd_eq_add]
  have hlin : e.linear (y - x) = e y - e x := eq_sub_of_add_eq h2.symm
  rw [h1, e.map_vadd, vadd_eq_add, map_smul, hlin, ha, smul_sub, sub_smul, one_smul]
  abel

private lemma affineEquiv_mem_openSegment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) {x y z : E} :
    e z ∈ openSegment ℝ (e x) (e y) ↔ z ∈ openSegment ℝ x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    apply EquivLike.injective e
    rw [affineEquiv_map_comb e hab x y, h]
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← affineEquiv_map_comb e hab x y, h]

private lemma affineEquiv_image_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (S : Set E) :
    (e '' S).extremePoints ℝ = e '' S.extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hext⟩
    refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
    intro x₁ hx₁ x₂ hx₂ hseg
    have hseg' : e x ∈ openSegment ℝ (e x₁) (e x₂) :=
      (affineEquiv_mem_openSegment e).2 hseg
    exact EquivLike.injective e (@hext (e x₁) ⟨x₁, hx₁, rfl⟩ (e x₂) ⟨x₂, hx₂, rfl⟩ hseg')
  · rintro ⟨x, ⟨hxS, hext⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    intro y₁ hy₁ y₂ hy₂ hseg
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    have hseg' : x ∈ openSegment ℝ x₁ x₂ :=
      (affineEquiv_mem_openSegment e).1 hseg
    rw [@hext x₁ hx₁ x₂ hx₂ hseg']

theorem box_vertices (hb : IsParallelotope B) : (vertSet B).ncard = 2^n := by
  rcases hb with ⟨e, rfl⟩
  rw [vertSet, affineEquiv_image_extremePoints, unitCube_extremePoints_eq,
    Set.ncard_image_of_injective _ (EquivLike.injective e), ← Set.image_univ,
    Set.ncard_image_of_injective _ (cubeCorner_injective n), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end ParallelPlanes
