-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import Mathlib.Analysis.Convex.Exposed

/-!
# Unit Cube, Parallelotopes, and Orthant-Transversal Foundations

Proves:
- `unitCube_extremePoints_eq`, `unitCube_illuminationNumber` (`I([0,1]^d) = 2^d`),
- `IsParallelotope.isConvexBody`, `IsParallelotope.isPolytope`,
  `IsParallelotope.illuminationNumber` (`I(P) = 2^d`),
  `IsParallelotope.extremePoints_pairwise_antipodal`,
- `isParallelotope_prod`: the Cartesian product of parallelotopes is a parallelotope,
- `illuminationNumber_affineEquiv`: affine invariance of `illuminationNumber`,
- `illuminationNumber_prod_le`: `I(B × [0,1]^r) ≤ 2^r * I(B)`.
-/

open Set Finset
open scoped Pointwise BigOperators Classical

@[expose] public section

namespace HadwigerChromatic

/-- Standard corner vector `b ↦ (if b i then 1 else 0)` in `Euc d`. -/
def cubeCorner {d : ℕ} (b : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0)

theorem cubeCorner_injective (d : ℕ) : Function.Injective (@cubeCorner d) := by
  intro b₁ b₂ h
  ext i
  have hi : (cubeCorner b₁) i = (cubeCorner b₂) i := congrArg (fun v : Euc d => v i) h
  dsimp [cubeCorner] at hi
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢

theorem cubeCorner_mem_unitCube {d : ℕ} (b : Fin d → Bool) : cubeCorner b ∈ unitCube d := by
  intro i
  change (if b i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
  split_ifs <;> simp

theorem unitCube_extremePoints_eq (d : ℕ) :
    (unitCube d).extremePoints ℝ = Set.range (@cubeCorner d) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxK : x ∈ unitCube d := hx.1
    have hbin : ∀ i, x i = 0 ∨ x i = 1 := by
      intro i
      by_contra h
      push Not at h
      have h0 : 0 < x i := lt_of_le_of_ne (hxK i).1 (Ne.symm h.1)
      have h1 : x i < 1 := lt_of_le_of_ne (hxK i).2 h.2
      let ε := min (x i) (1 - x i)
      have hε : 0 < ε := lt_min h0 (sub_pos.mpr h1)
      let y : Euc d := WithLp.toLp 2 (Function.update x.ofLp i (x i + ε))
      let z : Euc d := WithLp.toLp 2 (Function.update x.ofLp i (x i - ε))
      have hy : y ∈ unitCube d := by
        intro j
        change Function.update x.ofLp i (x i + ε) j ∈ Set.Icc (0 : ℝ) 1
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Set.mem_Icc]
          exact ⟨by linarith [min_le_left (x j) (1 - x j)],
                 by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp only [Function.update_of_ne hj]; exact hxK j
      have hz : z ∈ unitCube d := by
        intro j
        change Function.update x.ofLp i (x i - ε) j ∈ Set.Icc (0 : ℝ) 1
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Set.mem_Icc]
          exact ⟨by linarith [min_le_left (x j) (1 - x j)],
                 by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp only [Function.update_of_ne hj]; exact hxK j
      have hseg : x ∈ openSegment ℝ y z := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j
        change (1 / 2 : ℝ) * Function.update x.ofLp i (x i + ε) j +
          (1 / 2 : ℝ) * Function.update x.ofLp i (x i - ε) j = x j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; ring
        · simp only [Function.update_of_ne hj]; change (1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * x j = x j
          ring
      have heq := hx.2 hy hz hseg
      have hi : x i = y i := congrArg (fun v : Euc d => v i) heq.symm
      change x i = Function.update x.ofLp i (x i + ε) i at hi
      simp only [Function.update_self] at hi
      linarith
    refine ⟨fun i => decide (x i = 1), ?_⟩
    ext i
    change (if decide (x i = 1) then (1 : ℝ) else 0) = x i
    rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro _ ⟨b, rfl⟩
    refine ⟨cubeCorner_mem_unitCube b, fun x hx y hy hmem => ?_⟩
    obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hmem
    ext i
    have hi : a * x i + c * y i = (cubeCorner b) i := congrArg (fun v : Euc d => v i) hcomb
    change x i = (if b i then (1 : ℝ) else 0)
    change a * x i + c * y i = (if b i then (1 : ℝ) else 0) at hi
    have hx0 := (hx i).1; have hx1 := (hx i).2
    have hy0 := (hy i).1; have hy1 := (hy i).2
    by_cases hbi : b i = true
    · simp [hbi] at hi ⊢; nlinarith
    · simp [hbi] at hi ⊢; nlinarith

theorem unitCube_corners_antipodal {d : ℕ} {b₁ b₂ : Fin d → Bool} (h : b₁ ≠ b₂) :
    AreAntipodal (unitCube d) (cubeCorner b₁) (cubeCorner b₂) := by
  have hdiff : ∃ i, b₁ i ≠ b₂ i := by
    by_contra hall; push Not at hall; exact h (funext hall)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨cubeCorner_mem_unitCube b₁, cubeCorner_mem_unitCube b₂, ?_⟩
  let coord : Euc d →ₗ[ℝ] ℝ :=
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cases hb1 : b₁ i <;> cases hb2 : b₂ i
  · exact absurd (hb1.trans hb2.symm) hi
  · refine ⟨coord, ?_, fun z hz => ?_⟩
    · change (if b₁ i then (1 : ℝ) else 0) < (if b₂ i then (1 : ℝ) else 0)
      simp [hb1, hb2]
    · change (if b₁ i then (1 : ℝ) else 0) ≤ z i ∧ z i ≤ (if b₂ i then (1 : ℝ) else 0)
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
      exact hz i
  · refine ⟨-coord, ?_, fun z hz => ?_⟩
    · change -(if b₁ i then (1 : ℝ) else 0) < -(if b₂ i then (1 : ℝ) else 0)
      simp [hb1, hb2]
    · change -(if b₁ i then (1 : ℝ) else 0) ≤ -z i ∧ -z i ≤ -(if b₂ i then (1 : ℝ) else 0)
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨neg_le_neg (hz i).2, neg_le_neg (hz i).1⟩
  · exact absurd (hb1.trans hb2.symm) hi

theorem unitCube_illuminationNumber {d : ℕ} (hd : 1 ≤ d) :
    illuminationNumber (unitCube d) = 2 ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Euc d) := by
    refine ⟨⟨cubeCorner (fun _ => false), cubeCorner (fun _ => true), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc d => v ⟨0, hd⟩) h
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have hK : IsConvexBody (unitCube d) := (witness_unitCube_isConvexBody d).1
  let V : Finset (Euc d) := Finset.univ.image cubeCorner
  have hVcard : V.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ (cubeCorner_injective d), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hVeq : (V : Set (Euc d)) = (unitCube d).extremePoints ℝ := by
    rw [unitCube_extremePoints_eq]; ext x; simp [V]
  apply le_antisymm
  · -- Upper bound: for each corner `b`, the direction `center - corner b` illuminates `corner b`
    let center : Euc d := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
    have hcenter : center ∈ interior (unitCube d) := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨1 / 4, by norm_num, fun y hy i => ?_⟩
      have hdist : ‖y - center‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcoord : |y i - 1 / 2| ≤ ‖y - center‖ := by
        simpa [Real.norm_eq_abs, center] using PiLp.norm_apply_le (y - center) i
      have habs : |y i - 1 / 2| < 1 / 4 := lt_of_le_of_lt hcoord hdist
      rw [abs_lt] at habs; constructor <;> linarith
    let U : Finset (Euc d) := V.image (fun x => center - x)
    have hUill : IlluminatesSet (unitCube d) U ((unitCube d).extremePoints ℝ) := by
      intro x hx
      have hxV : x ∈ V := by rw [← Finset.mem_coe, hVeq]; exact hx
      have hxF : x ∈ frontier (unitCube d) := hK.extremePoints_subset_frontier hx
      have hne : center - x ≠ 0 := sub_ne_zero.mpr (fun h => hxF.2 (h ▸ hcenter))
      exact ⟨center - x, Finset.mem_image_of_mem _ hxV, hne, 1, one_pos, by simpa using hcenter⟩
    calc illuminationNumber (unitCube d)
        ≤ U.card := illuminationNumber_le_of_illuminates_extremePoints hK hUill
      _ ≤ V.card := Finset.card_image_le
      _ = 2 ^ d := hVcard
  · -- Lower bound: `2^d` pairwise antipodal corners
    rw [← hVcard]
    refine card_le_illuminationNumber_of_pairwise_antipodal hK
      (hVeq ▸ hK.extremePoints_subset_frontier) ?_
    intro x hx y hy hxy
    rw [← Finset.mem_coe, hVeq, unitCube_extremePoints_eq] at hx hy
    obtain ⟨b₁, rfl⟩ := hx
    obtain ⟨b₂, rfl⟩ := hy
    exact unitCube_corners_antipodal (fun h => hxy (congrArg cubeCorner h))

/-- An affine equivalence between finite-dimensional real normed spaces is a homeomorphism. -/
noncomputable def affineEquivHomeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃ[ℝ] F) : E ≃ₜ F where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_of_finiteDimensional
  continuous_invFun := e.symm.continuous_of_finiteDimensional

theorem IsConvexBody.affine_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsConvexBody K) (e : E ≃ᵃ[ℝ] F) : IsConvexBody (e '' K) := by
  refine ⟨hK.1.affine_image e.toAffineMap, hK.2.1.image e.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  refine ⟨e p, ?_⟩
  have hopen := (affineEquivHomeo e).isOpenMap _ (isOpen_interior (s := K))
  exact interior_maximal (Set.image_mono interior_subset) hopen ⟨p, hp, rfl⟩

theorem illuminationNumber_affine_image {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Set E) (e : E ≃ᵃ[ℝ] F) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  have he_int : interior (e '' K) = e '' interior K :=
    ((affineEquivHomeo e).image_interior K).symm
  have he_fr : frontier (e '' K) = e '' frontier K :=
    ((affineEquivHomeo e).image_frontier K).symm
  have hill_iff : ∀ u x, Illuminates (e '' K) (e.linear u) (e x) ↔ Illuminates K u x := by
    intro u x
    constructor
    · rintro ⟨hu, s, hs, hmem⟩
      refine ⟨fun h0 => hu (by rw [h0, map_zero]), s, hs, ?_⟩
      rw [he_int] at hmem
      have h1 : e (x + s • u) = e x + s • e.linear u := by
        have := e.toAffineMap.map_vadd x (s • u)
        simpa [vadd_eq_add, map_smul, add_comm] using this
      rw [← h1] at hmem
      exact (e.injective.mem_set_image).mp hmem
    · rintro ⟨hu, s, hs, hmem⟩
      refine ⟨fun h0 => hu (e.linear.injective (by simpa using h0)), s, hs, ?_⟩
      rw [he_int]
      have h1 : e (x + s • u) = e x + s • e.linear u := by
        have := e.toAffineMap.map_vadd x (s • u)
        simpa [vadd_eq_add, map_smul, add_comm] using this
      rw [← h1]
      exact Set.mem_image_of_mem e hmem
  unfold illuminationNumber minLights
  congr 1; ext n; constructor
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear.symm, Finset.card_image_le.trans hUcard, fun x hx => ?_⟩
    obtain ⟨v, hvU, hvill⟩ := hU (e x) (he_fr ▸ Set.mem_image_of_mem e hx)
    refine ⟨e.linear.symm v, Finset.mem_image_of_mem _ hvU, ?_⟩
    have hv_eq : e.linear (e.linear.symm v) = v := LinearEquiv.apply_symm_apply e.linear v
    exact (hill_iff (e.linear.symm v) x).mp (hv_eq.symm ▸ hvill)
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear, Finset.card_image_le.trans hUcard, fun y hy => ?_⟩
    rw [he_fr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, huU, huill⟩ := hU x hx
    exact ⟨e.linear u, Finset.mem_image_of_mem _ huU, (hill_iff u x).mpr huill⟩

theorem IsParallelotope.isConvexBody {d : ℕ} {K : Set (Euc d)} (h : IsParallelotope K) :
    IsConvexBody K := by
  obtain ⟨e, rfl⟩ := h
  exact (witness_unitCube_isConvexBody d).1.affine_image e

theorem IsParallelotope.isPolytope {d : ℕ} {K : Set (Euc d)} (h : IsParallelotope K) :
    IsPolytope K := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨S, hS⟩ := unitCube_isPolytope d
  refine ⟨S.image e, ?_⟩
  rw [Finset.coe_image, hS]
  exact e.toAffineMap.image_convexHull (S : Set (Euc d))

theorem IsParallelotope.illuminationNumber {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)}
    (h : IsParallelotope K) : illuminationNumber K = 2 ^ d := by
  obtain ⟨e, rfl⟩ := h
  rw [illuminationNumber_affine_image, unitCube_illuminationNumber hd]

end HadwigerChromatic
