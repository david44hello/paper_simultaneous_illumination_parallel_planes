-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import HadwigerNoTriple.Antipodal1
public import HadwigerNoTriple.UniformGap

/-!
# Sections 8–10: Coordinates at an Unmarked Vertex, Cropped Cube Illumination, Theorem 1.3 & Corollary 1.4

Proves Sections 9, 10, and 11 of version 2 of the paper:
- Lemma 8.1 (`\label{simple}`), Lemma 8.2 (`\label{switch}`), Lemma 8.3 (`\label{corners}`),
- Section 9 cropped-cube independent-corner cap illumination,
- **Theorem 1.3 (`\label{antipodal}`)**,
- **Corollary 1.4 (`\label{extra}`)** (combining Theorem 1.1 and Theorem 1.3).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.Antipodal2

open HadwigerNoTriple.Antipodal1

/-! ### Section A: Affine Equivalences and Exposed Faces of Polytopes -/

private def affineHomeo {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_of_finiteDimensional
  continuous_invFun := e.symm.continuous_of_finiteDimensional

private lemma affineEquiv_map_convexComb {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    {s t : ℝ} (hst : s + t = 1) (a b : Fin d → ℝ) :
    e (s • a + t • b) = s • e a + t • e b := by
  have hs : s = 1 - t := by linarith
  subst hs
  have h := e.toAffineMap.apply_lineMap a b t
  simpa [AffineMap.lineMap_apply_module, add_comm] using h

private lemma affineEquiv_image_isConvexBody {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) : IsConvexBody (e '' K) := by
  refine ⟨hK.1.affine_image e.toAffineMap, hK.2.1.image e.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  refine ⟨e p, ?_⟩
  have hopen := (affineHomeo e).isOpenMap _ (isOpen_interior (s := K))
  exact interior_maximal (Set.image_mono interior_subset) hopen ⟨p, hp, rfl⟩

private lemma affineEquiv_image_isPolytope {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    {K : Set (Fin d → ℝ)} (hP : IsPolytope K) : IsPolytope (e '' K) := by
  obtain ⟨S, rfl⟩ := hP
  refine ⟨S.image e, ?_⟩
  rw [Finset.coe_image]
  exact e.toAffineMap.image_convexHull (S : Set (Fin d → ℝ))

private lemma affineEquiv_image_isParallelotope_iff {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    {K : Set (Fin d → ℝ)} : IsParallelotope (e '' K) ↔ IsParallelotope K := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans e.symm, ?_⟩
    rw [AffineEquiv.coe_trans, Set.image_comp, hf]
    ext x; simp
  · rintro ⟨f, rfl⟩
    refine ⟨f.trans e, ?_⟩
    rw [AffineEquiv.coe_trans, Set.image_comp]

private lemma affineEquiv_image_extremePoints {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) :
    (e '' K).extremePoints ℝ = e '' K.extremePoints ℝ := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hmem⟩
    refine ⟨x, ⟨hx, fun a ha b hb hab => ?_⟩, rfl⟩
    have hseg : e x ∈ openSegment ℝ (e a) (e b) := by
      obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hab
      exact ⟨s, t, hs, ht, hst, by rw [← hcomb, affineEquiv_map_convexComb e hst]⟩
    exact e.injective (hmem (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) hseg)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Set.mem_image_of_mem e hx.1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
    have hab : x ∈ openSegment ℝ a b := by
      obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
      refine ⟨s, t, hs, ht, hst, e.injective ?_⟩
      rw [affineEquiv_map_convexComb e hst, hcomb]
    exact congr_arg e (hx.2 ha hb hab)

private lemma affineEquiv_illuminates_iff {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (u x : Fin d → ℝ) :
    Illuminates (e '' K) (e.linear u) (e x) ↔ Illuminates K u x := by
  have he_int : interior (e '' K) = e '' interior K := ((affineHomeo e).image_interior K).symm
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

private lemma affineEquiv_illuminationNumber {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) :
    illuminationNumber (e '' K) = illuminationNumber K := by
  have he_fr : frontier (e '' K) = e '' frontier K := ((affineHomeo e).image_frontier K).symm
  unfold illuminationNumber minLights
  congr 1; ext n; constructor
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear.symm, Finset.card_image_le.trans hUcard, fun x hx => ?_⟩
    obtain ⟨v, hvU, hvill⟩ := hU (e x) (he_fr ▸ Set.mem_image_of_mem e hx)
    refine ⟨e.linear.symm v, Finset.mem_image_of_mem _ hvU, ?_⟩
    have hv_eq : e.linear (e.linear.symm v) = v := LinearEquiv.apply_symm_apply e.linear v
    exact (affineEquiv_illuminates_iff e K (e.linear.symm v) x).mp (hv_eq.symm ▸ hvill)
  · rintro ⟨U, hUcard, hU⟩
    refine ⟨U.image e.linear, Finset.card_image_le.trans hUcard, fun y hy => ?_⟩
    rw [he_fr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, huU, huill⟩ := hU x hx
    exact ⟨e.linear u, Finset.mem_image_of_mem _ huU, (affineEquiv_illuminates_iff e K u x).mpr huill⟩

private lemma affineEquiv_areAntipodal_iff {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (K : Set (Fin d → ℝ)) (a b : Fin d → ℝ) :
    AreAntipodal (e '' K) (e a) (e b) ↔ AreAntipodal K a b := by
  have hsub : ∀ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x y : Fin d → ℝ),
      ℓ (e y) - ℓ (e x) = (ℓ.comp e.linear.toLinearMap) y - (ℓ.comp e.linear.toLinearMap) x := by
    intro ℓ x y
    rw [← map_sub ℓ, ← map_sub (ℓ.comp e.linear.toLinearMap)]
    have h : e y - e x = e.linear (y - x) := by
      simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub y x).symm
    change ℓ (e y - e x) = ℓ (e.linear (y - x))
    rw [h]
  constructor
  · rintro ⟨ha, hb, ℓ, hlt, hbound⟩
    refine ⟨(e.injective.mem_set_image).mp ha, (e.injective.mem_set_image).mp hb,
      ℓ.comp e.linear.toLinearMap, ?_, fun z hz => ?_⟩
    · have := hsub ℓ a b; linarith
    · have h1 := hbound (e z) (Set.mem_image_of_mem e hz)
      have ha1 := hsub ℓ a z
      have hb1 := hsub ℓ z b
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb, ℓ, hlt, hbound⟩
    refine ⟨Set.mem_image_of_mem e ha, Set.mem_image_of_mem e hb,
      ℓ.comp e.linear.symm.toLinearMap, ?_, ?_⟩
    · have h1 : (ℓ.comp e.linear.symm.toLinearMap) (e b) -
          (ℓ.comp e.linear.symm.toLinearMap) (e a) = ℓ b - ℓ a := by
        rw [← map_sub (ℓ.comp e.linear.symm.toLinearMap), ← map_sub ℓ]
        have h : e b - e a = e.linear (b - a) := by
          simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub b a).symm
        change ℓ (e.linear.symm (e b - e a)) = ℓ (b - a)
        rw [h]; simp
      linarith
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : (ℓ.comp e.linear.symm.toLinearMap) (e z) -
          (ℓ.comp e.linear.symm.toLinearMap) (e a) = ℓ z - ℓ a := by
        rw [← map_sub (ℓ.comp e.linear.symm.toLinearMap), ← map_sub ℓ]
        have h : e z - e a = e.linear (z - a) := by
          simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub z a).symm
        change ℓ (e.linear.symm (e z - e a)) = ℓ (z - a)
        rw [h]; simp
      have h2 : (ℓ.comp e.linear.symm.toLinearMap) (e b) -
          (ℓ.comp e.linear.symm.toLinearMap) (e z) = ℓ b - ℓ z := by
        rw [← map_sub (ℓ.comp e.linear.symm.toLinearMap), ← map_sub ℓ]
        have h : e b - e z = e.linear (b - z) := by
          simpa [vsub_eq_sub] using (e.toAffineMap.linear_apply_vsub b z).symm
        change ℓ (e.linear.symm (e b - e z)) = ℓ (b - z)
        rw [h]; simp
      exact ⟨by linarith [(hbound z hz).1], by linarith [(hbound z hz).2]⟩

private lemma affineEquiv_isExposedFace_iff {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (K F : Set (Fin d → ℝ)) :
    IsExposedFace (e '' K) (e '' F) ↔ IsExposedFace K F := by
  constructor
  · rintro ⟨hsub, hne, u, h, hle, hFeq⟩
    refine ⟨fun x hx => (e.injective.mem_set_image).mp (hsub (Set.mem_image_of_mem e hx)),
      hne.of_image, u.comp e.linear.toLinearMap, h - u (e 0), ?_, ?_⟩
    · intro z hz
      have h1 : u (e z) - u (e 0) = u (e.linear z) := by
        rw [← map_sub]
        have := (e.toAffineMap.linear_apply_vsub z 0).symm
        simpa [vsub_eq_sub] using congr_arg u this
      have := hle (e z) (Set.mem_image_of_mem e hz)
      change u (e.linear z) ≤ h - u (e 0)
      linarith
    · ext z
      have h1 : u (e z) - u (e 0) = u (e.linear z) := by
        rw [← map_sub]
        have := (e.toAffineMap.linear_apply_vsub z 0).symm
        simpa [vsub_eq_sub] using congr_arg u this
      constructor
      · intro hz
        have hmem : e z ∈ e '' F := Set.mem_image_of_mem e hz
        rw [hFeq] at hmem
        exact ⟨(e.injective.mem_set_image).mp hmem.1, by change u (e.linear z) = h - u (e 0); linarith [hmem.2]⟩
      · rintro ⟨hzK, hzu⟩
        have hmem : e z ∈ {w ∈ e '' K | u w = h} := by
          refine ⟨Set.mem_image_of_mem e hzK, ?_⟩
          change u (e.linear z) = h - u (e 0) at hzu
          linarith
        rw [← hFeq] at hmem
        exact (e.injective.mem_set_image).mp hmem
  · rintro ⟨hsub, hne, u, h, hle, hFeq⟩
    refine ⟨Set.image_mono hsub, hne.image e, u.comp e.linear.symm.toLinearMap,
      h + u (e.linear.symm (e 0)), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : u (e.linear.symm (e z)) - u (e.linear.symm (e 0)) = u z := by
        rw [← map_sub, ← map_sub]
        have := (e.toAffineMap.linear_apply_vsub z 0).symm
        change u (e.linear.symm (e z - e 0)) = u z
        rw [show e z - e 0 = e.linear z by simpa [vsub_eq_sub] using this]
        simp
      change u (e.linear.symm (e z)) ≤ h + u (e.linear.symm (e 0))
      linarith [hle z hz]
    · ext w
      obtain ⟨z, rfl⟩ : ∃ z, e z = w := ⟨e.symm w, e.apply_symm_apply w⟩
      have h1 : u (e.linear.symm (e z)) - u (e.linear.symm (e 0)) = u z := by
        rw [← map_sub, ← map_sub]
        have := (e.toAffineMap.linear_apply_vsub z 0).symm
        change u (e.linear.symm (e z - e 0)) = u z
        rw [show e z - e 0 = e.linear z by simpa [vsub_eq_sub] using this]
        simp
      constructor
      · rintro ⟨z', hz', heq⟩
        have hzz : z' = z := e.injective heq
        rw [hzz] at hz'
        rw [hFeq] at hz'
        exact ⟨Set.mem_image_of_mem e hz'.1, by change u (e.linear.symm (e z)) = _; linarith [hz'.2]⟩
      · rintro ⟨hzK, hzu⟩
        have hzK' : z ∈ K := (e.injective.mem_set_image).mp hzK
        refine Set.mem_image_of_mem e ?_
        rw [hFeq]
        exact ⟨hzK', by change u (e.linear.symm (e z)) = _ at hzu; linarith⟩

private lemma affineEquiv_faceDim {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (F : Set (Fin d → ℝ)) : faceDim (e '' F) = faceDim F := by
  unfold faceDim
  have hmap : vectorSpan ℝ (e '' F) = Submodule.map e.linear.toLinearMap (vectorSpan ℝ F) :=
    (AffineMap.map_vectorSpan (f := e.toAffineMap) (s := F)).symm
  rw [hmap]
  exact LinearEquiv.finrank_map_eq e.linear (vectorSpan ℝ F)

/-! ### Section B: Polytope Exposed Faces, Transitivity, Tilting Facets, and H-Representation -/

private lemma exposedFace_convexHull_extremePoints {d : ℕ} {K F : Set (Fin d → ℝ)}
    (hP : IsPolytope K) (hF : IsExposedFace K F) :
    F = convexHull ℝ (F ∩ K.extremePoints ℝ) ∧
    IsPolytope F ∧
    F.extremePoints ℝ = F ∩ K.extremePoints ℝ := by
  rcases hF with ⟨hFK, _, u, h, hle, hFeq⟩
  have hFconv : Convex ℝ F := by
    rw [hFeq]
    intro x hx y hy a b ha hb hab
    refine ⟨hP.convex hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2, ← add_mul, hab, one_mul]
  have hF_eq_conv : F = convexHull ℝ (F ∩ K.extremePoints ℝ) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxK : x ∈ K := hFK hx
      rw [← hP.convexHull_extremePoints] at hxK
      obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxK
      have hx_u : u x = h := by rw [hFeq] at hx; exact hx.2
      have hpos_eq : ∀ i, 0 < w i → u (z i) = h := by
        intro i hi
        by_contra hne
        have hlt : u (z i) < h := lt_of_le_of_ne (hle (z i) (extremePoints_subset (hz i))) hne
        have hsum_lt : ∑ j, w j * u (z j) < ∑ j, w j * h := by
          refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
            (hle (z j) (extremePoints_subset (hz j))) (hw₀ j))
            ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
        have h1 : u x = ∑ j, w j * u (z j) := by
          rw [← hsum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
        have h2 : ∑ j, w j * h = h := by rw [← Finset.sum_mul, hw₁, one_mul]
        linarith
      let S_pos : Finset ι := Finset.univ.filter fun i => 0 < w i
      have hSsum : ∑ i ∈ S_pos, w i = 1 := by
        rw [← hw₁]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hle0 : w i ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
        exact le_antisymm hle0 (hw₀ i)
      have hSx : ∑ i ∈ S_pos, w i • z i = x := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hle0 : w i ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
        rw [le_antisymm hle0 (hw₀ i), zero_smul]
      rw [← hSx]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw₀ i) hSsum fun i hi => ?_
      refine subset_convexHull ℝ _ ⟨?_, hz i⟩
      rw [hFeq]
      exact ⟨extremePoints_subset (hz i), hpos_eq i (Finset.mem_filter.mp hi).2⟩
    · exact convexHull_min Set.inter_subset_left hFconv
  have hFfin : (F ∩ K.extremePoints ℝ).Finite := hP.extremePoints_finite.subset Set.inter_subset_right
  have hFpoly : IsPolytope F := ⟨hFfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hF_eq_conv⟩
  have hFext : F.extremePoints ℝ = F ∩ K.extremePoints ℝ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hsub := extremePoints_convexHull_subset (𝕜 := ℝ) (A := F ∩ K.extremePoints ℝ)
      rw [← hF_eq_conv] at hsub
      exact hsub hx
    · rintro x ⟨hxF, hxV⟩
      exact ⟨hxF, fun a ha b hb hseg => hxV.2 (hFK ha) (hFK hb) hseg⟩
  exact ⟨hF_eq_conv, hFpoly, hFext⟩

private lemma exposedFace_trans {d : ℕ} {K F G : Set (Fin d → ℝ)}
    (hP : IsPolytope K) (hF : IsExposedFace K F) (hG : IsExposedFace F G) :
    IsExposedFace K G := by
  have hFprop := exposedFace_convexHull_extremePoints hP hF
  rcases hF with ⟨hFK, _, u, h, hle, hFeq⟩
  rcases hG with ⟨hGF, hGne, w, c, hwle, hGeq⟩
  let V := hP.extremePoints_finite.toFinset
  let V_out := V.filter fun v => v ∉ F
  have hlt_out : ∀ v ∈ V_out, u v < h := by
    intro v hv
    have hvV : v ∈ K.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_filter.mp hv).1
    have hvK : v ∈ K := extremePoints_subset hvV
    have hvnotF : v ∉ F := (Finset.mem_filter.mp hv).2
    refine lt_of_le_of_ne (hle v hvK) fun heq => hvnotF ?_
    rw [hFeq]; exact ⟨hvK, heq⟩
  -- Pick `M > 0` such that `M * (h - u v) > w v - c` for all `v ∈ V_out`
  let M : ℝ := 1 + ∑ v ∈ V_out, (|w v - c| + 1) / (h - u v)
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ v ∈ V_out, (|w v - c| + 1) / (h - u v) :=
      Finset.sum_nonneg fun v hv => div_nonneg (by positivity) (sub_pos.mpr (hlt_out v hv)).le
    linarith
  have hM_gt : ∀ v ∈ V_out, w v - c < M * (h - u v) := by
    intro v hv
    have hpos : 0 < h - u v := sub_pos.mpr (hlt_out v hv)
    have hterm : (|w v - c| + 1) / (h - u v) ≤ ∑ v' ∈ V_out, (|w v' - c| + 1) / (h - u v') :=
      Finset.single_le_sum (f := fun v' => (|w v' - c| + 1) / (h - u v'))
        (fun v' hv' => div_nonneg (by positivity) (sub_pos.mpr (hlt_out v' hv')).le) hv
    have hMge : (|w v - c| + 1) / (h - u v) < M := by linarith
    have hmul := mul_lt_mul_of_pos_right hMge hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith [le_abs_self (w v - c)]
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := M • u + w
  let t : ℝ := M * h + c
  have hℓ_v : ∀ v ∈ K.extremePoints ℝ, ℓ v ≤ t ∧ (ℓ v = t ↔ v ∈ G) := by
    intro v hv
    by_cases hvF : v ∈ F
    · have huv : u v = h := by rw [hFeq] at hvF; exact hvF.2
      have hwv : w v ≤ c := hwle v hvF
      have hℓeq : ℓ v = M * h + w v := by simp [ℓ, huv]
      refine ⟨by linarith, ?_⟩
      rw [hGeq]
      constructor
      · intro heq; exact ⟨hvF, by linarith⟩
      · rintro ⟨_, hw⟩; linarith
    · have hv_out : v ∈ V_out := Finset.mem_filter.mpr ⟨hP.extremePoints_finite.mem_toFinset.mpr hv, hvF⟩
      have hlt : ℓ v < t := by
        have := hM_gt v hv_out
        simp only [ℓ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      exact ⟨hlt.le, ⟨fun heq => absurd heq hlt.ne, fun hvG => absurd (hGF hvG) hvF⟩⟩
  have hℓ_K : ∀ z ∈ K, ℓ z ≤ t := by
    intro z hz
    rw [← hP.convexHull_extremePoints] at hz
    obtain ⟨ι, _, α, p, hα0, hα1, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    rw [map_sum]
    calc ∑ i, ℓ (α i • p i) = ∑ i, α i * ℓ (p i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i, α i * t := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hℓ_v _ (hp i)).1 (hα0 i)
      _ = t := by rw [← Finset.sum_mul, hα1, one_mul]
  refine ⟨hGF.trans hFK, hGne, ℓ, t, hℓ_K, ?_⟩
  apply Set.Subset.antisymm
  · intro z hz
    have hzF : z ∈ F := hGF hz
    have huz : u z = h := by rw [hFeq] at hzF; exact hzF.2
    have hwz : w z = c := by rw [hGeq] at hz; exact hz.2
    exact ⟨hFK hzF, by simp [ℓ, t, huz, hwz]⟩
  · rintro z ⟨hzK, hℓz⟩
    rw [← hP.convexHull_extremePoints] at hzK
    obtain ⟨ι, _, α, p, hα0, hα1, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hzK
    have hGconv : Convex ℝ G := by
      rw [hGeq]
      intro x hx y hy a b ha hb hab
      refine ⟨hFprop.2.1.convex hx.1 hy.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2, ← add_mul, hab, one_mul]
    let S_pos := Finset.univ.filter fun i => 0 < α i
    have hSsum : ∑ i ∈ S_pos, α i = 1 := by
      rw [← hα1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have : α i ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
      exact le_antisymm this (hα0 i)
    have hSz : ∑ i ∈ S_pos, α i • p i = ∑ i, α i • p i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have : α i ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
      rw [le_antisymm this (hα0 i), zero_smul]
    rw [← hSz]
    refine hGconv.sum_mem (fun i _ => hα0 i) hSsum fun i hi => ?_
    refine (hℓ_v _ (hp i)).2.mp ?_
    by_contra hne
    have hlt : ℓ (p i) < t := lt_of_le_of_ne (hℓ_v _ (hp i)).1 hne
    have hsum_lt : ∑ j, α j * ℓ (p j) < ∑ j, α j * t :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hℓ_v _ (hp j)).1 (hα0 j))
        ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (Finset.mem_filter.mp hi).2⟩
    have h1 : ℓ (∑ j, α j • p j) = ∑ j, α j * ℓ (p j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have h2 : ∑ j, α j * t = t := by rw [← Finset.sum_mul, hα1, one_mul]
    linarith

private lemma exposedFace_inter {d : ℕ} {K F₁ F₂ : Set (Fin d → ℝ)}
    (h₁ : IsExposedFace K F₁) (h₂ : IsExposedFace K F₂) (hne : (F₁ ∩ F₂).Nonempty) :
    IsExposedFace K (F₁ ∩ F₂) := by
  rcases h₁ with ⟨h1K, _, u₁, h₁, hle₁, hEq₁⟩
  rcases h₂ with ⟨_, _, u₂, h₂, hle₂, hEq₂⟩
  refine ⟨Set.inter_subset_left.trans h1K, hne, u₁ + u₂, h₁ + h₂,
    fun z hz => add_le_add (hle₁ z hz) (hle₂ z hz), ?_⟩
  ext z
  rw [Set.mem_inter_iff, hEq₁, hEq₂]
  simp only [Set.mem_ofPred_eq, LinearMap.add_apply]
  constructor
  · rintro ⟨⟨hzK, hz1⟩, ⟨_, hz2⟩⟩; exact ⟨hzK, by linarith⟩
  · rintro ⟨hzK, hz12⟩
    have h1 := hle₁ z hzK
    have h2 := hle₂ z hzK
    exact ⟨⟨hzK, by linarith⟩, ⟨hzK, by linarith⟩⟩

private lemma exposedFace_self {d : ℕ} {K : Set (Fin d → ℝ)} (hne : K.Nonempty) :
    IsExposedFace K K :=
  ⟨Set.Subset.rfl, hne, 0, 0, fun _ _ => le_rfl, by ext z; simp⟩

private lemma singleton_extremePoint_isExposedFace {d : ℕ} {K : Set (Fin d → ℝ)}
    (hP : IsPolytope K) {w : Fin d → ℝ} (hw : w ∈ K.extremePoints ℝ) :
    IsExposedFace K {w} := by
  let V := hP.extremePoints_finite.toFinset
  let V' := V.erase w
  by_cases hV' : V' = ∅
  · have hKeq : K = {w} := by
      rw [← hP.convexHull_extremePoints]
      have hVeq : K.extremePoints ℝ = {w} := by
        ext x; constructor
        · intro hx
          by_contra hne
          have : x ∈ V' := Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hx⟩
          rw [hV'] at this; exact Finset.notMem_empty _ this
        · rintro rfl; exact hw
      rw [hVeq, convexHull_singleton]
    rw [hKeq]; exact exposedFace_self (Set.singleton_nonempty w)
  · have hCcomp : IsCompact (convexHull ℝ (V' : Set (Fin d → ℝ))) :=
      V'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hw_not : w ∉ convexHull ℝ (V' : Set (Fin d → ℝ)) := by
      intro hmem
      obtain ⟨ι, _, α, p, hα0, hα1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
      -- Show w cannot be convex combination of points in K \ {w}
      have hne_w : ∀ i, p i ≠ w := fun i => (Finset.mem_erase.mp (hp i)).1
      have hpK : ∀ i, p i ∈ K := fun i =>
        extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_erase.mp (hp i)).2)
      -- Pick an i₀ with 0 < α i₀
      have hpos : ∃ i, 0 < α i := by
        by_contra hall; push Not at hall
        have : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hα0 i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hpos
      by_cases h1 : α i₀ = 1
      · have hrest : ∀ i, i ≠ i₀ → α i = 0 := by
          intro i hi
          have hle : α i₀ + α i ≤ ∑ j, α j := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := Finset.univ)
              (Finset.subset_univ _) (fun j _ _ => hα0 j)
            rwa [Finset.sum_pair hi.symm] at this
          linarith [hα0 i]
        have : w = p i₀ := by
          rw [← hsum]
          calc ∑ i, α i • p i = α i₀ • p i₀ :=
                Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi, zero_smul])
                  (fun h => absurd (Finset.mem_univ i₀) h)
            _ = p i₀ := by rw [h1, one_smul]
        exact hne_w i₀ this.symm
      · have hlt1 : α i₀ < 1 := lt_of_le_of_ne
          (by calc α i₀ ≤ ∑ i, α i := Finset.single_le_sum (fun i _ => hα0 i) (Finset.mem_univ i₀)
                _ = 1 := hα1) h1
        have h1m : 0 < 1 - α i₀ := sub_pos.mpr hlt1
        let y := (1 - α i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, α i • p i
        have hyK : y ∈ K := by
          have hsum_er : ∑ i ∈ Finset.univ.erase i₀, (1 - α i₀)⁻¹ * α i = 1 := by
            rw [← Finset.mul_sum]
            have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀)
            rw [show ∑ i ∈ Finset.univ.erase i₀, α i = 1 - α i₀ by linarith, inv_mul_cancel₀ h1m.ne']
          have hyeq : y = ∑ i ∈ Finset.univ.erase i₀, ((1 - α i₀)⁻¹ * α i) • p i := by
            dsimp [y]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
          rw [hyeq]
          exact hP.convex.sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hα0 i)) hsum_er
            fun i _ => hpK i
        have hseg : w ∈ openSegment ℝ (p i₀) y := by
          refine ⟨α i₀, 1 - α i₀, hi₀, h1m, by ring, ?_⟩
          have hadd := Finset.add_sum_erase Finset.univ (fun i => α i • p i) (Finset.mem_univ i₀)
          dsimp [y]
          rw [← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, hadd, hsum]
        exact hne_w i₀ (hw.2 (hpK i₀) hyK hseg)
    obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (V' : Set (Fin d → ℝ))) hCcomp.isClosed hw_not
    -- f w < u < f z for all z ∈ conv V', so (-f) attains strict max at w!
    let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (-f).toLinearMap
    have hlt_v : ∀ v ∈ K.extremePoints ℝ, v ≠ w → ℓ v < ℓ w := by
      intro v hv hvw
      have hv' : v ∈ convexHull ℝ (V' : Set (Fin d → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨hvw, hP.extremePoints_finite.mem_toFinset.mpr hv⟩))
      have := hgt v hv'
      change -f v < -f w
      linarith
    have hle_K : ∀ z ∈ K, ℓ z ≤ ℓ w := by
      intro z hz
      rw [← hP.convexHull_extremePoints] at hz
      obtain ⟨ι, _, α, p, hα0, hα1, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
      rw [map_sum]
      calc ∑ i, ℓ (α i • p i) = ∑ i, α i * ℓ (p i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        _ ≤ ∑ i, α i * ℓ w := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (if h : p i = w then h ▸ le_rfl else (hlt_v _ (hp i) h).le) (hα0 i)
        _ = ℓ w := by rw [← Finset.sum_mul, hα1, one_mul]
    refine ⟨Set.singleton_subset_iff.mpr (extremePoints_subset hw), Set.singleton_nonempty w,
      ℓ, ℓ w, hle_K, ?_⟩
    ext z; constructor
    · rintro rfl; exact ⟨extremePoints_subset hw, rfl⟩
    · rintro ⟨hzK, hℓz⟩
      rw [← hP.convexHull_extremePoints] at hzK
      obtain ⟨ι, _, α, p, hα0, hα1, hp, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hzK
      have hall : ∀ i, 0 < α i → p i = w := by
        intro i hi
        by_contra hne
        have hlti := hlt_v _ (hp i) hne
        have hsum_lt : ∑ j, α j * ℓ (p j) < ∑ j, α j * ℓ w :=
          Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
            (if h : p j = w then h ▸ le_rfl else (hlt_v _ (hp j) h).le) (hα0 j))
            ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlti hi⟩
        have h1 : ℓ (∑ j, α j • p j) = ∑ j, α j * ℓ (p j) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        have h2 : ∑ j, α j * ℓ w = ℓ w := by rw [← Finset.sum_mul, hα1, one_mul]
        linarith
      have heq : ∑ i, α i • p i = ∑ i, α i • w := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : 0 < α i
        · rw [hall i hi]
        · have h0 : α i = 0 := le_antisymm (not_lt.mp hi) (hα0 i)
          rw [h0, zero_smul, zero_smul]
      rw [heq, ← Finset.sum_smul, hα1, one_smul]
      rfl

private lemma exposedFace_tilting_facet {d : ℕ} {B G : Set (Fin d → ℝ)}
    (hP : IsPolytope B) (hG : IsExposedFace B G) (hGne : G ≠ B) :
    ∃ F : Set (Fin d → ℝ), IsExposedFace B F ∧ G ⊆ F ∧ faceDim F + 1 = faceDim B := by
  let V := hP.extremePoints_finite.toFinset
  let allProper : Finset (Finset (Fin d → ℝ)) :=
    V.powerset.filter fun S => IsExposedFace B (convexHull ℝ (S : Set (Fin d → ℝ))) ∧
      convexHull ℝ (S : Set (Fin d → ℝ)) ≠ B ∧ G ⊆ convexHull ℝ (S : Set (Fin d → ℝ))
  have hGprop := exposedFace_convexHull_extremePoints hP hG
  let SG : Finset (Fin d → ℝ) := V.filter fun v => v ∈ G
  have hSG_eq : (SG : Set (Fin d → ℝ)) = G ∩ B.extremePoints ℝ := by
    ext x; simp [SG, V, and_comm]
  have hSG_mem : SG ∈ allProper := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_, ?_⟩
    · rw [hSG_eq, ← hGprop.1]; exact hG
    · rw [hSG_eq, ← hGprop.1]; exact hGne
    · rw [hSG_eq, ← hGprop.1]
  -- Pick `SF ∈ allProper` maximizing `SF.card`
  obtain ⟨SF, hSF_mem, hSF_max⟩ := Finset.exists_max_image allProper Finset.card ⟨SG, hSG_mem⟩
  let F : Set (Fin d → ℝ) := convexHull ℝ (SF : Set (Fin d → ℝ))
  have hSF_sub : SF ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hSF_mem).1
  have hF : IsExposedFace B F := (Finset.mem_filter.mp hSF_mem).2.1
  have hFne : F ≠ B := (Finset.mem_filter.mp hSF_mem).2.2.1
  have hGF : G ⊆ F := (Finset.mem_filter.mp hSF_mem).2.2.2
  have hFprop := exposedFace_convexHull_extremePoints hP hF
  refine ⟨F, hF, hGF, ?_⟩
  -- Show `faceDim F + 1 = faceDim B`
  have hdim_le : faceDim F ≤ faceDim B :=
    Submodule.finrank_mono (vectorSpan_mono ℝ hF.1)
  have hdim_lt : faceDim F < faceDim B := by
    rcases eq_or_lt_of_le hdim_le with heq | hlt
    · exfalso
      -- If `vectorSpan F = vectorSpan B`, then the supporting functional `u` of `F` is constant on `B`!
      have hspan_eq : vectorSpan ℝ F = vectorSpan ℝ B :=
        Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hF.1) heq
      rcases hF with ⟨hFB, ⟨f₀, hf₀⟩, u, h, hle, hFeq⟩
      have hFeqB : F = B := by
        apply Set.Subset.antisymm hFB
        intro z hz
        rw [hFeq]; refine ⟨hz, ?_⟩
        have hmem : z - f₀ ∈ vectorSpan ℝ F := by
          rw [hspan_eq]; exact vsub_mem_vectorSpan ℝ hz (hFB hf₀)
        -- `u` vanishes on `vectorSpan ℝ F`
        have hu0 : ∀ v ∈ vectorSpan ℝ F, u v = 0 := by
          intro v hv
          refine Submodule.span_induction ?_ (map_zero u) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
            (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hv
          rintro _ ⟨a, ha, b, hb, rfl⟩
          dsimp only
          rw [vsub_eq_sub, map_sub]
          have ha' : u a = h := by rw [hFeq] at ha; exact ha.2
          have hb' : u b = h := by rw [hFeq] at hb; exact hb.2
          linarith
        have h1 := hu0 (z - f₀) hmem
        rw [map_sub] at h1
        have hf0_u : u f₀ = h := by rw [hFeq] at hf₀; exact hf₀.2
        linarith
      exact hFne hFeqB
    · exact hlt
  by_contra hne_dim
  have hlt2 : faceDim F + 1 < faceDim B := by omega
  -- Tilt the supporting functional `u` of `F` to strictly enlarge `F`!
  rcases hF with ⟨hFB, ⟨f₀, hf₀⟩, u, h, hle, hFeq⟩
  let EB := vectorSpan ℝ B
  let L := vectorSpan ℝ F
  have hL_le_EB : L ≤ EB := vectorSpan_mono ℝ hFB
  have hu_L : ∀ v ∈ L, u v = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (map_zero u)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hv
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [vsub_eq_sub, map_sub]
    have ha' : u a = h := by rw [hFeq] at ha; exact ha.2
    have hb' : u b = h := by rw [hFeq] at hb; exact hb.2
    linarith
  let uEB : EB →ₗ[ℝ] ℝ := u.comp EB.subtype
  have hker_dim : Module.finrank ℝ (LinearMap.ker uEB) + 1 ≥ Module.finrank ℝ EB := by
    have hrn := LinearMap.finrank_range_add_finrank_ker uEB
    have hr_le : Module.finrank ℝ (LinearMap.range uEB) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range uEB)
    omega
  -- `L` embeds into `ker uEB` with strictly smaller finrank, so pick `p ∈ EB` with `u p = 0` and `p ∉ L`
  have hex_p : ∃ p ∈ EB, u p = 0 ∧ p ∉ L := by
    by_contra hall
    push Not at hall
    have hker_le : Submodule.map EB.subtype (LinearMap.ker uEB) ≤ L := by
      rintro x ⟨⟨y, hyEB⟩, hyker, rfl⟩
      exact hall y hyEB hyker
    have h1 := Submodule.finrank_mono hker_le
    have h2 : Module.finrank ℝ (Submodule.map EB.subtype (LinearMap.ker uEB)) =
        Module.finrank ℝ (LinearMap.ker uEB) :=
      Submodule.finrank_map_subtype_eq EB (LinearMap.ker uEB)
    have hEB_eq : Module.finrank ℝ EB = faceDim B := rfl
    have hL_eq : Module.finrank ℝ L = faceDim F := rfl
    omega
  obtain ⟨p, hpEB, hup, hpnotL⟩ := hex_p
  -- Find a linear functional `w : (Fin d → ℝ) →ₗ[ℝ] ℝ` vanishing on `L` with `w p ≠ 0`
  obtain ⟨w_raw, c_sep, hw_raw_lt, hw_raw_gt⟩ := geometric_hahn_banach_point_closed (E := Fin d → ℝ)
    L.convex L.isClosed_of_finiteDimensional hpnotL
  have hw_L : ∀ v ∈ L, w_raw v = 0 := by
    intro v hv
    by_contra hne0
    let c : ℝ := (c_sep - 1) / w_raw v
    have hcv : c • v ∈ L := L.smul_mem c hv
    have hgt := hw_raw_gt (c • v) hcv
    rw [map_smul, smul_eq_mul] at hgt
    have : c * w_raw v = c_sep - 1 := div_mul_cancel₀ _ hne0
    linarith
  have hwp_ne : w_raw p ≠ 0 := by
    have h0 := hw_raw_gt 0 L.zero_mem
    rw [map_zero] at h0
    linarith
  -- Ensure `∃ v ∈ V \ F, w (v - f₀) > 0` by flipping sign of `w_raw` if needed
  have hex_v_ne : ∃ v ∈ V, v ∉ F ∧ w_raw (v - f₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have hall_V : ∀ v ∈ V, w_raw (v - f₀) = 0 := by
      intro v hv
      by_cases hvF : v ∈ F
      · exact hw_L (v - f₀) (vsub_mem_vectorSpan ℝ hvF hf₀)
      · exact hall v hv hvF
    -- Then `w_raw` vanishes on `EB = vectorSpan ℝ B`, contradicting `w_raw p ≠ 0`!
    have hw_EB : ∀ x ∈ EB, w_raw x = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ (map_zero w_raw)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hx
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hconv_zero : ∀ z ∈ B, w_raw (z - f₀) = 0 := by
        intro z hz
        rw [← hP.convexHull_extremePoints] at hz
        obtain ⟨ι, _, α, q, hα0, hα1, hq, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
        have hsub_eq : (∑ i, α i • q i) - f₀ = ∑ i, α i • (q i - f₀) := by
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα1, one_smul]
        rw [hsub_eq, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hall_V (q i) (hP.extremePoints_finite.mem_toFinset.mpr (hq i)), smul_zero]
      have ha0 := hconv_zero a ha
      have hb0 := hconv_zero b hb
      dsimp only
      rw [vsub_eq_sub, show a - b = (a - f₀) - (b - f₀) by abel, map_sub, ha0, hb0, sub_self]
    exact hwp_ne (hw_EB p hpEB)
  obtain ⟨v_wit, hv_witV, hv_witnotF, hv_wit_ne⟩ := hex_v_ne
  let w : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    if 0 < w_raw (v_wit - f₀) then w_raw.toLinearMap else (-w_raw).toLinearMap
  have hw_L' : ∀ v ∈ L, w v = 0 := by
    intro v hv; dsimp [w]; split_ifs
    · exact hw_L v hv
    · change -w_raw v = 0; rw [hw_L v hv, neg_zero]
  have hwp_ne' : w p ≠ 0 := by
    dsimp [w]; split_ifs
    · exact hwp_ne
    · change -w_raw p ≠ 0; exact neg_ne_zero.mpr hwp_ne
  have hv_wit_pos : 0 < w (v_wit - f₀) := by
    dsimp [w]; split_ifs with hpos
    · exact hpos
    · change 0 < -w_raw (v_wit - f₀)
      have := lt_of_le_of_ne (not_lt.mp hpos) hv_wit_ne
      linarith
  let P_pos : Finset (Fin d → ℝ) := V.filter fun v => v ∉ F ∧ 0 < w (v - f₀)
  have hP_pos_ne : P_pos.Nonempty := ⟨v_wit, Finset.mem_filter.mpr ⟨hv_witV, hv_witnotF, hv_wit_pos⟩⟩
  let ratio : (Fin d → ℝ) → ℝ := fun v => (h - u v) / w (v - f₀)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image P_pos ratio hP_pos_ne
  have hv₀V : v₀ ∈ B.extremePoints ℝ :=
    hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_filter.mp hv₀_mem).1
  have hv₀notF : v₀ ∉ F := (Finset.mem_filter.mp hv₀_mem).2.1
  have hv₀wpos : 0 < w (v₀ - f₀) := (Finset.mem_filter.mp hv₀_mem).2.2
  have hv₀ult : u v₀ < h := lt_of_le_of_ne (hle v₀ (extremePoints_subset hv₀V)) fun heq =>
    hv₀notF (by rw [hFeq]; exact ⟨extremePoints_subset hv₀V, heq⟩)
  let t₀ : ℝ := ratio v₀
  have ht₀_pos : 0 < t₀ := div_pos (sub_pos.mpr hv₀ult) hv₀wpos
  let u' : (Fin d → ℝ) →ₗ[ℝ] ℝ := u + t₀ • w
  let h' : ℝ := h + t₀ * w f₀
  have hu'_v : ∀ v ∈ B.extremePoints ℝ, u' v ≤ h' := by
    intro v hv
    by_cases hvF : v ∈ F
    · have huv : u v = h := by rw [hFeq] at hvF; exact hvF.2
      have hwv : w (v - f₀) = 0 := hw_L' (v - f₀) (vsub_mem_vectorSpan ℝ hvF hf₀)
      rw [map_sub] at hwv
      simp only [u', h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
    · by_cases hwpos : 0 < w (v - f₀)
      · have hvP : v ∈ P_pos := Finset.mem_filter.mpr
          ⟨hP.extremePoints_finite.mem_toFinset.mpr hv, hvF, hwpos⟩
        have hmin : t₀ ≤ (h - u v) / w (v - f₀) := hv₀_min v hvP
        have hmul : t₀ * w (v - f₀) ≤ h - u v := (le_div_iff₀ hwpos).mp hmin
        rw [map_sub] at hmul
        simp only [u', h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      · have hwle : w (v - f₀) ≤ 0 := not_lt.mp hwpos
        rw [map_sub] at hwle
        have huv : u v ≤ h := hle v (extremePoints_subset hv)
        simp only [u', h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        nlinarith
  have hu'_B : ∀ z ∈ B, u' z ≤ h' := by
    intro z hz
    rw [← hP.convexHull_extremePoints] at hz
    obtain ⟨ι, _, α, q, hα0, hα1, hq, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    rw [map_sum]
    calc ∑ i, u' (α i • q i) = ∑ i, α i * u' (q i) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i, α i * h' := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu'_v _ (hq i)) (hα0 i)
      _ = h' := by rw [← Finset.sum_mul, hα1, one_mul]
  let F' : Set (Fin d → ℝ) := {z ∈ B | u' z = h'}
  have hF_sub_F' : F ⊆ F' := by
    intro z hz
    have huz : u z = h := by rw [hFeq] at hz; exact hz.2
    have hwz : w (z - f₀) = 0 := hw_L' (z - f₀) (vsub_mem_vectorSpan ℝ hz hf₀)
    rw [map_sub] at hwz
    exact ⟨hFB hz, by simp only [u', h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; nlinarith⟩
  have hv₀_mem_F' : v₀ ∈ F' := by
    refine ⟨extremePoints_subset hv₀V, ?_⟩
    have hmul : t₀ * w (v₀ - f₀) = h - u v₀ := div_mul_cancel₀ _ hv₀wpos.ne'
    rw [map_sub] at hmul
    simp only [u', h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hF'_exp : IsExposedFace B F' := ⟨fun _ hz => hz.1, ⟨f₀, hF_sub_F' hf₀⟩, u', h', hu'_B, rfl⟩
  have hF'_ne_B : F' ≠ B := by
    intro heq
    -- Then `u'` is constant on `B`, hence vanishes on `EB`, so `u' p = 0`, contradiction!
    have hu'_EB : ∀ x ∈ EB, u' x = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ (map_zero u')
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hx
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : u' a = h' := (heq ▸ ha : a ∈ F').2
      have hb' : u' b = h' := (heq ▸ hb : b ∈ F').2
      dsimp only
      rw [vsub_eq_sub, map_sub]; linarith
    have hp0 := hu'_EB p hpEB
    simp only [u', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hup, zero_add] at hp0
    rcases mul_eq_zero.mp hp0 with h0 | h0
    · exact ht₀_pos.ne' h0
    · exact hwp_ne' h0
  have hF'prop := exposedFace_convexHull_extremePoints hP hF'_exp
  let SF'_set : Finset (Fin d → ℝ) := V.filter fun v => v ∈ F'
  have hSF'_coe : (SF'_set : Set (Fin d → ℝ)) = F' ∩ B.extremePoints ℝ := by
    ext x; simp [SF'_set, V, and_comm]
  have hSF'_mem : SF'_set ∈ allProper := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_, ?_⟩
    · rw [hSF'_coe, ← hF'prop.1]; exact hF'_exp
    · rw [hSF'_coe, ← hF'prop.1]; exact hF'_ne_B
    · rw [hSF'_coe, ← hF'prop.1]; exact hGF.trans hF_sub_F'
  have hSF_ssub : SF ⊂ SF'_set := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro v hv
      have hvV : v ∈ V := hSF_sub hv
      have hvF : v ∈ F := subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
      exact Finset.mem_filter.mpr ⟨hvV, hF_sub_F' hvF⟩
    · intro heq
      have hv₀_in : v₀ ∈ SF'_set := Finset.mem_filter.mpr
        ⟨hP.extremePoints_finite.mem_toFinset.mpr hv₀V, hv₀_mem_F'⟩
      rw [← heq] at hv₀_in
      exact hv₀notF (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀_in))
  have hlt_card : SF.card < SF'_set.card := Finset.card_lt_card hSF_ssub
  have hle_card : SF'_set.card ≤ SF.card := hSF_max SF'_set hSF'_mem
  omega

private lemma linear_strict_lt_of_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {u : (Fin d → ℝ) →ₗ[ℝ] ℝ} {h : ℝ} (hu : u ≠ 0) (hle : ∀ z ∈ K, u z ≤ h)
    {p : Fin d → ℝ} (hp : p ∈ interior K) : u p < h := by
  have hex : ∃ v : Fin d → ℝ, u v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  have hvne : v ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let w := if 0 < u v then v else -v
  have hwu : 0 < u w := by
    dsimp [w]; split_ifs with hpos
    · exact hpos
    · rw [map_neg]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hv]
  have hwne : w ≠ 0 := fun h0 => hwu.ne' (by rw [h0, map_zero])
  let ε := r / (2 * ‖w‖)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hwne))
  have hmem : p + ε • w ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖w‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hwne]
    rw [this]; exact half_lt_self hr
  have h1 := hle _ hmem
  rw [map_add, map_smul, smul_eq_mul] at h1
  nlinarith

private lemma faceDim_of_isConvexBody {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    faceDim K = d := by
  unfold faceDim
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have htop : vectorSpan ℝ K = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    · let ε := r / (2 * ‖v‖)
      have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))
      have hmem : p + ε • v ∈ K := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        have : ε * ‖v‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hv]
        rw [this]; exact half_lt_self hr
      have hsub : ε • v ∈ vectorSpan ℝ K := by
        have := vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
        simpa [vsub_eq_sub] using this
      have := (vectorSpan ℝ K).smul_mem ε⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- H-representation and facet-normal illumination characterization for a full-dimensional polytope. -/
private lemma exists_facet_normals_polytope {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hP : IsPolytope K) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ι → ℝ),
      (∀ i, a i ≠ 0) ∧
      (∀ i, ∀ z ∈ K, a i z ≤ h i) ∧
      (∀ i, IsExposedFace K {z ∈ K | a i z = h i} ∧ faceDim {z ∈ K | a i z = h i} = d - 1) ∧
      (K = {z | ∀ i, a i z ≤ h i}) ∧
      (interior K = {z | ∀ i, a i z < h i}) ∧
      (∀ v ∈ frontier K, ∀ u : Fin d → ℝ,
        Illuminates K u v ↔ ∀ i, a i v = h i → a i u < 0) := by
  let V := hP.extremePoints_finite.toFinset
  let facets : Finset (Finset (Fin d → ℝ)) :=
    V.powerset.filter fun S =>
      IsExposedFace K (convexHull ℝ (S : Set (Fin d → ℝ))) ∧
      faceDim (convexHull ℝ (S : Set (Fin d → ℝ))) = d - 1
  have hfacet_supp : ∀ F : facets,
      ∃ (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ℝ),
        u ≠ 0 ∧ (∀ z ∈ K, u z ≤ h) ∧ convexHull ℝ (F.1 : Set (Fin d → ℝ)) = {z ∈ K | u z = h} := by
    intro F
    have hFexp := (Finset.mem_filter.mp F.2).2.1
    have hFdim := (Finset.mem_filter.mp F.2).2.2
    rcases hFexp with ⟨_, hFne, u, h, hle, hEq⟩
    refine ⟨u, h, ?_, hle, hEq⟩
    intro hu0
    have hKeq : convexHull ℝ (F.1 : Set (Fin d → ℝ)) = K := by
      rw [hEq]; ext z; simp only [Set.mem_ofPred_eq, hu0, LinearMap.zero_apply, and_iff_left_iff_imp]
      intro _
      obtain ⟨w, hw⟩ := hFne
      rw [hEq] at hw; simp only [Set.mem_ofPred_eq, hu0, LinearMap.zero_apply] at hw
      exact hw.2
    have := faceDim_of_isConvexBody hK
    rw [hKeq, this] at hFdim
    omega
  choose a h ha_ne ha_le ha_eq using hfacet_supp
  have hK_eq : K = {z | ∀ i : facets, a i z ≤ h i} := by
    apply Set.Subset.antisymm
    · intro z hz i; exact ha_le i z hz
    · intro p hp
      by_contra hpnotK
      obtain ⟨c, hc⟩ := hK.2.2
      let S_t : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • c + t • p ∈ K}
      have h0S : (0 : ℝ) ∈ S_t := ⟨le_rfl, zero_le_one, by simpa using interior_subset hc⟩
      have hSbdd : BddAbove S_t := ⟨1, fun _ ht => ht.2.1⟩
      let t₀ : ℝ := sSup S_t
      have ht₀_ge : 0 ≤ t₀ := le_csSup hSbdd h0S
      have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht => ht.2.1
      have hSclosed : IsClosed S_t := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_Ici
        have h2 : IsClosed {t : ℝ | t ≤ 1} := isClosed_Iic
        have h3 : IsClosed {t : ℝ | (1 - t) • c + t • p ∈ K} :=
          hK.isClosed.preimage (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
        exact h1.inter (h2.inter h3)
      have ht₀_mem : t₀ ∈ S_t := hSclosed.csSup_mem ⟨0, h0S⟩ hSbdd
      let b : Fin d → ℝ := (1 - t₀) • c + t₀ • p
      have hbK : b ∈ K := ht₀_mem.2.2
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le fun heq => by
        have : b = p := by dsimp [b]; rw [heq]; simp
        exact hpnotK (this ▸ hbK)
      have hb_not_int : b ∉ interior K := by
        intro hbint
        have hcont : Continuous fun t : ℝ => (1 - t) • c + t • p :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hopen : IsOpen ((fun t : ℝ => (1 - t) • c + t • p) ⁻¹' interior K) :=
          isOpen_interior.preimage hcont
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hbint
        let t₁ := min 1 (t₀ + ε / 2)
        have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
        have ht₁_S : t₁ ∈ S_t := by
          refine ⟨by linarith, min_le_left _ _, interior_subset (hball ?_)⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
          have : t₁ ≤ t₀ + ε / 2 := min_le_right _ _
          linarith
        exact ht₁_gt.not_ge (le_csSup hSbdd ht₁_S)
      -- Separate `b ∉ interior K` from `interior K`
      obtain ⟨f, hflt⟩ := geometric_hahn_banach_open_point hK.1.interior isOpen_interior hb_not_int
      have hcl : closure (interior K) = K := by
        apply Set.Subset.antisymm (hK.isClosed.closure_subset_iff.mpr interior_subset)
        intro z hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (1 / 2 : ℝ) (ε / (2 * (‖c - z‖ + 1)))
        have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨(1 - δ) • z + δ • c, ?_, ?_⟩
        · exact hK.1.openSegment_interior_closure_subset_interior hc (subset_closure hz)
            ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
        · rw [dist_eq_norm, show z - ((1 - δ) • z + δ • c) = (-δ) • (c - z) by
            rw [sub_smul, one_smul, neg_smul, smul_sub]; abel,
            norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
          calc δ * ‖c - z‖ ≤ (ε / (2 * (‖c - z‖ + 1))) * ‖c - z‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
            _ < (ε / (2 * (‖c - z‖ + 1))) * (‖c - z‖ + 1) := by gcongr; linarith
            _ = ε / 2 := by field_simp [show ‖c - z‖ + 1 ≠ 0 by positivity]
            _ < ε := half_lt_self hε
      have hfle : ∀ z ∈ K, f z ≤ f b := by
        intro z hz
        have hsub : interior K ⊆ {w | f w ≤ f b} := fun w hw => (hflt w hw).le
        exact ((isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hsub) (hcl.symm ▸ hz)
      let G : Set (Fin d → ℝ) := {z ∈ K | f z = f b}
      have hG : IsExposedFace K G := ⟨fun _ hz => hz.1, ⟨b, hbK, rfl⟩, f.toLinearMap, f b, hfle, rfl⟩
      have hGne : G ≠ K := by
        intro heq
        have hcG : c ∈ G := heq.symm ▸ interior_subset hc
        exact (hflt c hc).ne hcG.2
      obtain ⟨F, hFexp, hGF, hFdim⟩ := exposedFace_tilting_facet hP hG hGne
      have hFprop := exposedFace_convexHull_extremePoints hP hFexp
      let SF : Finset (Fin d → ℝ) := V.filter fun v => v ∈ F
      have hSF_coe : (SF : Set (Fin d → ℝ)) = F ∩ K.extremePoints ℝ := by
        ext x; simp [SF, V, and_comm]
      have hFdim' : faceDim F = d - 1 := by
        have := faceDim_of_isConvexBody hK; omega
      have hSF_mem : SF ∈ facets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩
        · rw [hSF_coe, ← hFprop.1]; exact hFexp
        · rw [hSF_coe, ← hFprop.1]; exact hFdim'
      let idx : facets := ⟨SF, hSF_mem⟩
      have hb_in_F : b ∈ F := hGF ⟨hbK, rfl⟩
      have hEq_idx : F = {z ∈ K | a idx z = h idx} := by
        rw [← ha_eq idx, hSF_coe, ← hFprop.1]
      have hab : a idx b = h idx := by rw [hEq_idx] at hb_in_F; exact hb_in_F.2
      have hac : a idx c < h idx := linear_strict_lt_of_mem_interior (ha_ne idx) (ha_le idx) hc
      have hap : a idx p ≤ h idx := hp idx
      have hab_lt : a idx b < h idx := by
        simp only [b, map_add, map_smul, smul_eq_mul]
        nlinarith
      linarith
  have hint_eq : interior K = {z | ∀ i : facets, a i z < h i} := by
    apply Set.Subset.antisymm
    · intro z hz i
      exact linear_strict_lt_of_mem_interior (ha_ne i) (ha_le i) hz
    · have hopen : IsOpen {z | ∀ i : facets, a i z < h i} := by
        rw [show {z | ∀ i : facets, a i z < h i} = ⋂ i : facets, {z | a i z < h i} by ext z; simp]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (a i).continuous_of_finiteDimensional continuous_const
      refine interior_maximal (fun z hz => ?_) hopen
      rw [hK_eq]
      exact fun i => (hz i).le
  refine ⟨facets, inferInstance, a, h, ha_ne, ha_le, fun i => ?_, hK_eq, hint_eq, ?_⟩
  · rw [← ha_eq i]
    exact (Finset.mem_filter.mp i.2).2
  · intro v hv u
    have hvK : v ∈ K := hK.frontier_subset hv
    constructor
    · rintro ⟨_, s, hs, hmem⟩ i hvi
      rw [hint_eq] at hmem
      have hi := hmem i
      rw [map_add, map_smul, smul_eq_mul, hvi] at hi
      nlinarith
    · intro hall
      have hex_act : ∃ i : facets, a i v = h i := by
        by_contra hnone; push Not at hnone
        have hv_int : v ∈ interior K := by
          rw [hint_eq]; intro i
          exact lt_of_le_of_ne (ha_le i v hvK) (hnone i)
        exact hv.2 hv_int
      obtain ⟨i₀, hi₀⟩ := hex_act
      have hu_ne : u ≠ 0 := by
        intro hu0; have := hall i₀ hi₀; rw [hu0, map_zero] at this; linarith
      -- Compute positive step `s > 0`
      have hex_s : ∃ s : ℝ, 0 < s ∧ ∀ i : facets, a i v < h i → a i v + s * a i u < h i := by
        let M : ℝ := 1 + ∑ i : facets, |a i u| / (if a i v < h i then h i - a i v else 1)
        have hM_pos : 0 < M := by
          have : 0 ≤ ∑ i : facets, |a i u| / (if a i v < h i then h i - a i v else 1) :=
            Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (by
              split_ifs with hlt
              · linarith
              · norm_num)
          linarith
        refine ⟨1 / (2 * M), by positivity, fun i hi => ?_⟩
        have hdiff : 0 < h i - a i v := sub_pos.mpr hi
        have hterm : |a i u| / (h i - a i v) ≤ M := by
          have h1 : |a i u| / (if a i v < h i then h i - a i v else 1) ≤
              ∑ j : facets, |a j u| / (if a j v < h j then h j - a j v else 1) :=
            Finset.single_le_sum (f := fun j : facets => |a j u| / (if a j v < h j then h j - a j v else 1))
              (fun j _ => div_nonneg (abs_nonneg _) (by
                split_ifs with hlt
                · linarith
                · norm_num)) (Finset.mem_univ i)
          simp only [hi, ↓reduceIte] at h1
          linarith
        have hmul : |a i u| ≤ M * (h i - a i v) := (div_le_iff₀ hdiff).mp hterm
        have hle1 : a i u ≤ M * (h i - a i v) := (le_abs_self _).trans hmul
        have h2 : (1 / (2 * M)) * a i u ≤ (1 / 2) * (h i - a i v) := by
          have := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ 1 / (2 * M) by positivity)
          calc (1 / (2 * M)) * a i u ≤ (1 / (2 * M)) * (M * (h i - a i v)) := this
            _ = (1 / 2) * (h i - a i v) := by field_simp [hM_pos.ne']
        linarith
      obtain ⟨s, hs, hs_inact⟩ := hex_s
      refine ⟨hu_ne, s, hs, ?_⟩
      rw [hint_eq]
      intro i
      rw [map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le (ha_le i v hvK) with heq | hlt
      · have := hall i heq
        nlinarith
      · exact hs_inact i hlt

/-! ### Section C: Cropped-Cube Illumination (Section 9) -/

private def binCorner {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ :=
  fun i => if b i then 1 else 0

private lemma binCorner_injective {d : ℕ} : Function.Injective (binCorner (d := d)) := by
  intro b₁ b₂ h
  ext i
  have hi := congr_fun h i
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [binCorner, hb1, hb2] at hi ⊢

private lemma binCorner_mem_unitCube {d : ℕ} (b : Fin d → Bool) : binCorner b ∈ unitCube d := by
  intro i; dsimp [binCorner]; split_ifs <;> simp

/-- **Section 9:** If `K ⊆ [0, 1]^d` (`d ≥ 3`) is a convex body containing `0` and every
binary corner of weight `≥ 2`, and `K ≠ [0, 1]^d`, then `I(K) ≤ 2^d - 1`. -/
private theorem croppedCube_illuminationNumber_le {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hKsub : K ⊆ unitCube d) (h0 : (0 : Fin d → ℝ) ∈ K)
    (hge2 : ∀ b : Fin d → Bool, 2 ≤ (Finset.univ.filter fun i => b i = true).card → binCorner b ∈ K)
    (hNotCube : K ≠ unitCube d) :
    illuminationNumber K ≤ 2 ^ d - 1 := by
  let I_miss : Finset (Fin d) := Finset.univ.filter fun i => Pi.single i (1 : ℝ) ∉ K
  have hI_miss_ne : I_miss.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    -- Then EVERY binary corner is in `K`, so `unitCube d ⊆ K`, contradicting `hNotCube`!
    have hall_corners : ∀ b : Fin d → Bool, binCorner b ∈ K := by
      intro b
      let S := Finset.univ.filter fun i => b i = true
      by_cases hS0 : S.card = 0
      · have hbeq : binCorner b = 0 := by
          ext i; simp only [binCorner, Pi.zero_apply]
          by_cases hbi : b i = true
          · have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
            have := Finset.card_pos.mpr ⟨i, this⟩; omega
          · simp [hbi]
        rw [hbeq]; exact h0
      · by_cases hS1 : S.card = 1
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
          have hbeq : binCorner b = Pi.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji
              have : j ∈ S := by rw [hi]; simp
              have hbj := (Finset.mem_filter.mp this).2
              simp [binCorner, hbj]
            · have : j ∉ S := by rw [hi]; simp [hji]
              have hbj : b j ≠ true := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
              simp [binCorner, hbj, Pi.single_eq_of_ne hji]
          rw [hbeq]
          by_contra hnot
          have : i ∈ I_miss := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · exact hge2 b (show 2 ≤ S.card by omega)
    have hcube_sub : unitCube d ⊆ K := by
      -- `unitCube d = conv {binCorner b}`
      have hconv_eq : unitCube d = convexHull ℝ ((Finset.univ.image (binCorner (d := d)) : Finset _) : Set _) := by
        have hP := unitCube_isPolytope d
        apply Set.Subset.antisymm
        · intro x hx
          let w : (Fin d → Bool) → ℝ := fun b => ∏ i : Fin d, if b i then x i else 1 - x i
          have hw_nn : ∀ b, 0 ≤ w b := fun b =>
            Finset.prod_nonneg fun i _ => by split_ifs; exact (hx i).1; linarith [(hx i).2]
          have hw_sum : ∑ b : Fin d → Bool, w b = 1 := by
            have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) => if t then x i else 1 - x i)
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
              Finset.prod_const_one] at h
            exact h.symm
          have hw_pt : ∑ b : Fin d → Bool, w b • binCorner b = x := by
            ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, binCorner]
            have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) =>
              (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1))
            have hL : (∏ i : Fin d, ∑ t : Bool,
                (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1)) = x j := by
              rw [Finset.prod_eq_single j]
              · simp
              · intro i _ hij; simp [hij]
              · intro h; exact absurd (Finset.mem_univ j) h
            rw [hL] at h; rw [h]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.prod_mul_distrib]; congr 1
            rw [Finset.prod_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [← hw_pt]
          exact (convex_convexHull ℝ _).sum_mem (fun b _ => hw_nn b) hw_sum fun b _ =>
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
        · exact convexHull_min (fun z hz => by
            rw [Finset.mem_coe, Finset.mem_image] at hz
            obtain ⟨b, _, rfl⟩ := hz; exact binCorner_mem_unitCube b) (unitCube_isConvexBody d).1
      rw [hconv_eq]
      refine convexHull_min ?_ hK.1
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨b, _, rfl⟩ := hz
      exact hall_corners b
    exact hNotCube (Set.Subset.antisymm hKsub hcube_sub)
  -- Retained corners `S_ret` and cropped cube `P'`
  let B_ret : Finset (Fin d → Bool) := Finset.univ.filter fun b => binCorner b ∈ K
  let S_ret : Finset (Fin d → ℝ) := B_ret.image binCorner
  let P' : Set (Fin d → ℝ) :=
    {z ∈ unitCube d | ∀ i ∈ I_miss, z i ≤ ∑ j ∈ Finset.univ.erase i, z j}
  have hP'_conv : Convex ℝ P' := by
    rintro x ⟨hxC, hxM⟩ y ⟨hyC, hyM⟩ a b ha hb hab
    refine ⟨(unitCube_isConvexBody d).1 hxC hyC ha hb hab, fun i hi => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hxM i hi, hyM i hi]
  have hP'_closed : IsClosed P' := by
    have h1 : IsClosed (unitCube d) := (unitCube_isConvexBody d).isClosed
    have h2 : IsClosed {z : Fin d → ℝ | ∀ i ∈ I_miss, z i ≤ ∑ j ∈ Finset.univ.erase i, z j} := by
      rw [show {z : Fin d → ℝ | ∀ i ∈ I_miss, z i ≤ ∑ j ∈ Finset.univ.erase i, z j} =
          ⋂ i ∈ I_miss, {z | z i ≤ ∑ j ∈ Finset.univ.erase i, z j} by ext z; simp]
      exact isClosed_biInter fun i _ =>
        isClosed_le (continuous_apply i) (by fun_prop)
    exact h1.inter h2
  have hP'_comp : IsCompact P' := (unitCube_isConvexBody d).2.1.of_isClosed_subset hP'_closed fun _ hz => hz.1
  -- Key lemma: every extreme point of `P'` lies in `convexHull ℝ S_ret`!
  have hP'_ext : P'.extremePoints ℝ ⊆ convexHull ℝ (S_ret : Set (Fin d → ℝ)) := by
    intro z hz
    have hzP' : z ∈ P' := hz.1
    by_cases htight : ∃ i ∈ I_miss, z i = ∑ j ∈ Finset.univ.erase i, z j
    · obtain ⟨i, _, hzi⟩ := htight
      -- Express `z = (1 - z i) • 0 + ∑_{j ≠ i} (z j) • (e_i + e_j)`!
      let e_pair : Fin d → (Fin d → ℝ) := fun j =>
        if j = i then 0 else Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)
      let w : Fin d → ℝ := fun j => if j = i then 1 - z i else z j
      have hw_nn : ∀ j, 0 ≤ w j := fun j => by
        dsimp [w]; split_ifs
        · linarith [(hzP'.1 i).2]
        · exact (hzP'.1 j).1
      have hw_sum : ∑ j : Fin d, w j = 1 := by
        rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
        have h1 : w i = 1 - z i := by simp [w]
        have h2 : ∑ j ∈ Finset.univ.erase i, w j = ∑ j ∈ Finset.univ.erase i, z j :=
          Finset.sum_congr rfl fun j hj => by simp [w, (Finset.mem_erase.mp hj).1]
        rw [h1, h2, ← hzi]; ring
      have hw_pt : ∑ j : Fin d, w j • e_pair j = z := by
        ext k
        rw [← Finset.add_sum_erase Finset.univ (fun j => w j • e_pair j) (Finset.mem_univ i)]
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        have h_i : w i * e_pair i k = 0 := by simp [e_pair]
        rw [h_i, zero_add]
        by_cases hki : k = i
        · subst hki
          have hterm : ∀ j ∈ Finset.univ.erase k, w j * e_pair j k = z j := by
            intro j hj
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            simp [w, e_pair, hjk]
          rw [Finset.sum_congr rfl hterm, ← hzi]
        · rw [Finset.sum_eq_single k]
          · simp [w, e_pair, hki]
          · intro j hj hjk
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [e_pair, hji, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne (Ne.symm hjk)]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) h
      have hpair_mem : ∀ j, e_pair j ∈ S_ret := by
        intro j
        by_cases hji : j = i
        · subst hji
          refine Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · convert h0 using 1; ext k; simp [binCorner]
          · ext k; simp [binCorner, e_pair]
        · let b : Fin d → Bool := fun k => decide (k = i ∨ k = j)
          have hcard : (Finset.univ.filter fun k => b k = true).card = 2 := by
            have heq : (Finset.univ.filter fun k => b k = true) = {i, j} := by
              ext k; simp [b]
            rw [heq, Finset.card_pair (Ne.symm hji)]
          have hb_eq : binCorner b = e_pair j := by
            ext k; dsimp [binCorner, b, e_pair]
            simp only [hji, ↓reduceIte, Pi.add_apply]
            by_cases hki : k = i
            · subst hki; simp [Pi.single_eq_of_ne (Ne.symm hji)]
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb_eq⟩
          exact hge2 b (by omega)
      rw [← hw_pt]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw_nn j) hw_sum fun j _ =>
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (hpair_mem j))
    · -- No cut is tight, so `z` must be a binary corner of `unitCube d` not in `I_miss`!
      push Not at htight
      have hstrict : ∀ i ∈ I_miss, z i < ∑ j ∈ Finset.univ.erase i, z j := fun i hi =>
        lt_of_le_of_ne (hzP'.2 i hi) (htight i hi)
      have hbin : ∀ k : Fin d, z k = 0 ∨ z k = 1 := by
        intro k
        by_contra hnot; push Not at hnot
        have h0k : 0 < z k := lt_of_le_of_ne (hzP'.1 k).1 (Ne.symm hnot.1)
        have h1k : z k < 1 := lt_of_le_of_ne (hzP'.1 k).2 hnot.2
        let gap : ℝ := I_miss.inf' hI_miss_ne fun i => (∑ j ∈ Finset.univ.erase i, z j) - z i
        have hgap : 0 < gap := (Finset.lt_inf'_iff hI_miss_ne).mpr fun i hi => sub_pos.mpr (hstrict i hi)
        let ε : ℝ := min (min (z k) (1 - z k)) (gap / 2)
        have hε : 0 < ε := lt_min (lt_min h0k (sub_pos.mpr h1k)) (half_pos hgap)
        have hε1 : ε ≤ z k := (min_le_left _ _).trans (min_le_left _ _)
        have hε2 : ε ≤ 1 - z k := (min_le_left _ _).trans (min_le_right _ _)
        have hε3 : ε ≤ gap / 2 := min_le_right _ _
        let y₁ := z + ε • Pi.single k (1 : ℝ)
        let y₂ := z - ε • Pi.single k (1 : ℝ)
        have hy₁ : y₁ ∈ P' := by
          refine ⟨fun j => ?_, fun i hi => ?_⟩
          · simp only [y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hjk : j = k
            · subst hjk; simp; exact ⟨by linarith, by linarith⟩
            · simp [Pi.single_eq_of_ne hjk]; exact hzP'.1 j
          · have hgi : gap ≤ (∑ j ∈ Finset.univ.erase i, z j) - z i := Finset.inf'_le _ hi
            by_cases hik : i = k
            · subst hik
              have hsum : ∑ j ∈ Finset.univ.erase i, y₁ j = ∑ j ∈ Finset.univ.erase i, z j :=
                Finset.sum_congr rfl fun j hj => by
                  simp [y₁, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
              rw [hsum]; simp only [y₁, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
              linarith
            · have hsum : ∑ j ∈ Finset.univ.erase i, y₁ j = (∑ j ∈ Finset.univ.erase i, z j) + ε := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
                  ← Finset.add_sum_erase (Finset.univ.erase i) z (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)]
                have hk' : y₁ k = z k + ε := by simp [y₁]
                have hrest : ∑ j ∈ (Finset.univ.erase i).erase k, y₁ j = ∑ j ∈ (Finset.univ.erase i).erase k, z j :=
                  Finset.sum_congr rfl fun j hj => by simp [y₁, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
                rw [hk', hrest]; ring
              have hi' : y₁ i = z i := by simp [y₁, Pi.single_eq_of_ne hik]
              rw [hsum, hi']; linarith
        have hy₂ : y₂ ∈ P' := by
          refine ⟨fun j => ?_, fun i hi => ?_⟩
          · simp only [y₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hjk : j = k
            · subst hjk; simp; exact ⟨by linarith, by linarith⟩
            · simp [Pi.single_eq_of_ne hjk]; exact hzP'.1 j
          · have hgi : gap ≤ (∑ j ∈ Finset.univ.erase i, z j) - z i := Finset.inf'_le _ hi
            by_cases hik : i = k
            · subst hik
              have hsum : ∑ j ∈ Finset.univ.erase i, y₂ j = ∑ j ∈ Finset.univ.erase i, z j :=
                Finset.sum_congr rfl fun j hj => by
                  simp [y₂, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
              rw [hsum]; simp only [y₂, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
              linarith
            · have hsum : ∑ j ∈ Finset.univ.erase i, y₂ j = (∑ j ∈ Finset.univ.erase i, z j) - ε := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
                  ← Finset.add_sum_erase (Finset.univ.erase i) z (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)]
                have hk' : y₂ k = z k - ε := by simp [y₂]
                have hrest : ∑ j ∈ (Finset.univ.erase i).erase k, y₂ j = ∑ j ∈ (Finset.univ.erase i).erase k, z j :=
                  Finset.sum_congr rfl fun j hj => by simp [y₂, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
                rw [hk', hrest]; ring
              have hi' : y₂ i = z i := by simp [y₂, Pi.single_eq_of_ne hik]
              rw [hsum, hi']; linarith
        have hseg : z ∈ openSegment ℝ y₁ y₂ := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext j; simp [y₁, y₂]; ring
        have heq := hz.2 hy₁ hy₂ hseg
        have hk := congr_fun heq k
        simp [y₁] at hk; linarith
      let b : Fin d → Bool := fun j => decide (z j = 1)
      have hz_eq : z = binCorner b := by
        ext j
        rcases hbin j with h0j | h1j
        · simp [b, binCorner, h0j]
        · simp [b, binCorner, h1j]
      have hzK : z ∈ K := by
        let S := Finset.univ.filter fun j => b j = true
        by_cases hS0 : S.card = 0
        · have : z = 0 := by
            rw [hz_eq]; ext j; simp only [binCorner, Pi.zero_apply]
            by_cases hbj : b j = true
            · have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩
              have := Finset.card_pos.mpr ⟨j, this⟩; omega
            · simp [hbj]
          rw [this]; exact h0
        · by_cases hS1 : S.card = 1
          · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hS1
            have hze : z = Pi.single i 1 := by
              rw [hz_eq]; ext j
              by_cases hji : j = i
              · subst hji
                have : j ∈ S := by rw [hi]; simp
                simp [binCorner, (Finset.mem_filter.mp this).2]
              · have : j ∉ S := by rw [hi]; simp [hji]
                have hbj : b j ≠ true := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                simp [binCorner, hbj, Pi.single_eq_of_ne hji]
            by_contra hnot
            have hiM : i ∈ I_miss := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hze ▸ hnot⟩
            have hlt := hstrict i hiM
            rw [hze] at hlt
            have hsum0 : ∑ j ∈ Finset.univ.erase i, (Pi.single i (1 : ℝ) : Fin d → ℝ) j = 0 :=
              Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1 _
            rw [hsum0, Pi.single_eq_same] at hlt
            linarith
          · rw [hz_eq]; exact hge2 b (show 2 ≤ S.card by omega)
      refine subset_convexHull ℝ _ (Finset.mem_coe.mpr ?_)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_eq ▸ hzK⟩, hz_eq.symm⟩
  -- Therefore `P' ⊆ convexHull ℝ S_ret ⊆ K`!
  have hP'_sub_conv : P' ⊆ convexHull ℝ (S_ret : Set (Fin d → ℝ)) := by
    have hcl := closure_convexHull_extremePoints hP'_comp hP'_conv
    have hScomp : IsCompact (convexHull ℝ (S_ret : Set (Fin d → ℝ))) :=
      S_ret.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    rw [← hcl]
    exact hScomp.isClosed.closure_subset_iff.mpr (convexHull_min hP'_ext (convex_convexHull ℝ _))
  have hSret_sub_K : (S_ret : Set (Fin d → ℝ)) ⊆ K := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    exact (Finset.mem_filter.mp hb).2
  have hP'_sub_K : P' ⊆ K := hP'_sub_conv.trans (convexHull_min hSret_sub_K hK.1)
  -- Explicit open subset `U_open ⊆ interior K`
  let U_open : Set (Fin d → ℝ) :=
    {z | (∀ j, 0 < z j ∧ z j < 1) ∧ ∀ i ∈ I_miss, z i < ∑ j ∈ Finset.univ.erase i, z j}
  have hU_open : IsOpen U_open := by
    have h1 : IsOpen {z : Fin d → ℝ | ∀ j, 0 < z j ∧ z j < 1} := by
      rw [show {z : Fin d → ℝ | ∀ j, 0 < z j ∧ z j < 1} =
          ⋂ j : Fin d, ({z | 0 < z j} ∩ {z | z j < 1}) by ext z; simp]
      exact isOpen_iInter_of_finite fun j =>
        (isOpen_lt continuous_const (continuous_apply j)).inter
          (isOpen_lt (continuous_apply j) continuous_const)
    have h2 : IsOpen {z : Fin d → ℝ | ∀ i ∈ I_miss, z i < ∑ j ∈ Finset.univ.erase i, z j} := by
      rw [show {z : Fin d → ℝ | ∀ i ∈ I_miss, z i < ∑ j ∈ Finset.univ.erase i, z j} =
          ⋂ i ∈ I_miss, {z | z i < ∑ j ∈ Finset.univ.erase i, z j} by ext z; simp]
      exact isOpen_biInter_finset fun i _ =>
        isOpen_lt (continuous_apply i) (by fun_prop)
    exact h1.inter h2
  have hU_sub_int : U_open ⊆ interior K :=
    interior_maximal (fun z hz => hP'_sub_K ⟨fun j => ⟨(hz.1 j).1.le, (hz.1 j).2.le⟩,
      fun i hi => (hz.2 i hi).le⟩) hU_open
  -- Pick `i₀ ∈ I_miss` (`b₀ = e_{i₀} ∉ K`) and `η > 0`
  obtain ⟨i₀, hi₀⟩ := hI_miss_ne
  let b₀_bool : Fin d → Bool := fun j => decide (j = i₀)
  let b₀ : Fin d → ℝ := Pi.single i₀ 1
  have hb₀_eq : binCorner b₀_bool = b₀ := by
    ext j; by_cases hji : j = i₀ <;> simp [binCorner, b₀_bool, b₀, hji]
  have hb₀_notK : b₀ ∉ K := (Finset.mem_filter.mp hi₀).2
  -- Compactness gives `δ > 0` with `∀ z ∈ K, δ ≤ ‖z - b₀‖`
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ ‖z - b₀‖ := by
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.2.1.exists_isMinOn hK.nonempty
      (continuous_id.sub continuous_const).norm.continuousOn
    refine ⟨‖z₀ - b₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hb₀_notK (h ▸ hz₀K)),
      fun z hz => hz₀min hz⟩
  let η : ℝ := min (1 / 4 : ℝ) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
  have hη_lt_half : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_lt_norm : ∀ z ∈ K, η < ‖z - b₀‖ := fun z hz =>
    lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hδ_pos) (hδ_le z hz))
  -- Define the `2^d - 1` illuminating directions indexed by `u ∈ Finset.univ.erase b₀_bool`
  let diag : (Fin d → Bool) → (Fin d → ℝ) := fun u j => if u j then -1 else 1
  let diffSet : (Fin d → Bool) → Finset (Fin d) := fun u => Finset.univ.filter fun j => u j ≠ b₀_bool j
  let speed : (Fin d → Bool) → Fin d → ℝ := fun u j =>
    if (diffSet u).card = 1 ∧ u j ≠ b₀_bool j then η else 1
  let dir : (Fin d → Bool) → (Fin d → ℝ) := fun u j => speed u j * diag u j
  have hspeed_pos : ∀ u j, 0 < speed u j := fun u j => by
    dsimp [speed]; split_ifs; exact hη_pos; exact one_pos
  have hspeed_le1 : ∀ u j, speed u j ≤ 1 := fun u j => by
    dsimp [speed]; split_ifs; linarith; exact le_rfl
  have hspeed_ge_η : ∀ u j, η ≤ speed u j := fun u j => by
    dsimp [speed]; split_ifs; exact le_rfl; linarith
  have hdir_ne0 : ∀ u, dir u ≠ 0 := by
    intro u h0
    have := congr_fun h0 ⟨0, by omega⟩
    have hsp := hspeed_pos u ⟨0, by omega⟩
    dsimp [dir, diag] at this
    split_ifs at this <;> linarith
  have hspeed_at_most_one : ∀ u (j₁ j₂ : Fin d), j₁ ≠ j₂ →
      speed u j₁ = η → speed u j₂ = 1 := by
    intro u j₁ j₂ hne h1
    dsimp [speed] at h1 ⊢
    split_ifs at h1 with hc1
    · split_ifs with hc2
      · exfalso
        have h1m : j₁ ∈ diffSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1.2⟩
        have h2m : j₂ ∈ diffSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2.2⟩
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1.1
        rw [hk, Finset.mem_singleton] at h1m h2m
        exact hne (h1m.trans h2m.symm)
      · rfl
    · linarith
  let U_dirs : Finset (Fin d → ℝ) := (Finset.univ.erase b₀_bool).image dir
  have hU_card : U_dirs.card ≤ 2 ^ d - 1 := by
    calc U_dirs.card ≤ (Finset.univ.erase b₀_bool).card := Finset.card_image_le
      _ = 2 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- Helper: every retained corner `binCorner u ∈ K` is illuminated by `dir u ∈ U_dirs`!
  have hret_ill : ∀ u ∈ B_ret, dir u ∈ U_dirs ∧ Illuminates K (dir u) (binCorner u) := by
    intro u hu
    have huK : binCorner u ∈ K := (Finset.mem_filter.mp hu).2
    have hu_ne : u ≠ b₀_bool := fun heq => hb₀_notK (by rw [← hb₀_eq, ← heq]; exact huK)
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩), ?_⟩
    -- Check `binCorner u + s • dir u ∈ U_open` for small `s > 0`
    have hrate : ∀ i ∈ I_miss,
        binCorner u i < ∑ j ∈ Finset.univ.erase i, binCorner u j ∨
        (binCorner u i = ∑ j ∈ Finset.univ.erase i, binCorner u j ∧
          dir u i < ∑ j ∈ Finset.univ.erase i, dir u j) := by
      intro i hi
      let S := Finset.univ.filter fun j => u j = true
      have hbin_sum : ∑ j ∈ Finset.univ.erase i, binCorner u j = ((S.erase i).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        have hsub : S.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ _)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hbu : u j = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
          simp [binCorner, hbu]
        · intro j hj hnot
          have hbu : u j ≠ true := fun h => hnot (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hj).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          simp [binCorner, hbu]
      by_cases hui : u i = true
      · have hSi_ge1 : 1 ≤ (S.erase i).card := by
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
          have hScard_ne1 : S.card ≠ 1 := by
            intro hc1
            obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
            have hik : i = k := by rw [hk, Finset.mem_singleton] at hiS; exact hiS
            subst hik
            have hue : binCorner u = Pi.single i 1 := by
              ext j; by_cases hji : j = i
              · subst hji; simp [binCorner, hui]
              · have : j ∉ S := by rw [hk]; simp [hji]
                have hbj : u j ≠ true := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp [binCorner, hbj, Pi.single_eq_of_ne hji]
            exact (Finset.mem_filter.mp hi).2 (hue ▸ huK)
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
          have := Finset.card_erase_of_mem hiS
          omega
        by_cases hgt1 : 1 < (S.erase i).card
        · left
          rw [hbin_sum]; simp only [binCorner, hui, ↓reduceIte]
          exact_mod_cast hgt1
        · right
          have hc1 : (S.erase i).card = 1 := by omega
          obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hc1
          have hm_mem : m ∈ S.erase i := by rw [hm]; simp
          have hmi : m ≠ i := (Finset.mem_erase.mp hm_mem).1
          have hum : u m = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm_mem)).2
          have hother : ∀ j, j ≠ i → j ≠ m → u j = false := by
            intro j hji hjm
            by_contra hne
            have hjt : u j = true := by cases hj : u j <;> simp [hj] at hne ⊢
            have : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩⟩
            rw [hm, Finset.mem_singleton] at this; exact hjm this
          refine ⟨by rw [hbin_sum, hc1]; simp [binCorner, hui], ?_⟩
          -- `dir u i = -speed u i`, `dir u m = -speed u m`, `dir u j = +speed u j` for `j ∉ {i, m}`
          have hdir_i : dir u i = -speed u i := by simp [dir, diag, hui]
          have hdir_m : dir u m = -speed u m := by simp [dir, diag, hum]
          have hdir_other : ∀ j ∈ (Finset.univ.erase i).erase m, dir u j = speed u j := by
            intro j hj
            have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
            have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
            simp [dir, diag, hother j hji hjm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩),
            hdir_i, hdir_m, Finset.sum_congr rfl hdir_other]
          -- Need `-speed u i < -speed u m + ∑_{j ∉ {i, m}} speed u j`, i.e., `speed u m < speed u i + ∑ speed u j`
          have hcard_rest : 1 ≤ ((Finset.univ.erase i).erase m).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase i).erase m).card)
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
          have hsum_ge : speed u r ≤ ∑ j ∈ (Finset.univ.erase i).erase m, speed u j :=
            Finset.single_le_sum (fun j _ => (hspeed_pos u j).le) hr
          by_cases hii0 : i = i₀
          · subst hii0
            -- `diffSet u = {m}` so `speed u m = η`, `speed u i = 1`, `speed u r = 1`!
            have hdiff_eq : diffSet u = {m} := by
              ext j; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, b₀_bool]
              by_cases hji : j = i
              · subst hji; simp [hui, hmi.symm]
              · by_cases hjm : j = m
                · subst hjm; simp [hmi, hum]
                · simp [hji, hjm, hother j hji hjm]
            have hsm : speed u m = η := by
              dsimp [speed]; rw [hdiff_eq, Finset.card_singleton]; simp [b₀_bool, hmi, hum]
            have hsi : speed u i = 1 := hspeed_at_most_one u m i hmi hsm
            linarith [hspeed_pos u r]
          · -- `speed u m ≤ 1`, and among `{i, r}` (two distinct coords!) at least one has speed `1` and the other `≥ η`!
            have hsm : speed u m ≤ 1 := hspeed_le1 u m
            by_cases hsi : speed u i = η
            · have hsr : speed u r = 1 := hspeed_at_most_one u i r (Ne.symm hri) hsi
              linarith
            · have hsi1 : speed u i = 1 := by
                dsimp [speed] at hsi ⊢; split_ifs at hsi ⊢; exact absurd rfl hsi; rfl
              have hsr : η ≤ speed u r := hspeed_ge_η u r
              linarith
      · -- `u i = false`
        have huif : u i = false := by cases h : u i <;> simp [h] at hui ⊢
        by_cases hSpos : 0 < (S.erase i).card
        · left
          rw [hbin_sum]; simp only [binCorner, huif, Bool.false_eq_true, ↓reduceIte]
          exact_mod_cast hSpos
        · right
          have hS0 : (S.erase i).card = 0 := Nat.eq_zero_of_not_pos hSpos
          have hall_f : ∀ j, u j = false := by
            intro j
            by_cases hji : j = i
            · rw [hji, huif]
            · by_contra hne
              have hjt : u j = true := by cases h : u j <;> simp [h] at hne ⊢
              have : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩⟩
              have := Finset.card_pos.mpr ⟨j, this⟩; omega
          refine ⟨by rw [hbin_sum, hS0]; simp [binCorner, huif], ?_⟩
          have hdir_all : ∀ j, dir u j = speed u j := fun j => by simp [dir, diag, hall_f j]
          simp_rw [hdir_all]
          have hdiff_eq : diffSet u = {i₀} := by
            ext j; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, b₀_bool, hall_f]
            by_cases hji0 : j = i₀ <;> simp [hji0]
          have hsi0 : speed u i₀ = η := by
            dsimp [speed]; rw [hdiff_eq, Finset.card_singleton]; simp [b₀_bool, hall_f]
          have hs_other : ∀ j, j ≠ i₀ → speed u j = 1 := fun j hj =>
            hspeed_at_most_one u i₀ j (Ne.symm hj) hsi0
          by_cases hii0 : i = i₀
          · subst hii0
            rw [hsi0, Finset.sum_congr rfl fun j hj => hs_other j (Finset.mem_erase.mp hj).1,
              Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            have : (2 : ℝ) ≤ (d - 1 : ℕ) := by exact_mod_cast (show 2 ≤ d - 1 by omega)
            linarith
          · rw [hs_other i hii0]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hii0, Finset.mem_univ i₀⟩),
              hsi0, Finset.sum_congr rfl fun j hj => hs_other j (Finset.mem_erase.mp hj).1,
              Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hii0, Finset.mem_univ i₀⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            have : (1 : ℝ) ≤ (d - 1 - 1 : ℕ) := by exact_mod_cast (show 1 ≤ d - 1 - 1 by omega)
            linarith
    -- Pick small `s > 0` so `binCorner u + s • dir u ∈ U_open`!
    have hex_s : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        ∀ i ∈ I_miss, binCorner u i + s * dir u i <
          ∑ j ∈ Finset.univ.erase i, (binCorner u j + s * dir u j) := by
      -- For `i ∈ I_miss` with strict inequality at `s = 0`, keep `s < gap / (2 * d + 2)`!
      let strictI := I_miss.filter fun i => binCorner u i < ∑ j ∈ Finset.univ.erase i, binCorner u j
      let s₀ : ℝ :=
        if hne : strictI.Nonempty then
          min (1 / 2) ((strictI.inf' hne fun i =>
            (∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i) / (2 * d + 2))
        else 1 / 2
      have hs₀_pos : 0 < s₀ := by
        dsimp [s₀]; split_ifs with hne
        · refine lt_min (by norm_num) (div_pos ?_ (by positivity))
          exact (Finset.lt_inf'_iff hne).mpr fun i hi => sub_pos.mpr (Finset.mem_filter.mp hi).2
        · norm_num
      have hs₀_lt1 : s₀ < 1 := by
        dsimp [s₀]; split_ifs
        · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        · norm_num
      refine ⟨s₀, hs₀_pos, hs₀_lt1, fun i hi => ?_⟩
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases hrate i hi with hlt | ⟨heq, hrate_lt⟩
      · have hi_st : i ∈ strictI := Finset.mem_filter.mpr ⟨hi, hlt⟩
        have hne : strictI.Nonempty := ⟨i, hi_st⟩
        have hs₀_le : s₀ ≤ ((∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i) / (2 * d + 2) := by
          dsimp [s₀]; rw [dite_eq_left hne]
          exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hi_st) (by positivity))
        have hdir_bd : ∀ j, |dir u j| ≤ 1 := fun j => by
          dsimp [dir, diag]
          rw [abs_mul, abs_of_pos (hspeed_pos u j)]
          split_ifs <;> simp [hspeed_le1 u j]
        have hdiff_bd : dir u i - ∑ j ∈ Finset.univ.erase i, dir u j ≤ (d : ℝ) := by
          have h1 : dir u i ≤ 1 := (le_abs_self _).trans (hdir_bd i)
          have h2 : -∑ j ∈ Finset.univ.erase i, dir u j ≤ ((Finset.univ.erase i).card : ℝ) := by
            rw [← Finset.sum_neg_distrib]
            calc ∑ j ∈ Finset.univ.erase i, -dir u j ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ => by linarith [neg_abs_le (dir u j), hdir_bd j]
              _ = ((Finset.univ.erase i).card : ℝ) := by simp
          have hcard : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          linarith
        have hgap_pos : 0 < (∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i := sub_pos.mpr hlt
        have hmul : s₀ * (dir u i - ∑ j ∈ Finset.univ.erase i, dir u j) <
            (∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i := by
          calc s₀ * (dir u i - ∑ j ∈ Finset.univ.erase i, dir u j)
              ≤ s₀ * (d : ℝ) := mul_le_mul_of_nonneg_left hdiff_bd hs₀_pos.le
            _ ≤ (((∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i) / (2 * d + 2)) * (d : ℝ) :=
                mul_le_mul_of_nonneg_right hs₀_le (Nat.cast_nonneg d)
            _ < (∑ j ∈ Finset.univ.erase i, binCorner u j) - binCorner u i := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d + 2)]
                nlinarith
        linarith
      · nlinarith
    obtain ⟨s, hs0, hs1, hs_cut⟩ := hex_s
    refine ⟨hdir_ne0 u, s, hs0, hU_sub_int ⟨fun j => ?_, fun i hi => ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, binCorner, dir, diag]
      have hsp0 := hspeed_pos u j
      have hsp1 := hspeed_le1 u j
      split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs_cut i hi
  -- Now prove `IlluminatesSet K U_dirs (frontier K)`!
  refine le_trans (minLights_le_of_illuminatesSet (U := U_dirs) ?_) hU_card
  intro z hz
  have hzK : z ∈ K := hK.frontier_subset hz
  have hzC : z ∈ unitCube d := hKsub hzK
  by_cases hzP' : z ∈ P'
  · -- Case 1: `z ∈ P' ⊆ convexHull ℝ S_ret`
    have hz_conv := hP'_sub_conv hzP'
    obtain ⟨ι, _, α, p, hα0, hα1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hz_conv
    have hpos : ∃ j, 0 < α j := by
      by_contra hall; push Not at hall
      have : ∑ j, α j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hα0 j)
      linarith
    obtain ⟨j₀, hj₀⟩ := hpos
    have hp0 : p j₀ ∈ S_ret := hp j₀
    obtain ⟨u, huB, hu_eq⟩ := Finset.mem_image.mp hp0
    obtain ⟨hduU, hdu_ne, s, hs, hs_int⟩ := hret_ill u huB
    refine ⟨dir u, hduU, hdu_ne, α j₀ * s, mul_pos hj₀ hs, ?_⟩
    by_cases hα1_eq : α j₀ = 1
    · have hrest : ∀ j, j ≠ j₀ → α j = 0 := by
        intro j hj
        have hle : α j₀ + α j ≤ ∑ r, α r := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := {j₀, j}) (t := Finset.univ)
            (Finset.subset_univ _) (fun r _ _ => hα0 r)
          rwa [Finset.sum_pair hj.symm] at this
        linarith [hα0 j]
      have hz_eq : z = binCorner u := by
        rw [← hsum]
        calc ∑ j, α j • p j = α j₀ • p j₀ :=
              Finset.sum_eq_single j₀ (fun j _ hj => by rw [hrest j hj, zero_smul])
                (fun h => absurd (Finset.mem_univ j₀) h)
          _ = binCorner u := by rw [hα1_eq, one_smul, ← hu_eq]
      rw [hz_eq, hα1_eq, one_mul]; exact hs_int
    · have hlt1 : α j₀ < 1 := lt_of_le_of_ne
        (by calc α j₀ ≤ ∑ j, α j := Finset.single_le_sum (fun j _ => hα0 j) (Finset.mem_univ j₀)
              _ = 1 := hα1) hα1_eq
      have h1m : 0 < 1 - α j₀ := sub_pos.mpr hlt1
      let y := (1 - α j₀)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, α j • p j
      have hyK : y ∈ K := by
        have hsum_er : ∑ j ∈ Finset.univ.erase j₀, (1 - α j₀)⁻¹ * α j = 1 := by
          rw [← Finset.mul_sum]
          have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀)
          rw [show ∑ j ∈ Finset.univ.erase j₀, α j = 1 - α j₀ by linarith, inv_mul_cancel₀ h1m.ne']
        have hyeq : y = ∑ j ∈ Finset.univ.erase j₀, ((1 - α j₀)⁻¹ * α j) • p j := by
          dsimp [y]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul]
        rw [hyeq]
        exact hK.1.sum_mem (fun j _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hα0 j)) hsum_er
          fun j _ => hSret_sub_K (hp j)
      have hseg : z + (α j₀ * s) • dir u ∈ openSegment ℝ (binCorner u + s • dir u) y := by
        refine ⟨α j₀, 1 - α j₀, hj₀, h1m, by ring, ?_⟩
        have hadd := Finset.add_sum_erase Finset.univ (fun j => α j • p j) (Finset.mem_univ j₀)
        dsimp [y]
        rw [hu_eq, smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, ← hsum, ← hadd]
        abel
      exact hK.1.openSegment_interior_closure_subset_interior hs_int (subset_closure hyK) hseg
  · -- Case 2: `z ∈ K \ P'`, so `∃ i ∈ I_miss, ∑_{j ≠ i} z j < z i`
    have hex_i : ∃ i ∈ I_miss, ∑ j ∈ Finset.univ.erase i, z j < z i := by
      by_contra hall; push Not at hall
      exact hzP' ⟨hzC, hall⟩
    obtain ⟨i, hiM, hzi_gt⟩ := hex_i
    -- Helper: if at some `s₀ > 0`, `w = z + s₀ • v` satisfies `∀ j, 0 < w j ∧ w j < 1`,
    -- `w i = ∑_{j ≠ i} w j`, `∀ m ≠ i, w m < ∑_{r ≠ m} w r`, and `v i < ∑_{j ≠ i} v j`,
    -- then `z + (s₀ + ε) • v ∈ U_open` for small `ε > 0`!
    have hstep_from_s0 : ∀ (v : Fin d → ℝ) (s₀ : ℝ), 0 < s₀ → v ≠ 0 →
        (∀ j, 0 < z j + s₀ * v j ∧ z j + s₀ * v j < 1) →
        (z i + s₀ * v i = ∑ j ∈ Finset.univ.erase i, (z j + s₀ * v j)) →
        (v i < ∑ j ∈ Finset.univ.erase i, v j) →
        Illuminates K v z := by
      intro v s₀ hs₀ hv_ne hbox hbal hrate
      let w : Fin d → ℝ := z + s₀ • v
      have hw_box : ∀ j, 0 < w j ∧ w j < 1 := fun j => by
        simpa [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbox j
      have hw_bal : w i = ∑ j ∈ Finset.univ.erase i, w j := by
        simpa [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hbal
      -- For every `m ≠ i`, `w m < w i ≤ ∑_{r ≠ m} w r`!
      have hw_other : ∀ m, m ≠ i → w m < ∑ r ∈ Finset.univ.erase m, w r := by
        intro m hmi
        have h1 : w m < ∑ j ∈ Finset.univ.erase i, w j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩)]
          have hcard : 0 < ((Finset.univ.erase i).erase m).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
          have hpos : 0 < ∑ j ∈ (Finset.univ.erase i).erase m, w j :=
            lt_of_lt_of_le (hw_box r).1 (Finset.single_le_sum (fun j _ => (hw_box j).1.le) hr)
          linarith
        have h2 : w i ≤ ∑ r ∈ Finset.univ.erase m, w r :=
          Finset.single_le_sum (fun r _ => (hw_box r).1.le) (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩)
        linarith
      -- Open neighborhood of `w` preserves box + other inequalities; step by tiny `ε > 0` along `v`!
      let V_open : Set (Fin d → ℝ) :=
        {y | (∀ j, 0 < y j ∧ y j < 1) ∧ ∀ m ∈ I_miss.erase i, y m < ∑ r ∈ Finset.univ.erase m, y r}
      have hV_open : IsOpen V_open := by
        have h1 : IsOpen {y : Fin d → ℝ | ∀ j, 0 < y j ∧ y j < 1} := by
          rw [show {y : Fin d → ℝ | ∀ j, 0 < y j ∧ y j < 1} =
              ⋂ j : Fin d, ({y | 0 < y j} ∩ {y | y j < 1}) by ext y; simp]
          exact isOpen_iInter_of_finite fun j =>
            (isOpen_lt continuous_const (continuous_apply j)).inter
              (isOpen_lt (continuous_apply j) continuous_const)
        have h2 : IsOpen {y : Fin d → ℝ | ∀ m ∈ I_miss.erase i, y m < ∑ r ∈ Finset.univ.erase m, y r} := by
          rw [show {y : Fin d → ℝ | ∀ m ∈ I_miss.erase i, y m < ∑ r ∈ Finset.univ.erase m, y r} =
              ⋂ m ∈ I_miss.erase i, {y | y m < ∑ r ∈ Finset.univ.erase m, y r} by ext y; simp]
          exact isOpen_biInter_finset fun m _ =>
            isOpen_lt (continuous_apply m) (by fun_prop)
        exact h1.inter h2
      have hwV : w ∈ V_open := ⟨hw_box, fun m hm => hw_other m (Finset.mem_erase.mp hm).1⟩
      have hcont : Continuous fun ε : ℝ => w + ε • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp (hV_open.preimage hcont) 0 (by simpa using hwV)
      let ε := δ' / 2
      have hε : 0 < ε := half_pos hδ'
      have hwε : w + ε • v ∈ V_open := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ'
      refine ⟨hv_ne, s₀ + ε, by linarith, hU_sub_int ⟨?_, ?_⟩⟩
      · have heq : z + (s₀ + ε) • v = w + ε • v := by simp only [w, add_smul]; abel
        rw [heq]; exact hwε.1
      · intro m hm
        have heq : z + (s₀ + ε) • v = w + ε • v := by simp only [w, add_smul]; abel
        rw [heq]
        by_cases hmi : m = i
        · subst hmi
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          nlinarith
        · exact hwε.2 m (Finset.mem_erase.mpr ⟨hmi, hm⟩)
    by_cases hii0 : i = i₀
    · -- Subcase 2b: `i = i₀`
      subst hii0
      -- Pick coordinate `k` maximizing `|z k - b₀ k|` (so `η < |z k - b₀ k|`)
      have hnorm_gt : η < ‖z - b₀‖ := hη_lt_norm z hzK
      have hex_k : ∃ k : Fin d, η < |z k - b₀ k| := by
        by_contra hall; push Not at hall
        have hle : ‖z - b₀‖ ≤ η :=
          (pi_norm_le_iff_of_nonneg hη_pos.le).mpr fun j => by simpa [Real.norm_eq_abs] using hall j
        linarith
      obtain ⟨k, hk_gt⟩ := hex_k
      -- Let `u` be the neighbor of `b₀_bool` differing ONLY at coordinate `k`!
      let u : Fin d → Bool := fun j => if j = k then !b₀_bool k else b₀_bool j
      have hu_ne : u ≠ b₀_bool := by
        intro h; have := congr_fun h k; simp [u] at this
      have hdiff_u : diffSet u = {k} := by
        ext j; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u]
        by_cases hjk : j = k <;> simp [hjk]
      have hsp_k : speed u k = η := by
        dsimp [speed]; rw [hdiff_u, Finset.card_singleton]; simp [u]
      have hsp_ne : ∀ j, j ≠ k → speed u j = 1 := fun j hj =>
        hspeed_at_most_one u k j (Ne.symm hj) hsp_k
      refine ⟨dir u, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩), ?_⟩
      let rate : ℝ := (d : ℝ) - 1 - η
      have hrate_gt1 : 1 < rate := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      let s₀ : ℝ := (z i - ∑ j ∈ Finset.univ.erase i, z j) / rate
      have hs₀_pos : 0 < s₀ := div_pos (sub_pos.mpr hzi_gt) (by linarith)
      have hs₀_lt1 : s₀ < 1 := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, z j := Finset.sum_nonneg fun j _ => (hzC j).1
        have hnum_le1 : z i - ∑ j ∈ Finset.univ.erase i, z j ≤ 1 := by linarith [(hzC i).2]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      by_cases hki : k = i
      · -- `u = false`, `dir u i = η`, `dir u j = 1` for `j ≠ i`, and `1 - z i > η`!
        have hdir_i : dir u i = η := by
          dsimp [dir, diag]; rw [← hki, hsp_k]; simp [u, b₀_bool, hki]
        have hdir_j : ∀ j, j ≠ i → dir u j = 1 := fun j hj => by
          dsimp [dir, diag]; rw [hsp_ne j (hki ▸ hj)]; simp [u, b₀_bool, hki]
        have hzi_lt : η < 1 - z i := by
          have : |z i - 1| = 1 - z i := by rw [abs_of_nonpos]; linarith [(hzC i).2]; linarith [(hzC i).2]
          rw [hki] at hk_gt
          simpa [b₀, this] using hk_gt
        have hsum_dir : ∑ j ∈ Finset.univ.erase i, dir u j = (d : ℝ) - 1 := by
          rw [Finset.sum_congr rfl fun j hj => hdir_j j (Finset.mem_erase.mp hj).1,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hbal : z i + s₀ * dir u i = ∑ j ∈ Finset.univ.erase i, (z j + s₀ * dir u j) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dir, hdir_i]
          have hmul : s₀ * rate = z i - ∑ j ∈ Finset.univ.erase i, z j := div_mul_cancel₀ _ (by linarith)
          dsimp [rate] at hmul; linarith
        refine hstep_from_s0 (dir u) s₀ hs₀_pos (hdir_ne0 u) (fun j => ?_) hbal (by rw [hdir_i, hsum_dir]; linarith)
        by_cases hji : j = i
        · subst hji; rw [hdir_i]
          exact ⟨by nlinarith [(hzC j).1], by nlinarith⟩
        · rw [hdir_j j hji]
          have hpos_all : ∀ r ∈ Finset.univ.erase i, 0 < z r + s₀ * dir u r := fun r hr => by
            rw [hdir_j r (Finset.mem_erase.mp hr).1]; linarith [(hzC r).1]
          have hle_sum : z j + s₀ * 1 ≤ ∑ r ∈ Finset.univ.erase i, (z r + s₀ * dir u r) := by
            rw [← hdir_j j hji]
            exact Finset.single_le_sum (fun r hr => (hpos_all r hr).le)
              (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          have hwi_lt1 : z i + s₀ * dir u i < 1 := by rw [hdir_i]; nlinarith
          exact ⟨by linarith [(hzC j).1], by linarith⟩
      · -- `k ≠ i`: `dir u i = -1`, `dir u k = -η`, `dir u j = 1` for `j ∉ {i, k}`, and `z k > η`!
        have hdir_i : dir u i = -1 := by
          dsimp [dir, diag]; rw [hsp_ne i (Ne.symm hki)]; simp [u, b₀_bool, Ne.symm hki]
        have hdir_k : dir u k = -η := by
          dsimp [dir, diag]; rw [hsp_k]; simp [u, b₀_bool, hki]
        have hdir_other : ∀ j, j ≠ i → j ≠ k → dir u j = 1 := fun j hji hjk => by
          dsimp [dir, diag]; rw [hsp_ne j hjk]; simp [u, b₀_bool, hji, hjk]
        have hzk_gt : η < z k := by
          have : b₀ k = 0 := Pi.single_eq_of_ne hki _
          rw [this, sub_zero, abs_of_nonneg (hzC k).1] at hk_gt
          exact hk_gt
        have hsum_dir : ∑ j ∈ Finset.univ.erase i, dir u j = (d : ℝ) - 2 - η := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩), hdir_k,
            Finset.sum_congr rfl fun j hj => hdir_other j
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1 (Finset.mem_erase.mp hj).1,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d - 1),
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          ring
        have hbal : z i + s₀ * dir u i = ∑ j ∈ Finset.univ.erase i, (z j + s₀ * dir u j) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dir, hdir_i]
          have hmul : s₀ * rate = z i - ∑ j ∈ Finset.univ.erase i, z j := div_mul_cancel₀ _ (by linarith)
          dsimp [rate] at hmul; linarith
        have hpos_j : ∀ j ∈ Finset.univ.erase i, 0 < z j + s₀ * dir u j := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          by_cases hjk : j = k
          · subst hjk; rw [hdir_k]; nlinarith
          · rw [hdir_other j hji hjk]; linarith [(hzC j).1]
        have hwi_pos : 0 < z i + s₀ * dir u i := by
          rw [hbal]
          exact lt_of_lt_of_le (hpos_j k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
            (Finset.single_le_sum (fun r hr => (hpos_j r hr).le)
              (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
        have hwi_lt1 : z i + s₀ * dir u i < 1 := by rw [hdir_i]; linarith [(hzC i).2]
        refine hstep_from_s0 (dir u) s₀ hs₀_pos (hdir_ne0 u) (fun j => ?_) hbal (by rw [hdir_i, hsum_dir]; linarith)
        by_cases hji : j = i
        · subst hji; exact ⟨hwi_pos, hwi_lt1⟩
        · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hle_sum : z j + s₀ * dir u j ≤ ∑ r ∈ Finset.univ.erase i, (z r + s₀ * dir u r) :=
            Finset.single_le_sum (fun r hr => (hpos_j r hr).le) hj_mem
          exact ⟨hpos_j j hj_mem, by linarith⟩
    · -- Subcase 2a: `i ≠ i₀`, use unmodified diagonal at `u = (fun j => decide (j = i))`!
      let u : Fin d → Bool := fun j => decide (j = i)
      have hu_ne : u ≠ b₀_bool := by
        intro h; have := congr_fun h i; simp [u, b₀_bool, hii0] at this
      have hdiff_card : (diffSet u).card = 2 := by
        have hdiff_eq : diffSet u = {i, i₀} := by
          ext j; simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, u, b₀_bool]
          by_cases hji : j = i
          · subst hji; simp [hii0]
          · by_cases hji0 : j = i₀
            · subst hji0; simp [hji]
            · simp [hji, hji0]
        rw [hdiff_eq, Finset.card_pair hii0]
      have hsp_all : ∀ j, speed u j = 1 := fun j => by
        dsimp [speed]; rw [hdiff_card]; simp
      have hdir_i : dir u i = -1 := by simp [dir, diag, u, hsp_all i]
      have hdir_j : ∀ j, j ≠ i → dir u j = 1 := fun j hj => by simp [dir, diag, u, hj, hsp_all j]
      refine ⟨dir u, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩), ?_⟩
      let s₀ : ℝ := (z i - ∑ j ∈ Finset.univ.erase i, z j) / (d : ℝ)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hs₀_pos : 0 < s₀ := div_pos (sub_pos.mpr hzi_gt) hd_pos
      have hsum_dir : ∑ j ∈ Finset.univ.erase i, dir u j = (d : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun j hj => hdir_j j (Finset.mem_erase.mp hj).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hbal : z i + s₀ * dir u i = ∑ j ∈ Finset.univ.erase i, (z j + s₀ * dir u j) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dir, hdir_i]
        have hmul : s₀ * (d : ℝ) = z i - ∑ j ∈ Finset.univ.erase i, z j := div_mul_cancel₀ _ hd_pos.ne'
        linarith
      have hpos_j : ∀ j ∈ Finset.univ.erase i, 0 < z j + s₀ * dir u j := fun j hj => by
        rw [hdir_j j (Finset.mem_erase.mp hj).1]; linarith [(hzC j).1]
      have hwi_pos : 0 < z i + s₀ * dir u i := by
        rw [hbal]
        have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
        obtain ⟨r, hr⟩ := hne
        exact lt_of_lt_of_le (hpos_j r hr) (Finset.single_le_sum (fun j hj => (hpos_j j hj).le) hr)
      have hwi_lt1 : z i + s₀ * dir u i < 1 := by rw [hdir_i]; linarith [(hzC i).2]
      refine hstep_from_s0 (dir u) s₀ hs₀_pos (hdir_ne0 u) (fun j => ?_) hbal (by
        rw [hdir_i, hsum_dir]
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith)
      by_cases hji : j = i
      · subst hji; exact ⟨hwi_pos, hwi_lt1⟩
      · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hle_sum : z j + s₀ * dir u j ≤ ∑ r ∈ Finset.univ.erase i, (z r + s₀ * dir u r) :=
          Finset.single_le_sum (fun r hr => (hpos_j r hr).le) hj_mem
        exact ⟨hpos_j j hj_mem, by linarith⟩

/-! ### Section D: Vertex Figures, 1-Polytopes, Face-Count Lower Bounds, and Lemma 8.1 -/

private lemma oneDim_polytope_card_extremePoints {d : ℕ} {B : Set (Fin d → ℝ)}
    (hP : IsPolytope B) (hdim : faceDim B = 1) :
    (hP.extremePoints_finite.toFinset).card = 2 := by
  let V := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set (Fin d → ℝ)) = B.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  -- Pick a nonzero vector `v₀ ∈ vectorSpan ℝ B` and a coordinate `k` with `v₀ k ≠ 0`
  have hne_bot : vectorSpan ℝ B ≠ ⊥ := by
    intro hbot
    unfold faceDim at hdim
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hex_k : ∃ k : Fin d, v₀ k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv₀_ne (funext hall)
  obtain ⟨k, hk⟩ := hex_k
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
  have hℓ_inj : Set.InjOn ℓ B := by
    intro a ha b hb hab
    have hsub : a - b ∈ vectorSpan ℝ B := vsub_mem_vectorSpan ℝ ha hb
    have hℓ0 : ℓ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    -- Show `vectorSpan ℝ B = ℝ ∙ v₀`, so `a - b = c • v₀`, forcing `c = 0`!
    let span1 : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ {v₀}
    have hle : span1 ≤ vectorSpan ℝ B := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)
    have hfin1 : Module.finrank ℝ span1 = 1 := finrank_span_singleton hv₀_ne
    have heq : span1 = vectorSpan ℝ B :=
      Submodule.eq_of_le_of_finrank_eq hle (by unfold faceDim at hdim; omega)
    rw [← heq] at hsub
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
    rw [← hc, map_smul, smul_eq_mul] at hℓ0
    have hc0 : c = 0 := (mul_eq_zero.mp hℓ0).resolve_right hk
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm
  have hV_ge2 : 2 ≤ V.card := by
    by_contra hlt; push Not at hlt
    have hdim0 : faceDim B = 0 := by
      unfold faceDim
      have hB_sub : B.Subsingleton := by
        rw [← hP.convexHull_extremePoints, ← hV_coe]
        rcases Nat.lt_succ_iff.mp hlt with hle1
        rcases eq_or_lt_of_le hle1 with h1 | h0
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
          rw [ha, Finset.coe_singleton, convexHull_singleton]
          exact Set.subsingleton_singleton
        · have hV0 : V = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hV0, Finset.coe_empty, convexHull_empty]
          exact Set.subsingleton_empty
      have hbot : vectorSpan ℝ B = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c a _ ha => Submodule.smul_mem _ c ha) hx
        rintro _ ⟨a, ha, b, hb, rfl⟩
        dsimp only; rw [hB_sub ha hb, vsub_self]; exact Submodule.zero_mem _
      rw [hbot, finrank_bot]
    omega
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v_min, hv_minV, hmin⟩ := Finset.exists_min_image V ℓ hVne
  obtain ⟨v_max, hv_maxV, hmax⟩ := Finset.exists_max_image V ℓ hVne
  have hv_minB : v_min ∈ B := extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hv_minV)
  have hv_maxB : v_max ∈ B := extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hv_maxV)
  have hne_mm : v_min ≠ v_max := by
    intro heq
    obtain ⟨w, hwV, hw_ne⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) v_min
    have h1 := hmin w hwV
    have h2 := hmax w hwV
    rw [← heq] at h2
    have hℓeq : ℓ w = ℓ v_min := le_antisymm h2 h1
    exact hw_ne (hℓ_inj (extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hwV)) hv_minB hℓeq)
  have hlt_mm : ℓ v_min < ℓ v_max :=
    lt_of_le_of_ne (hmin v_max hv_maxV) fun heq => hne_mm (hℓ_inj hv_minB hv_maxB heq)
  have hV_eq : V = {v_min, v_max} := by
    apply Finset.Subset.antisymm
    · intro w hwV
      by_contra hnot
      rw [Finset.mem_insert, Finset.mem_singleton] at hnot
      push Not at hnot
      have hwB : w ∈ B := extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hwV)
      have h1 : ℓ v_min < ℓ w := lt_of_le_of_ne (hmin w hwV) fun heq => hnot.1 (hℓ_inj hwB hv_minB heq.symm)
      have h2 : ℓ w < ℓ v_max := lt_of_le_of_ne (hmax w hwV) fun heq => hnot.2 (hℓ_inj hwB hv_maxB heq)
      let t : ℝ := (ℓ w - ℓ v_min) / (ℓ v_max - ℓ v_min)
      have ht0 : 0 < t := div_pos (sub_pos.mpr h1) (sub_pos.mpr hlt_mm)
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hlt_mm)).mpr (by linarith)
      let p : Fin d → ℝ := (1 - t) • v_min + t • v_max
      have hpB : p ∈ B := hP.convex hv_minB hv_maxB (by linarith) ht0.le (by ring)
      have hℓp : ℓ p = ℓ w := by
        simp only [p, map_add, map_smul, smul_eq_mul]
        have hmul : t * (ℓ v_max - ℓ v_min) = ℓ w - ℓ v_min := div_mul_cancel₀ _ (sub_pos.mpr hlt_mm).ne'
        linarith
      have hwp : w = p := hℓ_inj hwB hpB hℓp.symm
      have hseg : w ∈ openSegment ℝ v_min v_max := ⟨1 - t, t, by linarith, ht0, by ring, hwp.symm⟩
      have hwext : w ∈ B.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hwV
      exact hnot.1 (hwext.2 hv_minB hv_maxB hseg).symm
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
  change V.card = 2
  rw [hV_eq, Finset.card_pair hne_mm]

private lemma faceDim_singleton {d : ℕ} (x : Fin d → ℝ) : faceDim ({x} : Set (Fin d → ℝ)) = 0 := by
  unfold faceDim
  have hbot : vectorSpan ℝ ({x} : Set (Fin d → ℝ)) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c a _ ha => Submodule.smul_mem _ c ha) hv
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; dsimp only; rw [vsub_self]; exact Submodule.zero_mem _
  rw [hbot, finrank_bot]

/-- Vertex figure construction for a polytope `B` at a vertex `x` (`faceDim B ≥ 1`):
constructs a polytope `B_x` of dimension `faceDim B - 1`, a ray projection `π`,
a bijection between positive-dimensional exposed faces of `B` through `x` and exposed faces of `B_x`
dropping dimension by `1`, and the conical hull representation of `B` by edges through `x`. -/
private lemma exists_vertexFigure {d : ℕ} {B : Set (Fin d → ℝ)}
    (hP : IsPolytope B) {x : Fin d → ℝ} (hx : x ∈ B.extremePoints ℝ) (hdim : 1 ≤ faceDim B) :
    ∃ (B_x : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ z ∈ B, 0 ≤ φ (z - x)) ∧
      (∀ z ∈ B, φ (z - x) = 0 ↔ z = x) ∧
      (∀ v ∈ B.extremePoints ℝ, v ≠ x → 2 ≤ φ (v - x)) ∧
      (B_x = {z ∈ B | φ (z - x) = 1}) ∧
      IsPolytope B_x ∧ B_x.Nonempty ∧
      (faceDim B_x + 1 = faceDim B) ∧
      (∀ F : Set (Fin d → ℝ), IsExposedFace B F → x ∈ F → 1 ≤ faceDim F →
        IsExposedFace B_x (F ∩ B_x) ∧ faceDim (F ∩ B_x) + 1 = faceDim F) ∧
      (∀ F₁ F₂ : Set (Fin d → ℝ), IsExposedFace B F₁ → IsExposedFace B F₂ →
        x ∈ F₁ → x ∈ F₂ → F₁ ∩ B_x = F₂ ∩ B_x → F₁ = F₂) ∧
      (∀ G : Set (Fin d → ℝ), IsExposedFace B_x G →
        ∃ F : Set (Fin d → ℝ), IsExposedFace B F ∧ x ∈ F ∧ 1 ≤ faceDim F ∧ F ∩ B_x = G) := by
  -- Use `singleton_extremePoint_isExposedFace` to get a linear functional separating `x` from `B \ {x}`
  obtain ⟨_, _, ℓ_raw, h_raw, hle_raw, hEq_raw⟩ := singleton_extremePoint_isExposedFace hP hx
  have hℓx : ℓ_raw x = h_raw := by
    have : x ∈ ({x} : Set (Fin d → ℝ)) := Set.mem_singleton x
    rw [hEq_raw] at this; exact this.2
  let V := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set (Fin d → ℝ)) = B.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  let V' := V.erase x
  have hV'_ne : V'.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hB_eq : B = {x} := by
      rw [← hP.convexHull_extremePoints, ← hV_coe]
      have hV_eq : V = {x} := by
        ext v; constructor
        · intro hv
          by_contra hne
          rw [Finset.mem_singleton] at hne
          have : v ∈ V' := Finset.mem_erase.mpr ⟨hne, hv⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hP.extremePoints_finite.mem_toFinset.mpr hx
      rw [hV_eq, Finset.coe_singleton, convexHull_singleton]
    rw [hB_eq, faceDim_singleton] at hdim; omega
  have hpos_V' : ∀ v ∈ V', 0 < ℓ_raw (x - v) := by
    intro v hv
    have hvne : v ≠ x := (Finset.mem_erase.mp hv).1
    have hvB : v ∈ B := extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_erase.mp hv).2)
    have hlt : ℓ_raw v < h_raw := lt_of_le_of_ne (hle_raw v hvB) fun heq => by
      have : v ∈ ({x} : Set (Fin d → ℝ)) := by rw [hEq_raw]; exact ⟨hvB, heq⟩
      exact hvne (Set.mem_singleton_iff.mp this)
    rw [map_sub]; linarith
  let m_min : ℝ := V'.inf' hV'_ne fun v => ℓ_raw (x - v)
  have hm_pos : 0 < m_min := (Finset.lt_inf'_iff hV'_ne).mpr hpos_V'
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (-(2 / m_min)) • ℓ_raw
  have hφ_apply : ∀ w, φ w = (2 / m_min) * (-ℓ_raw w) := fun w => by
    simp [φ, smul_eq_mul]
  have hφ_nn : ∀ z ∈ B, 0 ≤ φ (z - x) := fun z hz => by
    rw [hφ_apply, map_sub]
    exact mul_nonneg (by positivity) (by linarith [hle_raw z hz])
  have hφ_zero : ∀ z ∈ B, φ (z - x) = 0 ↔ z = x := by
    intro z hz; constructor
    · intro h0
      rw [hφ_apply, map_sub] at h0
      have h1 : ℓ_raw z = h_raw := by
        have hpos : (2 / m_min) ≠ 0 := by positivity
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hpos
        · linarith
      have : z ∈ ({x} : Set (Fin d → ℝ)) := by rw [hEq_raw]; exact ⟨hz, h1⟩
      exact Set.mem_singleton_iff.mp this
    · rintro rfl; simp
  have hφ_ge2 : ∀ v ∈ B.extremePoints ℝ, v ≠ x → 2 ≤ φ (v - x) := by
    intro v hv hne
    have hv' : v ∈ V' := Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hv⟩
    have hmle : m_min ≤ ℓ_raw (x - v) := Finset.inf'_le _ hv'
    rw [hφ_apply, show -ℓ_raw (v - x) = ℓ_raw (x - v) by rw [map_sub, map_sub]; ring]
    have hmul : 2 ≤ (2 / m_min) * ℓ_raw (x - v) := by
      calc (2 : ℝ) = (2 / m_min) * m_min := by field_simp [hm_pos.ne']
        _ ≤ (2 / m_min) * ℓ_raw (x - v) := mul_le_mul_of_nonneg_left hmle (by positivity)
    exact hmul
  let B_x : Set (Fin d → ℝ) := {z ∈ B | φ (z - x) = 1}
  let π : (Fin d → ℝ) → (Fin d → ℝ) := fun z => x + (φ (z - x))⁻¹ • (z - x)
  have hπ_mem : ∀ v ∈ V', π v ∈ B_x := by
    intro v hv
    have hvV : v ∈ B.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp (Finset.mem_erase.mp hv).2
    have hvne : v ≠ x := (Finset.mem_erase.mp hv).1
    have hge2 : 2 ≤ φ (v - x) := hφ_ge2 v hvV hvne
    have hpos : 0 < φ (v - x) := by linarith
    have hinv_le : (φ (v - x))⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · have heq : π v = (1 - (φ (v - x))⁻¹) • x + (φ (v - x))⁻¹ • v := by
        dsimp [π]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hP.convex (extremePoints_subset hx) (extremePoints_subset hvV) (by linarith) (by positivity) (by ring)
    · simp only [π, add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  -- Show `B_x = convexHull ℝ (V'.image π)`
  have hBx_conv : Convex ℝ B_x := by
    rintro a ⟨haB, ha1⟩ b ⟨hbB, hb1⟩ s t hs ht hst
    refine ⟨hP.convex haB hbB hs ht hst, ?_⟩
    have hsub : (s • a + t • b) - x = s • (a - x) + t • (b - x) := by
      rw [smul_sub, smul_sub]
      have : x = (s + t) • x := by rw [hst, one_smul]
      conv_lhs => rw [this, add_smul]
      abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha1, hb1]
    linarith
  have hBx_eq_hull : B_x = convexHull ℝ ((V'.image π : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    apply Set.Subset.antisymm
    · intro z ⟨hzB, hz1⟩
      rw [← hP.convexHull_extremePoints] at hzB
      obtain ⟨ι, _, α, p, hα0, hα1, hp, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hzB
      let S_ne : Finset ι := Finset.univ.filter fun i => p i ≠ x
      let β : ι → ℝ := fun i => α i * φ (p i - x)
      have hβ_nn : ∀ i ∈ S_ne, 0 ≤ β i := fun i _ => mul_nonneg (hα0 i) (hφ_nn _ (extremePoints_subset (hp i)))
      have hsub_z : z - x = ∑ i, α i • (p i - x) := by
        rw [← hsum]; simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα1, one_smul]
      have hβ_sum : ∑ i ∈ S_ne, β i = 1 := by
        have h1 : 1 = ∑ i, β i := by
          rw [← hz1, hsub_z, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        have hpx : p i = x := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [β, hpx]
      have hpt : ∑ i ∈ S_ne, β i • π (p i) = z := by
        have h1 : ∑ i ∈ S_ne, β i • (π (p i) - x) = z - x := by
          rw [hsub_z]
          have h2 : ∑ i ∈ S_ne, β i • (π (p i) - x) = ∑ i ∈ S_ne, α i • (p i - x) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : p i ≠ x := (Finset.mem_filter.mp hi).2
            have hpos : 0 < φ (p i - x) := by linarith [hφ_ge2 _ (hp i) hne]
            simp only [β, π, add_sub_cancel_left, smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
          rw [h2]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          have hpx : p i = x := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hpx]
        have h3 : (∑ i ∈ S_ne, β i • π (p i)) - x = ∑ i ∈ S_ne, β i • (π (p i) - x) := by
          simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hβ_sum, one_smul]
        exact sub_left_inj.mp (h3.trans h1)
      rw [← hpt]
      refine (convex_convexHull ℝ _).sum_mem hβ_nn hβ_sum fun i hi => ?_
      refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ?_))
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2, hP.extremePoints_finite.mem_toFinset.mpr (hp i)⟩
    · refine convexHull_min ?_ hBx_conv
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      exact hπ_mem v hv
  have hBx_poly : IsPolytope B_x := ⟨V'.image π, hBx_eq_hull⟩
  have hBx_ne : B_x.Nonempty := by
    obtain ⟨v, hv⟩ := hV'_ne
    exact ⟨π v, hπ_mem v hv⟩
  -- Helper: `faceDim (F ∩ B_x) + 1 = faceDim F` for ANY polytope `F ⊆ B` with `x ∈ F` and `F ∩ B_x` nonempty
  have hdim_drop : ∀ (F : Set (Fin d → ℝ)), IsPolytope F → F ⊆ B → x ∈ F → (F ∩ B_x).Nonempty →
      (∀ v ∈ F.extremePoints ℝ, v ≠ x → π v ∈ F ∩ B_x) →
      faceDim (F ∩ B_x) + 1 = faceDim F := by
    intro F hPF hFB hxF ⟨p₀, hp₀F, hp₀Bx⟩ hπF
    have hp₀_φ : φ (p₀ - x) = 1 := hp₀Bx.2
    let EF := vectorSpan ℝ F
    let EFx := vectorSpan ℝ (F ∩ B_x)
    let L₀ : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ {p₀ - x}
    have hEFx_le : EFx ≤ EF := vectorSpan_mono ℝ Set.inter_subset_left
    have hL₀_le : L₀ ≤ EF := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hp₀F hxF))
    have hφ_EFx : ∀ w ∈ EFx, φ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hw
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only; rw [vsub_eq_sub, show a - b = (a - x) - (b - x) by abel, map_sub, ha.2.2, hb.2.2, sub_self]
    have hsup : EFx ⊔ L₀ = EF := by
      refine le_antisymm (sup_le hEFx_le hL₀_le) ?_
      -- Show every `a - b` (`a, b ∈ F`) lies in `EFx ⊔ L₀` by showing every `z - x` (`z ∈ F`) does!
      have hz_mem : ∀ z ∈ F, z - x ∈ EFx ⊔ L₀ := by
        intro z hz
        rw [← hPF.convexHull_extremePoints] at hz
        obtain ⟨ι, _, α, q, hα0, hα1, hq, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
        have hsub : (∑ i, α i • q i) - x = ∑ i, α i • (q i - x) := by
          simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hα1, one_smul]
        rw [hsub]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        by_cases hqx : q i = x
        · rw [hqx, sub_self]; exact Submodule.zero_mem _
        · have hπq : π (q i) ∈ F ∩ B_x := hπF (q i) (hq i) hqx
          have hpos : φ (q i - x) ≠ 0 := fun h0 => hqx ((hφ_zero _ (hFB (extremePoints_subset (hq i)))).mp h0)
          have hdecomp : q i - x = φ (q i - x) • ((π (q i) - p₀) + (p₀ - x)) := by
            simp only [π, sub_add_sub_cancel, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hpos, one_smul]
          rw [hdecomp]
          refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
          · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hπq ⟨hp₀F, hp₀Bx⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      intro w hw
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c a _ ha => Submodule.smul_mem _ c ha) hw
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only; rw [vsub_eq_sub, show a - b = (a - x) - (b - x) by abel]
      exact Submodule.sub_mem _ (hz_mem a ha) (hz_mem b hb)
    have hinf : EFx ⊓ L₀ = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hw1, hw2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw2
      have h0 := hφ_EFx _ hw1
      rw [map_smul, smul_eq_mul, hp₀_φ, mul_one] at h0
      rw [h0, zero_smul]; exact Submodule.zero_mem _
    have hL₀_dim : Module.finrank ℝ L₀ = 1 :=
      finrank_span_singleton (fun h0 => by rw [h0, map_zero] at hp₀_φ; norm_num at hp₀_φ)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq EFx L₀
    rw [hsup, hinf, finrank_bot, add_zero, hL₀_dim] at hmod
    exact hmod.symm
  have hBx_dim : faceDim B_x + 1 = faceDim B := by
    have hBBx : B ∩ B_x = B_x := Set.inter_eq_right.mpr (fun _ hz => hz.1)
    have h := hdim_drop B hP Set.Subset.rfl (extremePoints_subset hx) (hBBx.symm ▸ hBx_ne)
      (fun v hv hne => ⟨(hπ_mem v (Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hv⟩)).1,
        hπ_mem v (Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hv⟩)⟩)
    rwa [hBBx] at h
  -- Forward map on faces: `F ↦ F ∩ B_x`
  have hfwd : ∀ F : Set (Fin d → ℝ), IsExposedFace B F → x ∈ F → 1 ≤ faceDim F →
      IsExposedFace B_x (F ∩ B_x) ∧ faceDim (F ∩ B_x) + 1 = faceDim F := by
    intro F hF hxF hFdim
    have hFprop := exposedFace_convexHull_extremePoints hP hF
    rcases hF with ⟨hFB, _, u, h, hle, hFeq⟩
    have hux : u x = h := by rw [hFeq] at hxF; exact hxF.2
    have hπF : ∀ v ∈ F.extremePoints ℝ, v ≠ x → π v ∈ F ∩ B_x := by
      intro v hv hne
      have hvBV : v ∈ F ∩ B.extremePoints ℝ := hFprop.2.2 ▸ hv
      have hπv : π v ∈ B_x := hπ_mem v (Finset.mem_erase.mpr ⟨hne, hP.extremePoints_finite.mem_toFinset.mpr hvBV.2⟩)
      have huv : u v = h := by rw [hFeq] at hvBV; exact hvBV.1.2
      refine ⟨?_, hπv⟩
      rw [hFeq]
      refine ⟨hπv.1, ?_⟩
      simp only [π, map_add, map_smul, map_sub, smul_eq_mul, hux, huv, sub_self, mul_zero, add_zero]
    have hFBx_ne : (F ∩ B_x).Nonempty := by
      -- Since `1 ≤ faceDim F`, `F` has a vertex `v ≠ x`!
      have hex_v : ∃ v ∈ F.extremePoints ℝ, v ≠ x := by
        by_contra hall; push Not at hall
        have hF_eq : F = {x} := by
          rw [← hFprop.2.1.convexHull_extremePoints]
          have hext : F.extremePoints ℝ = {x} := by
            ext v; constructor
            · intro hv; exact Set.mem_singleton_iff.mpr (hall v hv)
            · rintro rfl; rw [hFprop.2.2]; exact ⟨hxF, hx⟩
          rw [hext, convexHull_singleton]
        rw [hF_eq, faceDim_singleton] at hFdim; omega
      obtain ⟨v, hv, hne⟩ := hex_v
      exact ⟨π v, hπF v hv hne⟩
    refine ⟨⟨Set.inter_subset_right, hFBx_ne, u, h, fun z hz => hle z hz.1, ?_⟩,
      hdim_drop F hFprop.2.1 hFB hxF hFBx_ne hπF⟩
    ext z; rw [Set.mem_inter_iff, hFeq]; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, huz⟩, hzBx⟩; exact ⟨hzBx, huz⟩
    · rintro ⟨hzBx, huz⟩; exact ⟨⟨hzBx.1, huz⟩, hzBx⟩
  -- Injectivity on exposed faces through `x`
  have hinj : ∀ F₁ F₂ : Set (Fin d → ℝ), IsExposedFace B F₁ → IsExposedFace B F₂ →
      x ∈ F₁ → x ∈ F₂ → F₁ ∩ B_x = F₂ ∩ B_x → F₁ = F₂ := by
    intro F₁ F₂ hF₁ hF₂ hx₁ hx₂ heq
    have h1 := exposedFace_convexHull_extremePoints hP hF₁
    have h2 := exposedFace_convexHull_extremePoints hP hF₂
    rw [h1.1, h2.1]
    congr 1
    ext v; constructor
    · rintro ⟨hv₁, hvV⟩
      refine ⟨?_, hvV⟩
      by_cases hvx : v = x
      · exact hvx ▸ hx₂
      · -- Show `π v ∈ F₁ ∩ B_x = F₂ ∩ B_x`, hence `v ∈ F₂`!
        rcases hF₁ with ⟨_, _, u₁, h₁, _, hEq₁⟩
        have hu1x : u₁ x = h₁ := by rw [hEq₁] at hx₁; exact hx₁.2
        have hu1v : u₁ v = h₁ := by rw [hEq₁] at hv₁; exact hv₁.2
        have hπv : π v ∈ B_x := hπ_mem v (Finset.mem_erase.mpr ⟨hvx, hP.extremePoints_finite.mem_toFinset.mpr hvV⟩)
        have hπ1 : π v ∈ F₁ ∩ B_x := ⟨by rw [hEq₁]; exact ⟨hπv.1, by simp [π, hu1x, hu1v]⟩, hπv⟩
        have hπ2 : π v ∈ F₂ := (heq ▸ hπ1).1
        rcases hF₂ with ⟨_, _, u₂, h₂, hle₂, hEq₂⟩
        have hu2x : u₂ x = h₂ := by rw [hEq₂] at hx₂; exact hx₂.2
        have hu2π : u₂ (π v) = h₂ := by rw [hEq₂] at hπ2; exact hπ2.2
        have hpos : 0 < φ (v - x) := by linarith [hφ_ge2 v hvV hvx]
        have hu2π' : h₂ + (φ (v - x))⁻¹ * (u₂ v - h₂) = h₂ := by
          simpa [π, map_add, map_smul, map_sub, smul_eq_mul, hu2x] using hu2π
        have hu2v : u₂ v = h₂ := by
          have : (φ (v - x))⁻¹ * (u₂ v - h₂) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · exact absurd (inv_eq_zero.mp h0) hpos.ne'
          · linarith
        rw [hEq₂]; exact ⟨extremePoints_subset hvV, hu2v⟩
    · rintro ⟨hv₂, hvV⟩
      refine ⟨?_, hvV⟩
      by_cases hvx : v = x
      · exact hvx ▸ hx₁
      · rcases hF₂ with ⟨_, _, u₂, h₂, _, hEq₂⟩
        have hu2x : u₂ x = h₂ := by rw [hEq₂] at hx₂; exact hx₂.2
        have hu2v : u₂ v = h₂ := by rw [hEq₂] at hv₂; exact hv₂.2
        have hπv : π v ∈ B_x := hπ_mem v (Finset.mem_erase.mpr ⟨hvx, hP.extremePoints_finite.mem_toFinset.mpr hvV⟩)
        have hπ2 : π v ∈ F₂ ∩ B_x := ⟨by rw [hEq₂]; exact ⟨hπv.1, by simp [π, hu2x, hu2v]⟩, hπv⟩
        have hπ1 : π v ∈ F₁ := (heq.symm ▸ hπ2).1
        rcases hF₁ with ⟨_, _, u₁, h₁, _, hEq₁⟩
        have hu1x : u₁ x = h₁ := by rw [hEq₁] at hx₁; exact hx₁.2
        have hu1π : u₁ (π v) = h₁ := by rw [hEq₁] at hπ1; exact hπ1.2
        have hpos : 0 < φ (v - x) := by linarith [hφ_ge2 v hvV hvx]
        have hu1π' : h₁ + (φ (v - x))⁻¹ * (u₁ v - h₁) = h₁ := by
          simpa [π, map_add, map_smul, map_sub, smul_eq_mul, hu1x] using hu1π
        have hu1v : u₁ v = h₁ := by
          have : (φ (v - x))⁻¹ * (u₁ v - h₁) = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · exact absurd (inv_eq_zero.mp h0) hpos.ne'
          · linarith
        rw [hEq₁]; exact ⟨extremePoints_subset hvV, hu1v⟩
  -- Surjectivity onto exposed faces of `B_x`
  have hsurj : ∀ G : Set (Fin d → ℝ), IsExposedFace B_x G →
      ∃ F : Set (Fin d → ℝ), IsExposedFace B F ∧ x ∈ F ∧ 1 ≤ faceDim F ∧ F ∩ B_x = G := by
    intro G ⟨hGBx, ⟨g₀, hg₀⟩, w, c, hwle, hGeq⟩
    let u : (Fin d → ℝ) →ₗ[ℝ] ℝ := w - (c - w x) • φ
    have hu_sub : ∀ z, u z - u x = w (z - x) - (c - w x) * φ (z - x) := fun z => by
      rw [← map_sub u]
      simp [u, smul_eq_mul]
    have hu_v : ∀ v ∈ B.extremePoints ℝ, u v ≤ u x := by
      intro v hv
      by_cases hvx : v = x
      · rw [hvx]
      · have hπv : π v ∈ B_x := hπ_mem v (Finset.mem_erase.mpr ⟨hvx, hP.extremePoints_finite.mem_toFinset.mpr hv⟩)
        have hpos : 0 < φ (v - x) := by linarith [hφ_ge2 v hv hvx]
        have h1 : w (π v) ≤ c := hwle (π v) hπv
        have h2 : w (π v - x) = (φ (v - x))⁻¹ * w (v - x) := by
          simp [π, map_smul, smul_eq_mul]
        rw [map_sub] at h2
        have h3 : (φ (v - x))⁻¹ * w (v - x) ≤ c - w x := by linarith
        have h4 : w (v - x) ≤ (c - w x) * φ (v - x) := by
          have := mul_le_mul_of_nonneg_right h3 hpos.le
          have hsimp : (φ (v - x))⁻¹ * w (v - x) * φ (v - x) = w (v - x) := by
            rw [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
          linarith
        have := hu_sub v
        linarith
    have hu_B : ∀ z ∈ B, u z ≤ u x := by
      intro z hz
      rw [← hP.convexHull_extremePoints] at hz
      obtain ⟨ι, _, α, q, hα0, hα1, hq, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
      rw [map_sum]
      calc ∑ i, u (α i • q i) = ∑ i, α i * u (q i) :=
            Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        _ ≤ ∑ i, α i * u x := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu_v _ (hq i)) (hα0 i)
        _ = u x := by rw [← Finset.sum_mul, hα1, one_mul]
    let F : Set (Fin d → ℝ) := {z ∈ B | u z = u x}
    have hFexp : IsExposedFace B F := ⟨fun _ hz => hz.1, ⟨x, extremePoints_subset hx, rfl⟩, u, u x, hu_B, rfl⟩
    have hxF : x ∈ F := ⟨extremePoints_subset hx, rfl⟩
    have hFBx_eq : F ∩ B_x = G := by
      ext z; rw [Set.mem_inter_iff, hGeq]
      simp only [F, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨_, huz⟩, hzBx⟩
        have h1 := hu_sub z
        rw [hzBx.2, map_sub, mul_one] at h1
        exact ⟨hzBx, by linarith⟩
      · rintro ⟨hzBx, hwz⟩
        have h1 := hu_sub z
        rw [hzBx.2, map_sub, mul_one] at h1
        exact ⟨⟨hzBx.1, by linarith⟩, hzBx⟩
    have hFdim : 1 ≤ faceDim F := by
      have hg₀F : g₀ ∈ F := (hFBx_eq.symm ▸ hg₀).1
      have hg₀ne : g₀ - x ≠ 0 := by
        intro h0
        have := (hGBx hg₀).2
        rw [h0, map_zero] at this; norm_num at this
      have hle : Submodule.span ℝ {g₀ - x} ≤ vectorSpan ℝ F :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hg₀F hxF))
      have h1 : Module.finrank ℝ (Submodule.span ℝ {g₀ - x}) = 1 := finrank_span_singleton hg₀ne
      have h2 := Submodule.finrank_mono hle
      unfold faceDim; omega
    exact ⟨F, hFexp, hxF, hFdim, hFBx_eq⟩
  exact ⟨B_x, φ, hφ_nn, hφ_zero, hφ_ge2, rfl, hBx_poly, hBx_ne, hBx_dim, hfwd, hinj, hsurj⟩

/-- Finite set of all exposed faces of a polytope `B` of dimension `r`. -/
private noncomputable def exposedFacesOfDim {d : ℕ} (B : Set (Fin d → ℝ)) (hP : IsPolytope B)
    (r : ℕ) : Finset (Set (Fin d → ℝ)) :=
  (hP.extremePoints_finite.toFinset.powerset.image (fun S : Finset (Fin d → ℝ) =>
    convexHull ℝ (S : Set (Fin d → ℝ)))).filter fun F => IsExposedFace B F ∧ faceDim F = r

private lemma mem_exposedFacesOfDim {d : ℕ} {B : Set (Fin d → ℝ)} (hP : IsPolytope B)
    {r : ℕ} {F : Set (Fin d → ℝ)} :
    F ∈ exposedFacesOfDim B hP r ↔ IsExposedFace B F ∧ faceDim F = r := by
  unfold exposedFacesOfDim
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨hF, _⟩
  have hFprop := exposedFace_convexHull_extremePoints hP hF
  let V := hP.extremePoints_finite.toFinset
  let SF := V.filter fun v => v ∈ F
  refine Finset.mem_image.mpr ⟨SF, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  have hcoe : (SF : Set (Fin d → ℝ)) = F ∩ B.extremePoints ℝ := by ext v; simp [SF, V, and_comm]
  rw [hcoe, ← hFprop.1]

/-- Face-count lower bound for an `m`-polytope `B` (Section 8, Lemma 8.1):
every `m`-polytope has at least `C(m + 1, r + 1)` exposed `r`-faces (`r ≤ m`),
and if `m ≥ 2` and `#vert(B) ≥ m + 2` then it has at least `m + 2` vertices and
at least `C(m + 1, 2) + 1` edges. -/
private theorem polytope_face_counts {d : ℕ} :
    ∀ m : ℕ, ∀ (B : Set (Fin d → ℝ)) (hP : IsPolytope B), B.Nonempty → faceDim B = m →
      (∀ r ≤ m, Nat.choose (m + 1) (r + 1) ≤ (exposedFacesOfDim B hP r).card) ∧
      (2 ≤ m → m + 2 ≤ (hP.extremePoints_finite.toFinset).card →
        m + 2 ≤ (exposedFacesOfDim B hP 0).card ∧
        Nat.choose (m + 1) 2 + 1 ≤ (exposedFacesOfDim B hP 1).card) := by
  intro m
  induction m with
  | zero =>
    intro B hP hBne hdim
    refine ⟨fun r hr => ?_, fun hm => by omega⟩
    have hr0 : r = 0 := by omega
    subst hr0
    have hmem : B ∈ exposedFacesOfDim B hP 0 := (mem_exposedFacesOfDim hP).mpr ⟨exposedFace_self hBne, hdim⟩
    have := Finset.card_pos.mpr ⟨B, hmem⟩
    simpa using this
  | succ m ih =>
    intro B hP hBne hdim
    let V := hP.extremePoints_finite.toFinset
    have hV_coe : (V : Set (Fin d → ℝ)) = B.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
    have hV_ne : V.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hB0 : B = ∅ := by
        rw [← hP.convexHull_extremePoints, ← hV_coe, hempty, Finset.coe_empty, convexHull_empty]
      exact hBne.ne_empty hB0
    have hpart1 : ∀ r ≤ m + 1, Nat.choose (m + 2) (r + 1) ≤ (exposedFacesOfDim B hP r).card := by
      intro r hr
      by_cases hrm : r = m + 1
      · subst hrm
        have hmem : B ∈ exposedFacesOfDim B hP (m + 1) :=
          (mem_exposedFacesOfDim hP).mpr ⟨exposedFace_self hBne, hdim⟩
        have := Finset.card_pos.mpr ⟨B, hmem⟩
        simpa [Nat.choose_self] using this
      · have hr_le : r ≤ m := by omega
        obtain ⟨w₀, hw₀V⟩ := hV_ne
        have hw₀_exp : IsExposedFace B {w₀} := singleton_extremePoint_isExposedFace hP (hP.extremePoints_finite.mem_toFinset.mp hw₀V)
        have hw₀_neB : ({w₀} : Set (Fin d → ℝ)) ≠ B := by
          intro heq; have := faceDim_singleton w₀; rw [heq, hdim] at this; omega
        obtain ⟨G, hGexp, _, hGdim⟩ := exposedFace_tilting_facet hP hw₀_exp hw₀_neB
        have hGdim' : faceDim G = m := by omega
        have hGprop := exposedFace_convexHull_extremePoints hP hGexp
        -- Pick a vertex `w ∈ V \ G`
        have hex_w : ∃ w ∈ V, w ∉ G := by
          by_contra hall; push Not at hall
          have hBG : B ⊆ G := by
            rw [← hP.convexHull_extremePoints, ← hV_coe]
            exact convexHull_min (fun v hv => hall v hv) hGprop.2.1.convex
          have : G = B := Set.Subset.antisymm hGexp.1 hBG
          rw [this, hdim] at hGdim'; omega
        obtain ⟨w, hwV, hwnotG⟩ := hex_w
        let A₁ := (exposedFacesOfDim B hP r).filter fun F => F ⊆ G
        let A₂ := (exposedFacesOfDim B hP r).filter fun F => w ∈ F
        have hdisj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro F hF1 hF2
          exact hwnotG ((Finset.mem_filter.mp hF1).2 (Finset.mem_filter.mp hF2).2)
        have hunion_le : A₁.card + A₂.card ≤ (exposedFacesOfDim B hP r).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hA₁_ge : Nat.choose (m + 1) (r + 1) ≤ A₁.card := by
          have hsub : exposedFacesOfDim G hGprop.2.1 r ⊆ A₁ := by
            intro F hF
            rw [mem_exposedFacesOfDim] at hF
            exact Finset.mem_filter.mpr
              ⟨(mem_exposedFacesOfDim hP).mpr ⟨exposedFace_trans hP hGexp hF.1, hF.2⟩, hF.1.1⟩
          exact ((ih G hGprop.2.1 hGexp.2.1 hGdim').1 r hr_le).trans (Finset.card_le_card hsub)
        have hA₂_ge : Nat.choose (m + 1) r ≤ A₂.card := by
          cases r with
          | zero =>
            have hw_mem : {w} ∈ A₂ := Finset.mem_filter.mpr
              ⟨(mem_exposedFacesOfDim hP).mpr ⟨singleton_extremePoint_isExposedFace hP (hP.extremePoints_finite.mem_toFinset.mp hwV),
                faceDim_singleton w⟩, Set.mem_singleton w⟩
            have := Finset.card_pos.mpr ⟨{w}, hw_mem⟩
            simpa using this
          | succ r' =>
            obtain ⟨Bw, _, _, _, _, _, hPBw, hBw_ne, hBw_dim, hfwd, hinj, hsurj⟩ :=
              exists_vertexFigure hP (hP.extremePoints_finite.mem_toFinset.mp hwV) (by omega)
            have hBw_dim' : faceDim Bw = m := by omega
            have hr'_le : r' ≤ m := by omega
            -- Bijection `F ↦ F ∩ Bw` from `A₂` to `exposedFacesOfDim Bw hPBw r'`
            have himg : A₂.image (fun F => F ∩ Bw) = exposedFacesOfDim Bw hPBw r' := by
              ext G'; constructor
              · intro hG'
                obtain ⟨F, hFA₂, rfl⟩ := Finset.mem_image.mp hG'
                have hF := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hFA₂).1
                have hwF : w ∈ F := (Finset.mem_filter.mp hFA₂).2
                have hf := hfwd F hF.1 hwF (by omega)
                exact (mem_exposedFacesOfDim hPBw).mpr ⟨hf.1, by omega⟩
              · intro hG'
                rw [mem_exposedFacesOfDim] at hG'
                obtain ⟨F, hFexp, hwF, hFdim1, hFBw⟩ := hsurj G' hG'.1
                have hf := hfwd F hFexp hwF hFdim1
                have hFdim : faceDim F = r' + 1 := by rw [hFBw, hG'.2] at hf; omega
                refine Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr
                  ⟨(mem_exposedFacesOfDim hP).mpr ⟨hFexp, hFdim⟩, hwF⟩, hFBw⟩
            have hinj_on : Set.InjOn (fun F => F ∩ Bw) (A₂ : Set (Set (Fin d → ℝ))) := by
              intro F₁ hF₁ F₂ hF₂ heq
              have h1 := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hF₁).1
              have h2 := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hF₂).1
              exact hinj F₁ F₂ h1.1 h2.1 (Finset.mem_filter.mp hF₁).2 (Finset.mem_filter.mp hF₂).2 heq
            have hcard_eq : A₂.card = (exposedFacesOfDim Bw hPBw r').card := by
              rw [← himg, Finset.card_image_of_injOn hinj_on]
            rw [hcard_eq]
            exact (ih Bw hPBw hBw_ne hBw_dim').1 r' hr'_le
        have hpascal : Nat.choose (m + 2) (r + 1) = Nat.choose (m + 1) r + Nat.choose (m + 1) (r + 1) :=
          Nat.choose_succ_succ (m + 1) r
        omega
    refine ⟨hpart1, fun hm2 hVge => ?_⟩
    -- Part 2: `m + 1 ≥ 2` and `V.card ≥ m + 3`
    have hcard0 : m + 1 + 2 ≤ (exposedFacesOfDim B hP 0).card := by
      have hinj0 : Function.Injective (fun w : Fin d → ℝ => ({w} : Set (Fin d → ℝ))) :=
        Set.singleton_injective
      have hsub0 : V.image (fun w => ({w} : Set (Fin d → ℝ))) ⊆ exposedFacesOfDim B hP 0 := by
        intro F hF
        obtain ⟨w, hwV, rfl⟩ := Finset.mem_image.mp hF
        exact (mem_exposedFacesOfDim hP).mpr ⟨singleton_extremePoint_isExposedFace hP (hP.extremePoints_finite.mem_toFinset.mp hwV),
          faceDim_singleton w⟩
      calc m + 1 + 2 ≤ V.card := hVge
        _ = (V.image (fun w => ({w} : Set (Fin d → ℝ)))).card := (Finset.card_image_of_injective V hinj0).symm
        _ ≤ (exposedFacesOfDim B hP 0).card := Finset.card_le_card hsub0
    -- Double count `(w, E)` with `w ∈ V`, `E ∈ exposedFacesOfDim B hP 1`, `w ∈ E`!
    let edges := exposedFacesOfDim B hP 1
    have hdeg_ge : ∀ w ∈ V, m + 1 ≤ (edges.filter fun E => w ∈ E).card := by
      intro w hwV
      obtain ⟨Bw, _, _, _, _, _, hPBw, hBw_ne, hBw_dim, hfwd, hinj, hsurj⟩ :=
        exists_vertexFigure hP (hP.extremePoints_finite.mem_toFinset.mp hwV) (by omega)
      have hBw_dim' : faceDim Bw = m := by omega
      have himg : (edges.filter fun E => w ∈ E).image (fun E => E ∩ Bw) = exposedFacesOfDim Bw hPBw 0 := by
        ext G'; constructor
        · intro hG'
          obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hG'
          have hE1 := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hE).1
          have hwE : w ∈ E := (Finset.mem_filter.mp hE).2
          have hf := hfwd E hE1.1 hwE (by omega)
          exact (mem_exposedFacesOfDim hPBw).mpr ⟨hf.1, by omega⟩
        · intro hG'
          rw [mem_exposedFacesOfDim] at hG'
          obtain ⟨E, hEexp, hwE, hEdim1, hEBw⟩ := hsurj G' hG'.1
          have hf := hfwd E hEexp hwE hEdim1
          have hEdim : faceDim E = 1 := by rw [hEBw, hG'.2] at hf; omega
          exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
            ⟨(mem_exposedFacesOfDim hP).mpr ⟨hEexp, hEdim⟩, hwE⟩, hEBw⟩
      have hinj_on : Set.InjOn (fun E => E ∩ Bw) ((edges.filter fun E => w ∈ E) : Set (Set (Fin d → ℝ))) := by
        intro E₁ hE₁ E₂ hE₂ heq
        have h1 := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hE₁).1
        have h2 := (mem_exposedFacesOfDim hP).mp (Finset.mem_filter.mp hE₂).1
        exact hinj E₁ E₂ h1.1 h2.1 (Finset.mem_filter.mp hE₁).2 (Finset.mem_filter.mp hE₂).2 heq
      rw [← Finset.card_image_of_injOn hinj_on, himg]
      have h0 := (ih Bw hPBw hBw_ne hBw_dim').1 0 (Nat.zero_le m)
      simpa using h0
    have hedge_verts : ∀ E ∈ edges, (V.filter fun w => w ∈ E).card = 2 := by
      intro E hE
      have hE1 := (mem_exposedFacesOfDim hP).mp hE
      have hEprop := exposedFace_convexHull_extremePoints hP hE1.1
      have h2 := oneDim_polytope_card_extremePoints hEprop.2.1 hE1.2
      have hset_eq : V.filter (fun w => w ∈ E) = hEprop.2.1.extremePoints_finite.toFinset := by
        ext w; simp [V, hEprop.2.2, and_comm]
      rw [hset_eq, h2]
    have hdouble : 2 * edges.card = ∑ w ∈ V, (edges.filter fun E => w ∈ E).card := by
      have hL : ∑ E ∈ edges, (V.filter fun w => w ∈ E).card = 2 * edges.card := by
        rw [Finset.sum_congr rfl hedge_verts, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hL]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hsum_ge : V.card * (m + 1) ≤ ∑ w ∈ V, (edges.filter fun E => w ∈ E).card := by
      calc V.card * (m + 1) = ∑ _w ∈ V, (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ V, (edges.filter fun E => w ∈ E).card := Finset.sum_le_sum hdeg_ge
    have hprod_ge : (m + 3) * (m + 1) ≤ 2 * edges.card := by
      have h1 : (m + 3) * (m + 1) ≤ V.card * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
      omega
    have hchoose2 : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(m + 2) * k, by rw [hk]; ring⟩
        · refine ⟨(k + 1) * (m + 1), ?_⟩
          have hm2 : m + 2 = 2 * (k + 1) := by omega
          rw [hm2]; ring
      exact Nat.mul_div_cancel' heven
    have hcard1 : Nat.choose (m + 2) 2 + 1 ≤ edges.card := by
      have hm1 : 1 ≤ m := by omega
      have hmul : (m + 2) * (m + 1) + 2 ≤ (m + 3) * (m + 1) := by nlinarith
      omega
    exact ⟨hcard0, hcard1⟩

/-- Sum of binomial coefficients `∑_{r = 0}^{k - 2} C(k, r + 1) = 2^k - 2` for `k ≥ 2`. -/
private lemma sum_choose_inner {k : ℕ} (hk : 2 ≤ k) :
    ∑ r ∈ Finset.range (k - 1), Nat.choose k (r + 1) = 2 ^ k - 2 := by
  have hfull : ∑ j ∈ Finset.range (k + 1), Nat.choose k j = 2 ^ k := Nat.sum_range_choose k
  rw [Finset.sum_range_succ, Nat.choose_self] at hfull
  have hsplit : ∑ j ∈ Finset.range k, Nat.choose k j =
      (∑ r ∈ Finset.range (k - 1), Nat.choose k (r + 1)) + Nat.choose k 0 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, Finset.sum_range_succ']
    rw [← hk1]
  rw [hsplit, Nat.choose_zero_right] at hfull
  omega

/-- **Lemma 8.1 (`\label{simple}`):** At an unmarked vertex `x ∈ vert(K) \ Q`, every
positive-dimensional exposed face `F` through `x` is the smallest exposed face `F(q)` containing
`{x, q}` for a unique mark `q ∈ Q`, and `x` lies on exactly `d` edges of `K`. -/
private theorem lemma_simple {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQvert : (Q : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    {x : Fin d → ℝ} (hxV : x ∈ K.extremePoints ℝ) (hxQ : x ∉ Q) :
    let minFace : (Fin d → ℝ) → Set (Fin d → ℝ) := fun q =>
      ⋂₀ {F : Set (Fin d → ℝ) | IsExposedFace K F ∧ x ∈ F ∧ q ∈ F}
    (∀ q ∈ Q, IsExposedFace K (minFace q) ∧ x ∈ minFace q ∧ q ∈ minFace q ∧ 1 ≤ faceDim (minFace q)) ∧
    (∀ F : Set (Fin d → ℝ), IsExposedFace K F → x ∈ F → 1 ≤ faceDim F →
      ∃! q : Fin d → ℝ, q ∈ Q ∧ minFace q = F) ∧
    ((exposedFacesOfDim K hPoly 1).filter fun E => x ∈ E).card = d := by
  intro minFace
  let V := hPoly.extremePoints_finite.toFinset
  have hV_coe : (V : Set (Fin d → ℝ)) = K.extremePoints ℝ := hPoly.extremePoints_finite.coe_toFinset
  -- Show `minFace q` is a finite intersection of exposed faces, hence an exposed face!
  have hminFace_prop : ∀ q ∈ Q,
      IsExposedFace K (minFace q) ∧ x ∈ minFace q ∧ q ∈ minFace q ∧ 1 ≤ faceDim (minFace q) := by
    intro q hqQ
    have hqx : q ≠ x := fun h => hxQ (h ▸ hqQ)
    let allFaces : Finset (Set (Fin d → ℝ)) :=
      (V.powerset.image (fun S : Finset (Fin d → ℝ) => convexHull ℝ (S : Set (Fin d → ℝ)))).filter
        fun F => IsExposedFace K F ∧ x ∈ F ∧ q ∈ F
    have hall_iff : ∀ F, F ∈ allFaces ↔ IsExposedFace K F ∧ x ∈ F ∧ q ∈ F := by
      intro F; simp only [allFaces, Finset.mem_filter, and_iff_right_iff_imp]
      rintro ⟨hF, _, _⟩
      have hFprop := exposedFace_convexHull_extremePoints hPoly hF
      let SF := V.filter fun v => v ∈ F
      refine Finset.mem_image.mpr ⟨SF, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      have hcoe : (SF : Set (Fin d → ℝ)) = F ∩ K.extremePoints ℝ := by ext v; simp [SF, V, and_comm]
      rw [hcoe, ← hFprop.1]
    have hK_mem : K ∈ allFaces := (hall_iff K).mpr
      ⟨exposedFace_self hK.nonempty, extremePoints_subset hxV, extremePoints_subset (hQvert hqQ)⟩
    have hmin_eq : minFace q = ⋂ F ∈ allFaces, F := by
      ext z; simp only [minFace, Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_iInter, hall_iff]
    -- Finite nonempty intersection of exposed faces containing `{x, q}` is an exposed face
    have hinter_exp : ∀ (S : Finset (Set (Fin d → ℝ))), S.Nonempty →
        (∀ F ∈ S, IsExposedFace K F ∧ x ∈ F ∧ q ∈ F) →
        IsExposedFace K (⋂ F ∈ S, F) ∧ x ∈ (⋂ F ∈ S, F) ∧ q ∈ (⋂ F ∈ S, F) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
      | @insert A S hA ih =>
        intro _ hS
        have hA_prop := hS A (Finset.mem_insert_self _ _)
        by_cases hSe : S = ∅
        · subst hSe
          simpa using hA_prop
        · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
          have hS_ih := ih hSne fun F hF => hS F (Finset.mem_insert_of_mem hF)
          have heq : (⋂ F ∈ insert A S, F) = A ∩ (⋂ F ∈ S, F) := by
            ext z; simp
          rw [heq]
          refine ⟨exposedFace_inter hA_prop.1 hS_ih.1 ⟨x, hA_prop.2.1, hS_ih.2.1⟩,
            ⟨hA_prop.2.1, hS_ih.2.1⟩, ⟨hA_prop.2.2, hS_ih.2.2⟩⟩
    have hres := hinter_exp allFaces ⟨K, hK_mem⟩ (fun F hF => (hall_iff F).mp hF)
    rw [← hmin_eq] at hres
    have hdim1 : 1 ≤ faceDim (minFace q) := by
      have hne0 : q - x ≠ 0 := sub_ne_zero.mpr hqx
      have hle : Submodule.span ℝ {q - x} ≤ vectorSpan ℝ (minFace q) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hres.2.2 hres.2.1))
      have h1 : Module.finrank ℝ (Submodule.span ℝ {q - x}) = 1 := finrank_span_singleton hne0
      have h2 := Submodule.finrank_mono hle
      unfold faceDim; omega
    exact ⟨hres.1, hres.2.1, hres.2.2, hdim1⟩
  have hminFace_le : ∀ {q : Fin d → ℝ} {F : Set (Fin d → ℝ)},
      IsExposedFace K F → x ∈ F → q ∈ F → minFace q ⊆ F := by
    intro q F hF hxF hqF z hz
    exact hz F ⟨hF, hxF, hqF⟩
  -- Strong induction on `k = faceDim F` (`1 ≤ k`)
  have hind : ∀ k : ℕ, 1 ≤ k → ∀ F : Set (Fin d → ℝ),
      IsExposedFace K F → x ∈ F → faceDim F = k →
      (∃! q : Fin d → ℝ, q ∈ Q ∧ minFace q = F) ∧
      ((exposedFacesOfDim K hPoly 1).filter fun E => E ⊆ F ∧ x ∈ E).card = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 F hF hxF hFdim
      have hFprop := exposedFace_convexHull_extremePoints hPoly hF
      have hQcount : (Q.filter fun q => q ∈ F).card = 2 ^ k - 1 := by
        rw [← hFdim]
        exact lemma_counts hd hK hPoly hQvert hQcard hAntip hI hF ⟨x, ⟨hxF, hxV⟩, hxQ⟩
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        -- `F` is an edge: `F` has exactly 2 vertices (`x` and some `q₀`) and `1` mark!
        have hQ1 : (Q.filter fun q => q ∈ F).card = 1 := by simpa using hQcount
        obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hQ1
        have hq₀_mem : q₀ ∈ Q.filter fun q => q ∈ F := by rw [hq₀_eq]; simp
        have hq₀Q : q₀ ∈ Q := (Finset.mem_filter.mp hq₀_mem).1
        have hq₀F : q₀ ∈ F := (Finset.mem_filter.mp hq₀_mem).2
        have hq₀x : q₀ ≠ x := fun h => hxQ (h ▸ hq₀Q)
        have hF_ext_eq : F.extremePoints ℝ = {x, q₀} := by
          have h2 := oneDim_polytope_card_extremePoints hFprop.2.1 hFdim
          have hsub : ({x, q₀} : Finset (Fin d → ℝ)) ⊆ hFprop.2.1.extremePoints_finite.toFinset := by
            intro v hv; rw [Finset.mem_insert, Finset.mem_singleton] at hv
            rw [Set.Finite.mem_toFinset, hFprop.2.2]
            rcases hv with rfl | rfl
            · exact ⟨hxF, hxV⟩
            · exact ⟨hq₀F, hQvert hq₀Q⟩
          have hcard2 : ({x, q₀} : Finset (Fin d → ℝ)).card = 2 := Finset.card_pair hq₀x.symm
          have heq_fin := Finset.eq_of_subset_of_card_le hsub (by omega)
          ext v; rw [← Set.Finite.mem_toFinset hFprop.2.1.extremePoints_finite, ← heq_fin]; simp
        have hmin_eq : minFace q₀ = F := by
          apply Set.Subset.antisymm (hminFace_le hF hxF hq₀F)
          rw [← hFprop.2.1.convexHull_extremePoints, hF_ext_eq]
          have hm := hminFace_prop q₀ hq₀Q
          have hmPoly := (exposedFace_convexHull_extremePoints hPoly hm.1).2.1
          exact convexHull_min (fun v hv => by
            rcases hv with rfl | rfl
            · exact hm.2.1
            · exact hm.2.2.1) hmPoly.convex
        refine ⟨⟨q₀, ⟨hq₀Q, hmin_eq⟩, ?_⟩, ?_⟩
        · rintro q ⟨hqQ, hqmin⟩
          have hqF : q ∈ F := by rw [← hqmin]; exact (hminFace_prop q hqQ).2.2.1
          have : q ∈ Q.filter fun q => q ∈ F := Finset.mem_filter.mpr ⟨hqQ, hqF⟩
          rw [hq₀_eq, Finset.mem_singleton] at this; exact this
        · have hedge_eq : (exposedFacesOfDim K hPoly 1).filter (fun E => E ⊆ F ∧ x ∈ E) = {F} := by
            ext E; simp only [Finset.mem_filter, mem_exposedFacesOfDim, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hE, hEdim⟩, hEF, hxE⟩
              have hEprop := exposedFace_convexHull_extremePoints hPoly hE
              have hE2 := oneDim_polytope_card_extremePoints hEprop.2.1 hEdim
              have hsub : hEprop.2.1.extremePoints_finite.toFinset ⊆ hFprop.2.1.extremePoints_finite.toFinset := by
                intro v hv; rw [Set.Finite.mem_toFinset, hEprop.2.2] at hv
                rw [Set.Finite.mem_toFinset, hFprop.2.2]; exact ⟨hEF hv.1, hv.2⟩
              have hF2 := oneDim_polytope_card_extremePoints hFprop.2.1 hFdim
              have heq_v := Finset.eq_of_subset_of_card_le hsub (by omega)
              rw [← hEprop.2.1.convexHull_extremePoints, ← hFprop.2.1.convexHull_extremePoints]
              congr 1; ext v
              rw [← Set.Finite.mem_toFinset hEprop.2.1.extremePoints_finite,
                ← Set.Finite.mem_toFinset hFprop.2.1.extremePoints_finite, heq_v]
            · rintro rfl; exact ⟨⟨hF, hFdim⟩, Set.Subset.rfl, hxF⟩
          rw [hedge_eq, Finset.card_singleton]
      · -- `k ≥ 2`: use vertex figure `B_F` of `F` at `x` (`faceDim B_F = k - 1 ≥ 1`)!
        have hk2 : 2 ≤ k := by omega
        have hxF_ext : x ∈ F.extremePoints ℝ := by rw [hFprop.2.2]; exact ⟨hxF, hxV⟩
        obtain ⟨BF, _, _, _, _, _, hPBF, hBF_ne, hBF_dim, hfwd, hinj, hsurj⟩ :=
          exists_vertexFigure hFprop.2.1 hxF_ext (by omega)
        have hBF_dim' : faceDim BF = k - 1 := by omega
        -- Proper positive-dimensional exposed faces of `F` through `x`
        let propFaces : Finset (Set (Fin d → ℝ)) :=
          (Finset.range (k - 1)).biUnion fun r =>
            (exposedFacesOfDim F hFprop.2.1 (r + 1)).filter fun G => x ∈ G
        have hprop_iff : ∀ G, G ∈ propFaces ↔
            IsExposedFace F G ∧ x ∈ G ∧ 1 ≤ faceDim G ∧ faceDim G ≤ k - 1 := by
          intro G; simp only [propFaces, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
            mem_exposedFacesOfDim]
          constructor
          · rintro ⟨r, hr, ⟨hG, hGdim⟩, hxG⟩; exact ⟨hG, hxG, by omega, by omega⟩
          · rintro ⟨hG, hxG, h1, h2⟩; exact ⟨faceDim G - 1, by omega, ⟨hG, by omega⟩, hxG⟩
        -- Bijection with nonempty proper exposed faces of `BF`
        let propBF : Finset (Set (Fin d → ℝ)) :=
          (Finset.range (k - 1)).biUnion fun r => exposedFacesOfDim BF hPBF r
        have hdisj_BF : (Finset.range (k - 1) : Set ℕ).PairwiseDisjoint (fun r => exposedFacesOfDim BF hPBF r) := by
          intro r₁ _ r₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro G h1 h2
          rw [mem_exposedFacesOfDim] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        have hpropBF_card : propBF.card = ∑ r ∈ Finset.range (k - 1), (exposedFacesOfDim BF hPBF r).card :=
          Finset.card_biUnion hdisj_BF
        have hbij_img : propFaces.image (fun G => G ∩ BF) = propBF := by
          ext G'; constructor
          · intro hG'
            obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
            have hGp := (hprop_iff G).mp hG
            have hf := hfwd G hGp.1 hGp.2.1 hGp.2.2.1
            refine Finset.mem_biUnion.mpr ⟨faceDim (G ∩ BF), Finset.mem_range.mpr (by omega),
              (mem_exposedFacesOfDim hPBF).mpr ⟨hf.1, rfl⟩⟩
          · intro hG'
            obtain ⟨r, hr, hG'r⟩ := Finset.mem_biUnion.mp hG'
            rw [Finset.mem_range] at hr
            rw [mem_exposedFacesOfDim] at hG'r
            obtain ⟨G, hGexp, hxG, hGdim1, hGBF⟩ := hsurj G' hG'r.1
            have hf := hfwd G hGexp hxG hGdim1
            have hGdim : faceDim G = r + 1 := by rw [hGBF, hG'r.2] at hf; omega
            refine Finset.mem_image.mpr ⟨G, (hprop_iff G).mpr ⟨hGexp, hxG, by omega, by omega⟩, hGBF⟩
        have hbij_inj : Set.InjOn (fun G => G ∩ BF) (propFaces : Set (Set (Fin d → ℝ))) := by
          intro G₁ h1 G₂ h2 heq
          have hp1 := (hprop_iff G₁).mp h1
          have hp2 := (hprop_iff G₂).mp h2
          exact hinj G₁ G₂ hp1.1 hp2.1 hp1.2.1 hp2.2.1 heq
        have hprop_card_eq : propFaces.card = propBF.card := by
          rw [← hbij_img, Finset.card_image_of_injOn hbij_inj]
        -- By IH, every `G ∈ propFaces` has a unique mark `q_G ∈ Q ∩ F` with `minFace q_G = G`!
        have hex_mark : ∀ G ∈ propFaces, ∃ q ∈ Q.filter (fun q => q ∈ F), minFace q = G := by
          intro G hG
          have hGp := (hprop_iff G).mp hG
          have hGK : IsExposedFace K G := exposedFace_trans hPoly hF hGp.1
          obtain ⟨q, ⟨hqQ, hqmin⟩, _⟩ := (ih (faceDim G) (by omega) hGp.2.2.1 G hGK hGp.2.1 rfl).1
          have hqF : q ∈ F := hGp.1.1 (hqmin ▸ (hminFace_prop q hqQ).2.2.1)
          exact ⟨q, Finset.mem_filter.mpr ⟨hqQ, hqF⟩, hqmin⟩
        choose qOf hqOf_mem hqOf_min using hex_mark
        let Q_prop : Finset (Fin d → ℝ) := propFaces.attach.image fun G => qOf G.1 G.2
        have hQ_prop_sub : Q_prop ⊆ Q.filter (fun q => q ∈ F) := by
          intro q hq
          obtain ⟨⟨G, hG⟩, _, rfl⟩ := Finset.mem_image.mp hq
          exact hqOf_mem G hG
        have hQ_prop_card : Q_prop.card = propFaces.card := by
          have hinj_q : Set.InjOn (fun G : propFaces => qOf G.1 G.2) (propFaces.attach : Set propFaces) := by
            intro G₁ _ G₂ _ heq
            exact Subtype.ext ((hqOf_min G₁.1 G₁.2).symm.trans ((congr_arg minFace heq).trans (hqOf_min G₂.1 G₂.2)))
          rw [Finset.card_image_of_injOn hinj_q, Finset.card_attach]
        -- Lower bound from `polytope_face_counts` on `BF` (`faceDim BF = k - 1`)
        have hBF_fc := polytope_face_counts (k - 1) BF hPBF hBF_ne hBF_dim'
        have hprop_ge : 2 ^ k - 2 ≤ propBF.card := by
          rw [hpropBF_card]
          calc 2 ^ k - 2 = ∑ r ∈ Finset.range (k - 1), Nat.choose k (r + 1) := (sum_choose_inner hk2).symm
            _ ≤ ∑ r ∈ Finset.range (k - 1), (exposedFacesOfDim BF hPBF r).card := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [Finset.mem_range] at hr
                have h := hBF_fc.1 r (by omega)
                rwa [show k - 1 + 1 = k by omega] at h
        -- Show `#vert(BF) = k`!
        let VBF := hPBF.extremePoints_finite.toFinset
        have hVBF_le : VBF.card ≤ k := by
          by_contra hgt; push Not at hgt
          have hge_k1 : k + 1 ≤ VBF.card := by omega
          have hk3 : 3 ≤ k := by
            by_contra hklt
            have hk2' : k = 2 := by omega
            have hBF1 : faceDim BF = 1 := by omega
            have hcard2 := oneDim_polytope_card_extremePoints hPBF hBF1
            change VBF.card = 2 at hcard2
            omega
          have hstrict := hBF_fc.2 (by omega) (by change k - 1 + 2 ≤ VBF.card; omega)
          -- Sum over `r ∈ range (k - 1)` beats `∑ C(k, r + 1)` by at least `+2` (`r = 0` and `r = 1`)!
          have h0_mem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
          have h1_mem : 1 ∈ (Finset.range (k - 1)).erase 0 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          have hge_2k : 2 ^ k ≤ propBF.card := by
            rw [hpropBF_card]
            have hsplit1 := Finset.add_sum_erase (Finset.range (k - 1))
              (fun r => (exposedFacesOfDim BF hPBF r).card) h0_mem
            have hsplit2 := Finset.add_sum_erase ((Finset.range (k - 1)).erase 0)
              (fun r => (exposedFacesOfDim BF hPBF r).card) h1_mem
            have hch1 := Finset.add_sum_erase (Finset.range (k - 1))
              (fun r => Nat.choose k (r + 1)) h0_mem
            have hch2 := Finset.add_sum_erase ((Finset.range (k - 1)).erase 0)
              (fun r => Nat.choose k (r + 1)) h1_mem
            have hrest_ge : ∑ r ∈ ((Finset.range (k - 1)).erase 0).erase 1, Nat.choose k (r + 1) ≤
                ∑ r ∈ ((Finset.range (k - 1)).erase 0).erase 1, (exposedFacesOfDim BF hPBF r).card := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr' := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
              have h := hBF_fc.1 r (by omega)
              rwa [show k - 1 + 1 = k by omega] at h
            have hc0 : Nat.choose k 1 + 1 ≤ (exposedFacesOfDim BF hPBF 0).card := by
              rw [Nat.choose_one_right]; omega
            have hc1 : Nat.choose k 2 + 1 ≤ (exposedFacesOfDim BF hPBF 1).card := by
              have h := hstrict.2
              rwa [show k - 1 + 1 = k by omega] at h
            have h01 : Nat.choose k (0 + 1) = Nat.choose k 1 := rfl
            have h11 : Nat.choose k (1 + 1) = Nat.choose k 2 := rfl
            have hsum_all := sum_choose_inner hk2
            have hpow : 4 ≤ 2 ^ k := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
            omega
          have hle_Q : propBF.card ≤ (Q.filter fun q => q ∈ F).card := by
            rw [← hprop_card_eq, ← hQ_prop_card]
            exact Finset.card_le_card hQ_prop_sub
          have hpow : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          omega
        have hVBF_ge : k ≤ VBF.card := by
          -- Every 0-face of `BF` is `{v}` for some `v ∈ VBF`
          have hsub : exposedFacesOfDim BF hPBF 0 ⊆ VBF.image (fun v => ({v} : Set (Fin d → ℝ))) := by
            intro G hG
            rw [mem_exposedFacesOfDim] at hG
            have hGprop := exposedFace_convexHull_extremePoints hPBF hG.1
            obtain ⟨v, hvG⟩ := hG.1.2.1
            have hGsub : G.Subsingleton := by
              intro a ha b hb
              have h0 : vectorSpan ℝ G = ⊥ := Submodule.finrank_eq_zero.mp hG.2
              have hmem : a - b ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ ha hb
              rw [h0, Submodule.mem_bot] at hmem
              exact sub_eq_zero.mp hmem
            have hGeq : G = {v} := Set.Subset.antisymm (fun a ha => Set.mem_singleton_iff.mpr (hGsub ha hvG))
              (Set.singleton_subset_iff.mpr hvG)
            have hvV : v ∈ BF.extremePoints ℝ := by
              have : v ∈ G.extremePoints ℝ := by rw [hGeq]; simp
              rw [hGprop.2.2] at this; exact this.2
            exact Finset.mem_image.mpr ⟨v, hPBF.extremePoints_finite.mem_toFinset.mpr hvV, hGeq.symm⟩
          have h0 := hBF_fc.1 0 (Nat.zero_le _)
          rw [show k - 1 + 1 = k by omega, Nat.choose_one_right] at h0
          exact h0.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
        have hVBF_card : VBF.card = k := le_antisymm hVBF_le hVBF_ge
        -- Upper bound `propBF.card ≤ 2^k - 2` (each face in `propBF` corresponds to a nonempty proper subset of `VBF`)!
        have hpropBF_le : propBF.card ≤ 2 ^ k - 2 := by
          let nonEmptyProper : Finset (Finset (Fin d → ℝ)) :=
            (VBF.powerset.erase ∅).erase VBF
          have hsub : propBF ⊆ nonEmptyProper.image (fun S : Finset (Fin d → ℝ) =>
              convexHull ℝ (S : Set (Fin d → ℝ))) := by
            intro G hG
            obtain ⟨r, hr, hG'r⟩ := Finset.mem_biUnion.mp hG
            rw [Finset.mem_range] at hr
            rw [mem_exposedFacesOfDim] at hG'r
            have hGprop := exposedFace_convexHull_extremePoints hPBF hG'r.1
            let SG : Finset (Fin d → ℝ) := VBF.filter fun v => v ∈ G
            have hSG_coe : (SG : Set (Fin d → ℝ)) = G ∩ BF.extremePoints ℝ := by
              ext v; simp [SG, VBF, and_comm]
            have hSG_eq : convexHull ℝ (SG : Set (Fin d → ℝ)) = G := by rw [hSG_coe, ← hGprop.1]
            have hSG_ne0 : SG ≠ ∅ := by
              intro h0
              rw [h0, Finset.coe_empty, convexHull_empty] at hSG_eq
              exact hG'r.1.2.1.ne_empty hSG_eq.symm
            have hSG_neV : SG ≠ VBF := by
              intro hfull
              rw [hfull, hPBF.extremePoints_finite.coe_toFinset, hPBF.convexHull_extremePoints] at hSG_eq
              rw [← hSG_eq, hBF_dim'] at hG'r; omega
            refine Finset.mem_image.mpr ⟨SG, Finset.mem_erase.mpr
              ⟨hSG_neV, Finset.mem_erase.mpr ⟨hSG_ne0, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩⟩, hSG_eq⟩
          have hcard_nep : nonEmptyProper.card = 2 ^ k - 2 := by
            have hVBF_ne_emp : VBF ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by omega))
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hVBF_ne_emp, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩),
              Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
              Finset.card_powerset, hVBF_card]
            omega
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_nep.le)
        have hprop_eq : propFaces.card = 2 ^ k - 2 := by omega
        -- Therefore `(Q.filter (· ∈ F) \ Q_prop).card = 1`!
        let Q_rem := (Q.filter fun q => q ∈ F) \ Q_prop
        have hQ_rem_card : Q_rem.card = 1 := by
          rw [Finset.card_sdiff_of_subset hQ_prop_sub, hQcount, hQ_prop_card, hprop_eq]
          have hpow : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          omega
        obtain ⟨q_top, hq_top_eq⟩ := Finset.card_eq_one.mp hQ_rem_card
        have hq_top_mem : q_top ∈ Q_rem := by rw [hq_top_eq]; simp
        have hq_top_QF : q_top ∈ Q.filter fun q => q ∈ F := (Finset.mem_sdiff.mp hq_top_mem).1
        have hq_top_notP : q_top ∉ Q_prop := (Finset.mem_sdiff.mp hq_top_mem).2
        have hq_top_Q : q_top ∈ Q := (Finset.mem_filter.mp hq_top_QF).1
        have hq_top_F : q_top ∈ F := (Finset.mem_filter.mp hq_top_QF).2
        -- Show `minFace q_top = F`!
        have hmin_top : minFace q_top = F := by
          have hm := hminFace_prop q_top hq_top_Q
          have hsubF : minFace q_top ⊆ F := hminFace_le hF hxF hq_top_F
          have hmF_exp : IsExposedFace F (minFace q_top) := by
            rcases hm.1 with ⟨_, hne, u, h, hle, hEq⟩
            refine ⟨hsubF, hne, u, h, fun z hz => hle z (hF.1 hz), ?_⟩
            ext z; constructor
            · intro hz; refine ⟨hsubF hz, ?_⟩; rw [hEq] at hz; exact hz.2
            · rintro ⟨hzF, huz⟩; rw [hEq]; exact ⟨hF.1 hzF, huz⟩
          have hdim_le : faceDim (minFace q_top) ≤ k := by
            rw [← hFdim]; exact Submodule.finrank_mono (vectorSpan_mono ℝ hsubF)
          by_cases hdim_lt : faceDim (minFace q_top) ≤ k - 1
          · exfalso
            have hG_mem : minFace q_top ∈ propFaces :=
              (hprop_iff (minFace q_top)).mpr ⟨hmF_exp, hm.2.1, hm.2.2.2, hdim_lt⟩
            have huniq := (ih (faceDim (minFace q_top)) (by omega) hm.2.2.2 (minFace q_top) hm.1 hm.2.1 rfl).1
            have hq_eq : q_top = qOf (minFace q_top) hG_mem := by
              have h1 := huniq.unique ⟨hq_top_Q, rfl⟩
                ⟨(Finset.mem_filter.mp (hqOf_mem _ hG_mem)).1, hqOf_min _ hG_mem⟩
              exact h1
            exact hq_top_notP (Finset.mem_image.mpr ⟨⟨minFace q_top, hG_mem⟩, Finset.mem_attach _ _, hq_eq.symm⟩)
          · have hdim_eq : faceDim (minFace q_top) = faceDim F := by omega
            have hspan_eq : vectorSpan ℝ (minFace q_top) = vectorSpan ℝ F :=
              Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsubF) hdim_eq
            rcases hmF_exp with ⟨_, _, u, h, hle, hEq⟩
            apply Set.Subset.antisymm hsubF
            intro z hz
            rw [hEq]; refine ⟨hz, ?_⟩
            have hux : u x = h := by rw [hEq] at hm; exact hm.2.1.2
            have hu0 : ∀ v ∈ vectorSpan ℝ (minFace q_top), u v = 0 := by
              intro v hv
              refine Submodule.span_induction ?_ (map_zero u)
                (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
                (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hv
              rintro _ ⟨a, ha, b, hb, rfl⟩
              dsimp only; rw [vsub_eq_sub, map_sub]
              rw [hEq] at ha hb; linarith [ha.2, hb.2]
            have h1 := hu0 (z - x) (hspan_eq.symm ▸ vsub_mem_vectorSpan ℝ hz hxF)
            rw [map_sub] at h1; linarith
        refine ⟨⟨q_top, ⟨hq_top_Q, hmin_top⟩, ?_⟩, ?_⟩
        · rintro q ⟨hqQ, hqmin⟩
          have hqF : q ∈ F := by rw [← hqmin]; exact (hminFace_prop q hqQ).2.2.1
          have hqQF : q ∈ Q.filter fun q => q ∈ F := Finset.mem_filter.mpr ⟨hqQ, hqF⟩
          have hqnotP : q ∉ Q_prop := by
            intro hmem
            obtain ⟨⟨G, hG⟩, _, heq⟩ := Finset.mem_image.mp hmem
            have hGeq : G = F := (hqOf_min G hG).symm.trans ((congr_arg minFace heq).trans hqmin)
            have hGp := (hprop_iff G).mp hG
            rw [hGeq, hFdim] at hGp; omega
          have : q ∈ Q_rem := Finset.mem_sdiff.mpr ⟨hqQF, hqnotP⟩
          rw [hq_top_eq, Finset.mem_singleton] at this; exact this
        · -- Count edges of `K` contained in `F` through `x`: bijects with `exposedFacesOfDim BF hPBF 0` = `{ {v} | v ∈ VBF }`!
          let edgesF := (exposedFacesOfDim K hPoly 1).filter fun E => E ⊆ F ∧ x ∈ E
          have himg0 : edgesF.image (fun E => E ∩ BF) = exposedFacesOfDim BF hPBF 0 := by
            ext G'; constructor
            · intro hG'
              obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hG'
              have hE1 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp hE).1
              have hEF : E ⊆ F := (Finset.mem_filter.mp hE).2.1
              have hxE : x ∈ E := (Finset.mem_filter.mp hE).2.2
              have hE_in_F : IsExposedFace F E := by
                rcases hE1.1 with ⟨_, hne, u, h, hle, hEq⟩
                refine ⟨hEF, hne, u, h, fun z hz => hle z (hF.1 hz), ?_⟩
                ext z; constructor
                · intro hz; refine ⟨hEF hz, ?_⟩; rw [hEq] at hz; exact hz.2
                · rintro ⟨hzF, huz⟩; rw [hEq]; exact ⟨hF.1 hzF, huz⟩
              have hf := hfwd E hE_in_F hxE (by omega)
              exact (mem_exposedFacesOfDim hPBF).mpr ⟨hf.1, by omega⟩
            · intro hG'
              rw [mem_exposedFacesOfDim] at hG'
              obtain ⟨E, hEexp, hxE, hEdim1, hEBF⟩ := hsurj G' hG'.1
              have hf := hfwd E hEexp hxE hEdim1
              have hEdim : faceDim E = 1 := by rw [hEBF, hG'.2] at hf; omega
              refine Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
                ⟨(mem_exposedFacesOfDim hPoly).mpr ⟨exposedFace_trans hPoly hF hEexp, hEdim⟩,
                  hEexp.1, hxE⟩, hEBF⟩
          have hinj0 : Set.InjOn (fun E => E ∩ BF) (edgesF : Set (Set (Fin d → ℝ))) := by
            intro E₁ h1 E₂ h2 heq
            have hE1 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp h1).1
            have hE2 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp h2).1
            have hE1F : IsExposedFace F E₁ := by
              rcases hE1.1 with ⟨_, hne, u, h, hle, hEq⟩
              refine ⟨(Finset.mem_filter.mp h1).2.1, hne, u, h, fun z hz => hle z (hF.1 hz), ?_⟩
              ext z; constructor
              · intro hz; refine ⟨(Finset.mem_filter.mp h1).2.1 hz, ?_⟩; rw [hEq] at hz; exact hz.2
              · rintro ⟨hzF, huz⟩; rw [hEq]; exact ⟨hF.1 hzF, huz⟩
            have hE2F : IsExposedFace F E₂ := by
              rcases hE2.1 with ⟨_, hne, u, h, hle, hEq⟩
              refine ⟨(Finset.mem_filter.mp h2).2.1, hne, u, h, fun z hz => hle z (hF.1 hz), ?_⟩
              ext z; constructor
              · intro hz; refine ⟨(Finset.mem_filter.mp h2).2.1 hz, ?_⟩; rw [hEq] at hz; exact hz.2
              · rintro ⟨hzF, huz⟩; rw [hEq]; exact ⟨hF.1 hzF, huz⟩
            exact hinj E₁ E₂ hE1F hE2F (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2 heq
          have h0_eq_VBF : exposedFacesOfDim BF hPBF 0 = VBF.image (fun v => ({v} : Set (Fin d → ℝ))) := by
            ext G; constructor
            · intro hG
              rw [mem_exposedFacesOfDim] at hG
              have hGprop := exposedFace_convexHull_extremePoints hPBF hG.1
              obtain ⟨v, hvG⟩ := hG.1.2.1
              have hGsub : G.Subsingleton := by
                intro a ha b hb
                have h0 : vectorSpan ℝ G = ⊥ := Submodule.finrank_eq_zero.mp hG.2
                have hmem : a - b ∈ vectorSpan ℝ G := vsub_mem_vectorSpan ℝ ha hb
                rw [h0, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
              have hGeq : G = {v} := Set.Subset.antisymm (fun a ha => Set.mem_singleton_iff.mpr (hGsub ha hvG))
                (Set.singleton_subset_iff.mpr hvG)
              have hvV : v ∈ BF.extremePoints ℝ := by
                have : v ∈ G.extremePoints ℝ := by rw [hGeq]; simp
                rw [hGprop.2.2] at this; exact this.2
              exact Finset.mem_image.mpr ⟨v, hPBF.extremePoints_finite.mem_toFinset.mpr hvV, hGeq.symm⟩
            · intro hG
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hG
              exact (mem_exposedFacesOfDim hPBF).mpr
                ⟨singleton_extremePoint_isExposedFace hPBF (hPBF.extremePoints_finite.mem_toFinset.mp hv),
                  faceDim_singleton v⟩
          rw [← Finset.card_image_of_injOn hinj0, himg0, h0_eq_VBF,
            Finset.card_image_of_injective VBF Set.singleton_injective, hVBF_card]
  refine ⟨hminFace_prop, fun F hF hxF hFdim => (hind (faceDim F) hFdim F hF hxF rfl).1, ?_⟩
  have hK_edges := (hind d (by omega) K (exposedFace_self hK.nonempty) (extremePoints_subset hxV)
    (faceDim_of_isConvexBody hK)).2
  convert hK_edges using 2
  ext E; simp only [Finset.mem_filter, mem_exposedFacesOfDim]
  exact ⟨fun ⟨hE, hxE⟩ => ⟨hE, hE.1.1, hxE⟩, fun ⟨hE, _, hxE⟩ => ⟨hE, hxE⟩⟩

/-! ### Section E: Coordinate Normalization, Lemma 8.2 (`switch`), Lemma 8.3 (`corners`), and Theorem 1.3 -/

/-- Recursive priority selector picking the first element of `L` in `unlitAt K V Q t`. -/
private noncomputable def firstUnlit {d : ℕ} (K V : Set (Fin d → ℝ)) (Q : Finset (Fin d → ℝ)) :
    List (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ
  | [], _ => 0
  | a :: as, t => if a ∈ unlitAt K V Q t then a else firstUnlit K V Q as t

private lemma firstUnlit_mem {d : ℕ} {K V : Set (Fin d → ℝ)} {Q : Finset (Fin d → ℝ)}
    {L : List (Fin d → ℝ)} {t : Fin d → ℝ} (hex : ∃ x ∈ L, x ∈ unlitAt K V Q t) :
    firstUnlit K V Q L t ∈ L ∧ firstUnlit K V Q L t ∈ unlitAt K V Q t := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons a as ih =>
    dsimp [firstUnlit]
    by_cases ha : a ∈ unlitAt K V Q t
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      have hex' : ∃ x ∈ as, x ∈ unlitAt K V Q t := by
        rcases hex with ⟨x, hx, hxu⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact absurd hxu ha
        · exact ⟨x, hxs, hxu⟩
      have hres := ih hex'
      exact ⟨List.mem_cons_of_mem a hres.1, hres.2⟩

private lemma firstUnlit_priority {d : ℕ} {K V : Set (Fin d → ℝ)} {Q : Finset (Fin d → ℝ)}
    (L : List (Fin d → ℝ)) {t₁ t₂ : Fin d → ℝ}
    (h12 : firstUnlit K V Q L t₁ ∈ unlitAt K V Q t₂)
    (h21 : firstUnlit K V Q L t₂ ∈ unlitAt K V Q t₁) :
    firstUnlit K V Q L t₁ = firstUnlit K V Q L t₂ := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    dsimp [firstUnlit] at h12 h21 ⊢
    by_cases h1 : a ∈ unlitAt K V Q t₁ <;> by_cases h2 : a ∈ unlitAt K V Q t₂
    · simp [h1, h2]
    · simp only [h1, ↓reduceIte] at h12; exact absurd h12 h2
    · simp only [h2, ↓reduceIte] at h21; exact absurd h21 h1
    · simp only [h1, h2, ↓reduceIte] at h12 h21 ⊢; exact ih h12 h21

private lemma firstUnlit_swap_eq {d : ℕ} {K V : Set (Fin d → ℝ)} {Q : Finset (Fin d → ℝ)}
    (v w : Fin d → ℝ) (rest : List (Fin d → ℝ)) {t : Fin d → ℝ}
    (hnot : ¬ (v ∈ unlitAt K V Q t ∧ w ∈ unlitAt K V Q t)) :
    firstUnlit K V Q (v :: w :: rest) t = firstUnlit K V Q (w :: v :: rest) t := by
  dsimp [firstUnlit]
  by_cases hv : v ∈ unlitAt K V Q t <;> by_cases hw : w ∈ unlitAt K V Q t
  · exact absurd ⟨hv, hw⟩ hnot
  · simp [hv, hw]
  · simp [hv, hw]
  · simp [hv, hw]

private lemma measurableSet_unlitAt_mem {d : ℕ} (K V : Set (Fin d → ℝ)) (Q : Finset (Fin d → ℝ))
    (a : Fin d → ℝ) : MeasurableSet {t : Fin d → ℝ | a ∈ unlitAt K V Q t} := by
  by_cases haV : a ∈ V
  · have heq : {t : Fin d → ℝ | a ∈ unlitAt K V Q t} =
        ⋂ q ∈ Q, {t : Fin d → ℝ | ¬ Illuminates K (t - q) a} := by
      ext t; simp [unlitAt, haV]
    rw [heq]
    refine MeasurableSet.biInter Q.countable_toSet fun q _ => ?_
    have hopen : IsOpen {t : Fin d → ℝ | Illuminates K (t - q) a} :=
      (isOpen_illuminating_dirs K a).preimage (continuous_id.sub continuous_const)
    exact hopen.isClosed_compl.measurableSet
  · have heq : {t : Fin d → ℝ | a ∈ unlitAt K V Q t} = ∅ := by
      ext t; simp [unlitAt, haV]
    rw [heq]; exact MeasurableSet.empty

private lemma measurableSet_firstUnlit_eq {d : ℕ} (K V : Set (Fin d → ℝ)) (Q : Finset (Fin d → ℝ))
    (L : List (Fin d → ℝ)) (x : Fin d → ℝ) :
    MeasurableSet {t : Fin d → ℝ | firstUnlit K V Q L t = x} := by
  induction L with
  | nil =>
    by_cases hx : (0 : Fin d → ℝ) = x
    · simp [firstUnlit, hx]
    · simp [firstUnlit, hx]
  | cons a as ih =>
    have heq : {t : Fin d → ℝ | firstUnlit K V Q (a :: as) t = x} =
        ({t | a ∈ unlitAt K V Q t} ∩ {t | a = x}) ∪
        ({t | a ∈ unlitAt K V Q t}ᶜ ∩ {t | firstUnlit K V Q as t = x}) := by
      ext t; simp only [firstUnlit, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases ha : a ∈ unlitAt K V Q t <;> simp [ha]
    rw [heq]
    have hm1 := measurableSet_unlitAt_mem K V Q a
    have hm2 : MeasurableSet {t : Fin d → ℝ | a = x} := by
      by_cases h : a = x <;> simp [h]
    exact (hm1.inter hm2).union (hm1.compl.inter ih)

/-- **Measure-theoretic uniqueness of the unlit vertex (Section 8, Lemma 8.2):**
For any two distinct vertices `v, w` of `K`, the set of `t ∈ K` where both `v` and `w`
are unlit by `{t - q : q ∈ Q}` has Lebesgue measure zero. -/
private lemma ae_unique_unlit {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQvert : (Q : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    {v w : Fin d → ℝ} (hv : v ∈ K.extremePoints ℝ) (hw : w ∈ K.extremePoints ℝ) (hvw : v ≠ w) :
    volume {t ∈ K | v ∈ unlitAt K (K.extremePoints ℝ) Q t ∧ w ∈ unlitAt K (K.extremePoints ℝ) Q t} = 0 := by
  have hd1 : 1 ≤ d := by omega
  let V_set := K.extremePoints ℝ
  let V := hPoly.extremePoints_finite.toFinset
  have hV_mem : ∀ x, x ∈ V ↔ x ∈ V_set := fun x => hPoly.extremePoints_finite.mem_toFinset
  obtain ⟨ι, _, a, h, _, ha_le, _, _, hint_eq, hill_iff⟩ := exists_facet_normals_polytope hd1 hK hPoly
  -- Every `t ∈ K` has at least one unlit vertex!
  have hunlit_ne : ∀ t ∈ K, (unlitAt K V_set Q t).Nonempty := by
    intro t _
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hill : IlluminatesSet K (Q.image fun q => t - q) V_set := by
      intro x hx
      have hnot : x ∉ unlitAt K V_set Q t := by rw [hempty]; exact Set.notMem_empty x
      simp only [unlitAt, Set.mem_ofPred_eq, hx, true_and, not_forall, Classical.not_not] at hnot
      obtain ⟨q, hqQ, hqill⟩ := hnot
      exact ⟨t - q, Finset.mem_image_of_mem _ hqQ, hqill⟩
    have hle : illuminationNumber K ≤ 2 ^ d - 1 := by
      rw [← minLights_extremePoints_eq_illuminationNumber hd1 hK hPoly]
      exact (minLights_le_of_illuminatesSet hill).trans (Finset.card_image_le.trans hQcard.le)
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  -- Volume of `B := (2 • K) \ (Q + interior K)` equals `volume K`!
  let B : Set (Fin d → ℝ) := ((2 : ℝ) • K) \ ((Q : Set (Fin d → ℝ)) + interior K)
  have hvol_img_add : ∀ (c : Fin d → ℝ) (s : Set (Fin d → ℝ)),
      volume ((fun t => t + c) '' s) = volume s := by
    intro c s
    have hpre : (fun t => t + c) '' s = (fun t => t + (-c)) ⁻¹' s := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨t, ht, h⟩ => by rw [← h]; simpa using ht, fun hz => ⟨z + (-c), hz, by abel⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hQint_sub : (Q : Set (Fin d → ℝ)) + interior K ⊆ (2 : ℝ) • K := by
    rintro z ⟨q, hq, k, hk, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (q + k), ?_, by dsimp only; rw [smul_smul]; norm_num⟩
    have := hK.1 (extremePoints_subset (hQvert hq)) (interior_subset hk)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add] using this
  have hQint_open : IsOpen ((Q : Set (Fin d → ℝ)) + interior K) := by
    have heq : (Q : Set (Fin d → ℝ)) + interior K = ⋃ q ∈ Q, (fun t => t + q) '' interior K := by
      ext z; simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨q, hq, k, hk, h⟩ => ⟨q, hq, k, hk, by rw [add_comm]; exact h⟩,
        fun ⟨q, hq, k, hk, h⟩ => ⟨q, hq, k, hk, by rw [add_comm]; exact h⟩⟩
    rw [heq]
    exact isOpen_biUnion fun q _ => (Homeomorph.addRight q).isOpenMap _ isOpen_interior
  have hvol_Qint : volume ((Q : Set (Fin d → ℝ)) + interior K) = ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * volume K := by
    have heq : (Q : Set (Fin d → ℝ)) + interior K = ⋃ q ∈ Q, (fun t => t + q) '' interior K := by
      ext z; simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨q, hq, k, hk, h⟩ => ⟨q, hq, k, hk, by rw [add_comm]; exact h⟩,
        fun ⟨q, hq, k, hk, h⟩ => ⟨q, hq, k, hk, by rw [add_comm]; exact h⟩⟩
    have hdisj : (Q : Set (Fin d → ℝ)).PairwiseDisjoint (fun q => (fun t => t + q) '' interior K) := by
      intro q₁ hq₁ q₂ hq₂ hne
      show Disjoint _ _
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hcomp := (areCompatible_iff_inter_interior_nonempty hK
        (extremePoints_subset (hQvert hq₁)) (extremePoints_subset (hQvert hq₂)) hne).mpr
        (Set.ne_empty_iff_nonempty.mp hne_int)
      exact not_areCompatible_of_areAntipodal (hAntip q₁ hq₁ q₂ hq₂ hne) hcomp
    rw [heq, measure_biUnion_finset hdisj (fun q _ => ((Homeomorph.addRight q).isOpenMap _ isOpen_interior).measurableSet)]
    have hterm : ∀ q ∈ Q, volume ((fun t => t + q) '' interior K) = volume K := fun q _ => by
      rw [hvol_img_add, hK.volume_interior_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hQcard]
  have hvol_2K : volume ((2 : ℝ) • K) = ((2 ^ d : ℕ) : ℝ≥0∞) * volume K := by
    rw [Measure.addHaar_smul]
    simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hvol_B : volume B = volume K := by
    have hfin : volume ((Q : Set (Fin d → ℝ)) + interior K) ≠ ⊤ := by
      rw [hvol_Qint]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_lt_top.ne
    rw [measure_sdiff hQint_sub hQint_open.measurableSet.nullMeasurableSet hfin, hvol_2K, hvol_Qint]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hsplit : ((2 ^ d : ℕ) : ℝ≥0∞) = ((2 ^ d - 1 : ℕ) : ℝ≥0∞) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hpow).symm
    rw [hsplit, add_mul, one_mul, ENNReal.add_sub_cancel_left
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_lt_top.ne)]
  -- For any full ordering `L` of `V`, `φ_L t = t + firstUnlit K V_set Q L t` maps `K` injectively into `B` with full measure!
  have hfull_order : ∀ (L : List (Fin d → ℝ)), (∀ x, x ∈ L ↔ x ∈ V_set) →
      let φ : (Fin d → ℝ) → Fin d → ℝ := fun t => t + firstUnlit K V_set Q L t
      Set.InjOn φ K ∧ φ '' K ⊆ B ∧ MeasurableSet (φ '' K) ∧ volume (B \ φ '' K) = 0 := by
    intro L hL φ
    have hpick : ∀ t ∈ K, firstUnlit K V_set Q L t ∈ unlitAt K V_set Q t := fun t ht => by
      obtain ⟨x, hx⟩ := hunlit_ne t ht
      exact (firstUnlit_mem ⟨x, (hL x).mpr hx.1, hx⟩).2
    have hinj : Set.InjOn φ K := by
      intro t₁ ht₁ t₂ ht₂ heq
      set x₁ := firstUnlit K V_set Q L t₁
      set x₂ := firstUnlit K V_set Q L t₂
      have heq' : t₁ + x₁ = t₂ + x₂ := heq
      have hx₁ := hpick t₁ ht₁
      have hx₂ := hpick t₂ ht₂
      have h12 : x₁ ∈ unlitAt K V_set Q t₂ := by
        refine ⟨hx₁.1, fun q hqQ hill => ?_⟩
        have hnot1 : ¬ Illuminates K (t₁ - q) x₁ := hx₁.2 q hqQ
        have hx₁_fr : x₁ ∈ frontier K := hK.extremePoints_subset_frontier hd1 hx₁.1
        rw [hill_iff x₁ hx₁_fr (t₁ - q)] at hnot1
        push Not at hnot1
        obtain ⟨k, hkx₁, hkge⟩ := hnot1
        have hkx₂ : a k x₂ ≤ h k := ha_le k x₂ (extremePoints_subset hx₂.1)
        have ht2_eq : t₂ - q = (t₁ - q) + (x₁ - x₂) := by
          ext j; have hj := congr_fun heq' j; simp only [Pi.add_apply] at hj; simp only [Pi.sub_apply, Pi.add_apply]; linarith
        have hkge2 : 0 ≤ a k (t₂ - q) := by
          rw [ht2_eq, map_add, map_sub (a k) x₁ x₂]; linarith
        have hlt2 := (hill_iff x₁ hx₁_fr (t₂ - q)).mp hill k hkx₁
        linarith
      have h21 : x₂ ∈ unlitAt K V_set Q t₁ := by
        refine ⟨hx₂.1, fun q hqQ hill => ?_⟩
        have hnot2 : ¬ Illuminates K (t₂ - q) x₂ := hx₂.2 q hqQ
        have hx₂_fr : x₂ ∈ frontier K := hK.extremePoints_subset_frontier hd1 hx₂.1
        rw [hill_iff x₂ hx₂_fr (t₂ - q)] at hnot2
        push Not at hnot2
        obtain ⟨k, hkx₂, hkge⟩ := hnot2
        have hkx₁ : a k x₁ ≤ h k := ha_le k x₁ (extremePoints_subset hx₁.1)
        have ht1_eq : t₁ - q = (t₂ - q) + (x₂ - x₁) := by
          ext j; have hj := congr_fun heq' j; simp only [Pi.add_apply] at hj; simp only [Pi.sub_apply, Pi.add_apply]; linarith
        have hkge1 : 0 ≤ a k (t₁ - q) := by
          rw [ht1_eq, map_add, map_sub (a k) x₂ x₁]; linarith
        have hlt1 := (hill_iff x₂ hx₂_fr (t₁ - q)).mp hill k hkx₂
        linarith
      have hx_eq : x₁ = x₂ := firstUnlit_priority L h12 h21
      have : t₁ + x₁ = t₂ + x₁ := hx_eq ▸ heq'
      exact add_right_cancel this
    have hsubB : φ '' K ⊆ B := by
      rintro _ ⟨t, ht, rfl⟩
      set x := firstUnlit K V_set Q L t
      have hx := hpick t ht
      refine ⟨?_, ?_⟩
      · refine ⟨(1 / 2 : ℝ) • (t + x), ?_, ?_⟩
        · have := hK.1 ht (extremePoints_subset hx.1)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa [smul_add] using this
        · change (2 : ℝ) • ((1 / 2 : ℝ) • (t + x)) = t + x
          rw [smul_smul]; norm_num
      · rintro ⟨q, hqQ, p, hpint, hqp⟩
        have hqp' : q + p = t + x := hqp
        have hnot : ¬ Illuminates K (t - q) x := hx.2 q hqQ
        have hx_fr : x ∈ frontier K := hK.extremePoints_subset_frontier hd1 hx.1
        rw [hill_iff x hx_fr (t - q)] at hnot
        push Not at hnot
        obtain ⟨k, hkx, hkge⟩ := hnot
        have hp_eq : p = (t - q) + x := by
          ext j; have hj := congr_fun hqp' j; simp only [Pi.add_apply] at hj; simp only [Pi.sub_apply, Pi.add_apply]; linarith
        have hkp : a k p < h k := (hint_eq ▸ hpint) k
        rw [hp_eq, map_add] at hkp
        linarith
    -- Decompose `φ '' K = ⋃ x ∈ V, (· + x) '' (K ∩ {t | firstUnlit ... = x})`
    let piece (x : Fin d → ℝ) : Set (Fin d → ℝ) := K ∩ {t | firstUnlit K V_set Q L t = x}
    have hpiece_meas : ∀ x, MeasurableSet (piece x) := fun x =>
      hK.isClosed.measurableSet.inter (measurableSet_firstUnlit_eq K V_set Q L x)
    have himg_eq : φ '' K = ⋃ x ∈ V, (fun t => t + x) '' piece x := by
      ext y; simp only [Set.mem_image, Set.mem_iUnion, piece, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨firstUnlit K V_set Q L t, (hV_mem _).mpr (hpick t ht).1, t, ⟨ht, rfl⟩, rfl⟩
      · rintro ⟨x, _, t, ⟨ht, hfx⟩, rfl⟩
        exact ⟨t, ht, by simp [φ, hfx]⟩
    have hmeas_img : MeasurableSet (φ '' K) := by
      rw [himg_eq]
      refine Finset.measurableSet_biUnion V fun x _ => ?_
      have hpre : (fun t => t + x) '' piece x = (fun t => t + (-x)) ⁻¹' piece x := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨t, ht, h⟩ => by rw [← h]; simpa using ht, fun hz => ⟨z + (-x), hz, by abel⟩⟩
      rw [hpre]
      exact (hpiece_meas x).preimage (continuous_id.add continuous_const).measurable
    have hvol_img : volume (φ '' K) = volume K := by
      have hdisj_img : (V : Set (Fin d → ℝ)).PairwiseDisjoint (fun x => (fun t => t + x) '' piece x) := by
        intro x₁ _ x₂ _ hne
        show Disjoint _ _
        rw [Set.disjoint_left]
        rintro y ⟨t₁, ⟨ht₁, hfx₁⟩, rfl⟩ ⟨t₂, ⟨ht₂, hfx₂⟩, hEq⟩
        have hφ_eq : φ t₁ = φ t₂ := by dsimp [φ]; rw [hfx₁, hfx₂]; exact hEq.symm
        have ht_eq : t₁ = t₂ := hinj ht₁ ht₂ hφ_eq
        exact hne (hfx₁.symm.trans (ht_eq ▸ hfx₂))
      have hdisj_K : (V : Set (Fin d → ℝ)).PairwiseDisjoint piece := by
        intro x₁ _ x₂ _ hne
        show Disjoint _ _
        rw [Set.disjoint_left]
        rintro t ⟨_, h1⟩ ⟨_, h2⟩
        exact hne (h1.symm.trans h2)
      have hK_eq : K = ⋃ x ∈ V, piece x := by
        ext t; simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ht => ⟨firstUnlit K V_set Q L t, (hV_mem _).mpr (hpick t ht).1, ht, rfl⟩,
          fun ⟨_, _, ht, _⟩ => ht⟩
      rw [himg_eq, measure_biUnion_finset hdisj_img (fun x _ => by
        have hpre : (fun t => t + x) '' piece x = (fun t => t + (-x)) ⁻¹' piece x := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨t, ht, h⟩ => by rw [← h]; simpa using ht, fun hz => ⟨z + (-x), hz, by abel⟩⟩
        rw [hpre]; exact (hpiece_meas x).preimage (continuous_id.add continuous_const).measurable)]
      simp_rw [hvol_img_add]
      rw [← measure_biUnion_finset hdisj_K (fun x _ => hpiece_meas x), ← hK_eq]
    have hvol_diff : volume (B \ φ '' K) = 0 := by
      rw [measure_sdiff hsubB hmeas_img.nullMeasurableSet (hvol_img ▸ hK.volume_lt_top.ne),
        hvol_B, hvol_img, tsub_self]
    exact ⟨hinj, hsubB, hmeas_img, hvol_diff⟩
  -- Compare `L₁ = v :: w :: rest` and `L₂ = w :: v :: rest`!
  let rest : List (Fin d → ℝ) := ((V.erase v).erase w).toList
  let L₁ : List (Fin d → ℝ) := v :: w :: rest
  let L₂ : List (Fin d → ℝ) := w :: v :: rest
  have hL₁ : ∀ x, x ∈ L₁ ↔ x ∈ V_set := fun x => by
    simp only [L₁, rest, List.mem_cons, Finset.mem_toList, Finset.mem_erase, hV_mem]
    by_cases hxv : x = v
    · subst hxv; simp [hv, V_set]
    · by_cases hxw : x = w
      · subst hxw; simp [hw, V_set]
      · simp [hxv, hxw]
  have hL₂ : ∀ x, x ∈ L₂ ↔ x ∈ V_set := fun x => by
    simp only [L₂, rest, List.mem_cons, Finset.mem_toList, Finset.mem_erase, hV_mem]
    by_cases hxv : x = v
    · subst hxv; simp [hv, V_set]
    · by_cases hxw : x = w
      · subst hxw; simp [hw, V_set]
      · simp [hxv, hxw]
  obtain ⟨hinj₁, hsub₁, _, hnull₁⟩ := hfull_order L₁ hL₁
  obtain ⟨hinj₂, hsub₂, _, hnull₂⟩ := hfull_order L₂ hL₂
  let E : Set (Fin d → ℝ) := {t ∈ K | v ∈ unlitAt K V_set Q t ∧ w ∈ unlitAt K V_set Q t}
  -- Show `((· + v) '' E) \ ((· + w) '' E) ⊆ B \ φ₂ '' K`, hence null!
  have hdiff_sub : ((fun t => t + v) '' E) \ ((fun t => t + w) '' E) ⊆
      B \ ((fun t => t + firstUnlit K V_set Q L₂ t) '' K) := by
    rintro y ⟨⟨t, htE, rfl⟩, hnot_w⟩
    have hL1t : firstUnlit K V_set Q L₁ t = v := by simp [L₁, firstUnlit, htE.2.1]
    refine ⟨hsub₁ ⟨t, htE.1, by simp [hL1t]⟩, ?_⟩
    rintro ⟨t', ht'K, hEq⟩
    dsimp only at hEq
    by_cases ht'E : t' ∈ E
    · have hL2t' : firstUnlit K V_set Q L₂ t' = w := by simp [L₂, firstUnlit, ht'E.2.2]
      rw [hL2t'] at hEq
      exact hnot_w ⟨t', ht'E, hEq⟩
    · have hnot_both : ¬ (v ∈ unlitAt K V_set Q t' ∧ w ∈ unlitAt K V_set Q t') := fun hb => ht'E ⟨ht'K, hb⟩
      have hswap : firstUnlit K V_set Q L₁ t' = firstUnlit K V_set Q L₂ t' :=
        firstUnlit_swap_eq v w rest hnot_both
      have hφ1_eq : t + firstUnlit K V_set Q L₁ t = t' + firstUnlit K V_set Q L₁ t' := by
        rw [hL1t, hswap]; exact hEq.symm
      have htt' : t = t' := hinj₁ htE.1 ht'K hφ1_eq
      exact ht'E (htt' ▸ htE)
  have hdiff_null : volume (((fun t => t + v) '' E) \ ((fun t => t + w) '' E)) = 0 :=
    measure_mono_null hdiff_sub hnull₂
  -- Shift by `-v`: letting `δ := w - v ≠ 0`, `volume (E \ ((· + δ) '' E)) = 0`!
  let δ : Fin d → ℝ := w - v
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hvw.symm
  have hshift1 : volume (E \ ((fun t => t + δ) '' E)) = 0 := by
    have hEq : (fun t => t + v) '' (E \ ((fun t => t + δ) '' E)) =
        ((fun t => t + v) '' E) \ ((fun t => t + w) '' E) := by
      ext y; simp only [Set.mem_image, Set.mem_sdiff]
      constructor
      · rintro ⟨t, ⟨htE, hnot⟩, rfl⟩
        refine ⟨⟨t, htE, rfl⟩, ?_⟩
        rintro ⟨t', ht'E, hEq⟩
        exact hnot ⟨t', ht'E, by dsimp [δ]; ext j; have hj := congr_fun hEq j; simp only [Pi.add_apply] at hj; simp only [Pi.add_apply, Pi.sub_apply]; linarith⟩
      · rintro ⟨⟨t, htE, rfl⟩, hnot⟩
        refine ⟨t, ⟨htE, ?_⟩, rfl⟩
        rintro ⟨t', ht'E, hEq⟩
        exact hnot ⟨t', ht'E, by ext j; have hj := congr_fun hEq j; simp only [δ, Pi.add_apply, Pi.sub_apply] at hj; simp only [Pi.add_apply]; linarith⟩
    rw [← hvol_img_add v, hEq, hdiff_null]
  -- Iterating translation by `δ`: `∀ n : ℕ, volume (E \ ((· + (n : ℝ) • δ) '' E)) = 0`!
  have hiter : ∀ n : ℕ, volume (E \ ((fun t => t + (n : ℝ) • δ) '' E)) = 0 := by
    intro n
    induction n with
    | zero =>
      have : E \ ((fun t => t + ((0 : ℕ) : ℝ) • δ) '' E) = ∅ := by ext t; simp
      rw [this, measure_empty]
    | succ n ih =>
      have hsub : E \ ((fun t => t + ((n + 1 : ℕ) : ℝ) • δ) '' E) ⊆
          (E \ ((fun t => t + δ) '' E)) ∪
          ((fun t => t + δ) '' (E \ ((fun t => t + (n : ℝ) • δ) '' E))) := by
        intro t ⟨htE, hnot⟩
        by_cases h1 : t ∈ (fun s => s + δ) '' E
        · right
          obtain ⟨s, hsE, rfl⟩ := h1
          refine ⟨s, ⟨hsE, ?_⟩, rfl⟩
          rintro ⟨u, huE, rfl⟩
          refine hnot ⟨u, huE, ?_⟩
          dsimp only; rw [Nat.cast_succ, add_smul, one_smul]; abel
        · exact Or.inl ⟨htE, h1⟩
      refine measure_mono_null hsub (measure_union_null hshift1 ?_)
      rw [hvol_img_add, ih]
  -- Since `E ⊆ K` is bounded and `δ ≠ 0`, pick `n` large enough that `E` and `E + n • δ` are disjoint!
  obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall (0 : Fin d → ℝ)
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * |R| + 1) / ‖δ‖)
  have hdisj : E \ ((fun t => t + (n : ℝ) • δ) '' E) = E := by
    ext t; simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    rintro htE ⟨s, hsE, hts⟩
    have ht_norm : ‖t‖ ≤ |R| := by
      have h1 : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR htE.1
      exact h1.trans (le_abs_self R)
    have hs_norm : ‖s‖ ≤ |R| := by
      have h1 : ‖s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hsE.1
      exact h1.trans (le_abs_self R)
    have hdiff_norm : ‖(n : ℝ) • δ‖ ≤ 2 * |R| := by
      have hts' : s + (n : ℝ) • δ = t := hts
      have : (n : ℝ) • δ = t - s := by rw [← hts']; abel
      rw [this]
      exact (norm_sub_le t s).trans (by linarith)
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hdiff_norm
    have hgt : 2 * |R| + 1 < (n : ℝ) * ‖δ‖ := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  change volume E = 0
  rw [← hdisj]
  exact hiter n

/-- Linear avoidance of finitely many proper hyperplanes: given a finite family of linear
functionals on `E` that are each nonzero on `ker (proj i)`, there exists `v` with `v i = 0`
on which all of them are nonzero. -/
private lemma exists_vec_avoid_linear {d : ℕ} (i : Fin d)
    (S : Finset ((Fin d → ℝ) →ₗ[ℝ] ℝ))
    (hS : ∀ f ∈ S, ∃ w : Fin d → ℝ, w i = 0 ∧ f w ≠ 0) :
    ∃ v : Fin d → ℝ, v i = 0 ∧ ∀ f ∈ S, f v ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert g S hg ih =>
    obtain ⟨v, hvi, hvS⟩ := ih fun f hf => hS f (Finset.mem_insert_of_mem hf)
    obtain ⟨u, hui, hgu⟩ := hS g (Finset.mem_insert_self _ _)
    -- For each `f ∈ insert g S`, `{c : ℝ | f (v + c • u) = 0}` has at most 1 element!
    let bad : Set ℝ := ⋃ f ∈ insert g S, {c : ℝ | f (v + c • u) = 0}
    have hbad_fin : bad.Finite := by
      refine (insert g S).finite_toSet.biUnion fun f hf => ?_
      by_cases hfu : f u = 0
      · have heq : {c : ℝ | f (v + c • u) = 0} = ∅ := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            map_add, map_smul, smul_eq_mul, hfu, mul_zero, add_zero]
          rcases Finset.mem_insert.mp hf with rfl | hfS
          · exact absurd hfu hgu
          · exact hvS f hfS
        rw [heq]; exact Set.finite_empty
      · have hsub : {c : ℝ | f (v + c • u) = 0} ⊆ {-f v / f u} := by
          intro c hc
          simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hc
          rw [Set.mem_singleton_iff]
          exact eq_div_iff hfu |>.mpr (by linarith)
        exact (Set.finite_singleton _).subset hsub
    obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    refine ⟨v + c • u, by simp [hvi, hui], fun f hf h0 => hc.2 ?_⟩
    exact Set.mem_biUnion hf h0

/-- **Lemma 8.2 (`\label{switch}`):** In normalized coordinates (`0 ∈ V \ Q`, `K ⊆ ℝ^d_{\ge 0}`,
every `q ∈ Q` uniquely indexed by its support `S ≠ ∅` with `q_{ {i} } = e_i`), if `M_i > 1`,
then every `q ∈ Q` with `q i > 0` and `q ≠ e_i` has `q i = M_i`. -/
private theorem lemma_switch {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQvert : (Q : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    (h0V : (0 : Fin d → ℝ) ∈ K.extremePoints ℝ) (h0Q : (0 : Fin d → ℝ) ∉ Q)
    (hNonneg : ∀ z ∈ K, ∀ j : Fin d, 0 ≤ z j)
    (hei_mem : ∀ j : Fin d, Pi.single j (1 : ℝ) ∈ Q)
    (hQ_supp : ∀ q ∈ Q, q ≠ 0 ∧ ∀ j, q = Pi.single j 1 ∨ ∃ k ≠ j, 0 < q k)
    (i : Fin d) (M_i : ℝ) (hM_ge : ∀ z ∈ K, z i ≤ M_i) (hM_att : ∃ z ∈ K, z i = M_i)
    (hM_gt1 : 1 < M_i) :
    ∀ q ∈ Q, 0 < q i → q ≠ Pi.single i 1 → q i = M_i := by
  have hd1 : 1 ≤ d := by omega
  let V_set := K.extremePoints ℝ
  let V := hPoly.extremePoints_finite.toFinset
  have hV_mem : ∀ x, x ∈ V ↔ x ∈ V_set := fun x => hPoly.extremePoints_finite.mem_toFinset
  obtain ⟨ι, _, a, h, ha_ne, ha_le, ha_facet, _, hint_eq, hill_iff⟩ :=
    exists_facet_normals_polytope hd1 hK hPoly
  -- Every `z ∈ interior K` has `∀ j, 0 < z j`
  have hint_pos : ∀ z ∈ interior K, ∀ j : Fin d, 0 < z j := by
    intro z hz j
    have hlt := linear_strict_lt_of_mem_interior (u := -LinearMap.proj j) (h := 0)
      (fun h0 => by
        have := LinearMap.congr_fun h0 (Pi.single j 1)
        simp at this)
      (fun w hw => by simp [hNonneg w hw j]) hz
    simpa using hlt
  -- Simplex `Δ = {z | (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1} ⊆ K`
  have hsimplex_sub : ∀ z : Fin d → ℝ, (∀ j, 0 ≤ z j) → (∑ j, z j) ≤ 1 → z ∈ K := by
    intro z hz0 hz1
    let w : Option (Fin d) → ℝ := fun o => match o with | none => 1 - ∑ j, z j | some j => z j
    let p : Option (Fin d) → Fin d → ℝ := fun o => match o with | none => 0 | some j => Pi.single j 1
    have hw_nn : ∀ o, 0 ≤ w o := fun o => by cases o with | none => linarith | some j => exact hz0 j
    have hw_sum : ∑ o : Option (Fin d), w o = 1 := by simp [w]
    have hw_pt : ∑ o : Option (Fin d), w o • p o = z := by
      ext k; simp only [Fintype.sum_option, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, w, p, Pi.zero_apply, mul_zero, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hpK : ∀ o, p o ∈ K := fun o => by
      cases o with
      | none => exact extremePoints_subset h0V
      | some j => exact extremePoints_subset (hQvert (hei_mem j))
    rw [← hw_pt]
    exact hK.1.sum_mem (fun o _ => hw_nn o) hw_sum (fun o _ => hpK o)
  -- Illumination at `0`: `Illuminates K u 0 ↔ ∀ j, 0 < u j`
  have hill0_iff : ∀ u : Fin d → ℝ, Illuminates K u 0 ↔ ∀ j, 0 < u j := by
    intro u; constructor
    · rintro ⟨_, s, hs, hmem⟩ j
      have hpos := hint_pos _ hmem j
      simp only [zero_add, Pi.smul_apply, smul_eq_mul] at hpos
      nlinarith
    · intro hpos
      have hu_ne : u ≠ 0 := fun h0 => by have := hpos ⟨0, by omega⟩; simp [h0] at this
      have hsum_pos : 0 < ∑ j : Fin d, u j :=
        lt_of_lt_of_le (hpos ⟨0, by omega⟩) (Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ _))
      let s : ℝ := 1 / (2 * ∑ j, u j)
      have hs : 0 < s := by positivity
      have hopen : IsOpen {z : Fin d → ℝ | (∀ j, 0 < z j) ∧ ∑ j, z j < 1} := by
        have h1 : IsOpen {z : Fin d → ℝ | ∀ j, 0 < z j} := by
          rw [show {z : Fin d → ℝ | ∀ j, 0 < z j} = ⋂ j : Fin d, {z | 0 < z j} by ext z; simp]
          exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
        exact h1.inter (isOpen_lt (show Continuous fun z : Fin d → ℝ => ∑ j : Fin d, z j by fun_prop) continuous_const)
      have hsub_int : {z : Fin d → ℝ | (∀ j, 0 < z j) ∧ ∑ j, z j < 1} ⊆ interior K :=
        interior_maximal (fun z hz => hsimplex_sub z (fun j => (hz.1 j).le) hz.2.le) hopen
      refine ⟨hu_ne, s, hs, hsub_int ⟨fun j => ?_, ?_⟩⟩
      · simp only [zero_add, Pi.smul_apply, smul_eq_mul]; exact mul_pos hs (hpos j)
      · simp only [zero_add, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        dsimp [s]; field_simp [hsum_pos.ne']; norm_num
  -- Near `e_i`, `0` is unlit iff `t i ≤ 1`!
  let Q_other := Q.erase (Pi.single i (1 : ℝ))
  have hQ_other_ne : Q_other.Nonempty := by
    have hpow : 8 ≤ 2 ^ d := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (hei_mem i), hQcard]; omega
  have hex_coord_pos : ∀ q ∈ Q_other, ∃ k ≠ i, 0 < q k := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_erase.mp hq).2
    have hqne : q ≠ Pi.single i 1 := (Finset.mem_erase.mp hq).1
    exact ((hQ_supp q hqQ).2 i).resolve_left hqne
  let maxOther : (Fin d → ℝ) → ℝ := fun q =>
    (Finset.univ.erase i).sup' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega))
      fun k => q k
  have hmaxOther_pos : ∀ q ∈ Q_other, 0 < maxOther q := by
    intro q hq
    obtain ⟨k, hki, hqk⟩ := hex_coord_pos q hq
    exact lt_of_lt_of_le hqk (Finset.le_sup' (f := fun j => q j) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
  let δ₀ : ℝ := Q_other.inf' hQ_other_ne maxOther
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hQ_other_ne).mpr hmaxOther_pos
  let W : Set (Fin d → ℝ) := {t ∈ interior K | ∀ j ≠ i, t j < δ₀}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {t : Fin d → ℝ | ∀ j ≠ i, t j < δ₀} := by
      rw [show {t : Fin d → ℝ | ∀ j ≠ i, t j < δ₀} = ⋂ j ∈ Finset.univ.erase i, {t | t j < δ₀} by
        ext t; simp]
      exact isOpen_biInter_finset fun j _ => isOpen_lt (continuous_apply j) continuous_const
    exact isOpen_interior.inter h1
  have h0_unlit_W : ∀ t ∈ W, (0 : Fin d → ℝ) ∈ unlitAt K V_set Q t ↔ t i ≤ 1 := by
    intro t htW
    simp only [unlitAt, V_set, Set.mem_ofPred_eq, h0V, true_and, hill0_iff]
    constructor
    · intro hall
      have h1 := hall (Pi.single i 1) (hei_mem i)
      push Not at h1
      obtain ⟨j, hj⟩ := h1
      by_cases hji : j = i
      · subst hji; simpa using hj
      · have hpos := hint_pos t htW.1 j
        simp [Pi.single_eq_of_ne hji] at hj
        linarith
    · intro hti q hqQ hpos
      by_cases hqe : q = Pi.single i 1
      · subst hqe
        have := hpos i; simp at this; linarith
      · have hqO : q ∈ Q_other := Finset.mem_erase.mpr ⟨hqe, hqQ⟩
        have hδle : δ₀ ≤ maxOther q := Finset.inf'_le _ hqO
        have her_ne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
        obtain ⟨k, hk_er, hk_eq⟩ := Finset.exists_mem_eq_sup' her_ne (fun j => q j)
        have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
        have htk : t k < δ₀ := htW.2 k hki
        have hpk : 0 < (t - q) k := hpos k
        simp only [Pi.sub_apply] at hpk
        have hδ_le_qk : δ₀ ≤ q k := by
          dsimp only [maxOther] at hδle
          linarith
        linarith
  -- Find a point `p ∈ W` with `p i = 1`!
  obtain ⟨z_max, hz_maxK, hz_maxi⟩ := hM_att
  obtain ⟨c_int, hc_int⟩ := hK.2.2
  have hex_a : ∃ a_pt ∈ interior K, 1 < a_pt i := by
    let θ := min (1 / 2 : ℝ) ((M_i - 1) / (2 * (|c_int i - M_i| + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let a_pt := (1 - θ) • z_max + θ • c_int
    have ha_int : a_pt ∈ interior K :=
      hK.1.openSegment_interior_closure_subset_interior hc_int (subset_closure hz_maxK)
        ⟨θ, 1 - θ, hθ_pos, sub_pos.mpr hθ_lt1, by ring, by dsimp [a_pt]; abel⟩
    refine ⟨a_pt, ha_int, ?_⟩
    have ha_eq : a_pt i = M_i + θ * (c_int i - M_i) := by
      simp only [a_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_maxi]; ring
    have hbd : θ * |c_int i - M_i| < (M_i - 1) / 2 := by
      calc θ * |c_int i - M_i|
          ≤ ((M_i - 1) / (2 * (|c_int i - M_i| + 1))) * |c_int i - M_i| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < ((M_i - 1) / (2 * (|c_int i - M_i| + 1))) * (|c_int i - M_i| + 1) := by
            gcongr; linarith
        _ = (M_i - 1) / 2 := by field_simp [show |c_int i - M_i| + 1 ≠ 0 by positivity]
    have hneg := neg_abs_le (c_int i - M_i)
    have : -(θ * |c_int i - M_i|) ≤ θ * (c_int i - M_i) := by nlinarith
    linarith
  obtain ⟨a_pt, ha_int, ha_gt1⟩ := hex_a
  have hex_b : ∃ b_pt ∈ interior K, b_pt i < 1 := by
    let b_pt : Fin d → ℝ := fun _ => 1 / (2 * (d : ℝ))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hopen : IsOpen {z : Fin d → ℝ | (∀ j, 0 < z j) ∧ ∑ j, z j < 1} := by
      have h1 : IsOpen {z : Fin d → ℝ | ∀ j, 0 < z j} := by
        rw [show {z : Fin d → ℝ | ∀ j, 0 < z j} = ⋂ j : Fin d, {z | 0 < z j} by ext z; simp]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
      exact h1.inter (isOpen_lt (show Continuous fun z : Fin d → ℝ => ∑ j : Fin d, z j by fun_prop) continuous_const)
    have hsub_int : {z : Fin d → ℝ | (∀ j, 0 < z j) ∧ ∑ j, z j < 1} ⊆ interior K :=
      interior_maximal (fun z hz => hsimplex_sub z (fun j => (hz.1 j).le) hz.2.le) hopen
    refine ⟨b_pt, hsub_int ⟨fun _ => by dsimp [b_pt]; positivity, ?_⟩, ?_⟩
    · simp only [b_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']; norm_num
    · dsimp [b_pt]
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_lt_one (by linarith)]; linarith
  obtain ⟨b_pt, hb_int, hb_lt1⟩ := hex_b
  let lam : ℝ := (1 - b_pt i) / (a_pt i - b_pt i)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let p₁ : Fin d → ℝ := (1 - lam) • b_pt + lam • a_pt
  have hp₁_int : p₁ ∈ interior K := hK.1.interior hb_int ha_int (by linarith) hlam0.le (by ring)
  have hp₁_i : p₁ i = 1 := by
    simp only [p₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : lam * (a_pt i - b_pt i) = 1 - b_pt i := div_mul_cancel₀ _ (by linarith)
    linarith
  -- Move from `p₁` toward `e_i` into `W`!
  let M_p1 : ℝ := 1 + ∑ j : Fin d, |p₁ j|
  have hM_p1_pos : 0 < M_p1 := by
    have : 0 ≤ ∑ j : Fin d, |p₁ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let θ_w : ℝ := min (1 / 2 : ℝ) (δ₀ / (2 * M_p1))
  have hθ_w_pos : 0 < θ_w := lt_min (by norm_num) (div_pos hδ₀_pos (by positivity))
  have hθ_w_lt1 : θ_w < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p : Fin d → ℝ := (1 - θ_w) • Pi.single i (1 : ℝ) + θ_w • p₁
  have hp_int : p ∈ interior K :=
    hK.1.openSegment_interior_closure_subset_interior hp₁_int
      (subset_closure (extremePoints_subset (hQvert (hei_mem i))))
      ⟨θ_w, 1 - θ_w, hθ_w_pos, sub_pos.mpr hθ_w_lt1, by ring, by dsimp [p]; abel⟩
  have hp_i : p i = 1 := by
    simp only [p, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hp₁_i]; ring
  have hp_W : p ∈ W := by
    refine ⟨hp_int, fun j hji => ?_⟩
    have hpj : p j = θ_w * p₁ j := by
      simp [p, Pi.single_eq_of_ne hji]
    rw [hpj]
    have hleM : p₁ j < M_p1 := by
      have h1 : |p₁ j| ≤ ∑ r : Fin d, |p₁ r| :=
        Finset.single_le_sum (f := fun r : Fin d => |p₁ r|) (fun r _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (p₁ j)]
    have hle1 : θ_w * p₁ j ≤ (δ₀ / (2 * M_p1)) * M_p1 := by
      have hpos : 0 < p₁ j := hint_pos p₁ hp₁_int j
      exact mul_le_mul (min_le_right _ _) hleM.le hpos.le (by positivity)
    have hsimp : (δ₀ / (2 * M_p1)) * M_p1 = δ₀ / 2 := by field_simp [hM_p1_pos.ne']
    linarith
  obtain ⟨r, hr_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open p hp_W
  -- Pick `t₀ ∈ Metric.ball p r` with `t₀ i = 1` avoiding all test hyperplanes not parallel to `z_i = 1`!
  let activeIdx : Finset ι := Finset.univ.filter fun k => ∃ w : Fin d → ℝ, w i = 0 ∧ a k w ≠ 0
  obtain ⟨v_dir, hv_diri, hv_dir_ne⟩ := exists_vec_avoid_linear i (activeIdx.image a) (by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    exact (Finset.mem_filter.mp hk).2)
  have hav_ne : ∀ k ∈ activeIdx, a k v_dir ≠ 0 := fun k hk =>
    hv_dir_ne (a k) (Finset.mem_image_of_mem _ hk)
  let badS : Set ℝ := ⋃ k ∈ activeIdx, ⋃ q ∈ Q, {s : ℝ | a k (p + s • v_dir - q) = 0}
  have hbadS_fin : badS.Finite := by
    refine activeIdx.finite_toSet.biUnion fun k hk => Q.finite_toSet.biUnion fun q _ => ?_
    have hne := hav_ne k hk
    have hsub : {s : ℝ | a k (p + s • v_dir - q) = 0} ⊆ {-a k (p - q) / a k v_dir} := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs
      have h1 : a k (p - q) + s * a k v_dir = 0 := by
        have : p + s • v_dir - q = (p - q) + s • v_dir := by abel
        rw [this, map_add, map_smul, smul_eq_mul] at hs; exact hs
      rw [Set.mem_singleton_iff]
      exact (eq_div_iff hne).mpr (by linarith)
    exact (Set.finite_singleton _).subset hsub
  let step_rad : ℝ := r / (‖v_dir‖ + 1)
  have hstep_pos : 0 < step_rad := div_pos hr_pos (by positivity)
  obtain ⟨s₀, hs₀_Ioo, hs₀_not_bad⟩ := ((Set.Ioo_infinite (show -step_rad < step_rad by linarith)).sdiff hbadS_fin).nonempty
  let t₀ : Fin d → ℝ := p + s₀ • v_dir
  have ht₀_i : t₀ i = 1 := by simp [t₀, hp_i, hv_diri]
  have ht₀_ball : t₀ ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show t₀ - p = s₀ • v_dir by simp [t₀],
      norm_smul, Real.norm_eq_abs]
    have habs : |s₀| < step_rad := abs_lt.mpr hs₀_Ioo
    calc |s₀| * ‖v_dir‖ ≤ |s₀| * (‖v_dir‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < step_rad * (‖v_dir‖ + 1) := mul_lt_mul_of_pos_right habs (by positivity)
      _ = r := div_mul_cancel₀ _ (by positivity)
  have ht₀_W : t₀ ∈ W := hball_W ht₀_ball
  -- For EVERY `(k, q) ∈ ι × Q`, either `a k (t₀ - q) ≠ 0`, OR `a k` is a nonzero multiple of `proj i` and `q i = 1`!
  have htest_dichot : ∀ (k : ι) (q : Fin d → ℝ), q ∈ Q →
      a k (t₀ - q) ≠ 0 ∨ (∃ c : ℝ, c ≠ 0 ∧ (∀ w : Fin d → ℝ, a k w = c * w i) ∧ q i = 1) := by
    intro k q hqQ
    by_cases hk : k ∈ activeIdx
    · left
      intro h0
      exact hs₀_not_bad (Set.mem_biUnion hk (Set.mem_biUnion hqQ h0))
    · have hall0 : ∀ w : Fin d → ℝ, w i = 0 → a k w = 0 := by
        intro w hw; by_contra hne
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨w, hw, hne⟩⟩)
      let c : ℝ := a k (Pi.single i 1)
      have hak_eq : ∀ w : Fin d → ℝ, a k w = c * w i := by
        intro w
        have hdecomp : w = w i • (Pi.single i (1 : ℝ) : Fin d → ℝ) + (w - w i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by abel
        have h0i : (w - w i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) i = 0 := by simp
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, smul_eq_mul, hall0 _ h0i, add_zero, mul_comm]
      have hc_ne : c ≠ 0 := by
        intro hc0
        exact ha_ne k (LinearMap.ext fun w => by rw [hak_eq w, hc0, zero_mul, LinearMap.zero_apply])
      by_cases hqi : q i = 1
      · right; exact ⟨c, hc_ne, hak_eq, hqi⟩
      · left
        rw [hak_eq (t₀ - q), Pi.sub_apply, ht₀_i]
        exact mul_ne_zero hc_ne (sub_ne_zero.mpr (Ne.symm hqi))
  -- Choose `ε > 0` so `Metric.ball t₀ ε ⊆ W` and all nonzero tests keep constant sign on `Metric.ball t₀ ε`!
  let nonzeroPairs : Finset (ι × (Fin d → ℝ)) :=
    (Finset.univ ×ˢ Q).filter fun p => a p.1 (t₀ - p.2) ≠ 0
  have hopen_ball : IsOpen (W ∩ ⋂ pq ∈ nonzeroPairs, {t : Fin d → ℝ | 0 < a pq.1 (t₀ - pq.2) * a pq.1 (t - pq.2)}) := by
    refine hW_open.inter (isOpen_biInter_finset fun pq _ => ?_)
    exact isOpen_lt continuous_const (continuous_const.mul
      ((a pq.1).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))
  have ht₀_in : t₀ ∈ W ∩ ⋂ pq ∈ nonzeroPairs, {t : Fin d → ℝ | 0 < a pq.1 (t₀ - pq.2) * a pq.1 (t - pq.2)} := by
    refine ⟨ht₀_W, Set.mem_iInter₂.mpr fun pq hpq => ?_⟩
    have hne : a pq.1 (t₀ - pq.2) ≠ 0 := (Finset.mem_filter.mp hpq).2
    exact mul_self_pos.mpr hne
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen_ball t₀ ht₀_in
  -- Define open lower and upper half-balls `B_lo` and `B_hi`!
  let B_lo : Set (Fin d → ℝ) := {t ∈ Metric.ball t₀ ε | t i < 1}
  let B_hi : Set (Fin d → ℝ) := {t ∈ Metric.ball t₀ ε | 1 < t i}
  have hBlo_open : IsOpen B_lo := by
    change IsOpen (Metric.ball t₀ ε ∩ {t : Fin d → ℝ | t i < 1})
    exact Metric.isOpen_ball.inter (isOpen_lt (continuous_apply i) continuous_const)
  have hBhi_open : IsOpen B_hi := by
    change IsOpen (Metric.ball t₀ ε ∩ {t : Fin d → ℝ | 1 < t i})
    exact Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply i))
  let t_lo : Fin d → ℝ := t₀ - (ε / 2) • Pi.single i 1
  let t_hi : Fin d → ℝ := t₀ + (ε / 2) • Pi.single i 1
  have htlo_mem : t_lo ∈ B_lo := by
    refine ⟨?_, by simp [t_lo, ht₀_i]; linarith⟩
    rw [Metric.mem_ball, dist_eq_norm, show t_lo - t₀ = -(ε / 2) • Pi.single i (1 : ℝ) by simp [t_lo],
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε_pos), Pi.norm_single, norm_one, mul_one]
    exact half_lt_self hε_pos
  have hthi_mem : t_hi ∈ B_hi := by
    refine ⟨?_, by simp [t_hi, ht₀_i]; linarith⟩
    rw [Metric.mem_ball, dist_eq_norm, show t_hi - t₀ = (ε / 2) • Pi.single i (1 : ℝ) by simp [t_hi],
      norm_smul, Real.norm_of_nonneg (half_pos hε_pos).le, Pi.norm_single, norm_one, mul_one]
    exact half_lt_self hε_pos
  -- Sign of `a k (t - q)` is constant on `B_lo` and constant on `B_hi`!
  have hsign_const : ∀ (k : ι) (q : Fin d → ℝ), q ∈ Q →
      (∀ t ∈ B_lo, a k (t - q) < 0 ↔ a k (t_lo - q) < 0) ∧
      (∀ t ∈ B_hi, a k (t - q) < 0 ↔ a k (t_hi - q) < 0) := by
    intro k q hqQ
    rcases htest_dichot k q hqQ with hne | ⟨c, hc_ne, hak_eq, hqi⟩
    · have hpq : (k, q) ∈ nonzeroPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k, hqQ⟩, hne⟩
      have hsame : ∀ t ∈ Metric.ball t₀ ε, a k (t - q) < 0 ↔ a k (t₀ - q) < 0 := fun t ht => by
        have hpos : 0 < a k (t₀ - q) * a k (t - q) :=
          Set.mem_iInter₂.mp (hε_ball ht).2 (k, q) hpq
        constructor <;> intro hlt <;> nlinarith
      exact ⟨fun t ht => (hsame t ht.1).trans (hsame t_lo htlo_mem.1).symm,
        fun t ht => (hsame t ht.1).trans (hsame t_hi hthi_mem.1).symm⟩
    · constructor
      · intro t ht
        rw [hak_eq (t - q), hak_eq (t_lo - q), Pi.sub_apply, Pi.sub_apply, hqi]
        have h1 : t i - 1 < 0 := sub_neg.mpr ht.2
        have h2 : t_lo i - 1 < 0 := sub_neg.mpr htlo_mem.2
        constructor <;> intro hlt <;> nlinarith
      · intro t ht
        rw [hak_eq (t - q), hak_eq (t_hi - q), Pi.sub_apply, Pi.sub_apply, hqi]
        have h1 : 0 < t i - 1 := sub_pos.mpr ht.2
        have h2 : 0 < t_hi i - 1 := sub_pos.mpr hthi_mem.2
        constructor <;> intro hlt <;> nlinarith
  -- Hence `unlitAt K V_set Q` is constant on `B_lo` and constant on `B_hi`!
  have hunlit_const_lo : ∀ t ∈ B_lo, unlitAt K V_set Q t = unlitAt K V_set Q t_lo := by
    intro t ht; ext v
    simp only [unlitAt, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hvV, hall⟩ <;> refine ⟨hvV, fun q hqQ => ?_⟩
    · rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)]
      have h1 := hall q hqQ
      rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)] at h1
      intro h2; exact h1 fun k hkv => ((hsign_const k q hqQ).1 t ht).mpr (h2 k hkv)
    · rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)]
      have h1 := hall q hqQ
      rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)] at h1
      intro h2; exact h1 fun k hkv => ((hsign_const k q hqQ).1 t ht).mp (h2 k hkv)
  have hunlit_const_hi : ∀ t ∈ B_hi, unlitAt K V_set Q t = unlitAt K V_set Q t_hi := by
    intro t ht; ext v
    simp only [unlitAt, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hvV, hall⟩ <;> refine ⟨hvV, fun q hqQ => ?_⟩
    · rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)]
      have h1 := hall q hqQ
      rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)] at h1
      intro h2; exact h1 fun k hkv => ((hsign_const k q hqQ).2 t ht).mpr (h2 k hkv)
    · rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)]
      have h1 := hall q hqQ
      rw [hill_iff v (hK.extremePoints_subset_frontier hd1 hvV)] at h1
      intro h2; exact h1 fun k hkv => ((hsign_const k q hqQ).2 t ht).mp (h2 k hkv)
  -- Since `B_lo` has positive volume and `0 ∈ unlitAt t_lo`, `unlitAt t_lo = {0}`!
  have h0_lo : (0 : Fin d → ℝ) ∈ unlitAt K V_set Q t_lo :=
    (h0_unlit_W t_lo (hε_ball htlo_mem.1).1).mpr htlo_mem.2.le
  have h0_not_hi : (0 : Fin d → ℝ) ∉ unlitAt K V_set Q t_hi :=
    fun h => not_le_of_gt hthi_mem.2 ((h0_unlit_W t_hi (hε_ball hthi_mem.1).1).mp h)
  -- Pick an unlit vertex `y ∈ unlitAt K V_set Q t_hi`!
  have hex_y : (unlitAt K V_set Q t_hi).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hill : IlluminatesSet K (Q.image fun q => t_hi - q) V_set := by
      intro x hx
      have hnot : x ∉ unlitAt K V_set Q t_hi := by rw [hempty]; exact Set.notMem_empty x
      simp only [unlitAt, Set.mem_ofPred_eq, hx, true_and, not_forall, Classical.not_not] at hnot
      obtain ⟨q, hqQ, hqill⟩ := hnot
      exact ⟨t_hi - q, Finset.mem_image_of_mem _ hqQ, hqill⟩
    have hle : illuminationNumber K ≤ 2 ^ d - 1 := by
      rw [← minLights_extremePoints_eq_illuminationNumber hd1 hK hPoly]
      exact (minLights_le_of_illuminatesSet hill).trans (Finset.card_image_le.trans hQcard.le)
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  obtain ⟨y, hy_hi⟩ := hex_y
  have hyV : y ∈ V_set := hy_hi.1
  have hy_ne0 : y ≠ 0 := fun h0 => h0_not_hi (h0 ▸ hy_hi)
  -- `y ∉ unlitAt t_lo` because otherwise `B_lo` (positive volume!) has BOTH `0` and `y` unlit!
  have hy_not_lo : y ∉ unlitAt K V_set Q t_lo := by
    intro hy_lo
    have hsub : B_lo ⊆ {t ∈ K | (0 : Fin d → ℝ) ∈ unlitAt K V_set Q t ∧ y ∈ unlitAt K V_set Q t} := by
      intro t ht
      refine ⟨interior_subset (hε_ball ht.1).1.1, ?_, ?_⟩
      · rw [hunlit_const_lo t ht]; exact h0_lo
      · rw [hunlit_const_lo t ht]; exact hy_lo
    have hnull := ae_unique_unlit hd hK hPoly hQvert hQcard hAntip hI h0V hyV hy_ne0.symm
    have hpos : 0 < volume B_lo := hBlo_open.measure_pos volume ⟨t_lo, htlo_mem⟩
    exact hpos.ne' (measure_mono_null hsub hnull)
  -- So some `q* ∈ Q` illuminates `y` at `t_lo` and fails at `t_hi`!
  simp only [unlitAt, Set.mem_ofPred_eq, hyV, true_and, not_forall, Classical.not_not] at hy_not_lo
  obtain ⟨q_star, hq_starQ, hq_ill_lo⟩ := hy_not_lo
  have hq_not_hi : ¬ Illuminates K (t_hi - q_star) y := hy_hi.2 q_star hq_starQ
  have hy_fr : y ∈ frontier K := hK.extremePoints_subset_frontier hd1 hyV
  rw [hill_iff y hy_fr] at hq_ill_lo hq_not_hi
  push Not at hq_not_hi
  obtain ⟨k_star, hk_y, hk_ge_hi⟩ := hq_not_hi
  have hk_lt_lo : a k_star (t_lo - q_star) < 0 := hq_ill_lo k_star hk_y
  -- Sign of `a k_star (t - q_star)` changed between `t_lo` and `t_hi`, so `a k_star = c * proj i`!
  have hk_para : ∃ c : ℝ, c ≠ 0 ∧ (∀ w : Fin d → ℝ, a k_star w = c * w i) ∧ q_star i = 1 := by
    rcases htest_dichot k_star q_star hq_starQ with hne | hpara
    · exfalso
      have hpq : (k_star, q_star) ∈ nonzeroPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ k_star, hq_starQ⟩, hne⟩
      have h1 : 0 < a k_star (t₀ - q_star) * a k_star (t_lo - q_star) :=
        Set.mem_iInter₂.mp (hε_ball htlo_mem.1).2 (k_star, q_star) hpq
      have h2 : 0 < a k_star (t₀ - q_star) * a k_star (t_hi - q_star) :=
        Set.mem_iInter₂.mp (hε_ball hthi_mem.1).2 (k_star, q_star) hpq
      nlinarith
    · exact hpara
  obtain ⟨c_star, hc_ne, hak_eq, hq_star_i⟩ := hk_para
  have hc_pos : 0 < c_star := by
    rw [hak_eq (t_lo - q_star), Pi.sub_apply, hq_star_i] at hk_lt_lo
    have : t_lo i - 1 < 0 := sub_neg.mpr htlo_mem.2
    nlinarith
  -- Therefore `F_M := {z ∈ K | z i = M_i}` equals the facet `{z ∈ K | a k_star z = h k_star}` and contains unmarked `y`!
  have hy_i : y i = M_i := by
    have hle_y : ∀ z ∈ K, z i ≤ y i := fun z hz => by
      have h1 := ha_le k_star z hz
      rw [hak_eq z, ← hk_y, hak_eq y] at h1
      nlinarith
    exact le_antisymm (hM_ge y (extremePoints_subset hyV)) (hz_maxi ▸ hle_y z_max hz_maxK)
  have hFM_eq : {z ∈ K | z i = M_i} = {z ∈ K | a k_star z = h k_star} := by
    ext z; simp only [Set.mem_ofPred_eq, hak_eq z, ← hk_y, hak_eq y, hy_i]
    exact ⟨fun ⟨hzK, hzi⟩ => ⟨hzK, by rw [hzi]⟩, fun ⟨hzK, hcz⟩ => ⟨hzK, mul_left_cancel₀ hc_ne hcz⟩⟩
  have hFM_facet := ha_facet k_star
  rw [← hFM_eq] at hFM_facet
  have hy_notQ : y ∉ Q := by
    intro hyQ
    have hthi_int : t_hi ∈ interior K := (hε_ball hthi_mem.1).1.1
    have hne : y ≠ t_hi := fun heq => hy_fr.2 (heq ▸ hthi_int)
    exact hy_hi.2 y hyQ (illuminates_sub_of_mem_interior hne hthi_int)
  -- Apply `lemma_counts` to BOTH parallel facets `F_0 = {z ∈ K | z i = 0}` and `F_M = {z ∈ K | z i = M_i}`!
  let F_0 : Set (Fin d → ℝ) := {z ∈ K | z i = 0}
  have hF0_exp : IsExposedFace K F_0 :=
    ⟨fun _ hz => hz.1, ⟨0, extremePoints_subset h0V, rfl⟩, -LinearMap.proj i, 0,
      fun z hz => by simp [hNonneg z hz i], by ext z; simp [F_0]⟩
  have hF0_dim : faceDim F_0 = d - 1 := by
    unfold faceDim
    have hspan_eq : vectorSpan ℝ F_0 = LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change (a - b) i = 0
        simp [ha.2, hb.2]
      · intro w hw
        change w i = 0 at hw
        have hdecomp : w = ∑ j ∈ Finset.univ.erase i, w j • Pi.single j (1 : ℝ) := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hki : k = i
          · subst hki; rw [hw]
            exact (Finset.sum_eq_zero fun j hj => by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1.symm]).symm
          · rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) h
        rw [hdecomp]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hej : Pi.single j (1 : ℝ) ∈ F_0 :=
          ⟨extremePoints_subset (hQvert (hei_mem j)), Pi.single_eq_of_ne hji.symm _⟩
        have h0F : (0 : Fin d → ℝ) ∈ F_0 := ⟨extremePoints_subset h0V, rfl⟩
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hej h0F
    rw [hspan_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    have hsurj : LinearMap.range (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.mpr fun r => ⟨Pi.single i r, by simp⟩
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hcnt0 : (Q.filter fun q => q ∈ F_0).card = 2 ^ (d - 1) - 1 := by
    have h := lemma_counts hd hK hPoly hQvert hQcard hAntip hI hF0_exp ⟨0, ⟨⟨extremePoints_subset h0V, rfl⟩, h0V⟩, h0Q⟩
    rw [hF0_dim] at h
    convert h
  have hcntM : (Q.filter fun q => q ∈ {z ∈ K | z i = M_i}).card = 2 ^ (d - 1) - 1 := by
    have h := lemma_counts hd hK hPoly hQvert hQcard hAntip hI hFM_facet.1
      ⟨y, ⟨⟨extremePoints_subset hyV, hy_i⟩, hyV⟩, hy_notQ⟩
    rw [hFM_facet.2] at h
    convert h
  -- `Q0`, `QM`, `{e_i}` are pairwise disjoint subsets of `Q` whose cardinalities sum to `2^d - 1 = Q.card`!
  let Q0 := Q.filter fun q => q ∈ F_0
  let QM := Q.filter fun q => q ∈ {z ∈ K | z i = M_i}
  let Qall := Q0 ∪ QM ∪ {Pi.single i (1 : ℝ)}
  have hsub_Q : Qall ⊆ Q := by
    intro q hq
    simp only [Qall, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (h | h) | rfl
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
    · exact hei_mem i
  have hdisj0M : Disjoint Q0 QM := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have h0' : q i = 0 := (Finset.mem_filter.mp h1).2.2
    have hM' : q i = M_i := (Finset.mem_filter.mp h2).2.2
    linarith
  have hei_not0M : Pi.single i (1 : ℝ) ∉ Q0 ∪ QM := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have := (Finset.mem_filter.mp h1).2.2; simp at this
    · have := (Finset.mem_filter.mp h2).2.2; simp at this; linarith
  have hcard_Qall : Qall.card = 2 ^ d - 1 := by
    have h1 : (Q0 ∪ QM).card = Q0.card + QM.card := Finset.card_union_of_disjoint hdisj0M
    have h2 : Qall.card = (Q0 ∪ QM).card + 1 := by
      dsimp [Qall]
      rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hei_not0M]
    have hQ0c : Q0.card = 2 ^ (d - 1) - 1 := hcnt0
    have hQMc : QM.card = 2 ^ (d - 1) - 1 := hcntM
    have hpow_split : 2 ^ d = 2 * 2 ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    omega
  have hQ_eq : Qall = Q := Finset.eq_of_subset_of_card_le hsub_Q (by omega)
  intro q hqQ hqi_pos hqne
  rw [← hQ_eq] at hqQ
  simp only [Qall, Finset.mem_union, Finset.mem_singleton] at hqQ
  rcases hqQ with (h0' | hM') | hEq
  · exfalso; have := (Finset.mem_filter.mp h0').2.2; linarith
  · exact (Finset.mem_filter.mp hM').2.2
  · exact absurd hEq hqne

/-- **Lemma 8.3 (`\label{corners}`):** In normalized coordinates, every mark `q_S` with `2 ≤ S.card`
satisfies `(q_S) i = M_i` for all `i ∈ S`. -/
private theorem lemma_corners {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQvert : (Q : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    (h0V : (0 : Fin d → ℝ) ∈ K.extremePoints ℝ) (h0Q : (0 : Fin d → ℝ) ∉ Q)
    (hNonneg : ∀ z ∈ K, ∀ j : Fin d, 0 ≤ z j)
    (qOf : Finset (Fin d) → Fin d → ℝ)
    (hq_mem : ∀ S : Finset (Fin d), S.Nonempty → qOf S ∈ Q)
    (hq_pos : ∀ S : Finset (Fin d), S.Nonempty → ∀ j : Fin d, 0 < qOf S j ↔ j ∈ S)
    (hq_single : ∀ i : Fin d, qOf {i} = Pi.single i 1)
    (hq_surj : ∀ q ∈ Q, ∃ S : Finset (Fin d), S.Nonempty ∧ qOf S = q)
    (M : Fin d → ℝ) (hM_ge : ∀ i, ∀ z ∈ K, z i ≤ M i) (hM_att : ∀ i, ∃ z ∈ K, z i = M i) :
    ∀ S : Finset (Fin d), 2 ≤ S.card → ∀ i ∈ S, qOf S i = M i := by
  have hei_mem : ∀ j : Fin d, Pi.single j (1 : ℝ) ∈ Q := fun j =>
    hq_single j ▸ hq_mem {j} (Finset.singleton_nonempty j)
  have hM_ge1 : ∀ j : Fin d, 1 ≤ M j := fun j => by
    have := hM_ge j (Pi.single j 1) (extremePoints_subset (hQvert (hei_mem j)))
    simpa using this
  have hQ_supp : ∀ q ∈ Q, q ≠ 0 ∧ ∀ j, q = Pi.single j 1 ∨ ∃ k ≠ j, 0 < q k := by
    intro q hqQ
    obtain ⟨S, hSne, rfl⟩ := hq_surj q hqQ
    refine ⟨?_, fun j => ?_⟩
    · have ⟨k, hkS⟩ := hSne
      intro h0
      have := (hq_pos S hSne k).mpr hkS
      rw [h0] at this; simp at this
    · by_cases hSj : S = {j}
      · left; rw [hSj, hq_single j]
      · right
        have hex : ∃ k ∈ S, k ≠ j := by
          by_contra hall; push Not at hall
          apply hSj; ext k; constructor
          · intro hk; exact Finset.mem_singleton.mpr (hall k hk)
          · intro hk; rw [Finset.mem_singleton.mp hk]
            obtain ⟨r, hr⟩ := hSne
            exact hall r hr ▸ hr
        obtain ⟨k, hkS, hkj⟩ := hex
        exact ⟨k, hkj, (hq_pos S hSne k).mpr hkS⟩
  have hq_zero : ∀ S : Finset (Fin d), S.Nonempty → ∀ j, j ∉ S → qOf S j = 0 := by
    intro S hSne j hj
    have hnn := hNonneg (qOf S) (extremePoints_subset (hQvert (hq_mem S hSne))) j
    have hnot : ¬ (0 < qOf S j) := fun h => hj ((hq_pos S hSne j).mp h)
    linarith
  have hswitch : ∀ i : Fin d, 1 < M i → ∀ S : Finset (Fin d), 2 ≤ S.card → i ∈ S → qOf S i = M i := by
    intro i hMgt S hScard hiS
    have hSne : S.Nonempty := ⟨i, hiS⟩
    have hne : qOf S ≠ Pi.single i 1 := by
      intro heq
      obtain ⟨k, hkS, hki⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
      have hpos := (hq_pos S hSne k).mpr hkS
      rw [heq, Pi.single_eq_of_ne hki] at hpos; linarith
    exact lemma_switch hd hK hPoly hQvert hQcard hAntip hI h0V h0Q hNonneg hei_mem hQ_supp
      i (M i) (hM_ge i) (hM_att i) hMgt (qOf S) (hq_mem S hSne) ((hq_pos S hSne i).mpr hiS) hne
  -- Strong induction on `n = S.card`!
  have hind : ∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Fin d), S.card = n → ∀ i ∈ S, qOf S i = M i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn2 S hScard i hiS
      have hSne : S.Nonempty := ⟨i, hiS⟩
      by_cases hMgt : 1 < M i
      · exact hswitch i hMgt S (by omega) hiS
      · have hMi1 : M i = 1 := le_antisymm (not_lt.mp hMgt) (hM_ge1 i)
        let R := S.erase i
        have hRcard : R.card = n - 1 := by rw [Finset.card_erase_of_mem hiS, hScard]
        have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        have hq_ne : qOf R ≠ qOf S := by
          intro heq
          have hpos := (hq_pos S hSne i).mpr hiS
          rw [← heq] at hpos
          have := (hq_pos R hRne i).mp hpos
          exact (Finset.notMem_erase i S) this
        obtain ⟨_, _, w, hw_lt, hw_bd⟩ := hAntip (qOf R) (hq_mem R hRne) (qOf S) (hq_mem S hSne) hq_ne
        let wc : Fin d → ℝ := fun j => w (Pi.single j 1)
        have hw_eval : ∀ z : Fin d → ℝ, w z = ∑ j : Fin d, wc j * z j := fun z => by
          have hz : z = ∑ j : Fin d, z j • Pi.single j (1 : ℝ) := by
            ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
            · intro h; exact absurd (Finset.mem_univ k) h
          conv_lhs => rw [hz, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        have hw_on_T : ∀ T : Finset (Fin d), T.Nonempty → w (qOf T) = ∑ j ∈ T, wc j * qOf T j := fun T hTne => by
          rw [hw_eval]
          refine (Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_).symm
          rw [hq_zero T hTne j hj, mul_zero]
        -- **Claim:** `∑ j ∈ R, wc j * qOf S j ≤ 0`, strictly `< 0` if `∃ j ∈ R, wc j ≠ 0`!
        have hclaim : (∑ j ∈ R, wc j * qOf S j) ≤ 0 ∧
            ((∃ j ∈ R, wc j ≠ 0) → (∑ j ∈ R, wc j * qOf S j) < 0) := by
          by_cases hR1 : R.card = 1
          · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hR1
            have hjS : j ∈ S := Finset.mem_of_mem_erase (hj.symm ▸ Finset.mem_singleton_self j)
            have hqR_eq : qOf R = Pi.single j 1 := by rw [hj, hq_single j]
            have hwj : wc j ≤ 0 := by
              have h0 := (hw_bd 0 (extremePoints_subset h0V)).1
              rw [map_zero, hqR_eq] at h0; exact h0
            have hqSj_pos : 0 < qOf S j := (hq_pos S hSne j).mpr hjS
            rw [hj, Finset.sum_singleton]
            refine ⟨mul_nonpos_of_nonpos_of_nonneg hwj hqSj_pos.le, ?_⟩
            rintro ⟨k, hk, hwk⟩
            rw [Finset.mem_singleton.mp hk] at hwk
            exact mul_neg_of_neg_of_pos (lt_of_le_of_ne hwj hwk) hqSj_pos
          · by_cases hR2 : R.card = 2
            · obtain ⟨j, k, hjk, hReq⟩ := Finset.card_eq_two.mp hR2
              have hjR : j ∈ R := by rw [hReq]; simp
              have hkR : k ∈ R := by rw [hReq]; simp
              have hjS : j ∈ S := Finset.mem_of_mem_erase hjR
              have hkS : k ∈ S := Finset.mem_of_mem_erase hkR
              have hqSj_pos : 0 < qOf S j := (hq_pos S hSne j).mpr hjS
              have hqSk_pos : 0 < qOf S k := (hq_pos S hSne k).mpr hkS
              have hpair_pos : ∀ a b : Fin d, a ≠ b → R = {a, b} → 0 < wc a →
                  wc a * qOf S a + wc b * qOf S b < 0 := by
                intro a b hab hRab hwa_pos
                have haR : a ∈ R := by rw [hRab]; simp
                have hbR : b ∈ R := by rw [hRab]; simp
                have haS : a ∈ S := Finset.mem_of_mem_erase haR
                have hbS : b ∈ S := Finset.mem_of_mem_erase hbR
                have hqRa : qOf R a = M a := ih R.card (by omega) (by omega) R rfl a haR
                have hqRb : qOf R b = M b := ih R.card (by omega) (by omega) R rfl b hbR
                have hwR : w (qOf R) = wc a * M a + wc b * M b := by
                  rw [hw_on_T R hRne]
                  have hsum2 : ∑ j ∈ R, wc j * qOf R j = wc a * qOf R a + wc b * qOf R b := by
                    rw [hRab, Finset.sum_pair hab, ← hRab]
                  rw [hsum2, hqRa, hqRb]
                have hcmp : wc a * M a + wc b * M b ≤ wc b := by
                  have h1 := (hw_bd (Pi.single b 1) (extremePoints_subset (hQvert (hei_mem b)))).1
                  rwa [hwR] at h1
                have hMa : 1 ≤ M a := hM_ge1 a
                have hMb : 1 ≤ M b := hM_ge1 b
                have hwb_neg : wc b < 0 := by nlinarith
                have hMb_gt1 : 1 < M b := by nlinarith
                have hqSb : qOf S b = M b := hswitch b hMb_gt1 S (by omega) hbS
                have hqSa_le : qOf S a ≤ M a := hM_ge a (qOf S) (extremePoints_subset (hQvert (hq_mem S hSne)))
                nlinarith
              rw [hReq, Finset.sum_pair hjk]
              by_cases hwj : 0 < wc j
              · have hlt := hpair_pos j k hjk hReq hwj
                exact ⟨hlt.le, fun _ => hlt⟩
              · by_cases hwk : 0 < wc k
                · have hReq' : R = {k, j} := by rw [hReq, Finset.pair_comm]
                  have hlt := hpair_pos k j hjk.symm hReq' hwk
                  exact ⟨by linarith, fun _ => by linarith⟩
                · have hwj' : wc j ≤ 0 := not_lt.mp hwj
                  have hwk' : wc k ≤ 0 := not_lt.mp hwk
                  refine ⟨by nlinarith, ?_⟩
                  rintro ⟨m, hm, hwm⟩
                  rw [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl
                  · have : wc m < 0 := lt_of_le_of_ne hwj' hwm; nlinarith
                  · have : wc m < 0 := lt_of_le_of_ne hwk' hwm; nlinarith
            · -- `R.card ≥ 3`: for every `j ∈ R`, drop `j` from `R` and use IH on `R` and `R.erase j`!
              have hR3 : 3 ≤ R.card := by omega
              have hwc_le0 : ∀ j ∈ R, wc j ≤ 0 := by
                intro j hjR
                let R' := R.erase j
                have hR'card : R'.card = R.card - 1 := Finset.card_erase_of_mem hjR
                have hR'ne : R'.Nonempty := Finset.card_pos.mp (by omega)
                have hqR_M : ∀ m ∈ R, qOf R m = M m := fun m hm =>
                  ih R.card (by omega) (by omega) R rfl m hm
                have hqR'_M : ∀ m ∈ R', qOf R' m = M m := fun m hm =>
                  ih R'.card (by omega) (by omega) R' rfl m hm
                have hle : w (qOf R) ≤ w (qOf R') :=
                  (hw_bd (qOf R') (extremePoints_subset (hQvert (hq_mem R' hR'ne)))).1
                rw [hw_on_T R hRne, hw_on_T R' hR'ne] at hle
                rw [← Finset.add_sum_erase R (fun m => wc m * qOf R m) hjR] at hle
                have hsum_eq : ∑ m ∈ R', wc m * qOf R m = ∑ m ∈ R', wc m * qOf R' m :=
                  Finset.sum_congr rfl fun m hm => by
                    rw [hqR_M m (Finset.mem_of_mem_erase hm), hqR'_M m hm]
                change wc j * qOf R j + ∑ m ∈ R', wc m * qOf R m ≤ ∑ m ∈ R', wc m * qOf R' m at hle
                rw [hsum_eq, hqR_M j hjR] at hle
                have hMj : 0 < M j := by linarith [hM_ge1 j]
                nlinarith
              refine ⟨Finset.sum_nonpos fun j hjR =>
                mul_nonpos_of_nonpos_of_nonneg (hwc_le0 j hjR)
                  ((hq_pos S hSne j).mpr (Finset.mem_of_mem_erase hjR)).le, ?_⟩
              rintro ⟨j₀, hj₀R, hwj₀⟩
              have hj₀_lt : wc j₀ * qOf S j₀ < 0 :=
                mul_neg_of_neg_of_pos (lt_of_le_of_ne (hwc_le0 j₀ hj₀R) hwj₀)
                  ((hq_pos S hSne j₀).mpr (Finset.mem_of_mem_erase hj₀R))
              rw [← Finset.add_sum_erase R (fun j => wc j * qOf S j) hj₀R]
              have hrest : ∑ j ∈ R.erase j₀, wc j * qOf S j ≤ 0 :=
                Finset.sum_nonpos fun j hj =>
                  mul_nonpos_of_nonpos_of_nonneg (hwc_le0 j (Finset.mem_of_mem_erase hj))
                    ((hq_pos S hSne j).mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).le
              linarith
        -- Deduce `0 < wc i` and then `1 ≤ qOf S i`!
        have hwS_eq : w (qOf S) = wc i * qOf S i + ∑ j ∈ R, wc j * qOf S j := by
          rw [hw_on_T S hSne, ← Finset.add_sum_erase S (fun j => wc j * qOf S j) hiS]
        have hwS_ge0 : 0 ≤ w (qOf S) := by
          have := (hw_bd 0 (extremePoints_subset h0V)).2
          rwa [map_zero] at this
        have hqSi_pos : 0 < qOf S i := (hq_pos S hSne i).mpr hiS
        have hwi_pos : 0 < wc i := by
          by_cases hex_nz : ∃ j ∈ R, wc j ≠ 0
          · have hlt := hclaim.2 hex_nz
            nlinarith
          · push Not at hex_nz
            have hwR0 : w (qOf R) = 0 := by
              rw [hw_on_T R hRne]
              exact Finset.sum_eq_zero fun j hj => by rw [hex_nz j hj, zero_mul]
            have hsum0 : ∑ j ∈ R, wc j * qOf S j = 0 :=
              Finset.sum_eq_zero fun j hj => by rw [hex_nz j hj, zero_mul]
            nlinarith
        have hcmp_ei : wc i ≤ w (qOf S) :=
          (hw_bd (Pi.single i 1) (extremePoints_subset (hQvert (hei_mem i)))).2
        have hqSi_ge1 : 1 ≤ qOf S i := by nlinarith [hclaim.1]
        have hqSi_le1 : qOf S i ≤ 1 := by
          rw [← hMi1]; exact hM_ge i (qOf S) (extremePoints_subset (hQvert (hq_mem S hSne)))
        linarith
  exact fun S hScard i hiS => hind S.card hScard S rfl i hiS

/-- **Theorem 1.3 (`\label{antipodal}`):** For `d ≥ 3`, if a convex body `K ⊆ ℝ^d` contains
`2^d - 1` points pairwise antipodal in `K`, then `I(K) = 2^d` if `K` is a parallelotope and
`I(K) = 2^d - 1` otherwise. -/
theorem theorem_1_3_proof {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y) :
    (IsParallelotope K → illuminationNumber K = 2 ^ d) ∧
    (¬ IsParallelotope K → illuminationNumber K = 2 ^ d - 1) := by
  have hd1 : 1 ≤ d := by omega
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
  refine ⟨fun hPar => IsParallelotope.illuminationNumber hd1 hPar, fun hNotPar => ?_⟩
  -- Lower bound: `2^d - 1 ≤ illuminationNumber K` since `Q ⊆ frontier K` is pairwise antipodal!
  have hpow_ge8 : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hQ_fr : (Q : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro q hqQ
    rw [hK.frontier_eq_sdiff]
    refine ⟨hQsub hqQ, fun hq_int => ?_⟩
    obtain ⟨q', hq'Q, hqq'⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) q
    obtain ⟨_, _, ℓ, hlt, hbd⟩ := hAntip q hqQ q' hq'Q hqq'.symm
    have hℓ_ne : -ℓ ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun h0 q
      have h2 := LinearMap.congr_fun h0 q'
      simp at h1 h2; linarith
    have hstrict := linear_strict_lt_of_mem_interior hℓ_ne (h := -ℓ q)
      (fun z hz => by simp [(hbd z hz).1]) hq_int
    simp at hstrict
  have hlower : 2 ^ d - 1 ≤ illuminationNumber K := by
    rw [← hQcard, ← minLights_eq_card_of_pairwise_antipodal hdim hK hQ_fr hAntip]
    exact minLights_mono hdim hK hK.frontier_subset hQ_fr
  -- Upper bound: suppose for contradiction `2^d ≤ illuminationNumber K`!
  by_contra hne
  have hI : 2 ^ d ≤ illuminationNumber K := by omega
  -- Step 1: `K` is a polytope (`Antipodal1.lemma_poly`), replace `Q` by vertex marks (`Antipodal1.exists_vertex_marks`)!
  have hPoly : IsPolytope K := lemma_poly hd hK hQsub hQcard hAntip hI
  obtain ⟨Qv, hQv_vert, hQv_card, hQv_antip⟩ := exists_vertex_marks hd hK hPoly hQsub hQcard hAntip
  -- Step 2: Pick an unmarked vertex `x ∈ K.extremePoints ℝ \ Qv`!
  have hex_x : ∃ x ∈ K.extremePoints ℝ, x ∉ Qv := by
    by_contra hall; push Not at hall
    have hsub : K.extremePoints ℝ ⊆ (Qv : Set (Fin d → ℝ)) := fun v hv => hall v hv
    have hle : illuminationNumber K ≤ 2 ^ d - 1 := by
      rw [← minLights_extremePoints_eq_illuminationNumber hd1 hK hPoly]
      have hQv_fr : (Qv : Set (Fin d → ℝ)) ⊆ frontier K := hQv_vert.trans (hK.extremePoints_subset_frontier hd1)
      calc minLights K (K.extremePoints ℝ) ≤ minLights K (Qv : Set (Fin d → ℝ)) :=
            minLights_mono hdim hK (hQv_fr.trans hK.frontier_subset) hsub
        _ = Qv.card := minLights_eq_card_of_pairwise_antipodal hdim hK hQv_fr hQv_antip
        _ = 2 ^ d - 1 := hQv_card
    omega
  obtain ⟨x, hxV, hxQ⟩ := hex_x
  -- Step 3: Apply Lemma 8.1 (`lemma_simple`) and vertex figure at `x` for affine coordinate normalization!
  obtain ⟨_, _, hEdges_card⟩ := lemma_simple hd hK hPoly hQv_vert hQv_card hQv_antip hI hxV hxQ
  obtain ⟨Bx, φ, hφ_nn, hφ_zero, hφ_ge2, hBx_eq, hPBx, hBx_ne, hBx_dim, hfwd, hinj, hsurj⟩ :=
    exists_vertexFigure hPoly hxV (by rw [faceDim_of_isConvexBody hK]; omega)
  let VBx := hPBx.extremePoints_finite.toFinset
  -- Bijection between `VBx` and the `d` edges of `K` through `x`!
  let edgesX := (exposedFacesOfDim K hPoly 1).filter fun E => x ∈ E
  have hVBx_card : VBx.card = d := by
    have himg : edgesX.image (fun E => E ∩ Bx) = VBx.image (fun p => ({p} : Set (Fin d → ℝ))) := by
      ext G; constructor
      · intro hG
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hG
        have hE1 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp hE).1
        have hxE : x ∈ E := (Finset.mem_filter.mp hE).2
        have hf := hfwd E hE1.1 hxE (by omega)
        have hGdim0 : faceDim (E ∩ Bx) = 0 := by omega
        obtain ⟨p, hp⟩ := hf.1.2.1
        have hsub_s : (E ∩ Bx).Subsingleton := by
          intro a ha b hb
          have h0 : vectorSpan ℝ (E ∩ Bx) = ⊥ := Submodule.finrank_eq_zero.mp hGdim0
          have hmem : a - b ∈ vectorSpan ℝ (E ∩ Bx) := vsub_mem_vectorSpan ℝ ha hb
          rw [h0, Submodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
        have hEq_s : E ∩ Bx = {p} := Set.Subset.antisymm (fun a ha => Set.mem_singleton_iff.mpr (hsub_s ha hp))
          (Set.singleton_subset_iff.mpr hp)
        have hpV : p ∈ Bx.extremePoints ℝ := by
          have hGprop := exposedFace_convexHull_extremePoints hPBx hf.1
          have : p ∈ (E ∩ Bx).extremePoints ℝ := by rw [hEq_s]; simp
          rw [hGprop.2.2] at this; exact this.2
        exact Finset.mem_image.mpr ⟨p, hPBx.extremePoints_finite.mem_toFinset.mpr hpV, hEq_s.symm⟩
      · intro hG
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hG
        have hp_exp := singleton_extremePoint_isExposedFace hPBx (hPBx.extremePoints_finite.mem_toFinset.mp hp)
        obtain ⟨E, hEexp, hxE, hEdim1, hEBx⟩ := hsurj {p} hp_exp
        have hf := hfwd E hEexp hxE hEdim1
        have hEdim : faceDim E = 1 := by rw [hEBx, faceDim_singleton] at hf; omega
        exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr
          ⟨(mem_exposedFacesOfDim hPoly).mpr ⟨hEexp, hEdim⟩, hxE⟩, hEBx⟩
    have hinj_e : Set.InjOn (fun E => E ∩ Bx) (edgesX : Set (Set (Fin d → ℝ))) := by
      intro E₁ h1 E₂ h2 heq
      have hE1 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp h1).1
      have hE2 := (mem_exposedFacesOfDim hPoly).mp (Finset.mem_filter.mp h2).1
      exact hinj E₁ E₂ hE1.1 hE2.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
    have h1 := congr_arg Finset.card himg
    rw [Finset.card_image_of_injOn hinj_e, Finset.card_image_of_injective VBx Set.singleton_injective] at h1
    exact h1.symm.trans hEdges_card
  -- Index the `d` vertices `p : Fin d → Fin d → ℝ` of `Bx` and their corresponding edge neighbors `v : Fin d → Fin d → ℝ`!
  let eIdx : Fin d ≃ VBx := (Fintype.equivFinOfCardEq (by simp [hVBx_card])).symm
  let p_vert : Fin d → Fin d → ℝ := fun i => (eIdx i).1
  have hp_vert_mem : ∀ i : Fin d, p_vert i ∈ Bx.extremePoints ℝ := fun i =>
    hPBx.extremePoints_finite.mem_toFinset.mp (eIdx i).2
  have hex_edge_nbr : ∀ i : Fin d,
      ∃ v ∈ K.extremePoints ℝ, v ≠ x ∧
        p_vert i - x = (φ (v - x))⁻¹ • (v - x) ∧
        IsExposedFace K (convexHull ℝ ({x, v} : Set (Fin d → ℝ))) := by
    intro i
    have hp_exp := singleton_extremePoint_isExposedFace hPBx (hp_vert_mem i)
    obtain ⟨E, hEexp, hxE, hEdim1, hEBx⟩ := hsurj {p_vert i} hp_exp
    have hf := hfwd E hEexp hxE hEdim1
    have hEdim : faceDim E = 1 := by rw [hEBx, faceDim_singleton] at hf; omega
    have hEprop := exposedFace_convexHull_extremePoints hPoly hEexp
    have hE2 := oneDim_polytope_card_extremePoints hEprop.2.1 hEdim
    have hx_in_VE : x ∈ hEprop.2.1.extremePoints_finite.toFinset := by
      rw [Set.Finite.mem_toFinset, hEprop.2.2]; exact ⟨hxE, hxV⟩
    obtain ⟨v, hv_in_VE, hvx⟩ := Finset.exists_mem_ne (by omega : 1 < hEprop.2.1.extremePoints_finite.toFinset.card) x
    have hv_ext : v ∈ E ∩ K.extremePoints ℝ := hEprop.2.2 ▸ (hEprop.2.1.extremePoints_finite.mem_toFinset.mp hv_in_VE)
    have hE_verts : hEprop.2.1.extremePoints_finite.toFinset = {x, v} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hE2, Finset.card_pair hvx.symm])).symm
      intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl; exact hx_in_VE; exact hv_in_VE
    have hE_eq : E = convexHull ℝ ({x, v} : Set (Fin d → ℝ)) := by
      rw [← hEprop.2.1.convexHull_extremePoints]
      congr 1; ext u; rw [← Set.Finite.mem_toFinset hEprop.2.1.extremePoints_finite, hE_verts]; simp
    -- `p_vert i ∈ E = conv {x, v}` and `φ (p_vert i - x) = 1` forces `p_vert i - x = (φ (v - x))⁻¹ • (v - x)`!
    have hpE : p_vert i ∈ convexHull ℝ ({x, v} : Set (Fin d → ℝ)) := by
      rw [← hE_eq]
      have hp_in : p_vert i ∈ E ∩ Bx := by rw [hEBx]; exact Set.mem_singleton _
      exact hp_in.1
    have hp_seg : p_vert i ∈ segment ℝ x v := by rwa [convexHull_pair] at hpE
    obtain ⟨a_s, b_s, ha_s, hb_s, hab_s, hcomb⟩ := hp_seg
    have hp_sub : p_vert i - x = b_s • (v - x) := by
      have has_eq : a_s = 1 - b_s := by linarith
      rw [← hcomb, has_eq, sub_smul, one_smul, smul_sub]
      abel
    have hφ_p : φ (p_vert i - x) = 1 := (hBx_eq ▸ extremePoints_subset (hp_vert_mem i)).2
    have hφ_v_pos : 0 < φ (v - x) := by linarith [hφ_ge2 v hv_ext.2 hvx]
    have hbs_eq : b_s = (φ (v - x))⁻¹ := by
      have h1 : 1 = b_s * φ (v - x) := by rw [← hφ_p, hp_sub, map_smul, smul_eq_mul]
      exact eq_inv_of_mul_eq_one_left h1.symm
    exact ⟨v, hv_ext.2, hvx, hbs_eq ▸ hp_sub, hE_eq ▸ hEexp⟩
  choose v_nbr hv_nbr_ext hv_nbr_ne hp_eq_v hv_edge using hex_edge_nbr
  -- Conical hull property: every `z ∈ K` has `z - x = ∑ i, α i • (v_nbr i - x)` with `∀ i, 0 ≤ α i`!
  have hcone_V : ∀ u ∈ K.extremePoints ℝ, ∃ α : Fin d → ℝ,
      (∀ i, 0 ≤ α i) ∧ u - x = ∑ i : Fin d, α i • (v_nbr i - x) := by
    intro u hu
    by_cases hux : u = x
    · exact ⟨0, fun _ => le_rfl, by simp [hux]⟩
    · have hφu_pos : 0 < φ (u - x) := by linarith [hφ_ge2 u hu hux]
      let πu : Fin d → ℝ := x + (φ (u - x))⁻¹ • (u - x)
      have hπu_Bx : πu ∈ Bx := by
        rw [hBx_eq]
        have hinv_le : (φ (u - x))⁻¹ ≤ 1 := (inv_le_one₀ hφu_pos).mpr (by linarith [hφ_ge2 u hu hux])
        refine ⟨?_, by simp only [πu, add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_cancel₀ hφu_pos.ne']⟩
        have heq : πu = (1 - (φ (u - x))⁻¹) • x + (φ (u - x))⁻¹ • u := by
          dsimp [πu]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [heq]
        exact hK.1 (extremePoints_subset hxV) (extremePoints_subset hu) (by linarith) (by positivity) (by ring)
      rw [← hPBx.convexHull_extremePoints] at hπu_Bx
      obtain ⟨ι_c, _, w_c, q_c, hw_nn, hw_sum, hq_c, hq_pt⟩ := mem_convexHull_iff_exists_fintype.mp hπu_Bx
      -- Regroup weights over `i : Fin d` via `eIdx`!
      let idxOf : ι_c → Fin d := fun r => eIdx.symm ⟨q_c r, hPBx.extremePoints_finite.mem_toFinset.mpr (hq_c r)⟩
      let c_wt : Fin d → ℝ := fun i => ∑ r ∈ Finset.univ.filter (fun r => idxOf r = i), w_c r
      have hc_nn : ∀ i, 0 ≤ c_wt i := fun i => Finset.sum_nonneg fun r _ => hw_nn r
      have hc_sum : ∑ i : Fin d, c_wt i = 1 := by
        rw [← hw_sum]
        exact Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) w_c
      have hπu_comb : πu = ∑ i : Fin d, c_wt i • p_vert i := by
        rw [← hq_pt]
        have h1 : ∀ r : ι_c, q_c r = p_vert (idxOf r) := fun r => by
          dsimp [p_vert, idxOf]; simp
        simp_rw [h1]
        rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      refine ⟨fun i => φ (u - x) * c_wt i * (φ (v_nbr i - x))⁻¹, fun i => ?_, ?_⟩
      · have hφv_pos : 0 < φ (v_nbr i - x) := by linarith [hφ_ge2 _ (hv_nbr_ext i) (hv_nbr_ne i)]
        exact mul_nonneg (mul_nonneg hφu_pos.le (hc_nn i)) (inv_nonneg.mpr hφv_pos.le)
      · have hsub_π : πu - x = ∑ i : Fin d, c_wt i • (p_vert i - x) := by
          rw [hπu_comb]; simp_rw [smul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, one_smul]
        have hu_eq : u - x = φ (u - x) • (πu - x) := by
          simp only [πu, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hφu_pos.ne', one_smul]
        conv_lhs => rw [hu_eq, hsub_π, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp_eq_v i, smul_smul, smul_smul]
  have hcone_K : ∀ z ∈ K, ∃ α : Fin d → ℝ,
      (∀ i, 0 ≤ α i) ∧ z - x = ∑ i : Fin d, α i • (v_nbr i - x) := by
    intro z hz
    rw [← hPoly.convexHull_extremePoints] at hz
    obtain ⟨ι_c, _, w_c, q_c, hw_nn, hw_sum, hq_c, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hz
    choose α_q hα_nn hα_eq using fun r => hcone_V (q_c r) (hq_c r)
    refine ⟨fun i => ∑ r, w_c r * α_q r i, fun i => Finset.sum_nonneg fun r _ => mul_nonneg (hw_nn r) (hα_nn r i), ?_⟩
    have hsub : (∑ r, w_c r • q_c r) - x = ∑ r, w_c r • (q_c r - x) := by
      simp_rw [smul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    rw [hsub]
    simp_rw [hα_eq, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  -- Hence `fun i => v_nbr i - x` spans `Fin d → ℝ`, forming a `Basis (Fin d) ℝ (Fin d → ℝ)`!
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin d => v_nbr i - x) := by
    have hK_top : vectorSpan ℝ K = ⊤ := by
      have hdimK := faceDim_of_isConvexBody hK
      unfold faceDim at hdimK
      exact Submodule.eq_top_of_finrank_eq (by rw [hdimK, Module.finrank_pi, Fintype.card_fin])
    rw [← hK_top]
    intro w hw
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c a _ ha => Submodule.smul_mem _ c ha) hw
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨αa, _, hαa⟩ := hcone_K a ha
    obtain ⟨αb, _, hαb⟩ := hcone_K b hb
    dsimp only
    rw [vsub_eq_sub, show a - b = (a - x) - (b - x) by abel, hαa, hαb]
    refine Submodule.sub_mem _ ?_ ?_ <;>
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Build invertible linear map `T c = ∑ i, c i • (v_nbr i - x)`, surjective hence bijective!
  let T_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c => ∑ i : Fin d, c i • (v_nbr i - x)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hT_surj : Function.Surjective T_lin := by
    intro w
    have hw_span : w ∈ Submodule.span ℝ (Set.range fun i : Fin d => v_nbr i - x) := hspan_top trivial
    refine Submodule.span_induction ?_ ⟨0, by simp [T_lin]⟩
      (fun a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩ => ⟨ca + cb, by rw [map_add, hca, hcb]⟩)
      (fun r a _ ⟨ca, hca⟩ => ⟨r • ca, by rw [map_smul, hca]⟩) hw_span
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change ∑ j : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) j • (v_nbr j - x) = v_nbr i - x
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hT_inj : Function.Injective T_lin := LinearMap.injective_iff_surjective.mpr hT_surj
  let L_norm : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (LinearEquiv.ofBijective T_lin ⟨hT_inj, hT_surj⟩).symm
  let e_norm : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    (AffineEquiv.vaddConst ℝ (-x)).trans L_norm.toAffineEquiv
  have he_norm_apply : ∀ z : Fin d → ℝ, e_norm z = L_norm (z - x) := fun z => by
    simp [e_norm, vadd_eq_add, sub_eq_add_neg]
  have he_norm_x : e_norm x = 0 := by rw [he_norm_apply, sub_self, map_zero]
  have he_norm_v : ∀ i : Fin d, e_norm (v_nbr i) = Pi.single i 1 := fun i => by
    rw [he_norm_apply]
    have hTi : T_lin (Pi.single i 1) = v_nbr i - x := by
      change ∑ j : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) j • (v_nbr j - x) = v_nbr i - x
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hTi]
    exact (LinearEquiv.ofBijective T_lin ⟨hT_inj, hT_surj⟩).symm_apply_apply (Pi.single i 1)
  -- Transport `K` and `Qv` by `e_norm`!
  let K' : Set (Fin d → ℝ) := e_norm '' K
  let Q' : Finset (Fin d → ℝ) := Qv.image e_norm
  have hK' : IsConvexBody K' := affineEquiv_image_isConvexBody e_norm hK
  have hPoly' : IsPolytope K' := affineEquiv_image_isPolytope e_norm hPoly
  have hNotPar' : ¬ IsParallelotope K' := mt (affineEquiv_image_isParallelotope_iff e_norm).mp hNotPar
  have hI' : 2 ^ d ≤ illuminationNumber K' := by rw [affineEquiv_illuminationNumber]; exact hI
  have hQ'_vert : (Q' : Set (Fin d → ℝ)) ⊆ K'.extremePoints ℝ := by
    rw [affineEquiv_image_extremePoints, Finset.coe_image]
    exact Set.image_mono hQv_vert
  have hQ'_card : Q'.card = 2 ^ d - 1 := by
    rw [Finset.card_image_of_injective _ e_norm.injective, hQv_card]
  have hQ'_antip : ∀ a ∈ Q', ∀ b ∈ Q', a ≠ b → AreAntipodal K' a b := by
    intro a ha b hb hab
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    exact (affineEquiv_areAntipodal_iff e_norm K a₀ b₀).mpr (hQv_antip a₀ ha₀ b₀ hb₀ fun h => hab (congr_arg e_norm h))
  have h0V' : (0 : Fin d → ℝ) ∈ K'.extremePoints ℝ := by
    rw [affineEquiv_image_extremePoints, ← he_norm_x]; exact Set.mem_image_of_mem e_norm hxV
  have h0Q' : (0 : Fin d → ℝ) ∉ Q' := by
    intro hmem; obtain ⟨y, hy, hy0⟩ := Finset.mem_image.mp hmem
    exact hxQ (e_norm.injective (hy0.trans he_norm_x.symm) ▸ hy)
  have hNonneg' : ∀ z ∈ K', ∀ j : Fin d, 0 ≤ z j := by
    rintro _ ⟨z, hz, rfl⟩ j
    obtain ⟨α, hα_nn, hα_eq⟩ := hcone_K z hz
    rw [he_norm_apply, hα_eq, map_sum]
    have hsum : ∑ i : Fin d, L_norm (α i • (v_nbr i - x)) = α := by
      ext k; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      have hbi : ∀ i, L_norm (v_nbr i - x) = Pi.single i 1 := fun i => by
        rw [← he_norm_apply]; exact he_norm_v i
      simp_rw [hbi]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum]; exact hα_nn j
  -- Apply `lemma_simple` to `(K', Q', 0)` to index `Q'` by nonempty subsets `S : Finset (Fin d)`!
  obtain ⟨hmin'_prop, hmin'_uniq, _⟩ := lemma_simple hd hK' hPoly' hQ'_vert hQ'_card hQ'_antip hI' h0V' h0Q'
  let minFace' : (Fin d → ℝ) → Set (Fin d → ℝ) := fun q =>
    ⋂₀ {F : Set (Fin d → ℝ) | IsExposedFace K' F ∧ (0 : Fin d → ℝ) ∈ F ∧ q ∈ F}
  -- Coordinate face `F_S = {z ∈ K' | ∀ j ∉ S, z j = 0}` is an exposed face of dim `S.card` containing `0`!
  let coordFace : Finset (Fin d) → Set (Fin d → ℝ) := fun S => {z ∈ K' | ∀ j ∉ S, z j = 0}
  have hei_K' : ∀ i : Fin d, Pi.single i (1 : ℝ) ∈ K' := fun i => by
    rw [← he_norm_v i]; exact Set.mem_image_of_mem e_norm (extremePoints_subset (hv_nbr_ext i))
  have hcoordFace_exp : ∀ S : Finset (Fin d), IsExposedFace K' (coordFace S) ∧ (0 : Fin d → ℝ) ∈ coordFace S ∧
      faceDim (coordFace S) = S.card := by
    intro S
    let uS : (Fin d → ℝ) →ₗ[ℝ] ℝ := -∑ j ∈ Finset.univ \ S, LinearMap.proj j
    have huS_apply : ∀ z : Fin d → ℝ, uS z = -∑ j ∈ Finset.univ \ S, z j := fun z => by
      simp [uS, LinearMap.sum_apply]
    have huS_le : ∀ z ∈ K', uS z ≤ 0 := fun z hz => by
      rw [huS_apply]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun j _ => hNonneg' z hz j)
    have hEq : coordFace S = {z ∈ K' | uS z = 0} := by
      ext z; simp only [coordFace, Set.mem_ofPred_eq, huS_apply, neg_eq_zero]
      constructor
      · rintro ⟨hzK, h0s⟩
        exact ⟨hzK, Finset.sum_eq_zero fun j hj => h0s j (Finset.mem_sdiff.mp hj).2⟩
      · rintro ⟨hzK, hsum0⟩
        refine ⟨hzK, fun j hj => ?_⟩
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hNonneg' z hzK k).mp hsum0
          j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
    have h0_mem : (0 : Fin d → ℝ) ∈ coordFace S := ⟨extremePoints_subset h0V', fun _ _ => rfl⟩
    have hdim_S : faceDim (coordFace S) = S.card := by
      unfold faceDim
      have hspan : vectorSpan ℝ (coordFace S) = Submodule.span ℝ ((fun i : Fin d => Pi.single i (1 : ℝ)) '' (S : Set (Fin d))) := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have hdecomp : a - b = ∑ i ∈ S, (a i - b i) • Pi.single i (1 : ℝ) := by
            ext k; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hkS : k ∈ S
            · rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
              · intro h; exact absurd hkS h
            · rw [ha.2 k hkS, hb.2 k hkS, sub_self]
              exact (Finset.sum_eq_zero fun j hj => by
                have hjk : j ≠ k := fun h => hkS (h ▸ hj)
                simp [Pi.single_eq_of_ne hjk.symm]).symm
          dsimp only; rw [vsub_eq_sub, hdecomp]
          exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, hiS, rfl⟩
          have hei_mem : Pi.single i (1 : ℝ) ∈ coordFace S := ⟨hei_K' i, fun j hj => by
            have hji : j ≠ i := fun h => hj (h ▸ hiS)
            exact Pi.single_eq_of_ne hji _⟩
          simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hei_mem h0_mem
      rw [hspan]
      -- Linearly independent family of `S.card` standard basis vectors!
      have hli : LinearIndependent ℝ (fun i : S => (Pi.single i.1 (1 : ℝ) : Fin d → ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hi := congr_fun hg i.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single i] at hi
        · simpa using hi
        · intro j _ hji
          have hval : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp [Pi.single_eq_of_ne hval.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hrange : Set.range (fun i : S => (Pi.single i.1 (1 : ℝ) : Fin d → ℝ)) =
          (fun i : Fin d => Pi.single i (1 : ℝ)) '' (S : Set (Fin d)) := by
        ext x; simp
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
    exact ⟨⟨fun _ hz => hz.1, ⟨0, h0_mem⟩, uS, 0, huS_le, hEq⟩, h0_mem, hdim_S⟩
  have hex_qS : ∀ S : Finset (Fin d), S.Nonempty → ∃ q ∈ Q', minFace' q = coordFace S := fun S hSne => by
    have hCF := hcoordFace_exp S
    obtain ⟨q, ⟨hqQ, hqmin⟩, _⟩ := hmin'_uniq (coordFace S) hCF.1 hCF.2.1 (by rw [hCF.2.2]; exact Finset.card_pos.mpr hSne)
    exact ⟨q, hqQ, hqmin⟩
  choose qOf hq_mem hq_min using hex_qS
  -- Verify `0 < qOf S j ↔ j ∈ S`, `qOf {i} = Pi.single i 1`, and `qOf` is surjective onto `Q'`!
  have hq_pos : ∀ S (hSne : S.Nonempty) (j : Fin d), 0 < qOf S hSne j ↔ j ∈ S := by
    intro S hSne j
    have hqF : qOf S hSne ∈ coordFace S := by
      rw [← hq_min S hSne]; exact (hmin'_prop _ (hq_mem S hSne)).2.2.1
    constructor
    · intro hpos
      by_contra hnot
      have := hqF.2 j hnot; linarith
    · intro hjS
      have hnn := hNonneg' _ hqF.1 j
      by_contra hnot
      have h0 : qOf S hSne j = 0 := by linarith
      have hq_er : qOf S hSne ∈ coordFace (S.erase j) := by
        refine ⟨hqF.1, fun k hk => ?_⟩
        by_cases hkj : k = j
        · rw [hkj, h0]
        · exact hqF.2 k fun hkS => hk (Finset.mem_erase.mpr ⟨hkj, hkS⟩)
      have hsub : coordFace S ⊆ coordFace (S.erase j) := by
        rw [← hq_min S hSne]
        intro z hz; exact hz (coordFace (S.erase j)) ⟨(hcoordFace_exp _).1, (hcoordFace_exp _).2.1, hq_er⟩
      have hei_in : Pi.single j (1 : ℝ) ∈ coordFace S := ⟨hei_K' j, fun k hk =>
        Pi.single_eq_of_ne (fun h : k = j => hk (h ▸ hjS)) _⟩
      have hei_er := (hsub hei_in).2 j (Finset.notMem_erase j S)
      simp at hei_er
  have hq_single : ∀ i : Fin d, qOf {i} (Finset.singleton_nonempty i) = Pi.single i 1 := by
    intro i
    -- `coordFace {i}` is a 1-polytope with 2 vertices `0` and `e_i` (`e_i` is an extreme point of `K'`)!
    have hq_in_CF : qOf {i} (Finset.singleton_nonempty i) ∈ coordFace {i} := by
      rw [← hq_min {i} (Finset.singleton_nonempty i)]
      exact (hmin'_prop _ (hq_mem {i} (Finset.singleton_nonempty i))).2.2.1
    -- `coordFace {i}` is a 1-polytope with 2 vertices `0` and `e_i` (`e_i` is an extreme point of `K'`)!
    have hei_ext : Pi.single i (1 : ℝ) ∈ K'.extremePoints ℝ := by
      rw [affineEquiv_image_extremePoints, ← he_norm_v i]
      exact Set.mem_image_of_mem e_norm (hv_nbr_ext i)
    have hCF_prop := exposedFace_convexHull_extremePoints hPoly' (hcoordFace_exp {i}).1
    have hCF_2 := oneDim_polytope_card_extremePoints hCF_prop.2.1 (by rw [(hcoordFace_exp {i}).2.2]; simp)
    have h0_ne_ei : (0 : Fin d → ℝ) ≠ Pi.single i 1 := fun h => by
      have := congr_fun h i; simp at this
    have hsub_V : ({(0 : Fin d → ℝ), Pi.single i 1} : Finset (Fin d → ℝ)) ⊆
        hCF_prop.2.1.extremePoints_finite.toFinset := by
      intro u hu; rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Set.Finite.mem_toFinset, hCF_prop.2.2]
      rcases hu with rfl | rfl
      · exact ⟨(hcoordFace_exp {i}).2.1, h0V'⟩
      · exact ⟨⟨hei_K' i, fun j hj => Pi.single_eq_of_ne (by simpa using hj) _⟩, hei_ext⟩
    have hV_eq := Finset.eq_of_subset_of_card_le hsub_V (by rw [hCF_2, Finset.card_pair h0_ne_ei])
    have hq_in_V : qOf {i} (Finset.singleton_nonempty i) ∈ hCF_prop.2.1.extremePoints_finite.toFinset := by
      rw [Set.Finite.mem_toFinset, hCF_prop.2.2]
      exact ⟨hq_in_CF, hQ'_vert (hq_mem {i} (Finset.singleton_nonempty i))⟩
    rw [← hV_eq, Finset.mem_insert, Finset.mem_singleton] at hq_in_V
    rcases hq_in_V with h0' | hei'
    · exfalso; exact h0Q' (h0' ▸ hq_mem {i} (Finset.singleton_nonempty i))
    · exact hei'
  -- Total map `qTot` (returns `0` on `∅`) and surjectivity onto `Q'` by cardinality!
  let qTot : Finset (Fin d) → Fin d → ℝ := fun S => if h : S.Nonempty then qOf S h else 0
  let nonEmptySubs : Finset (Finset (Fin d)) := Finset.univ.powerset.erase ∅
  have hqTot_surj : ∀ q ∈ Q', ∃ S : Finset (Fin d), S.Nonempty ∧ qTot S = q := by
    have hinj : Set.InjOn qTot (nonEmptySubs : Set (Finset (Fin d))) := by
      intro S₁ h1 S₂ h2 heq
      have h1ne : S₁.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp h1).1
      have h2ne : S₂.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp h2).1
      simp only [qTot, h1ne, h2ne, ↓reduceDIte] at heq
      ext j; rw [← hq_pos S₁ h1ne j, ← hq_pos S₂ h2ne j, heq]
    have hsub : nonEmptySubs.image qTot ⊆ Q' := by
      intro q hq
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
      have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1
      simp only [qTot, hSne, ↓reduceDIte]
      exact hq_mem S hSne
    have hcard_img : (nonEmptySubs.image qTot).card = Q'.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
        Finset.card_powerset, Finset.card_univ, Fintype.card_fin, hQ'_card]
    have hEq := Finset.eq_of_subset_of_card_le hsub hcard_img.ge
    intro q hqQ
    rw [← hEq] at hqQ
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hqQ
    exact ⟨S, Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1, rfl⟩
  -- Define `M i = max_{z ∈ K'} z i` (`≥ 1` since `e_i ∈ K'`)!
  have hex_M : ∀ i : Fin d, ∃ z ∈ K', ∀ w ∈ K', w i ≤ z i := fun i =>
    hK'.2.1.exists_isMaxOn hK'.nonempty (continuous_apply i).continuousOn
  choose z_max hz_maxK hM_ge using hex_M
  let M : Fin d → ℝ := fun i => z_max i i
  have hM_att : ∀ i : Fin d, ∃ z ∈ K', z i = M i := fun i => ⟨z_max i, hz_maxK i, rfl⟩
  have hM_pos : ∀ i : Fin d, 0 < M i := fun i => by
    have h1 := hM_ge i (Pi.single i 1) (hei_K' i)
    simp at h1; linarith
  -- Apply **Lemma 8.3 (`lemma_corners`)**!
  have hcorners : ∀ S : Finset (Fin d), 2 ≤ S.card → ∀ i ∈ S, qTot S i = M i :=
    lemma_corners hd hK' hPoly' hQ'_vert hQ'_card hQ'_antip hI' h0V' h0Q' hNonneg' qTot
      (fun S hSne => by simp only [qTot, hSne, ↓reduceDIte]; exact hq_mem S hSne)
      (fun S hSne j => by simp only [qTot, hSne, ↓reduceDIte]; exact hq_pos S hSne j)
      (fun i => by simp only [qTot, Finset.singleton_nonempty i, ↓reduceDIte]; exact hq_single i)
      hqTot_surj M hM_ge hM_att
  -- Step 4: Scale coordinate `i` by `1 / M i` and apply Section 9 (`croppedCube_illuminationNumber_le`)!
  let L_scale : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (M i)⁻¹ (inv_ne_zero (hM_pos i).ne')
  let e_scale : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := L_scale.toAffineEquiv
  have he_scale_apply : ∀ (z : Fin d → ℝ) (i : Fin d), (e_scale z) i = z i / M i := fun z i => by
    simp [e_scale, L_scale, div_eq_inv_mul]
  let K'' : Set (Fin d → ℝ) := e_scale '' K'
  have hK'' : IsConvexBody K'' := affineEquiv_image_isConvexBody e_scale hK'
  have hNotPar'' : ¬ IsParallelotope K'' := mt (affineEquiv_image_isParallelotope_iff e_scale).mp hNotPar'
  have hI'' : 2 ^ d ≤ illuminationNumber K'' := by rw [affineEquiv_illuminationNumber]; exact hI'
  have hK''_sub : K'' ⊆ unitCube d := by
    rintro _ ⟨z, hz, rfl⟩ i
    rw [he_scale_apply]
    exact ⟨div_nonneg (hNonneg' z hz i) (hM_pos i).le, (div_le_one (hM_pos i)).mpr (hM_ge i z hz)⟩
  have h0_K'' : (0 : Fin d → ℝ) ∈ K'' := by
    refine ⟨0, extremePoints_subset h0V', ?_⟩
    ext i; rw [he_scale_apply]; simp
  have hge2_K'' : ∀ b : Fin d → Bool, 2 ≤ (Finset.univ.filter fun i => b i = true).card → binCorner b ∈ K'' := by
    intro b hb2
    let S := Finset.univ.filter fun i => b i = true
    have hSne : S.Nonempty := Finset.card_pos.mp (by change 0 < (Finset.univ.filter fun i => b i = true).card; omega)
    have hqS_K' : qTot S ∈ K' := extremePoints_subset (hQ'_vert (by simp only [qTot, hSne, ↓reduceDIte]; exact hq_mem S hSne))
    refine ⟨qTot S, hqS_K', ?_⟩
    ext i; rw [he_scale_apply]
    by_cases hbi : b i = true
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
      rw [hcorners S hb2 i hiS, div_self (hM_pos i).ne']
      simp [binCorner, hbi]
    · have hinotS : i ∉ S := fun h => hbi (Finset.mem_filter.mp h).2
      have h0 : qTot S i = 0 := by
        have hnn := hNonneg' _ hqS_K' i
        have hnot : ¬ (0 < qTot S i) := fun hpos => hinotS ((by simp only [qTot, hSne, ↓reduceDIte] at hpos; exact (hq_pos S hSne i).mp hpos))
        linarith
      rw [h0, zero_div]
      simp [binCorner, hbi]
  have hNotCube : K'' ≠ unitCube d := fun heq => hNotPar'' (heq ▸ unitCube_isParallelotope d)
  have hle_I'' : illuminationNumber K'' ≤ 2 ^ d - 1 :=
    croppedCube_illuminationNumber_le hd hK'' hK''_sub h0_K'' hge2_K'' hNotCube
  omega

/-- **Corollary 1.4 (`\label{extra}`):** For `d ≥ 3` and any non-parallelotope convex body
`K ⊆ ℝ^d`, every set of at most `2^d + 2` boundary points can be illuminated by at most
`2^d - 1` directions. -/
theorem corollary_1_4_proof {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hNotPar : ¬ IsParallelotope K)
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K)
    (hXcard : X.card ≤ 2 ^ d + 2) :
    minLights K (X : Set (Fin d → ℝ)) ≤ 2 ^ d - 1 := by
  have hd1 : 1 ≤ d := by omega
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simp; omega
  by_cases hNoT : NoLitTriple K (X : Set (Fin d → ℝ))
  · have h1 := UniformGap.theorem_1_1_proof hd1 hK hX hNoT
    have hle : (minLights K (X : Set (Fin d → ℝ)) : ℝ) ≤ (2 : ℝ) ^ d := h1.2.1.1.trans h1.2.1.2
    have hleN : minLights K (X : Set (Fin d → ℝ)) ≤ 2 ^ d := by exact_mod_cast hle
    have hne : minLights K (X : Set (Fin d → ℝ)) ≠ 2 ^ d := fun heq =>
      hNotPar (h1.2.2.2.mp heq).1
    omega
  · unfold NoLitTriple at hNoT
    push Not at hNoT
    obtain ⟨u₀, a, haX, b, hbX, c, hcX, hua, hub, huc, hab, hac, hbc⟩ := hNoT
    let Y : Finset (Fin d → ℝ) := ((X.erase a).erase b).erase c
    have hYsub : Y ⊆ X := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hYcard : Y.card = X.card - 3 := by
      have hc1 : c ∈ (X.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hcX⟩⟩
      have hb1 : b ∈ X.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbX⟩
      rw [Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem haX]
      omega
    obtain ⟨p, hp⟩ := hK.2.2
    by_cases hYle : Y.card ≤ 2 ^ d - 2
    · let U := insert u₀ (Y.image fun y => p - y)
      refine le_trans (minLights_le_of_illuminatesSet (U := U) ?_) ?_
      · intro x hx
        by_cases hxa : x = a
        · exact ⟨u₀, Finset.mem_insert_self _ _, hxa ▸ hua⟩
        · by_cases hxb : x = b
          · exact ⟨u₀, Finset.mem_insert_self _ _, hxb ▸ hub⟩
          · by_cases hxc : x = c
            · exact ⟨u₀, Finset.mem_insert_self _ _, hxc ▸ huc⟩
            · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
              have hxp : x ≠ p := fun h => (hX hx).2 (h ▸ hp)
              exact ⟨p - x, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxY),
                illuminates_sub_of_mem_interior hxp hp⟩
      · dsimp only [U]
        have h1 := Finset.card_insert_le u₀ (Y.image fun y => p - y)
        have h2 : (Y.image fun y => p - y).card ≤ Y.card := Finset.card_image_le
        have hpow : 4 ≤ 2 ^ d := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · have hYeq : Y.card = 2 ^ d - 1 := by omega
      by_cases hcomp : ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, AreCompatible K y₁ y₂
      · obtain ⟨y₁, hy₁, y₂, hy₂, hy12, u₁, hu11, hu12⟩ := hcomp
        let Z := (Y.erase y₁).erase y₂
        let U := insert u₀ (insert u₁ (Z.image fun y => p - y))
        refine le_trans (minLights_le_of_illuminatesSet (U := U) ?_) ?_
        · intro x hx
          by_cases hxa : x = a
          · exact ⟨u₀, Finset.mem_insert_self _ _, hxa ▸ hua⟩
          · by_cases hxb : x = b
            · exact ⟨u₀, Finset.mem_insert_self _ _, hxb ▸ hub⟩
            · by_cases hxc : x = c
              · exact ⟨u₀, Finset.mem_insert_self _ _, hxc ▸ huc⟩
              · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩⟩
                by_cases hxy1 : x = y₁
                · exact ⟨u₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxy1 ▸ hu11⟩
                · by_cases hxy2 : x = y₂
                  · exact ⟨u₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxy2 ▸ hu12⟩
                  · have hxZ : x ∈ Z := Finset.mem_erase.mpr ⟨hxy2, Finset.mem_erase.mpr ⟨hxy1, hxY⟩⟩
                    have hxp : x ≠ p := fun h => (hX hx).2 (h ▸ hp)
                    exact ⟨p - x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_image_of_mem _ hxZ)), illuminates_sub_of_mem_interior hxp hp⟩
        · dsimp only [U]
          have hZcard : Z.card = Y.card - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy₂⟩),
              Finset.card_erase_of_mem hy₁]
            omega
          have h1 := Finset.card_insert_le u₀ (insert u₁ (Z.image fun y => p - y))
          have h2 := Finset.card_insert_le u₁ (Z.image fun y => p - y)
          have h3 : (Z.image fun y => p - y).card ≤ Z.card := Finset.card_image_le
          have hpow : 4 ≤ 2 ^ d := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · push Not at hcomp
        have hYfr : (Y : Set (Fin d → ℝ)) ⊆ frontier K := (Finset.coe_subset.mpr hYsub).trans hX
        have hYsubK : (Y : Set (Fin d → ℝ)) ⊆ K := hYfr.trans hK.frontier_subset
        have hAntip : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal K x y := fun x hx y hy hxy =>
          (not_areCompatible_iff_areAntipodal hK (hYfr hx) (hYfr hy) hxy).mp (hcomp x hx y hy)
        have hI := (theorem_1_3_proof hd hK hYsubK hYeq hAntip).2 hNotPar
        calc minLights K (X : Set (Fin d → ℝ))
            ≤ minLights K (frontier K) := minLights_mono hdim hK hK.frontier_subset hX
          _ = illuminationNumber K := rfl
          _ = 2 ^ d - 1 := hI

end HadwigerNoTriple.Antipodal2
