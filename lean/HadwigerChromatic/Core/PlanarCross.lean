-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

/-!
# Planar Illumination, Orthogonal Crosses, Antipodal-Pair Savings, and Parallelogram Orthants
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic

noncomputable section

private abbrev Plane := Euc 2

private def pcUnit (v : Plane) : Plane := ‖v‖⁻¹ • v

private lemma pcUnit_norm {v : Plane} (hv : v ≠ 0) :
    ‖pcUnit v‖ = 1 := by
  rw [pcUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

private lemma pcUnit_neg (v : Plane) : pcUnit (-v) = -pcUnit v := by
  simp [pcUnit]

private lemma pcUnit_self {v : Plane} (hv : ‖v‖ = 1) : pcUnit v = v := by
  simp [pcUnit, hv]

private lemma pcUnit_continuousAt {v : Plane} (hv : v ≠ 0) :
    ContinuousAt pcUnit v := by
  unfold pcUnit
  exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private lemma pcUnit_illuminates {C : Set Plane} {v x : Plane}
    (h : Illuminates C v x) : Illuminates C (pcUnit v) x :=
  illuminates_smul_pos (inv_pos.mpr (norm_pos_iff.mpr h.1)) h

private lemma pcSegment_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • (y - x) ∈ K := by
  have h := hK hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
  convert h using 1
  module

private lemma pcIlluminate_segment_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x y u : E}
    (hx : x ∈ K) (hy : y ∈ K) (hu : Illuminates K u x)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Illuminates K u (x + t • (y - x)) := by
  let z := x + t • (y - x)
  have hz : z ∈ K := pcSegment_mem hK.convex hx hy ⟨ht₀, ht₁.le⟩
  by_cases hi : z ∈ interior K
  · exact illuminates_of_mem_interior hu.1 hi
  have hz' : z ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    exact ⟨hz, hi⟩
  apply (illuminates_iff_forall_outwardNormal_neg hK hz' hu.1).2
  intro N hN
  have hnx := hN.2.2 x hx
  have hny := hN.2.2 y hy
  have he : N z = N x + t * (N y - N x) := by
    simp [z, map_add, map_smul, map_sub]
  have he' : N x = N z := by
    by_contra h
    have hlt : N x < N z := lt_of_le_of_ne hnx h
    nlinarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hlt),
      mul_nonneg ht₀ (sub_nonneg.mpr hny)]
  have hNx : IsOutwardNormal K x N :=
    ⟨hx, hN.2.1, fun p hp => (hN.2.2 p hp).trans_eq he'.symm⟩
  by_cases hxi : x ∈ interior K
  · exfalso
    apply hNx.2.1
    ext v
    change N v = 0
    by_cases hv : v = 0
    · rw [hv, map_zero]
    obtain ⟨_, s, hs, hsu⟩ := illuminates_of_mem_interior hv hxi
    obtain ⟨_, r, hr, hru⟩ :=
      illuminates_of_mem_interior (neg_ne_zero.mpr hv) hxi
    have h₁ := hNx.2.2 _ (interior_subset hsu)
    have h₂ := hNx.2.2 _ (interior_subset hru)
    simp only [map_add, map_smul, map_neg, smul_eq_mul] at h₁ h₂
    apply le_antisymm
    · by_contra! h
      linarith [mul_pos hs h]
    · by_contra! h
      linarith [mul_pos hr (neg_pos.mpr h)]
  · have hx' : x ∈ frontier K := by
      rw [hK.frontier_eq_sdiff]
      exact ⟨hx, hxi⟩
    exact (illuminates_iff_forall_outwardNormal_neg hK hx' hu.1).1 hu N hNx

private lemma pcIlluminate_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x y u : E}
    (hx : x ∈ K) (hy : y ∈ K) (hux : Illuminates K u x)
    (huy : Illuminates K u y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Illuminates K u (x + t • (y - x)) := by
  rcases ht.2.eq_or_lt with h | h
  · subst t
    simpa using huy
  · exact pcIlluminate_segment_left hK hx hy hux ht.1 h

private lemma pcAnti_of_incompatible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (h : ¬ AreCompatible K x y) :
    AreAntipodal K x y := by
  obtain ⟨U, hU⟩ := exists_finset_illuminates_subset hK (Set.Subset.refl K)
  obtain ⟨u, _, hu⟩ := hU x hx
  obtain ⟨v, _, hv⟩ := hU y hy
  have hxy : x ≠ y := by
    rintro rfl
    exact h ⟨u, hu, hu⟩
  have hxf : x ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    exact ⟨hx, fun hi => h ⟨v, illuminates_of_mem_interior hv.1 hi, hv⟩⟩
  have hyf : y ∈ frontier K := by
    rw [hK.frontier_eq_sdiff]
    exact ⟨hy, fun hi => h ⟨u, hu, illuminates_of_mem_interior hu.1 hi⟩⟩
  exact (not_areCompatible_iff_areAntipodal hK hxf hyf hxy).1 h

private def pcVec (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def pcCoord (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pcMap (f : Fin 2 → (Plane →ₗ[ℝ] ℝ)) : Plane →ₗ[ℝ] Plane where
  toFun x := WithLp.toLp 2 (fun i => f i x)
  map_add' x y := by
    ext i
    exact map_add (f i) x y
  map_smul' c x := by
    ext i
    exact map_smul (f i) c x

private lemma pcMap_apply (f : Fin 2 → (Plane →ₗ[ℝ] ℝ)) (x : Plane) (i : Fin 2) :
    pcMap f x i = f i x := rfl

private lemma pcForm_nonzero {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (i : Fin 2) :
    ∃ x : Plane, f i x ≠ 0 := by
  by_contra! h
  apply hf.ne_zero i
  ext x
  exact h x

private lemma pcMap_surjective {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) : Function.Surjective (pcMap f) := by
  obtain ⟨y, hy⟩ := pcForm_nonzero hf 1
  let v := (f 1 y)⁻¹ • y
  have hv : f 1 v = 1 := by
    simp [v, map_smul, hy]
  have hex : ∃ x : Plane, f 1 x = 0 ∧ f 0 x ≠ 0 := by
    by_contra! h
    have he : f 0 = (f 0 v) • f 1 := by
      ext x
      have hx := h (x - (f 1 x) • v) (by simp [map_sub, map_smul, hv])
      simp only [map_sub, map_smul, smul_eq_mul] at hx
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linarith
    let c : Fin 2 → ℝ := ![1, -(f 0 v)]
    have hc : ∑ i, c i • f i = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : ℝ) • f 0 + (-(f 0 v)) • f 1 = 0
      rw [one_smul, neg_smul, ← he, add_neg_cancel]
    have hz := Fintype.linearIndependent_iff.mp hf c hc 0
    change (1 : ℝ) = 0 at hz
    exact one_ne_zero hz
  obtain ⟨x, hx₁, hx₀⟩ := hex
  let u := (f 0 x)⁻¹ • x
  have hu₀ : f 0 u = 1 := by simp [u, map_smul, hx₀]
  have hu₁ : f 1 u = 0 := by simp [u, map_smul, hx₁]
  intro z
  refine ⟨(z 0 - z 1 * f 0 v) • u + z 1 • v, ?_⟩
  ext i
  rw [pcMap_apply]
  fin_cases i
  · change f 0 ((z 0 - z 1 * f 0 v) • u + z 1 • v) = z 0
    simp only [map_add, map_smul, smul_eq_mul, hu₀, mul_one, sub_add_cancel]
  · change f 1 ((z 0 - z 1 * f 0 v) • u + z 1 • v) = z 1
    simp [map_add, map_smul, hu₁, hv]

private def pcEquiv {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofBijective (pcMap f)
    ⟨LinearMap.injective_iff_surjective.mpr (pcMap_surjective hf), pcMap_surjective hf⟩

private lemma pcEquiv_apply {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (x : Plane) (i : Fin 2) :
    pcEquiv hf x i = f i x := rfl

private lemma pcEquiv_symm_apply {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (x : Plane) (i : Fin 2) :
    f i ((pcEquiv hf).symm x) = x i := by
  rw [← pcEquiv_apply hf, LinearEquiv.apply_symm_apply]

private def pcBox (f : Fin 2 → (Plane →ₗ[ℝ] ℝ)) : Set Plane :=
  {v | ∀ i : Fin 2, f i v ∈ Icc (0 : ℝ) 1}

private lemma pcBox_parallelotope {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) : IsParallelotope (pcBox f) := by
  refine ⟨(pcEquiv hf).symm.toAffineEquiv, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro i
    change f i ((pcEquiv hf).symm y) ∈ Icc (0 : ℝ) 1
    rw [pcEquiv_symm_apply hf]
    exact hy i
  · intro hx
    refine ⟨pcEquiv hf x, ?_, ?_⟩
    · intro i
      rw [pcEquiv_apply hf]
      exact hx i
    · exact (pcEquiv hf).symm_apply_apply x

private lemma pcBox_mem_interior {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    {x : Plane} (hx : ∀ i, f i x ∈ Ioo (0 : ℝ) 1) :
    x ∈ interior (pcBox f) := by
  let S := ⋂ i : Fin 2, (f i) ⁻¹' Ioo (0 : ℝ) 1
  have ho : IsOpen S :=
    isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (f i).continuous_of_finiteDimensional
  have hsub : S ⊆ pcBox f := by
    intro y hy i
    exact Ioo_subset_Icc_self (Set.mem_iInter.mp hy i)
  exact interior_maximal hsub ho (Set.mem_iInter.mpr hx)

private lemma pcEventually_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
  self_mem_nhdsWithin

private lemma pcBox_interior_strict {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) {x : Plane} (hx : x ∈ interior (pcBox f)) (i : Fin 2) :
    f i x ∈ Ioo (0 : ℝ) 1 := by
  let d := (pcEquiv hf).symm (pcVec 1 1)
  have hd : f i d = 1 := by
    rw [show d = (pcEquiv hf).symm (pcVec 1 1) from rfl, pcEquiv_symm_apply hf]
    fin_cases i <;> rfl
  have hc₁ : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ => x - t • d) := by fun_prop
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ interior (pcBox f) := by
    apply (hc₁.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    apply isOpen_interior.mem_nhds
    simpa using hx
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, x - t • d ∈ interior (pcBox f) := by
    apply (hc₂.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    apply isOpen_interior.mem_nhds
    simpa using hx
  obtain ⟨t, ht, ht₁, ht₂⟩ :=
    (pcEventually_pos.and (h₁.and h₂)).exists
  have ht' : 0 < t := ht
  have ha := (interior_subset ht₁ : x + t • d ∈ pcBox f) i
  have hb := (interior_subset ht₂ : x - t • d ∈ pcBox f) i
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hd, mul_one, Set.mem_Icc] at ha hb
  exact ⟨by linarith [hb.1], by linarith [ha.2]⟩

private lemma pcStep {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (h₀ : a = 0 → 0 < b) (h₁ : a = 1 → b < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * b ∈ Ioo (0 : ℝ) 1 := by
  have hc : Continuous (fun t : ℝ => a + t * b) := by fun_prop
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t * b := by
    rcases ha.1.eq_or_lt with h | h
    · have hb := h₀ h.symm
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact add_pos_of_nonneg_of_pos ha.1 (mul_pos ht' hb)
    · apply (hc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      apply isOpen_Ioi.mem_nhds
      simpa using h
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * b < 1 := by
    rcases ha.2.eq_or_lt with h | h
    · have hb := h₁ h
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      linarith [mul_neg_of_pos_of_neg ht' hb]
    · have he : ∀ᶠ y : ℝ in 𝓝 (a + 0 * b), y < 1 :=
        eventually_lt_nhds (by simpa using h)
      exact (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.eventually he
  exact hl.and hr

private def pcSigns (f : Fin 2 → (Plane →ₗ[ℝ] ℝ)) (x : Plane) : Fin 2 → Bool :=
  fun i => decide (f i x = 0)

private lemma pcOrthant_illuminates {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    {x v : Plane} (hx : x ∈ pcBox f) (hv : v ∈ openOrthant f (pcSigns f x)) :
    Illuminates (pcBox f) v x := by
  have hv₀ : v ≠ 0 := by
    intro h
    have h' := hv 0
    simp [h] at h'
  have hstep : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ i : Fin 2, f i (x + t • v) ∈ Ioo (0 : ℝ) 1 := by
    rw [Filter.eventually_all]
    intro i
    simp only [map_add, map_smul, smul_eq_mul]
    apply pcStep (hx i)
    · intro h
      have hi := hv i
      simpa [pcSigns, signVal, h] using hi
    · intro h
      have hi := hv i
      simp [pcSigns, signVal, h] at hi
      linarith
  obtain ⟨t, ht, hti⟩ := (pcEventually_pos.and hstep).exists
  exact ⟨hv₀, t, ht, pcBox_mem_interior hti⟩

private def pcCorner {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (σ : Fin 2 → Bool) : Plane :=
  (pcEquiv hf).symm (cubeCorner (fun i => !(σ i)))

private lemma pcCorner_apply {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (σ : Fin 2 → Bool) (i : Fin 2) :
    f i (pcCorner hf σ) = if σ i then 0 else 1 := by
  rw [pcCorner, pcEquiv_symm_apply hf]
  cases h : σ i <;> simp [cubeCorner, h]

private lemma pcCorner_frontier {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (σ : Fin 2 → Bool) :
    pcCorner hf σ ∈ frontier (pcBox f) := by
  rw [(pcBox_parallelotope hf).isConvexBody.frontier_eq_sdiff]
  constructor
  · intro i
    rw [pcCorner_apply hf]
    split <;> norm_num
  · intro hi
    have hs := pcBox_interior_strict hf hi 0
    rw [pcCorner_apply hf] at hs
    split at hs <;> simp at hs

private lemma pcCorner_orthant {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (σ : Fin 2 → Bool) {v : Plane}
    (hv : Illuminates (pcBox f) v (pcCorner hf σ)) :
    v ∈ openOrthant f σ := by
  obtain ⟨_, t, ht, hti⟩ := hv
  intro i
  have hs := pcBox_interior_strict hf hti i
  rw [map_add, map_smul, smul_eq_mul, pcCorner_apply hf] at hs
  cases h : σ i
  · simp [h, signVal] at hs ⊢
    by_contra! hn
    nlinarith [mul_nonneg ht.le hn]
  · simp [h, signVal] at hs ⊢
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn]

private lemma pcOrthant_unique {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    {σ τ : Fin 2 → Bool} {v : Plane}
    (hσ : v ∈ openOrthant f σ) (hτ : v ∈ openOrthant f τ) : σ = τ := by
  funext i
  have h₁ := hσ i
  have h₂ := hτ i
  cases hs : σ i <;> cases ht : τ i <;> simp [hs, ht, signVal] at h₁ h₂ ⊢ <;>
    linarith

private lemma pcTransversal_body {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) :
    IsOrthantTransversalBody f (pcBox f) := by
  have hC := (pcBox_parallelotope hf).isConvexBody
  refine ⟨hf, hC, ?_⟩
  intro L hL x hx
  let σ := pcSigns f x
  exact ⟨L σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩,
    pcOrthant_illuminates (hC.frontier_subset hx) (hL σ).2⟩

private lemma pcFour_transversal {f : Fin 2 → (Plane →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) (L : Finset Plane)
    (hL : IsFourUnitIllum (pcBox f) L) :
    ∃ T : (Fin 2 → Bool) → Plane, IsOrthantTransversal f T ∧ transversalSet T = L := by
  have hex : ∀ σ : Fin 2 → Bool, ∃ v ∈ L, v ∈ openOrthant f σ := by
    intro σ
    obtain ⟨v, hv, hi⟩ := hL.2.2 _ (pcCorner_frontier hf σ)
    exact ⟨v, hv, pcCorner_orthant hf σ hi⟩
  choose T hT hO using hex
  have hinj : Function.Injective T := by
    intro σ τ h
    exact pcOrthant_unique (hO σ) (h.symm ▸ hO τ)
  have hsub : transversalSet T ⊆ L := by
    intro v hv
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv
    exact hT σ
  have hcard : (transversalSet T).card = 4 := by
    rw [transversalSet, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp
  refine ⟨T, fun σ => ⟨hL.2.1 _ (hT σ), hO σ⟩, ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hL.1)

/-- For any linearly independent pair `f` of linear forms on `ℝ^2`, the coordinate parallelogram
`P(f) = {v | ∀ i, f i v ∈ [0, 1]}` is a convex body, a parallelotope, and `IsOrthantTransversalBody f P`,
and every 4-ray unit illuminating list `L` of `P(f)` is an open-orthant transversal of `f`! -/
theorem parallelogram_of_forms_orthant_equiv {f : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) :
    let P : Set (Euc 2) := {v | ∀ i : Fin 2, f i v ∈ Set.Icc (0 : ℝ) 1}
    IsConvexBody P ∧ IsParallelotope P ∧ IsOrthantTransversalBody f P ∧
    ∀ L : Finset (Euc 2), IsFourUnitIllum P L →
      ∃ T : (Fin 2 → Bool) → Euc 2, IsOrthantTransversal f T ∧ transversalSet T = L := by
  have hp := pcBox_parallelotope hf
  exact ⟨hp.isConvexBody, hp, pcTransversal_body hf, pcFour_transversal hf⟩

/-- Moreover, if `HasOrthantWidth f φ`, then the coordinate parallelogram `P(f)` has
`HasMinLightAngle P(f) φ`. -/
theorem parallelogram_hasMinLightAngle_of_hasOrthantWidth {f : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)} {φ : ℝ}
    (hφ : 0 < φ) (hw : HasOrthantWidth f φ) :
    HasMinLightAngle {v : Euc 2 | ∀ i : Fin 2, f i v ∈ Set.Icc (0 : ℝ) 1} φ := by
  intro x hx
  have hC := (pcBox_parallelotope hw.1).isConvexBody
  obtain ⟨a, ha⟩ := hw.2 (pcSigns f x)
  refine ⟨a, ?_⟩
  intro v hv
  have hi := pcOrthant_illuminates (hC.frontier_subset hx) (ha hv)
  obtain ⟨θ, hθ, rfl⟩ := hv
  exact ⟨unitVecDeg_norm θ, hi⟩

private structure PCFrame where
  a : Plane →ₗ[ℝ] ℝ
  b : Plane →ₗ[ℝ] ℝ
  u : Plane
  v : Plane
  au : a u = 1
  av : a v = 0
  bu : b u = 0
  bv : b v = 1

private def PCFrame.map (s : PCFrame) : Plane →ₗ[ℝ] Plane :=
  pcMap ![s.a, s.b]

private lemma PCFrame.map_surjective (s : PCFrame) : Function.Surjective s.map := by
  intro x
  refine ⟨x 0 • s.u + x 1 • s.v, ?_⟩
  ext i
  fin_cases i
  · change s.a (x 0 • s.u + x 1 • s.v) = x 0
    simp [map_add, map_smul, s.au, s.av]
  · change s.b (x 0 • s.u + x 1 • s.v) = x 1
    simp [map_add, map_smul, s.bu, s.bv]

private lemma PCFrame.unique (s : PCFrame) {x y : Plane}
    (ha : s.a x = s.a y) (hb : s.b x = s.b y) : x = y := by
  apply (LinearMap.injective_iff_surjective.mpr s.map_surjective)
  ext i
  fin_cases i
  · exact ha
  · exact hb

private lemma PCFrame.expand (s : PCFrame) (x : Plane) :
    x = s.a x • s.u + s.b x • s.v := by
  apply s.unique <;> simp [map_add, map_smul, s.au, s.av, s.bu, s.bv]

private lemma PCFrame.eval (s : PCFrame) (N : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    N x = s.a x * N s.u + s.b x * N s.v := by
  calc
    N x = N (s.a x • s.u + s.b x • s.v) := congrArg N (s.expand x)
    _ = _ := by simp [map_add, map_smul]

private lemma PCFrame.eval_sub (s : PCFrame) (N : Plane →ₗ[ℝ] ℝ) (x y : Plane) :
    N x - N y = (s.a x - s.a y) * N s.u + (s.b x - s.b y) * N s.v := by
  rw [← map_sub, s.eval N (x - y), map_sub, map_sub]

private lemma PCFrame.u_ne (s : PCFrame) : s.u ≠ 0 := by
  intro h
  have he := s.au
  rw [h, map_zero] at he
  exact zero_ne_one he

private lemma PCFrame.v_ne (s : PCFrame) : s.v ≠ 0 := by
  intro h
  have he := s.bv
  rw [h, map_zero] at he
  exact zero_ne_one he

private def PCFrame.reverse (s : PCFrame) : PCFrame where
  a := s.a
  b := -s.b
  u := s.u
  v := -s.v
  au := s.au
  av := by simp [s.av]
  bu := by simp [s.bu]
  bv := by simp [s.bv]

private def PCFrame.swap (s : PCFrame) : PCFrame where
  a := s.b
  b := s.a
  u := s.v
  v := s.u
  au := s.bv
  av := s.bu
  bu := s.av
  bv := s.au

private def pcLow (C : Set Plane) (s : PCFrame) (x : Plane) : Prop :=
  ∀ y ∈ C, s.b x ≤ s.b y

private def pcHigh (C : Set Plane) (s : PCFrame) (x : Plane) : Prop :=
  ∀ y ∈ C, s.b y ≤ s.b x

private def pcSafe (C : Set Plane) (s : PCFrame) : Prop :=
  ∀ z ∈ C, pcHigh C s z →
    ∀ N M : Plane →ₗ[ℝ] ℝ, IsOutwardNormal C z N → IsOutwardNormal C z M →
      0 < N s.u → M s.u < 0 → False

private lemma pcSafe_of_segment {C : Set Plane} {s : PCFrame} {x y : Plane}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (h₁ : pcHigh C s x) (h₂ : pcHigh C s y) : pcSafe C s := by
  intro z hz htop N M hN hM hn hm
  have he : ∀ q ∈ C, pcHigh C s q → q = z := by
    intro q hq hqt
    have hb : s.b q = s.b z := le_antisymm (htop q hq) (hqt z hz)
    have hnq := s.eval_sub N q z
    have hmq := s.eval_sub M q z
    rw [hb, sub_self, zero_mul, add_zero] at hnq hmq
    have h₃ := hN.2.2 q hq
    have h₄ := hM.2.2 q hq
    apply s.unique _ hb
    apply le_antisymm
    · by_contra! ha
      nlinarith [mul_pos (sub_pos.mpr ha) hn]
    · by_contra! ha
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr ha) hm]
  exact hxy ((he x hx h₁).trans (he y hy h₂).symm)

private lemma pcNormal_strict {C : Set Plane} (hC : IsConvexBody C)
    {z q : Plane} (hz : z ∈ frontier C) (hq : q ∈ interior C)
    {N : Plane →ₗ[ℝ] ℝ} (hN : IsOutwardNormal C z N) : N q < N z := by
  have hne : q - z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    subst q
    rw [hC.frontier_eq_sdiff] at hz
    exact hz.2 hq
  have hi : Illuminates C (q - z) z :=
    ⟨hne, 1, one_pos, by simpa using hq⟩
  have h := (illuminates_iff_forall_outwardNormal_neg hC hz hne).1 hi N hN
  rwa [map_sub, sub_neg] at h

private lemma pcOpposing_high {C : Set Plane} (hC : IsConvexBody C)
    {s : PCFrame} {z q : Plane} (hz : z ∈ frontier C)
    (hq : q ∈ C) (hbelow : s.b q < s.b z)
    {N M : Plane →ₗ[ℝ] ℝ} (hN : IsOutwardNormal C z N)
    (hM : IsOutwardNormal C z M) (hn : 0 < N s.u) (hm : M s.u < 0) :
    pcHigh C s z := by
  let k := (-M s.u) * N s.v + N s.u * M s.v
  have he (y : Plane) :
      (s.b y - s.b z) * k =
        (-M s.u) * (N y - N z) + N s.u * (M y - M z) := by
    rw [s.eval_sub N y z, s.eval_sub M y z]
    unfold k
    ring
  have hle (y : Plane) (hy : y ∈ C) : (s.b y - s.b z) * k ≤ 0 := by
    rw [he]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hm.le)
        (sub_nonpos.mpr (hN.2.2 y hy)))
      (mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr (hM.2.2 y hy)))
  have hk₀ : 0 ≤ k := by
    by_contra! hk
    exact (not_lt_of_ge (hle q hq))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hbelow) hk)
  have hk : 0 < k := by
    rcases hk₀.eq_or_lt with h | h
    · obtain ⟨r, hr⟩ := hC.interior_nonempty
      have hr₁ := pcNormal_strict hC hz hr hN
      have hr₂ := pcNormal_strict hC hz hr hM
      have ht := he r
      rw [← h, mul_zero] at ht
      have hneg := add_neg
        (mul_neg_of_pos_of_neg (neg_pos.mpr hm) (sub_neg.mpr hr₁))
        (mul_neg_of_pos_of_neg hn (sub_neg.mpr hr₂))
      exact (ne_of_lt hneg ht.symm).elim
    · exact h
  intro y hy
  by_contra! h
  exact (not_lt_of_ge (hle y hy)) (mul_pos (sub_pos.mpr h) hk)

private lemma pcTilt_sign {a b x y t : ℝ}
    (ht : 0 < t) (hgap : t * |a| < -b)
    (hxy : a * x + b * y ≤ 0) (hfailed : 0 ≤ x - t * y)
    (hne : x ≠ 0 ∨ y ≠ 0) : 0 < x := by
  by_contra! hx
  have hy : y ≤ 0 := by
    by_contra! h
    nlinarith [mul_pos ht h]
  rcases hy.eq_or_lt with h | h
  · have hx' : x = 0 := by nlinarith
    exact hne.elim (fun hn => hn hx') (fun hn => hn h)
  · have h₁ : -(t * |a|) > b := by linarith
    have h₂ := mul_lt_mul_of_neg_right h₁ h
    have h₃ : t * |a| * y ≤ a * x := by
      calc
        t * |a| * y = |a| * (t * y) := by ring
        _ ≤ |a| * x := mul_le_mul_of_nonneg_left
          (by linarith : t * y ≤ x) (abs_nonneg a)
        _ ≤ a * x := mul_le_mul_of_nonpos_right (le_abs_self a) hx
    linarith only [h₂, h₃, hxy]

private lemma pcNonzero_eval (s : PCFrame) {N : Plane →ₗ[ℝ] ℝ} (hN : N ≠ 0) :
    N s.u ≠ 0 ∨ N s.v ≠ 0 := by
  by_contra! h
  apply hN
  ext x
  rw [s.eval N x, h.1, h.2]
  simp

private lemma pcTilt_illuminates {C : Set Plane} (hC : IsConvexBody C)
    {s : PCFrame} (hs : pcSafe C s) {q z : Plane} (hq : q ∈ C)
    (hz : z ∈ frontier C) {t : ℝ} (ht : 0 < t)
    (hgap : t * |s.a q - s.a z| < s.b z - s.b q) :
    Illuminates C (s.u - t • s.v) z ∨ Illuminates C (-s.u - t • s.v) z := by
  have hne₁ : s.u - t • s.v ≠ 0 := by
    intro h
    have he := congrArg s.a h
    simp [map_sub, map_smul, s.au, s.av] at he
  have hne₂ : -s.u - t • s.v ≠ 0 := by
    intro h
    have he := congrArg s.a h
    simp [map_sub, map_smul, map_neg, s.au, s.av] at he
  by_contra! h
  have hn := mt (illuminates_iff_forall_outwardNormal_neg hC hz hne₁).2 h.1
  have hm := mt (illuminates_iff_forall_outwardNormal_neg hC hz hne₂).2 h.2
  push Not at hn hm
  obtain ⟨N, hN, hn⟩ := hn
  obtain ⟨M, hM, hm⟩ := hm
  simp only [map_sub, map_neg, map_smul, smul_eq_mul] at hn hm
  have h₁ : 0 < N s.u := by
    apply pcTilt_sign (a := s.a q - s.a z) (b := s.b q - s.b z)
      (y := N s.v) ht (by linarith) _ hn (pcNonzero_eval s hN.2.1)
    rw [← s.eval_sub N q z]
    exact sub_nonpos.mpr (hN.2.2 q hq)
  have h₂ : M s.u < 0 := by
    have haux : -M s.u ≠ 0 ∨ M s.v ≠ 0 := by
      simpa using pcNonzero_eval s hM.2.1
    have hgap' : t * |-(s.a q - s.a z)| < -(s.b q - s.b z) := by
      rw [abs_neg]
      linarith
    have hle : -(s.a q - s.a z) * -M s.u + (s.b q - s.b z) * M s.v ≤ 0 := by
      rw [neg_mul_neg, ← s.eval_sub M q z]
      exact sub_nonpos.mpr (hM.2.2 q hq)
    exact neg_pos.mp (pcTilt_sign ht hgap' hle hm haux)
  have hb : s.b q < s.b z := by
    linarith [mul_nonneg ht.le (abs_nonneg (s.a q - s.a z))]
  exact hs z (hC.frontier_subset hz)
    (pcOpposing_high hC hz hq hb hN hM h₁ h₂) N M hN hM h₁ h₂

private lemma pcSmall_tilts {C : Set Plane} (hC : IsConvexBody C)
    {s : PCFrame} (hs : pcSafe C s) {U : Set Plane} (ho : IsOpen U)
    (hU : ∀ x ∈ C, pcLow C s x → x ∈ U) :
    ∀ δ : ℝ, 0 < δ → ∃ u₁ u₂ : Plane,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₁ - pcUnit s.u‖ < δ ∧
      ‖u₂ - (-pcUnit s.u)‖ < δ ∧
      IlluminatesSet C ({u₁, u₂} : Finset Plane) (frontier C \ U) := by
  intro δ hδ
  let S := frontier C \ U
  by_cases hS : S.Nonempty
  · have hcS : IsCompact S :=
      (hC.isCompact.of_isClosed_subset isClosed_frontier hC.frontier_subset).diff ho
    obtain ⟨q, hq, hmin⟩ := hC.isCompact.exists_isMinOn hC.nonempty
      s.b.continuous_of_finiteDimensional.continuousOn
    let r : Plane → ℝ := fun z => (s.b z - s.b q) / (|s.a q - s.a z| + 1)
    have hr : Continuous r := by
      have ha := s.a.continuous_of_finiteDimensional
      have hb := s.b.continuous_of_finiteDimensional
      exact (hb.sub continuous_const).div
        ((continuous_const.sub ha).abs.add continuous_const)
        (fun x => ne_of_gt (by positivity))
    have hrpos (z : Plane) (hz : z ∈ S) : 0 < r z := by
      have hzC := hC.frontier_subset hz.1
      have hlt : s.b q < s.b z := by
        rcases (show s.b q ≤ s.b z from hmin hzC).eq_or_lt with h | h
        · exact (hz.2 (hU z hzC (fun _ hy => h.symm.trans_le (hmin hy)))).elim
        · exact h
      exact div_pos (sub_pos.mpr hlt) (by positivity)
    obtain ⟨z₀, hz₀, hminr⟩ := hcS.exists_isMinOn hS hr.continuousOn
    have hr₀ := hrpos z₀ hz₀
    have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r z₀ :=
      (eventually_lt_nhds hr₀).filter_mono nhdsWithin_le_nhds
    have hl₁ : Tendsto (fun t : ℝ => pcUnit (s.u - t • s.v))
        (𝓝[>] 0) (𝓝 (pcUnit s.u)) := by
      have hl : Tendsto (fun t : ℝ => s.u - t • s.v) (𝓝[>] 0) (𝓝 s.u) := by
        simpa using
          (show Continuous (fun t : ℝ => s.u - t • s.v) by fun_prop).continuousWithinAt
            (s := Ioi 0) (x := 0) |>.tendsto
      exact (pcUnit_continuousAt s.u_ne).tendsto.comp hl
    have hl₂ : Tendsto (fun t : ℝ => pcUnit (-s.u - t • s.v))
        (𝓝[>] 0) (𝓝 (-pcUnit s.u)) := by
      have hl : Tendsto (fun t : ℝ => -s.u - t • s.v) (𝓝[>] 0) (𝓝 (-s.u)) := by
        simpa using
          (show Continuous (fun t : ℝ => -s.u - t • s.v) by fun_prop).continuousWithinAt
            (s := Ioi 0) (x := 0) |>.tendsto
      rw [← pcUnit_neg]
      exact (pcUnit_continuousAt (neg_ne_zero.mpr s.u_ne)).tendsto.comp hl
    have he₁ := hl₁.eventually (Metric.ball_mem_nhds _ hδ)
    have he₂ := hl₂.eventually (Metric.ball_mem_nhds _ hδ)
    obtain ⟨t, ht, htr, ht₁, ht₂⟩ :=
      (pcEventually_pos.and (ht₀.and (he₁.and he₂))).exists
    have ht' : 0 < t := ht
    have hn₁ : s.u - t • s.v ≠ 0 := by
      intro h
      have he := congrArg s.a h
      simp [map_sub, map_smul, s.au, s.av] at he
    have hn₂ : -s.u - t • s.v ≠ 0 := by
      intro h
      have he := congrArg s.a h
      simp [map_sub, map_neg, map_smul, s.au, s.av] at he
    refine ⟨pcUnit (s.u - t • s.v), pcUnit (-s.u - t • s.v),
      pcUnit_norm hn₁, pcUnit_norm hn₂, ?_, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_eq_norm] using ht₁
    · simpa [Metric.mem_ball, dist_eq_norm] using ht₂
    · intro z hz
      have htz : t < r z := lt_of_lt_of_le htr (hminr hz)
      have hgap := (lt_div_iff₀ (by positivity : 0 < |s.a q - s.a z| + 1)).mp htz
      have hgap' : t * |s.a q - s.a z| < s.b z - s.b q := by
        linarith
      rcases pcTilt_illuminates hC hs hq hz.1 ht' hgap' with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, pcUnit_illuminates h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          pcUnit_illuminates h⟩
  · refine ⟨pcUnit s.u, -pcUnit s.u, pcUnit_norm s.u_ne, ?_, ?_, ?_, ?_⟩
    · rw [norm_neg, pcUnit_norm s.u_ne]
    · simpa using hδ
    · simpa using hδ
    · intro z hz
      exact (hS ⟨z, hz⟩).elim

private structure PCScene (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  C : Set Plane
  K : Set E
  D : Plane →ₗ[ℝ] E
  o : E
  hC : IsConvexBody C
  hK : IsConvexBody K
  inj : Function.Injective D
  mem : ∀ x ∈ C, o + D x ∈ K

section Scene

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

private def PCScene.T (S : PCScene E) (x : Plane) : E := S.o + S.D x

private lemma PCScene.T_injective (S : PCScene E) : Function.Injective S.T := by
  intro x y h
  exact S.inj (add_left_cancel h)

private lemma PCScene.T_mem (S : PCScene E) {x : Plane} (hx : x ∈ S.C) :
    S.T x ∈ S.K := S.mem x hx

private lemma PCScene.T_segment (S : PCScene E) (x y : Plane) (t : ℝ) :
    S.T (x + t • (y - x)) = S.T x + t • (S.T y - S.T x) := by
  simp only [PCScene.T, map_add, map_sub, map_smul]
  module

private def PCScene.good (S : PCScene E) (s : PCFrame) : Prop :=
  ∃ w : E, ∀ x ∈ S.C, pcLow S.C s x → Illuminates S.K w (S.T x)

private def PCScene.rigid (S : PCScene E) : Prop :=
  IsParallelotope S.C ∧
    ∀ x ∈ vertSet (S.T '' S.C), ∀ y ∈ vertSet (S.T '' S.C),
      x ≠ y → ¬ AreCompatible S.K x y

private lemma PCScene.low_extrema (S : PCScene E) (s : PCFrame) :
    ∃ x ∈ S.C, ∃ y ∈ S.C, pcLow S.C s x ∧ pcLow S.C s y ∧
      ∀ z ∈ S.C, pcLow S.C s z → s.a x ≤ s.a z ∧ s.a z ≤ s.a y := by
  obtain ⟨q, hq, hqmin⟩ := S.hC.isCompact.exists_isMinOn S.hC.nonempty
    s.b.continuous_of_finiteDimensional.continuousOn
  let F := S.C ∩ s.b ⁻¹' {s.b q}
  have hF : IsCompact F :=
    S.hC.isCompact.inter_right
      (isClosed_singleton.preimage s.b.continuous_of_finiteDimensional)
  have hne : F.Nonempty := ⟨q, hq, rfl⟩
  obtain ⟨x, hx, hxmin⟩ := hF.exists_isMinOn hne
    s.a.continuous_of_finiteDimensional.continuousOn
  obtain ⟨y, hy, hymax⟩ := hF.exists_isMaxOn hne
    s.a.continuous_of_finiteDimensional.continuousOn
  have hlow (z : Plane) (hz : z ∈ F) : pcLow S.C s z := by
    intro p hp
    have he : s.b z = s.b q := hz.2
    exact he.trans_le (hqmin hp)
  refine ⟨x, hx.1, y, hy.1, hlow x hx, hlow y hy, ?_⟩
  intro z hz hzl
  have hzF : z ∈ F := ⟨hz, le_antisymm (hzl q hq) (hqmin hz)⟩
  exact ⟨hxmin hzF, hymax hzF⟩

private lemma PCScene.bad_edge (S : PCScene E) (s : PCFrame)
    (hbad : ¬ S.good s) :
    ∃ x ∈ S.C, ∃ y ∈ S.C, pcLow S.C s x ∧ pcLow S.C s y ∧
      s.a x < s.a y ∧ AreAntipodal S.K (S.T x) (S.T y) := by
  obtain ⟨x, hx, y, hy, hxl, hyl, he⟩ := S.low_extrema s
  have hinc : ¬ AreCompatible S.K (S.T x) (S.T y) := by
    rintro ⟨w, hwx, hwy⟩
    apply hbad
    refine ⟨w, ?_⟩
    intro z hz hzl
    have hb : s.b z = s.b x := le_antisymm (hzl x hx) (hxl z hz)
    have hby : s.b y = s.b x := le_antisymm (hyl x hx) (hxl y hy)
    obtain ⟨hl, hr⟩ := he z hz hzl
    by_cases hxy : s.a x = s.a y
    · have hzx : z = x := s.unique (by linarith) hb
      rwa [hzx]
    have hpos : 0 < s.a y - s.a x := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) hxy)
    let t := (s.a z - s.a x) / (s.a y - s.a x)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hl) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩
    have ht' : t * (s.a y - s.a x) = s.a z - s.a x :=
      div_mul_cancel₀ _ hpos.ne'
    have hz' : z = x + t • (y - x) := by
      apply s.unique
      · rw [map_add, map_smul, map_sub, smul_eq_mul, ht']
        ring
      · simp [map_add, map_sub, map_smul, hb, hby]
    rw [hz', S.T_segment]
    exact pcIlluminate_segment S.hK (S.T_mem hx) (S.T_mem hy) hwx hwy ht
  have hant := pcAnti_of_incompatible S.hK (S.T_mem hx) (S.T_mem hy) hinc
  have hxy : x ≠ y := by
    intro h
    obtain ⟨_, _, N, hN, _⟩ := hant
    rw [h] at hN
    exact (lt_irrefl _ hN)
  have hlt : s.a x < s.a y := by
    refine lt_of_le_of_ne (he x hx hxl).2 ?_
    intro ha
    exact hxy (s.unique ha (le_antisymm (hxl y hy) (hyl x hx)))
  exact ⟨x, hx, y, hy, hxl, hyl, hlt, hant⟩

private lemma PCScene.bad_opposite (S : PCScene E)
    (hn : ¬ ∃ s : PCFrame, pcSafe S.C s ∧ S.good s)
    {s : PCFrame} (hbad : ¬ S.good s) :
    ¬ S.good s.reverse := by
  obtain ⟨x, hx, y, hy, hxl, hyl, hlt, _⟩ := S.bad_edge s hbad
  have hxy : x ≠ y := by
    rintro rfl
    exact lt_irrefl _ hlt
  have h₁ : pcHigh S.C s.reverse x := by
    intro z hz
    change -s.b z ≤ -s.b x
    exact neg_le_neg (hxl z hz)
  have h₂ : pcHigh S.C s.reverse y := by
    intro z hz
    change -s.b z ≤ -s.b y
    exact neg_le_neg (hyl z hz)
  exact fun hg => hn ⟨s.reverse, pcSafe_of_segment hx hy hxy h₁ h₂, hg⟩

private lemma PCScene.opposite_width (S : PCScene E) (s : PCFrame)
    {x y p q : Plane} (hx : x ∈ S.C) (hy : y ∈ S.C)
    (hp : p ∈ S.C) (hq : q ∈ S.C)
    (hxy : s.b x = s.b y) (hpq : s.b p = s.b q)
    (hlt : s.a x < s.a y)
    (hant : AreAntipodal S.K (S.T x) (S.T y)) :
    s.a q - s.a p ≤ s.a y - s.a x := by
  obtain ⟨_, _, N, hN, hbound⟩ := hant
  let f := N.comp S.D
  have he (z w : Plane) (hb : s.b z = s.b w) :
      N (S.T z) - N (S.T w) = (s.a z - s.a w) * f s.u := by
    have hh := s.eval_sub f z w
    rw [hb, sub_self, zero_mul, add_zero] at hh
    simp only [PCScene.T, map_add]
    change N S.o + f z - (N S.o + f w) = _
    linarith
  have h₁ := he y x hxy.symm
  have hf : 0 < f s.u := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) h
    linarith
  have h₂ := he q p hpq.symm
  have h₃ := (hbound (S.T p) (S.T_mem hp)).1
  have h₄ := (hbound (S.T q) (S.T_mem hq)).2
  apply (mul_le_mul_iff_left₀ hf).mp
  linarith

private def PCScene.square (S : PCScene E) (s : PCFrame) (x : Plane) : Prop :=
  ∀ z : Plane, z ∈ S.C ↔
    s.a (z - x) ∈ Icc (0 : ℝ) 1 ∧ s.b (z - x) ∈ Icc (0 : ℝ) 1

private lemma PCScene.square_of_opposite_bad_edges (S : PCScene E)
    (s : PCFrame) (hb : ¬ S.good s) (ht : ¬ S.good s.reverse) :
    ∃ r : PCFrame, ∃ x : Plane, S.square r x := by
  obtain ⟨x, hx, y, hy, hxl, hyl, hxy, ha⟩ := S.bad_edge s hb
  obtain ⟨p, hp, q, hq, hpl, hql, hpq, hc⟩ := S.bad_edge s.reverse ht
  have hpH : pcHigh S.C s p := by
    intro z hz
    have h := hpl z hz
    change -s.b p ≤ -s.b z at h
    linarith
  have hqH : pcHigh S.C s q := by
    intro z hz
    have h := hql z hz
    change -s.b q ≤ -s.b z at h
    linarith
  have h₁ : s.b x = s.b y := le_antisymm (hxl y hy) (hyl x hx)
  have h₂ : s.b p = s.b q := le_antisymm (hqH p hp) (hpH q hq)
  change s.a p < s.a q at hpq
  have hw₁ := S.opposite_width s hx hy hp hq h₁ h₂ hxy ha
  have hw₂ := S.opposite_width s hp hq hx hy h₂ h₁ hpq hc
  have hw : s.a q - s.a p = s.a y - s.a x := le_antisymm hw₁ hw₂
  have he : q = p + (y - x) := by
    apply s.unique
    · rw [map_add, map_sub]
      linarith
    · rw [map_add, map_sub]
      linarith
  have hheight : 0 < s.b p - s.b x := by
    have hle := hxl p hp
    by_contra! h
    obtain ⟨z, hz⟩ := S.hC.interior_nonempty
    have hzc := interior_subset hz
    have hzb : s.b z = s.b x := by
      linarith [hxl z hzc, hpH z hzc]
    obtain ⟨_, t, ht', hzt⟩ := illuminates_of_mem_interior s.v_ne hz
    have hh := hpH _ (interior_subset hzt)
    rw [map_add, map_smul, smul_eq_mul, s.bv] at hh
    linarith
  obtain ⟨_, _, N, hN, hbound⟩ := ha
  let f := N.comp S.D
  let w := N (S.T y) - N (S.T x)
  let d := s.b p - s.b x
  have hwpos : 0 < w := sub_pos.mpr hN
  have hdpos : 0 < d := hheight
  have hf (z : Plane) : f (z - x) = N (S.T z) - N (S.T x) := by
    simp [f, PCScene.T, map_add, map_sub]
  have hfy : f (y - x) = w := hf y
  have hfp : f (p - x) = 0 := by
    have h₃ := (hbound (S.T p) (S.T_mem hp)).1
    have h₄ := (hbound (S.T q) (S.T_mem hq)).2
    have h₅ : f (q - x) = f (p - x) + w := by
      rw [he, show p + (y - x) - x = (p - x) + (y - x) by abel,
        map_add, hfy]
    rw [hf q, hf p] at h₅
    rw [hf p]
    unfold w at h₅
    linarith
  let r : PCFrame :=
    { a := w⁻¹ • f
      b := d⁻¹ • s.b
      u := y - x
      v := p - x
      au := by
        simp [LinearMap.smul_apply, hfy, hwpos.ne']
      av := by
        simp [LinearMap.smul_apply, hfp]
      bu := by
        simp [LinearMap.smul_apply, map_sub, h₁]
      bv := by
        change d⁻¹ * s.b (p - x) = 1
        rw [map_sub]
        exact inv_mul_cancel₀ hdpos.ne' }
  refine ⟨r, x, ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨hl, hu⟩ := hbound (S.T z) (S.T_mem hz)
    constructor
    · change w⁻¹ * f (z - x) ∈ Icc (0 : ℝ) 1
      rw [hf, ← div_eq_inv_mul]
      exact ⟨div_nonneg (sub_nonneg.mpr hl) hwpos.le,
        (div_le_one hwpos).mpr (by unfold w; linarith)⟩
    · change d⁻¹ * s.b (z - x) ∈ Icc (0 : ℝ) 1
      rw [map_sub, ← div_eq_inv_mul]
      exact ⟨div_nonneg (sub_nonneg.mpr (hxl z hz)) hdpos.le,
        (div_le_one hdpos).mpr (by unfold d; linarith [hpH z hz])⟩
  · rintro ⟨ha', hb'⟩
    let a := r.a (z - x)
    let b := r.b (z - x)
    have hbot := pcSegment_mem S.hC.convex hx hy ha'
    have htop := pcSegment_mem S.hC.convex hp hq ha'
    have hmid := pcSegment_mem S.hC.convex hbot htop hb'
    have hexp : z - x = a • (y - x) + b • (p - x) := r.expand (z - x)
    change x + a • (y - x) + b • (p + a • (q - p) - (x + a • (y - x))) ∈ S.C at hmid
    rw [he, show p + (y - x) - p = y - x by abel] at hmid
    have hz' : z = x + a • (y - x) + b • (p + a • (y - x) - (x + a • (y - x))) := by
      calc
        z = x + (z - x) := by abel
        _ = _ := by rw [hexp]; module
    exact hz'.symm ▸ hmid

private lemma PCScene.square_parallelotope (S : PCScene E)
    {s : PCFrame} {x : Plane} (hs : S.square s x) :
    IsParallelotope S.C := by
  let e := LinearEquiv.ofBijective s.map
    ⟨LinearMap.injective_iff_surjective.mpr s.map_surjective, s.map_surjective⟩
  let A : Plane ≃ᵃ[ℝ] Plane :=
    { toFun := fun z => x + e.symm z
      invFun := fun z => e (z - x)
      left_inv := by
        intro z
        simp
      right_inv := by
        intro z
        simp
      linear := e.symm
      map_vadd' := by
        intro p v
        change x + e.symm (v + p) = e.symm v + (x + e.symm p)
        rw [map_add]
        abel }
  have he (z : Plane) :
      e (z - x) ∈ unitCube 2 ↔ z ∈ S.C := by
    rw [hs]
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨h₁, h₂⟩ i
      fin_cases i
      · exact h₁
      · exact h₂
  refine ⟨A, ?_⟩
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← he]
    change e (x + e.symm y - x) ∈ unitCube 2
    simpa using hy
  · intro hz
    exact ⟨e (z - x), (he z).2 hz, A.apply_symm_apply z⟩

private lemma PCScene.square_extreme_coord (S : PCScene E)
    {s : PCFrame} {x p : Plane} (hs : S.square s x)
    (hp : p ∈ S.C) (hext : S.T p ∈ vertSet (S.T '' S.C)) :
    s.a (p - x) = 0 ∨ s.a (p - x) = 1 := by
  obtain ⟨ha, hb⟩ := (hs p).1 hp
  by_contra! hne
  let t := s.a (p - x)
  let b := s.b (p - x)
  let l := x + b • s.v
  let r := l + s.u
  have ht : 0 < t := lt_of_le_of_ne ha.1 hne.1.symm
  have ht' : t < 1 := lt_of_le_of_ne ha.2 hne.2
  have hla : s.a (l - x) = 0 := by
    simp [l, s.av]
  have hlb : s.b (l - x) = b := by
    simp [l, s.bv]
  have hra : s.a (r - x) = 1 := by
    rw [show r - x = l - x + s.u by unfold r; abel, map_add, hla, s.au, zero_add]
  have hrb : s.b (r - x) = b := by
    rw [show r - x = l - x + s.u by unfold r; abel, map_add, hlb, s.bu, add_zero]
  have hl : l ∈ S.C := by
    rw [hs, hla, hlb]
    exact ⟨by norm_num, hb⟩
  have hr : r ∈ S.C := by
    rw [hs, hra, hrb]
    exact ⟨by norm_num, hb⟩
  have hrep : p = l + t • (r - l) := by
    have h : p - x = t • s.u + b • s.v := s.expand (p - x)
    calc
      p = x + (p - x) := by abel
      _ = l + t • (r - l) := by
        rw [h]
        unfold r l
        module
  have hopen : S.T p ∈ openSegment ℝ (S.T l) (S.T r) := by
    refine ⟨1 - t, t, sub_pos.mpr ht', ht, by ring, ?_⟩
    calc
      (1 - t) • S.T l + t • S.T r =
          S.T l + t • (S.T r - S.T l) := by module
      _ = S.T p := (S.T_segment l r t).symm.trans (congrArg S.T hrep.symm)
  have hL : S.T l ∈ S.T '' S.C := ⟨l, hl, rfl⟩
  have hR : S.T r ∈ S.T '' S.C := ⟨r, hr, rfl⟩
  have hleft := (mem_extremePoints_iff_left.mp hext).2
  have he : S.T l = S.T p := by
    first
    | exact @hleft _ hL _ hR hopen
    | exact @hleft _ _ hL hR hopen
    | exact (@hleft _ hL _ hR hopen).symm
    | exact (@hleft _ _ hL hR hopen).symm
  have hlp := S.T_injective he
  exact hne.1 (by rw [← hlp]; exact hla)

private lemma PCScene.square_axis_incompatible (S : PCScene E)
    (hn : ¬ ∃ s : PCFrame, pcSafe S.C s ∧ S.good s)
    {s : PCFrame} {x p q : Plane} (hs : S.square s x)
    (hp : p ∈ S.C) (hq : q ∈ S.C)
    (hap : s.a (p - x) = 0) (haq : s.a (q - x) = 1) :
    ¬ AreCompatible S.K (S.T p) (S.T q) := by
  have hx : x ∈ S.C := (hs x).2 (by norm_num)
  have hu : x + s.u ∈ S.C := by
    rw [hs, add_sub_cancel_left, s.au, s.bu]
    norm_num
  have hv : x + s.v ∈ S.C := by
    rw [hs, add_sub_cancel_left, s.av, s.bv]
    norm_num
  have huv : x + s.u + s.v ∈ S.C := by
    rw [hs, show x + s.u + s.v - x = s.u + s.v by abel,
      map_add, map_add, s.au, s.av, s.bu, s.bv]
    norm_num
  have hhigh (z : Plane) (hz : z ∈ S.C) : s.b z ≤ s.b x + 1 := by
    have h := ((hs z).1 hz).2.2
    rw [map_sub] at h
    linarith
  have htop₁ : pcHigh S.C s (x + s.v) := by
    intro z hz
    rw [map_add, s.bv]
    exact hhigh z hz
  have htop₂ : pcHigh S.C s (x + s.u + s.v) := by
    intro z hz
    rw [map_add, map_add, s.bu, s.bv, add_zero]
    exact hhigh z hz
  have hne : x + s.v ≠ x + s.u + s.v := by
    intro h
    have he := congrArg s.a h
    simp only [map_add, s.au, s.av] at he
    linarith
  have hsafe := pcSafe_of_segment hv huv hne htop₁ htop₂
  have hbad : ¬ AreCompatible S.K (S.T x) (S.T (x + s.u)) := by
    rintro ⟨w, hw₁, hw₂⟩
    apply hn
    refine ⟨s, hsafe, w, ?_⟩
    intro z hz hlow
    obtain ⟨ha, hb⟩ := (hs z).1 hz
    have hb₀ : s.b (z - x) = 0 := by
      apply le_antisymm _ hb.1
      rw [map_sub]
      exact sub_nonpos.mpr (hlow x hx)
    have he := s.expand (z - x)
    rw [hb₀, zero_smul, add_zero] at he
    have hz' : z = x + s.a (z - x) • (x + s.u - x) := by
      rw [add_sub_cancel_left, ← he]
      abel
    have hi := pcIlluminate_segment S.hK (S.T_mem hx) (S.T_mem hu) hw₁ hw₂ ha
    rw [← S.T_segment, ← hz'] at hi
    exact hi
  obtain ⟨_, _, N, hN, hbound⟩ :=
    pcAnti_of_incompatible S.hK (S.T_mem hx) (S.T_mem hu) hbad
  let f := N.comp S.D
  have hfv : f s.v = 0 := by
    have h₁ := (hbound _ (S.T_mem hv)).1
    have h₂ := (hbound _ (S.T_mem huv)).2
    simp only [PCScene.T, map_add] at h₁ h₂
    change N (S.D s.v) = 0
    linarith
  have he (z : Plane) :
      N (S.T z) = N (S.T x) + s.a (z - x) * f s.u := by
    have hh := s.eval f (z - x)
    rw [hfv, mul_zero, add_zero] at hh
    rw [← hh]
    simp only [f, PCScene.T, LinearMap.comp_apply, map_sub, map_add]
    ring
  have h₁ : N (S.T p) = N (S.T x) := by
    rw [he p, hap, zero_mul, add_zero]
  have h₂ : N (S.T q) = N (S.T (x + s.u)) := by
    rw [he q, he (x + s.u), haq, add_sub_cancel_left, s.au]
  apply not_areCompatible_of_areAntipodal
  refine ⟨S.T_mem hp, S.T_mem hq, N, ?_⟩
  rw [h₁, h₂]
  exact ⟨hN, hbound⟩

private lemma PCScene.square_rigidity (S : PCScene E)
    (hn : ¬ ∃ s : PCFrame, pcSafe S.C s ∧ S.good s)
    {s : PCFrame} {x : Plane} (hs : S.square s x) :
    ∀ p ∈ vertSet (S.T '' S.C), ∀ q ∈ vertSet (S.T '' S.C),
      p ≠ q → ¬ AreCompatible S.K p q := by
  intro p hp q hq hne hc
  have hpm : p ∈ S.T '' S.C := hp.1
  have hqm : q ∈ S.T '' S.C := hq.1
  obtain ⟨z, hz, rfl⟩ := hpm
  obtain ⟨w, hw, rfl⟩ := hqm
  have hc' : AreCompatible S.K (S.T w) (S.T z) := by
    obtain ⟨v, hv, hv'⟩ := hc
    exact ⟨v, hv', hv⟩
  have heq (r : PCFrame) (hr : S.square r x) :
      r.a (z - x) = r.a (w - x) := by
    rcases S.square_extreme_coord hr hz hp with h₁ | h₁ <;>
      rcases S.square_extreme_coord hr hw hq with h₂ | h₂
    · exact h₁.trans h₂.symm
    · exact (S.square_axis_incompatible hn hr hz hw h₁ h₂ hc).elim
    · exact (S.square_axis_incompatible hn hr hw hz h₂ h₁ hc').elim
    · exact h₁.trans h₂.symm
  have hswap : S.square s.swap x := by
    intro y
    exact (hs y).trans and_comm
  have he : z - x = w - x := s.unique (heq s hs) (heq s.swap hswap)
  have hzw : z = w := by
    simpa using congrArg (fun v : Plane => v + x) he
  exact hne (congrArg S.T hzw)

private def PCFrame.shear (s : PCFrame) (t : ℝ) : PCFrame where
  a := s.a
  b := s.b + t • s.a
  u := s.u - t • s.v
  v := s.v
  au := by simp [s.au, s.av]
  av := s.av
  bu := by simp [s.au, s.av, s.bu, s.bv]
  bv := by simp [s.av, s.bv]

private lemma pcSafe_of_right_point {C : Set Plane} {s : PCFrame}
    {z q : Plane} (hz : z ∈ C) (htop : pcHigh C s z)
    (hq : q ∈ C) (hqz : s.a z < s.a q) :
    ∃ r : PCFrame, pcSafe C r := by
  let A : Set ℝ :=
    {t | ∀ y ∈ C, s.b y + t * s.a y ≤ s.b z + t * s.a z}
  have hclosed : IsClosed A := by
    have he : A = ⋂ y : ↥C,
        {t : ℝ | s.b y.1 + t * s.a y.1 ≤ s.b z + t * s.a z} := by
      ext t
      simp only [A, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h y
        exact h y.1 y.2
      · intro h y hy
        exact h ⟨y, hy⟩
    rw [he]
    exact isClosed_iInter fun y => isClosed_le (by fun_prop) (by fun_prop)
  have hzero : (0 : ℝ) ∈ A := by
    intro y hy
    simpa using htop y hy
  let B := (s.b z - s.b q) / (s.a q - s.a z)
  have hbound (t : ℝ) (ht : t ∈ A) : t ≤ B := by
    apply (le_div_iff₀ (sub_pos.mpr hqz)).2
    linarith [ht q hq]
  have hcomp : IsCompact (Icc (0 : ℝ) B ∩ A) :=
    isCompact_Icc.inter_right hclosed
  have hne : (Icc (0 : ℝ) B ∩ A).Nonempty :=
    ⟨0, ⟨le_rfl, hbound 0 hzero⟩, hzero⟩
  obtain ⟨t, ht, hmax⟩ := hcomp.exists_isMaxOn hne continuous_id.continuousOn
  let r := s.shear t
  have htop' : pcHigh C r z := ht.2
  refine ⟨r, ?_⟩
  intro p hp hpH N M hN hM hn hm
  have hpz : p = z := by
    by_contra h
    exact pcSafe_of_segment hp hz h hpH htop' p hp hpH N M hN hM hn hm
  subst p
  let d := max (N r.v) 1
  have hd : 0 < d := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnd : N r.v ≤ d := le_max_left _ _
  let k := N r.u / d
  have hk : 0 < k := div_pos hn hd
  have hkd : k * d = N r.u := div_mul_cancel₀ _ hd.ne'
  have hnext : t + k ∈ A := by
    intro y hy
    have he := r.eval_sub N y z
    have hny := hN.2.2 y hy
    have hle := mul_le_mul_of_nonpos_left hnd (sub_nonpos.mpr (htop' y hy))
    have hsum : (r.b y - r.b z) + k * (r.a y - r.a z) ≤ 0 := by
      by_contra! h
      have hprod := mul_pos h hd
      rw [add_mul, mul_right_comm k _ d, hkd] at hprod
      linarith only [hprod, he, hny, hle]
    change (s.b y + t * s.a y - (s.b z + t * s.a z)) +
      k * (s.a y - s.a z) ≤ 0 at hsum
    linarith only [hsum]
  have hmem : t + k ∈ Icc (0 : ℝ) B ∩ A :=
    ⟨⟨add_nonneg ht.1.1 hk.le, hbound _ hnext⟩, hnext⟩
  have hle : t + k ≤ t := hmax hmem
  exact (not_lt_of_ge hle) (lt_add_of_pos_right _ hk)

private lemma pcExists_safe_frame {C : Set Plane} (hC : IsConvexBody C) :
    ∃ s : PCFrame, pcSafe C s := by
  let s : PCFrame :=
    { a := pcCoord 0
      b := pcCoord 1
      u := pcVec 1 0
      v := pcVec 0 1
      au := rfl
      av := rfl
      bu := rfl
      bv := rfl }
  obtain ⟨z, hz, hmax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty
    s.b.continuous_of_finiteDimensional.continuousOn
  have htop : pcHigh C s z := fun _ hy => hmax hy
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  rcases le_or_gt (s.a z) (s.a p) with h | h
  · obtain ⟨_, t, ht, hi⟩ := illuminates_of_mem_interior s.u_ne hp
    apply pcSafe_of_right_point hz htop (interior_subset hi)
    rw [map_add, map_smul, smul_eq_mul, s.au]
    linarith
  · exact pcSafe_of_right_point (s := s.swap.reverse.swap)
      hz htop (interior_subset hp) (neg_lt_neg h)

private lemma PCScene.exists_good_frame (S : PCScene E) (h : ¬ S.rigid) :
    ∃ s : PCFrame, pcSafe S.C s ∧ S.good s := by
  by_contra hn
  obtain ⟨s, hs⟩ := pcExists_safe_frame S.hC
  have hb : ¬ S.good s := fun hg => hn ⟨s, hs, hg⟩
  have ht := S.bad_opposite hn hb
  obtain ⟨r, x, hr⟩ := S.square_of_opposite_bad_edges s hb ht
  exact h ⟨S.square_parallelotope hr, S.square_rigidity hn hr⟩

private lemma PCScene.saving (S : PCScene E) (h : ¬ S.rigid) :
    ∃ (u : Plane) (w : E) (U : Set Plane),
      ‖u‖ = 1 ∧ IsOpen U ∧
      (∀ v ∈ U, v ∈ S.C → Illuminates S.K w (S.T v)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ u₁ u₂ : Plane,
        ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₁ - u‖ < δ ∧ ‖u₂ - (-u)‖ < δ ∧
        IlluminatesSet S.C ({u₁, u₂} : Finset Plane) (frontier S.C \ U) := by
  obtain ⟨s, hs, w, hw⟩ := S.exists_good_frame h
  let U := S.T ⁻¹' {z : E | Illuminates S.K w z}
  have hc : Continuous S.T := continuous_const.add S.D.continuous_of_finiteDimensional
  have ho : IsOpen U := (isOpen_illuminated_points S.K w).preimage hc
  have hU : ∀ v ∈ S.C, pcLow S.C s v → v ∈ U := hw
  exact ⟨pcUnit s.u, w, U, pcUnit_norm s.u_ne, ho, fun _ hv _ => hv,
    pcSmall_tilts S.hC hs ho hU⟩

end Scene

private lemma pcThree_lights {C : Set Plane} (hC : IsConvexBody C)
    (hp : ¬ IsParallelotope C) :
    ∃ u₁ u₂ u₃ : Plane, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
      IlluminatesSet C ({u₁, u₂, u₃} : Finset Plane) (frontier C) := by
  let S : PCScene Plane :=
    { C := C
      K := C
      D := LinearMap.id
      o := 0
      hC := hC
      hK := hC
      inj := fun _ _ h => h
      mem := by
        intro x hx
        simpa using hx }
  have hnr : ¬ S.rigid := fun hr => hp hr.1
  obtain ⟨s, hs, w, hw⟩ := S.exists_good_frame hnr
  have hserve : ∀ x ∈ C, pcLow C s x → Illuminates C w x := by
    intro x hx hl
    simpa [PCScene.T, S] using hw x hx hl
  obtain ⟨q, hq, hmin⟩ := hC.isCompact.exists_isMinOn hC.nonempty
    s.b.continuous_of_finiteDimensional.continuousOn
  have hwne := (hserve q hq (fun _ hy => hmin hy)).1
  let U := {x : Plane | Illuminates C w x}
  have ho : IsOpen U := isOpen_illuminated_points C w
  obtain ⟨u₁, u₂, h₁, h₂, _, _, hpair⟩ :=
    pcSmall_tilts hC hs ho hserve 1 one_pos
  refine ⟨pcUnit w, u₁, u₂, pcUnit_norm hwne, h₁, h₂, ?_⟩
  intro x hx
  by_cases h : x ∈ U
  · exact ⟨pcUnit w, Finset.mem_insert_self _ _, pcUnit_illuminates h⟩
  · obtain ⟨v, hv, hi⟩ := hpair x ⟨hx, h⟩
    exact ⟨v, Finset.mem_insert_of_mem hv, hi⟩

/-- **Lemma 2.1(c) / 10.1(c) (Levi planar illumination):** Every planar convex body `C ⊆ ℝ^2`
satisfies `I(C) ≤ 4`, with equality iff `C` is a parallelogram; if `C` is not a parallelogram,
three unit rays illuminate `∂C`. -/
theorem levi_planar_illumination {C : Set (Euc 2)} (hC : IsConvexBody C) :
    illuminationNumber C ≤ 4 ∧
    (illuminationNumber C = 4 ↔ IsParallelotope C) ∧
    (¬ IsParallelotope C →
      ∃ u₁ u₂ u₃ : Euc 2, ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
        IlluminatesSet C ({u₁, u₂, u₃} : Finset (Euc 2)) (frontier C)) := by
  have hthree := pcThree_lights hC
  by_cases hp : IsParallelotope C
  · have he : illuminationNumber C = 4 := by
      simpa using IsParallelotope.illuminationNumber (by decide : 1 ≤ 2) hp
    exact ⟨he.le, ⟨fun _ => hp, fun _ => he⟩, hthree⟩
  · obtain ⟨u₁, u₂, u₃, _, _, _, hU⟩ := hthree hp
    have hcard : ({u₁, u₂, u₃} : Finset (Euc 2)).card ≤ 3 := by
      calc
        _ ≤ ({u₂, u₃} : Finset (Euc 2)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u₃} : Finset (Euc 2)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ = 3 := by simp
    have hle : illuminationNumber C ≤ 3 :=
      (minLights_le_of_illuminatesSet hU).trans hcard
    exact ⟨by omega, ⟨fun h => by omega, fun h => (hp h).elim⟩, hthree⟩

private def pcPerp (x : Plane) : Plane := pcVec (-(x 1)) (x 0)

private lemma pcInner (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

private lemma pcPerp_inner (x : Plane) : inner ℝ x (pcPerp x) = 0 := by
  rw [pcInner]
  change x 0 * (-x 1) + x 1 * x 0 = 0
  ring

private lemma pcPerp_norm (x : Plane) : ‖pcPerp x‖ = ‖x‖ := by
  have h : ‖pcPerp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, pcInner, pcInner]
    change (-x 1) * (-x 1) + x 0 * x 0 = x 0 * x 0 + x 1 * x 1
    ring
  nlinarith [norm_nonneg x, norm_nonneg (pcPerp x)]

private def pcDot (x : Plane) : Plane →ₗ[ℝ] ℝ :=
  (innerSL ℝ x).toLinearMap

private lemma pcDot_apply (x y : Plane) : pcDot x y = inner ℝ x y := rfl

private def pcOrthogonalFrame (x : Plane) (hx : x ≠ 0) : PCFrame where
  a := (‖x‖ ^ 2)⁻¹ • pcDot x
  b := (‖x‖ ^ 2)⁻¹ • pcDot (pcPerp x)
  u := x
  v := pcPerp x
  au := by
    change (‖x‖ ^ 2)⁻¹ * inner ℝ x x = 1
    rw [real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  av := by
    change (‖x‖ ^ 2)⁻¹ * inner ℝ x (pcPerp x) = 0
    rw [pcPerp_inner, mul_zero]
  bu := by
    change (‖x‖ ^ 2)⁻¹ * inner ℝ (pcPerp x) x = 0
    rw [real_inner_comm, pcPerp_inner, mul_zero]
  bv := by
    change (‖x‖ ^ 2)⁻¹ * inner ℝ (pcPerp x) (pcPerp x) = 1
    rw [real_inner_self_eq_norm_sq, pcPerp_norm]
    exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))

set_option maxHeartbeats 800000 in
private lemma pcDiameter {C : Set Plane} (hC : IsConvexBody C) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ p ∈ C, ∀ q ∈ C, ‖p - q‖ ≤ ‖y - x‖ := by
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  have hne : unitVecDeg 0 ≠ 0 := by
    intro h
    have h' := unitVecDeg_norm 0
    simp [h] at h'
  obtain ⟨_, t, ht, hpt⟩ := illuminates_of_mem_interior hne hp
  have hpos : 0 < ‖(p + t • unitVecDeg 0) - p‖ := by
    rw [add_sub_cancel_left, norm_smul, unitVecDeg_norm, mul_one]
    exact norm_pos_iff.mpr ht.ne'
  have hc : Continuous (fun r : Plane × Plane => ‖r.1 - r.2‖) := by fun_prop
  obtain ⟨r, hr, hm⟩ := (hC.isCompact.prod hC.isCompact).exists_isMaxOn
    (hC.nonempty.prod hC.nonempty) hc.continuousOn
  have hmax : ∀ a ∈ C, ∀ b ∈ C, ‖a - b‖ ≤ ‖r.1 - r.2‖ := by
    intro a ha b hb
    have hmem : (a, b) ∈ C ×ˢ C := ⟨ha, hb⟩
    have hle := hm hmem
    exact hle
  refine ⟨r.2, hr.2, r.1, hr.1, ?_, hmax⟩
  intro h
  have hle := hmax _ (interior_subset hpt) _ (interior_subset hp)
  rw [h, sub_self, norm_zero] at hle
  exact (not_lt_of_ge hle) hpos

private lemma pcDiameter_projection {C : Set Plane} {x y : Plane}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hd : ∀ p ∈ C, ∀ q ∈ C, ‖p - q‖ ≤ ‖y - x‖)
    {z : Plane} (hz : z ∈ C) (hzx : z ≠ x) (hzy : z ≠ y) :
    let s := pcOrthogonalFrame (y - x) (sub_ne_zero.mpr hxy.symm)
    0 < s.a (z - x) ∧ s.a (z - x) < 1 := by
  let d := y - x
  let w := z - x
  have hd₀ : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hw₀ : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx))
  have hwd : 0 < ‖d - w‖ ^ 2 := by
    have he : d - w = y - z := by unfold d w; abel
    rw [he]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzy.symm))
  have h₁ : ‖w‖ ^ 2 ≤ ‖d‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hd z hz x hx) 2
  have h₂ : ‖d - w‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    have he : d - w = y - z := by unfold d w; abel
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (hd y hy z hz) 2
  have he := norm_sub_sq_real d w
  have hi : 0 < inner ℝ d w := by linarith
  have hi' : inner ℝ d w < ‖d‖ ^ 2 := by linarith
  change 0 < (‖d‖ ^ 2)⁻¹ * inner ℝ d w ∧ (‖d‖ ^ 2)⁻¹ * inner ℝ d w < 1
  rw [← div_eq_inv_mul]
  exact ⟨div_pos hi hd₀, (div_lt_one hd₀).mpr hi'⟩

private lemma pcVertical_lights {C : Set Plane} (hC : IsConvexBody C)
    {s : PCFrame} {x z : Plane} (hx : x ∈ C) (hy : x + s.u ∈ C)
    (hz : z ∈ frontier C) (ha : 0 < s.a (z - x)) (ha' : s.a (z - x) < 1)
    (hb : s.b (z - x) ≠ 0) :
    Illuminates C s.v z ∨ Illuminates C (-s.v) z := by
  have hstrict (N : Plane →ₗ[ℝ] ℝ) (hN : IsOutwardNormal C z N) :
      0 < s.b (z - x) * N s.v := by
    have h₁ : 0 ≤ N (z - x) := by
      rw [map_sub]
      exact sub_nonneg.mpr (hN.2.2 x hx)
    have h₂ : N s.u ≤ N (z - x) := by
      rw [map_sub]
      have h := hN.2.2 _ hy
      rw [map_add] at h
      linarith
    rw [s.eval N (z - x)] at h₁ h₂
    by_contra! h
    have hnu : N s.u = 0 := by
      rcases lt_trichotomy (N s.u) 0 with h₃ | h₃ | h₃
      · nlinarith [mul_neg_of_pos_of_neg ha h₃]
      · exact h₃
      · nlinarith [mul_pos (sub_pos.mpr ha') h₃]
    have hnv : N s.v = 0 := by
      rw [hnu, mul_zero, zero_add] at h₁
      exact (mul_eq_zero.mp (le_antisymm h h₁)).resolve_left hb
    exact (pcNonzero_eval s hN.2.1).elim (fun h => h hnu) (fun h => h hnv)
  rcases lt_or_gt_of_ne hb with hb' | hb'
  · left
    apply (illuminates_iff_forall_outwardNormal_neg hC hz s.v_ne).2
    intro N hN
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hb'.le h)) (hstrict N hN)
  · right
    apply (illuminates_iff_forall_outwardNormal_neg hC hz (neg_ne_zero.mpr s.v_ne)).2
    intro N hN
    rw [map_neg, neg_neg_iff_pos]
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb'.le h)) (hstrict N hN)

private lemma pcCross_from_diameter {C : Set Plane} (hC : IsConvexBody C)
    {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hd : ∀ p ∈ C, ∀ q ∈ C, ‖p - q‖ ≤ ‖y - x‖)
    {u w : Plane} (hu : Illuminates C u x) (hw : Illuminates C w y) :
    IlluminatesSet C
      ({u, pcUnit (pcPerp (y - x)), w, -pcUnit (pcPerp (y - x))} : Finset Plane)
      (frontier C) := by
  let s := pcOrthogonalFrame (y - x) (sub_ne_zero.mpr hxy.symm)
  intro z hz
  by_cases hzx : z = x
  · subst z
    exact ⟨u, by simp, hu⟩
  by_cases hzy : z = y
  · subst z
    exact ⟨w, by simp, hw⟩
  obtain ⟨ha, ha'⟩ := pcDiameter_projection hx hy hxy hd (hC.frontier_subset hz) hzx hzy
  change 0 < s.a (z - x) at ha
  change s.a (z - x) < 1 at ha'
  by_cases hb : s.b (z - x) = 0
  · have he := s.expand (z - x)
    rw [hb, zero_smul, add_zero] at he
    have hz' : z = x + s.a (z - x) • (y - x) := by
      change z = x + s.a (z - x) • s.u
      rw [← he]
      abel
    refine ⟨u, by simp, ?_⟩
    have hi := pcIlluminate_segment_left hC hx hy hu ha.le ha'
    exact hz'.symm ▸ hi
  · have hy' : x + s.u ∈ C := by
      change x + (y - x) ∈ C
      simpa using hy
    rcases pcVertical_lights hC hx hy' hz ha ha' hb with h | h
    · exact ⟨pcUnit (pcPerp (y - x)), by simp, pcUnit_illuminates h⟩
    · refine ⟨-pcUnit (pcPerp (y - x)), by simp, ?_⟩
      rw [← pcUnit_neg]
      exact pcUnit_illuminates h

private lemma pcUnitVec_continuous : Continuous unitVecDeg := by
  have he : unitVecDeg = fun θ : ℝ =>
      Real.cos (degToRad θ) • pcVec 1 0 + Real.sin (degToRad θ) • pcVec 0 1 := by
    funext θ
    ext i
    fin_cases i <;> simp [unitVecDeg, pcVec]
  rw [he]
  unfold degToRad
  fun_prop

private lemma pcUnitVec_neg (θ : ℝ) : unitVecDeg (θ + 180) = -unitVecDeg θ := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]

private lemma pcUnitVec_perp (θ : ℝ) : unitVecDeg (θ + 90) = pcPerp (unitVecDeg θ) := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, pcPerp, pcVec, degToRad_add, degToRad_90,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma pcPerp_unit (x : Plane) : pcPerp (pcUnit x) = pcUnit (pcPerp x) := by
  unfold pcUnit
  rw [pcPerp_norm]
  ext i
  fin_cases i <;> simp [pcPerp, pcVec]

private lemma pcNear_endpoint_angle {C : Set Plane} (hC : IsConvexBody C)
    {x y : Plane} (hy : y ∈ C) (hxy : x ≠ y)
    {θ : ℝ} (hθ : pcUnit (y - x) = unitVecDeg θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ, |φ - θ| < ε ∧ Illuminates C (unitVecDeg φ) x := by
  let α := min ε 180
  have hα : 0 < α := lt_min hε (by norm_num)
  have hα₁ : α ≤ ε := min_le_left _ _
  have hα₂ : α ≤ 180 := min_le_right _ _
  have hrad : 0 < degToRad (α / 2) := by
    unfold degToRad
    positivity
  have hrad' : degToRad (α / 2) ≤ Real.pi := by
    unfold degToRad
    have hp := Real.pi_pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hα₂) hp.le]
  have hcos : Real.cos (degToRad (α / 2)) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hrad' hrad
    simpa using h
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hc : ContinuousAt (fun p : Plane => inner ℝ (pcUnit (p - x)) (unitVecDeg θ)) y := by
    have hsub : ContinuousAt (fun p : Plane => p - x) y :=
      continuousAt_id.sub continuousAt_const
    have hu : ContinuousAt (fun p : Plane => pcUnit (p - x)) y :=
      (pcUnit_continuousAt hne).tendsto.comp hsub.tendsto
    exact hu.inner continuousAt_const
  have he : inner ℝ (pcUnit (y - x)) (unitVecDeg θ) = 1 := by
    rw [hθ, real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
  have h₁ : ∀ᶠ p : Plane in 𝓝 y,
      Real.cos (degToRad (α / 2)) < inner ℝ (pcUnit (p - x)) (unitVecDeg θ) := by
    apply hc.eventually
    apply isOpen_Ioi.mem_nhds
    change Real.cos (degToRad (α / 2)) < inner ℝ (pcUnit (y - x)) (unitVecDeg θ)
    rw [he]
    exact hcos
  have h₂ : ∀ᶠ p : Plane in 𝓝 y, p ≠ x :=
    isClosed_singleton.isOpen_compl.mem_nhds hxy.symm
  have hcl : y ∈ closure (interior C) := by
    rw [hC.closure_interior_eq]
    exact hy
  obtain ⟨p, hp, hpc, hpx⟩ :=
    (mem_closure_iff_frequently.mp hcl).and_eventually (h₁.and h₂) |>.exists
  have hpne : p - x ≠ 0 := sub_ne_zero.mpr hpx
  have hcap : pcUnit (p - x) ∈ closedArcDeg (θ - α / 2) α := by
    rw [closedArcDeg_eq_inner_cap θ α hα.le (by linarith)]
    exact ⟨pcUnit_norm hpne, hpc.le⟩
  obtain ⟨φ, hφ, heφ⟩ := hcap
  refine ⟨φ, abs_lt.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
  rw [← heφ]
  exact pcUnit_illuminates ⟨hpne, 1, one_pos, by simpa using hp⟩

private lemma pcCross_angles {C : Set Plane} (hC : IsConvexBody C) :
    ∃ θ : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ φ : Fin 4 → ℝ,
        (∀ k : Fin 4, |φ k - (θ + 90 * (k : ℝ))| < ε) ∧
        IlluminatesSet C (Finset.univ.image fun k => unitVecDeg (φ k)) (frontier C) := by
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := pcDiameter hC
  obtain ⟨θ, _, hθ⟩ := exists_angle_unitVecDeg
    (pcUnit_norm (sub_ne_zero.mpr hxy.symm))
  refine ⟨θ, ?_⟩
  intro ε hε
  have hθ' : pcUnit (x - y) = unitVecDeg (θ + 180) := by
    rw [← neg_sub y x, pcUnit_neg, hθ, pcUnitVec_neg]
  obtain ⟨a, ha, hia⟩ := pcNear_endpoint_angle hC hy hxy hθ hε
  obtain ⟨b, hb, hib⟩ := pcNear_endpoint_angle hC hx hxy.symm hθ' hε
  let φ : Fin 4 → ℝ := ![a, θ + 90, b, θ + 270]
  have h₁ : unitVecDeg (θ + 90) = pcUnit (pcPerp (y - x)) := by
    rw [pcUnitVec_perp, ← hθ, pcPerp_unit]
  have h₃ : unitVecDeg (θ + 270) = -pcUnit (pcPerp (y - x)) := by
    rw [show θ + 270 = θ + 90 + 180 by ring, pcUnitVec_neg, h₁]
  refine ⟨φ, ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [φ] using ha
    · norm_num [φ]
      exact hε
    · norm_num [φ]
      exact hb
    · norm_num [φ]
      exact hε
  · have hL := pcCross_from_diameter hC hx hy hxy hd hia hib
    intro z hz
    obtain ⟨v, hv, hi⟩ := hL z hz
    refine ⟨v, Finset.mem_image.mpr ?_, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact ⟨0, Finset.mem_univ _, h.symm⟩
    · exact ⟨1, Finset.mem_univ _, h₁.trans h.symm⟩
    · exact ⟨2, Finset.mem_univ _, h.symm⟩
    · exact ⟨3, Finset.mem_univ _, h₃.trans h.symm⟩

private lemma pcFinite_radius {ι : Type*} (F : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ F, δ ≤ r i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨δ, hδ, hF⟩ := ih
    refine ⟨min δ (r i), lt_min hδ (hr i), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hF j h)

private lemma pcCross_stable {C : Set Plane} (hC : IsConvexBody C)
    (φ : Fin 4 → ℝ)
    (hφ : IlluminatesSet C (Finset.univ.image fun k => unitVecDeg (φ k)) (frontier C)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : Fin 4 → ℝ, (∀ k : Fin 4, |ψ k - φ k| < δ) →
      IlluminatesSet C (Finset.univ.image fun k => unitVecDeg (ψ k)) (frontier C) := by
  let X := ↥(frontier C)
  have hex (x : X) : ∃ k : Fin 4, Illuminates C (unitVecDeg (φ k)) x.1 := by
    obtain ⟨u, hu, hi⟩ := hφ x.1 x.2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨k, hi⟩
  choose k hk using hex
  let W := {p : ℝ × Plane | Illuminates C (unitVecDeg p.1) p.2}
  have hW : IsOpen W :=
    (isOpen_illuminates_prod C).preimage
      ((pcUnitVec_continuous.comp continuous_fst).prodMk continuous_snd)
  have hexr (x : X) : ∃ r : ℝ, 0 < r ∧
      Metric.ball (φ (k x), x.1) r ⊆ W :=
    Metric.isOpen_iff.mp hW _ (hk x)
  choose r hr hball using hexr
  have hcompact : IsCompact (frontier C) :=
    hC.isCompact.of_isClosed_subset isClosed_frontier hC.frontier_subset
  have hcover : frontier C ⊆ ⋃ x : X, Metric.ball x.1 (r x) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr _)⟩
  obtain ⟨F, hF⟩ := hcompact.elim_finite_subcover
    (fun x : X => Metric.ball x.1 (r x)) (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨δ, hδ, hδr⟩ := pcFinite_radius F r hr
  refine ⟨δ, hδ, ?_⟩
  intro ψ hψ z hz
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hF hz)
  obtain ⟨hxF, hxz⟩ := Set.mem_iUnion.mp hx
  have hdist : dist (ψ (k x)) (φ (k x)) < r x := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (hψ _) (hδr x hxF)
  have hp : (ψ (k x), z) ∈ Metric.ball (φ (k x), x.1) (r x) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hdist (Metric.mem_ball.mp hxz)
  exact ⟨_, Finset.mem_image.mpr ⟨k x, Finset.mem_univ _, rfl⟩, hball x hp⟩

/-- **Lemma 2.1(c) / 10.1(c) (Orthogonal cross perturbation):** Every planar convex body `C ⊆ ℝ^2`
admits an angle `θ` such that for every `ε > 0`, there exist angles `θ₀, θ₁, θ₂, θ₃` with
`|θ_k - (θ + 90 * k)| < ε` and `δ > 0` such that any independent `δ`-perturbations of the four
unit vectors `unitVecDeg (θ_k)` illuminate `∂C`. In particular, `C` admits antipodally-paired or
arbitrary four-ray illuminating lists with circular gap arbitrarily close to `90`. -/
theorem planar_orthogonal_cross {C : Set (Euc 2)} (hC : IsConvexBody C) :
    ∃ θ : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ (φ : Fin 4 → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ k : Fin 4, |φ k - (θ + 90 * (k : ℝ))| < ε) ∧
        ∀ ψ : Fin 4 → ℝ, (∀ k : Fin 4, |ψ k - φ k| < δ) →
          IlluminatesSet C (Finset.univ.image fun k => unitVecDeg (ψ k)) (frontier C) := by
  obtain ⟨θ, hθ⟩ := pcCross_angles hC
  refine ⟨θ, ?_⟩
  intro ε hε
  obtain ⟨φ, hφ, hL⟩ := hθ ε hε
  obtain ⟨δ, hδ, hs⟩ := pcCross_stable hC φ hL
  exact ⟨φ, δ, hδ, hφ, hs⟩

private def pcFiberMap {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker π) : Plane →ₗ[ℝ] Euc (n + 2) :=
  (LinearMap.ker π).subtype.comp ι.toLinearEquiv.toLinearMap

private lemma pcFiberMap_injective {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker π) :
    Function.Injective (pcFiberMap π ι) := by
  intro x y h
  apply ι.injective
  exact Subtype.ext h

private lemma pcFiber_image {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p) :
    (fun v : Plane => z₀ + pcFiberMap π ι v) '' (ι ⁻¹' fiberInKer π K z₀) =
      fiber π K p := by
  have hπz : π z₀ = p := hz₀.2
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hv, ?_⟩
    change π (z₀ + (ι v : Euc (n + 2))) = p
    have hker : π (ι v : Euc (n + 2)) = 0 := (ι v).property
    rw [map_add, hπz, hker, add_zero]
  · intro hz
    have hπ' : π z = p := hz.2
    let w : LinearMap.ker π :=
      ⟨z - z₀, by
        change π (z - z₀) = 0
        rw [map_sub, hπ', hπz, sub_self]⟩
    refine ⟨ι.symm w, ?_, ?_⟩
    · change z₀ + (ι (ι.symm w) : Euc (n + 2)) ∈ K
      rw [ι.apply_symm_apply]
      change z₀ + (z - z₀) ∈ K
      simpa using hz.1
    · change z₀ + (ι (ι.symm w) : Euc (n + 2)) = z
      rw [ι.apply_symm_apply]
      change z₀ + (z - z₀) = z
      abel

/-- **Lemma 2.1(c) (Antipodal-pair saving for planar vertex fibers):** If `K ⊆ ℝ^{n+2}` projects
onto an `n`-polytope `B` along `E ≅ ℝ^2` (`ι : ℝ^2 ≃ₗᵢ ker π`), and `p ∈ vertSet B` has a full
planar fiber `K_p` that is NOT a parallelogram whose four vertices are pairwise incompatible in `K`,
then there exist a unit vector `u ∈ ℝ^2`, a fixed ambient direction `w₀ ∈ ℝ^{n+2}`, and an open
subset `U₀ ⊆ Euc 2` such that `w₀` illuminates every `z ∈ fiber π K p` corresponding to `U₀` in
`K`, and for every `δ > 0` there exist two unit vectors `u₁, u₂ ∈ ℝ^2` within `δ` of `+u, -u`
respectively whose images relatively illuminate `(ι ⁻¹' fiberInKer π K z₀) \ U₀`. -/
theorem planar_antipodal_pair_saving {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ : Euc (n + 2)} (hz₀ : z₀ ∈ fiber π K p)
    (hfull : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    (hnotsq : ¬ (IsParallelotope (ι ⁻¹' fiberInKer π K z₀) ∧
      ∀ x ∈ vertSet (fiber π K p), ∀ y ∈ vertSet (fiber π K p), x ≠ y → ¬ AreCompatible K x y)) :
    ∃ (u : Euc 2) (w₀ : Euc (n + 2)) (U₀ : Set (Euc 2)),
      ‖u‖ = 1 ∧ IsOpen U₀ ∧
      (∀ v ∈ U₀, v ∈ ι ⁻¹' fiberInKer π K z₀ → Illuminates K w₀ (z₀ + (ι v : Euc (n + 2)))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ u₁ u₂ : Euc 2,
        ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₁ - u‖ < δ ∧ ‖u₂ - (-u)‖ < δ ∧
        IlluminatesSet (ι ⁻¹' fiberInKer π K z₀) ({u₁, u₂} : Finset (Euc 2))
          (frontier (ι ⁻¹' fiberInKer π K z₀) \ U₀) := by
  let S : PCScene (Euc (n + 2)) :=
    { C := ι ⁻¹' fiberInKer π K z₀
      K := K
      D := pcFiberMap π ι
      o := z₀
      hC := hfull
      hK := hK
      inj := pcFiberMap_injective π ι
      mem := fun _ hx => hx }
  have him : S.T '' S.C = fiber π K p := pcFiber_image π ι hz₀
  have hnr : ¬ S.rigid := by
    intro hr
    apply hnotsq
    refine ⟨hr.1, ?_⟩
    rw [← him]
    exact hr.2
  exact S.saving hnr

end

end HadwigerChromatic
