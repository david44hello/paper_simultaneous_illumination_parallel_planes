-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The finite-face lemmas are also used by the line projection argument.

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.FiberTilt
public import Mathlib.Analysis.Normed.Operator.Banach

set_option maxSynthPendingDepth 3

/-!
# Vertex Fiber Normal Limit and Inward Tilt Illumination Criterion

Proves Lemma 2.3(a)–(b) and Lemma 10.3(a)–(b):
- `fiber_normal_limit`: vertex fiber continuity (`z_j → z ∈ K_q`, `a_j ∈ restrictedNormals π K z_j`,
  `a_j → a` ⇒ `a` is an outward supporting normal to `K_q` at `z` in `ker π`).
- `inward_tilt_limit_test`: sequential inward-tilt limit test (Lemma 10.3(b) first half).
- `inward_tilt_relative_fiber`: relative fiber tilt for vertex fibers of arbitrary dimension
  (Lemma 10.3(b) second half).
- `exists_vertex_inward_lift`, `exists_edge_in_minExposedFace`, and
  `inward_tilt_global_matching`: unified global inward-tilt illumination theorem with optional
  fixed lights and compatible matchings.
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace BigOperators Classical

@[expose] public section

namespace HadwigerChromatic

/-! ## Auxiliary helpers -/

private lemma convexHull_insert_eq_join {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : E) {C : Set E} (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) :
    convexHull ℝ (insert q C) =
      {x : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ C, x = (1 - t) • q + t • y} := by
  let T : Set E := {x : E | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ C, x = (1 - t) • q + t • y}
  have hT_conv : Convex ℝ T := by
    rintro x₁ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ x₂ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ α β hα hβ hαβ
    let t : ℝ := α * t₁ + β * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg hα ht₁.1) (mul_nonneg hβ ht₂.1)
    have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
    by_cases ht_eq : t = 0
    · obtain ⟨y₀, hy₀⟩ := hC_ne
      have h1 : α * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
      have h2 : β * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀, ?_⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      have hsub1 : α * (1 - t₁) = α := by linarith
      have hsub2 : β * (1 - t₂) = β := by linarith
      calc α • ((1 - t₁) • q + t₁ • y₁) + β • ((1 - t₂) • q + t₂ • y₂)
          = (α * (1 - t₁)) • q + (α * t₁) • y₁ + ((β * (1 - t₂)) • q + (β * t₂) • y₂) := by
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        _ = α • q + β • q := by rw [hsub1, hsub2, h1, h2, zero_smul, zero_smul, add_zero, add_zero]
        _ = q := by rw [← add_smul, hαβ, one_smul]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      let y : E := (α * t₁ / t) • y₁ + (β * t₂ / t) • y₂
      have hyC : y ∈ C := hC_conv hy₁ hy₂
        (div_nonneg (mul_nonneg hα ht₁.1) ht_pos.le)
        (div_nonneg (mul_nonneg hβ ht₂.1) ht_pos.le)
        (by rw [← add_div]; exact div_self ht_pos.ne')
      refine ⟨t, ⟨ht0, ht1⟩, y, hyC, ?_⟩
      dsimp [y]
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        smul_smul, smul_smul, mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne']
      have hq : α * (1 - t₁) + β * (1 - t₂) = 1 - t := by dsimp [t]; linarith
      rw [← hq, add_smul]
      abel
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ hT_conv
    rintro x (rfl | hxC)
    · obtain ⟨y₀, hy₀⟩ := hC_ne
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀, by simp⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, x, hxC, by simp⟩
  · rintro x ⟨t, ht, y, hyC, rfl⟩
    exact (convex_convexHull ℝ _ )
      (subset_convexHull ℝ _ (Set.mem_insert q C))
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem q hyC))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)

private lemma exists_rightInverse_of_surjective_linear {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π) :
    ∃ σ : Euc n →ₗ[ℝ] Euc (n + r), ∀ y : Euc n, π (σ y) = y := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ)
  exact ⟨σ, fun y => congrArg (fun f : Euc n →ₗ[ℝ] Euc n => f y) hσ⟩

private lemma interior_image_of_surjective_linear {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + r))} {y : Euc (n + r)} (hy : y ∈ interior K) :
    π y ∈ interior (π '' K) := by
  have hopen : IsOpenMap π :=
    ContinuousLinearMap.isOpenMap (LinearMap.toContinuousLinearMap π) hπ
  exact interior_maximal (Set.image_mono interior_subset) (hopen _ isOpen_interior) ⟨y, hy, rfl⟩

private lemma not_isOutwardNormal_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {x : E} (hx : x ∈ interior K) {N : E →ₗ[ℝ] ℝ}
    (hN : IsOutwardNormal K x N) : False := by
  obtain ⟨_, hNne, hNmax⟩ := hN
  obtain ⟨w, hw⟩ : ∃ w : E, N w ≠ 0 := by
    by_contra h; push Not at h
    exact hNne (LinearMap.ext fun y => by simp [h y])
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let w' : E := if 0 < N w then w else -w
  have hw'_pos : 0 < N w' := by
    dsimp [w']; split_ifs with h
    · exact h
    · rw [map_neg]; push Not at h; exact neg_pos.mpr (lt_of_le_of_ne h hw)
  have hw'_ne : w' ≠ 0 := fun h0 => by rw [h0, map_zero] at hw'_pos; linarith
  let t : ℝ := r / (2 * ‖w'‖)
  have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw'_ne))
  have hmem : x + t • w' ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖w'‖ = r / 2 := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hw'_ne]
    rw [this]; exact half_lt_self hr
  have hle := hNmax _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hle
  have : 0 < t * N w' := mul_pos ht hw'_pos
  linarith

/-! ## Theorem 1: Vertex Fiber Normal Limit -/

/-- **Lemma 2.3(a) / 10.3(a) (Vertex fiber normal limit):** If `K ⊆ ℝ^{n+r}` projects onto an
`n`-polytope `B = π(K)`, `q ∈ vertSet B`, `z_j ∈ frontier K` converges to `z ∈ fiber π K q`, and
`a_j ∈ restrictedNormals π K (z_j)` converges to `a`, then `a` is an outward supporting normal of
`fiber π K q` at `z` within `ker π`. -/
theorem fiber_normal_limit {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    (hB_poly : IsPolytope (π '' K))
    {q : Euc n} (hq : q ∈ vertSet (π '' K))
    {z : ℕ → Euc (n + r)} {z_lim : Euc (n + r)}
    (hz_fr : ∀ j, z j ∈ frontier K) (hz_tend : Tendsto z atTop (𝓝 z_lim))
    (hz_fib : z_lim ∈ fiber π K q)
    {a : ℕ → LinearMap.ker π} {a_lim : LinearMap.ker π}
    (ha_mem : ∀ j, a j ∈ restrictedNormals π K (z j))
    (ha_tend : Tendsto a atTop (𝓝 a_lim)) :
    ‖a_lim‖ = 1 ∧ ∀ w ∈ fiber π K q, inner ℝ (a_lim : Euc (n + r)) (w - z_lim) ≤ 0 := by
  have hnorm_lim : ‖a_lim‖ = 1 := by
    have ht : Tendsto (fun j => ‖a j‖) atTop (𝓝 ‖a_lim‖) := ha_tend.norm
    have hconst : (fun j => ‖a j‖) = fun _ => (1 : ℝ) := funext fun j => (ha_mem j).1
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hnorm_lim, fun w hw => ?_⟩
  obtain ⟨S, hS⟩ := hB_poly
  have hq_ext : q ∈ (convexHull ℝ (S : Set (Euc n))).extremePoints ℝ := hS ▸ hq
  have hqS : q ∈ S := extremePoints_convexHull_subset hq_ext
  by_cases herase : (S.erase q).Nonempty
  · let C : Set (Euc n) := convexHull ℝ ((S.erase q : Finset (Euc n)) : Set (Euc n))
    have hC_ne : C.Nonempty := by
      obtain ⟨s, hs⟩ := herase
      exact ⟨s, subset_convexHull ℝ _ (Finset.mem_coe.mpr hs)⟩
    have hC_conv : Convex ℝ C := convex_convexHull ℝ _
    have hC_comp : IsCompact C := (S.erase q).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hq_not_C : q ∉ C := by
      rw [(convex_convexHull ℝ (S : Set (Euc n))).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at hq_ext
      intro hqC
      apply hq_ext.2
      refine convexHull_mono (fun y hy => ?_) hqC
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hy.2), hy.1⟩
    obtain ⟨f, u, hf_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hC_conv hC_comp.isClosed hq_not_C
    have hS_eq : convexHull ℝ (S : Set (Euc n)) = convexHull ℝ (insert q C) := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro s hs
        by_cases hsq : s = q
        · rw [hsq]; exact subset_convexHull ℝ _ (Set.mem_insert q C)
        · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem q
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hsq, hs⟩))))
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro x (rfl | hxC)
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hqS)
        · exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset q S)) hxC
    have hB_join : π '' K =
        {x : Euc n | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ C, x = (1 - t) • q + t • y} := by
      rw [hS, hS_eq, convexHull_insert_eq_join q hC_conv hC_ne]
    have hdecomp : ∀ j, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ yLift ∈ K,
        π yLift ∈ C ∧ π (z j) = (1 - t) • q + t • π yLift := by
      intro j
      have hmem : π (z j) ∈ π '' K := ⟨z j, hK.frontier_subset (hz_fr j), rfl⟩
      rw [hB_join] at hmem
      obtain ⟨t, ht, y, hyC, hxy⟩ := hmem
      have hyB : y ∈ π '' K := by
        rw [hS]
        exact convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset q S)) hyC
      obtain ⟨yLift, hyLiftK, hyLiftπ⟩ := hyB
      exact ⟨t, ht, yLift, hyLiftK, hyLiftπ.symm ▸ hyC, hyLiftπ.symm ▸ hxy⟩
    choose t ht yLift hyLiftK hyLiftC hπz using hdecomp
    have ht_tend : Tendsto t atTop (𝓝 0) := by
      have hπ_cont : Continuous π := π.continuous_of_finiteDimensional
      have hπ_lim : Tendsto (fun j => π (z j)) atTop (𝓝 q) := by
        have h1 := (hπ_cont.tendsto z_lim).comp hz_tend
        have h2 : π z_lim = q := hz_fib.2
        rwa [h2] at h1
      have hf_lim : Tendsto (fun j => (f q - f (π (z j))) / (f q - u)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun j => f (π (z j))) atTop (𝓝 (f q)) := (f.continuous.tendsto q).comp hπ_lim
        have h2 : Tendsto (fun j => (f q - f (π (z j))) / (f q - u)) atTop
            (𝓝 ((f q - f q) / (f q - u))) :=
          (tendsto_const_nhds.sub h1).div_const (f q - u)
        simpa using h2
      refine squeeze_zero (fun j => (ht j).1) (fun j => ?_) hf_lim
      have hf_eq : f (π (z j)) = (1 - t j) * f q + t j * f (π (yLift j)) := by
        rw [hπz j, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hfy_le : f (π (yLift j)) ≤ u := (hf_lt _ (hyLiftC j)).le
      have hpos : 0 < f q - u := sub_pos.mpr hu_lt
      rw [le_div_iff₀ hpos]
      have hmul : t j * f (π (yLift j)) ≤ t j * u := mul_le_mul_of_nonneg_left hfy_le (ht j).1
      linarith
    let wseq : ℕ → Euc (n + r) := fun j => (1 - t j) • w + t j • yLift j
    have hwseq_K : ∀ j, wseq j ∈ K := fun j =>
      hK.convex hw.1 (hyLiftK j) (sub_nonneg.mpr (ht j).2) (ht j).1 (by ring)
    have hwseq_ker : ∀ j, wseq j - z j ∈ LinearMap.ker π := by
      intro j
      rw [LinearMap.mem_ker, map_sub, map_add, map_smul, map_smul, show π w = q from hw.2, hπz j]
      abel
    have hinner_le : ∀ j, inner ℝ (a j : Euc (n + r)) (wseq j - z j) ≤ 0 := by
      intro j
      obtain ⟨_, N, ⟨_, _, hNmax⟩, c, hcpos, hNker⟩ := ha_mem j
      let v : LinearMap.ker π := ⟨wseq j - z j, hwseq_ker j⟩
      have h1 : N (v : Euc (n + r)) ≤ 0 := by
        change N (wseq j - z j) ≤ 0
        rw [map_sub]; linarith [hNmax (wseq j) (hwseq_K j)]
      have h2 := hNker v
      have h3 : c * inner ℝ (a j) v ≤ 0 := h2 ▸ h1
      have h4 : inner ℝ (a j) v ≤ 0 := nonpos_of_mul_nonpos_right h3 hcpos
      simpa [v] using h4
    have hwseq_tend : Tendsto wseq atTop (𝓝 w) := by
      obtain ⟨M, hM⟩ := hK.isCompact.isBounded.subset_closedBall (0 : Euc (n + r))
      have hbound : ∀ j, ‖wseq j - w‖ ≤ t j * (M + ‖w‖) := by
        intro j
        have hsub : wseq j - w = t j • (yLift j - w) := by
          dsimp [wseq]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (ht j).1]
        have hyM : ‖yLift j‖ ≤ M := by simpa [Metric.mem_closedBall, dist_eq_norm] using hM (hyLiftK j)
        have htri : ‖yLift j - w‖ ≤ M + ‖w‖ := (norm_sub_le _ _).trans (by linarith)
        exact mul_le_mul_of_nonneg_left htri (ht j).1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun j => norm_nonneg _) hbound ?_
      simpa using ht_tend.mul_const (M + ‖w‖)
    have ha_coe_tend : Tendsto (fun j => (a j : Euc (n + r))) atTop (𝓝 (a_lim : Euc (n + r))) :=
      (continuous_subtype_val.tendsto a_lim).comp ha_tend
    have hprod_tend : Tendsto (fun j => inner ℝ (a j : Euc (n + r)) (wseq j - z j))
        atTop (𝓝 (inner ℝ (a_lim : Euc (n + r)) (w - z_lim))) :=
      ha_coe_tend.inner (hwseq_tend.sub hz_tend)
    exact le_of_tendsto hprod_tend (Eventually.of_forall hinner_le)
  · rw [Finset.not_nonempty_iff_eq_empty] at herase
    have hS_sing : S = {q} := by
      ext x; constructor
      · intro hx
        by_contra hxq
        rw [Finset.mem_singleton] at hxq
        have : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxq, hx⟩
        rw [herase] at this; exact Finset.notMem_empty x this
      · intro hx; rw [Finset.mem_singleton] at hx; exact hx ▸ hqS
    have hπz_eq : ∀ j, π (z j) = q := by
      intro j
      have hmem : π (z j) ∈ convexHull ℝ (S : Set (Euc n)) := hS ▸ ⟨z j, hK.frontier_subset (hz_fr j), rfl⟩
      rw [hS_sing, Finset.coe_singleton, convexHull_singleton] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hinner_le : ∀ j, inner ℝ (a j : Euc (n + r)) (w - z j) ≤ 0 := by
      intro j
      obtain ⟨_, N, ⟨_, _, hNmax⟩, c, hcpos, hNker⟩ := ha_mem j
      have hker : w - z j ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, show π w = q from hw.2, hπz_eq j, sub_self]
      let v : LinearMap.ker π := ⟨w - z j, hker⟩
      have h1 : N (v : Euc (n + r)) ≤ 0 := by
        change N (w - z j) ≤ 0; rw [map_sub]; linarith [hNmax w hw.1]
      have h3 : c * inner ℝ (a j) v ≤ 0 := (hNker v) ▸ h1
      simpa [v] using nonpos_of_mul_nonpos_right h3 hcpos
    have ha_coe_tend : Tendsto (fun j => (a j : Euc (n + r))) atTop (𝓝 (a_lim : Euc (n + r))) :=
      (continuous_subtype_val.tendsto a_lim).comp ha_tend
    exact le_of_tendsto (ha_coe_tend.inner (tendsto_const_nhds.sub hz_tend))
      (Eventually.of_forall hinner_le)

/-! ## Theorem 2: Sequential Tilt-Limit Test -/

/-- **Lemma 10.3(b) part 1 (Sequential tilt-limit test):** If `z_j ∈ frontier K` converges to
`z_lim ∈ frontier K`, `h` illuminates `π z_lim` in `B = π '' K` with lift `r_h` (`π r_h = h`),
unit kernel directions `d_j` satisfy `inner ℝ u (d_j) ≤ -c` for all `u ∈ restrictedNormals π K (z_j)`
(with `c > 0`), and `ε_j > 0`, `ε_j → 0`, then eventually `(d_j : Euc (n + r)) + ε_j • r_h`
illuminates `z_j` in `K`. -/
theorem inward_tilt_limit_test {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    (hπ : Function.Surjective π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    {z : ℕ → Euc (n + r)} {z_lim : Euc (n + r)}
    (hz_fr : ∀ j, z j ∈ frontier K) (hz_tend : Tendsto z atTop (𝓝 z_lim))
    {h : Euc n} (hh : Illuminates (π '' K) h (π z_lim))
    {r_h : Euc (n + r)} (hr_h : π r_h = h)
    {d : ℕ → LinearMap.ker π} (hd_norm : ∀ j, ‖d j‖ = 1)
    {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ᶠ j in atTop, ∀ u ∈ restrictedNormals π K (z j), inner ℝ u (d j) ≤ -c)
    {ε : ℕ → ℝ} (hε_pos : ∀ j, 0 < ε j) (hε_tend : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ j in atTop, Illuminates K ((d j : Euc (n + r)) + ε j • r_h) (z j) := by
  by_contra hnot
  have hfreq : ∃ᶠ j in atTop,
      ¬ Illuminates K ((d j : Euc (n + r)) + ε j • r_h) (z j) ∧
      (∀ u ∈ restrictedNormals π K (z j), inner ℝ u (d j) ≤ -c) ∧
      ε j * ‖r_h‖ < 1 / 2 := by
    have hev1 : ∀ᶠ j in atTop, ε j * ‖r_h‖ < 1 / 2 := by
      have ht : Tendsto (fun j => ε j * ‖r_h‖) atTop (𝓝 0) := by
        simpa using hε_tend.mul_const ‖r_h‖
      exact (isOpen_lt continuous_id continuous_const).mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        |> ht.eventually
    have hfreq0 : ∃ᶠ j in atTop, ¬ Illuminates K ((d j : Euc (n + r)) + ε j • r_h) (z j) :=
      Filter.not_eventually.mp hnot
    exact hfreq0.and_eventually (hmargin.and hev1)
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- For each `k`, produce a unit outward normal vector `g k` of `K` at `z (φ k)` with
  -- `0 ≤ inner ℝ (g k) (d (φ k) + ε (φ k) • r_h)`
  have hchoose_g : ∀ k, ∃ g : Euc (n + r), ‖g‖ = 1 ∧
      (∀ y ∈ K, inner ℝ g y ≤ inner ℝ g (z (φ k))) ∧
      0 ≤ inner ℝ g ((d (φ k) : Euc (n + r)) + ε (φ k) • r_h) := by
    intro k
    have hv_ne : (d (φ k) : Euc (n + r)) + ε (φ k) • r_h ≠ 0 := by
      intro h0
      have h1 : ‖(d (φ k) : Euc (n + r))‖ = ‖-(ε (φ k) • r_h)‖ := by
        rw [show (d (φ k) : Euc (n + r)) = -(ε (φ k) • r_h) by
          exact eq_neg_of_add_eq_zero_left h0]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (hε_pos _).le] at h1
      have hdn : ‖(d (φ k) : Euc (n + r))‖ = 1 := hd_norm (φ k)
      linarith [(hφ k).2.2]
    have hnot_all : ¬ ∀ N : Euc (n + r) →ₗ[ℝ] ℝ, IsOutwardNormal K (z (φ k)) N →
        N ((d (φ k) : Euc (n + r)) + ε (φ k) • r_h) < 0 := by
      rw [← illuminates_iff_forall_outwardNormal_neg hK (hz_fr (φ k)) hv_ne]
      exact (hφ k).1
    push Not at hnot_all
    obtain ⟨N, ⟨_, hNne, hNmax⟩, hNge⟩ := hnot_all
    let Ncont : Euc (n + r) →L[ℝ] ℝ := N.toContinuousLinearMap
    let g₀ : Euc (n + r) := (InnerProductSpace.toDual ℝ (Euc (n + r))).symm Ncont
    have hg₀_eq : ∀ x, inner ℝ g₀ x = N x := fun x => by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Euc (n + r)) (x := x) (y := Ncont)
      simp [g₀, Ncont]
    have hg₀_ne : g₀ ≠ 0 := by
      intro h0; apply hNne; ext x; rw [← hg₀_eq, h0, inner_zero_left]; rfl
    have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
    refine ⟨‖g₀‖⁻¹ • g₀, ?_, fun y hy => ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg₀_pos.ne']
    · rw [inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      exact mul_le_mul_of_nonneg_left (by rw [hg₀_eq, hg₀_eq]; exact hNmax y hy)
        (inv_nonneg.mpr hg₀_pos.le)
    · rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_nonneg (inv_nonneg.mpr hg₀_pos.le) (by rw [hg₀_eq]; exact hNge)
  choose g hg_norm hg_max hg_ge using hchoose_g
  -- Orthogonal projection of `g k` onto `ker π` via Riesz duality (continuous, zero extra imports!)
  let P_lin : Euc (n + r) →ₗ[ℝ] LinearMap.ker π :=
    { toFun := fun g =>
        (InnerProductSpace.toDual ℝ (LinearMap.ker π)).symm
          ((InnerProductSpace.toDual ℝ (Euc (n + r)) g).comp (LinearMap.ker π).subtypeL)
      map_add' := fun x y => by
        apply (InnerProductSpace.toDual ℝ (LinearMap.ker π)).injective
        ext v
        simp [InnerProductSpace.toDual_apply_apply, inner_add_left]
      map_smul' := fun r x => by
        apply (InnerProductSpace.toDual ℝ (LinearMap.ker π)).injective
        ext v
        simp [InnerProductSpace.toDual_apply_apply, inner_smul_left] }
  let P : Euc (n + r) →L[ℝ] LinearMap.ker π := P_lin.toContinuousLinearMap
  have hP_inner : ∀ (g : Euc (n + r)) (v : LinearMap.ker π),
      inner ℝ (P g) v = inner ℝ g (v : Euc (n + r)) := fun g v => by
    change inner ℝ ((InnerProductSpace.toDual ℝ (LinearMap.ker π)).symm
      ((InnerProductSpace.toDual ℝ (Euc (n + r)) g).comp (LinearMap.ker π).subtypeL)) v = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hker_bound : ∀ k, c * ‖P (g k)‖ ≤ ε (φ k) * ‖r_h‖ ∧ 0 ≤ inner ℝ (g k) r_h := by
    intro k
    have hinner_d : inner ℝ (g k) (d (φ k) : Euc (n + r)) ≤ -c * ‖P (g k)‖ := by
      rw [← hP_inner (g k) (d (φ k))]
      by_cases hp0 : P (g k) = 0
      · simp [hp0]
      · have hp_pos : 0 < ‖P (g k)‖ := norm_pos_iff.mpr hp0
        let u : LinearMap.ker π := ‖P (g k)‖⁻¹ • P (g k)
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp_pos.ne']
        have hu_mem : u ∈ restrictedNormals π K (z (φ k)) := by
          refine ⟨hu_norm, (InnerProductSpace.toDual ℝ (Euc (n + r)) (g k)).toLinearMap,
            ⟨hK.frontier_subset (hz_fr (φ k)), ?_, fun y hy => hg_max k y hy⟩,
            ‖P (g k)‖, hp_pos, fun v => ?_⟩
          · intro h0
            have := congrArg (fun f : Euc (n + r) →ₗ[ℝ] ℝ => f (g k)) h0
            simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
              real_inner_self_eq_norm_sq, hg_norm k, one_pow, LinearMap.zero_apply] at this
            norm_num at this
          · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply]
            change inner ℝ (g k) (v : Euc (n + r)) = ‖P (g k)‖ * inner ℝ u v
            rw [← hP_inner (g k) v]
            simp only [u, inner_smul_left, conj_trivial]
            field_simp [hp_pos.ne']
        have hle := (hφ k).2.1 u hu_mem
        have hscaled : inner ℝ (P (g k)) (d (φ k)) = ‖P (g k)‖ * inner ℝ u (d (φ k)) := by
          simp only [u, inner_smul_left, conj_trivial]
          field_simp [hp_pos.ne']
        rw [hscaled]
        nlinarith
    have hsplit : inner ℝ (g k) ((d (φ k) : Euc (n + r)) + ε (φ k) • r_h) =
        inner ℝ (g k) (d (φ k) : Euc (n + r)) + ε (φ k) * inner ℝ (g k) r_h := by
      rw [inner_add_right, inner_smul_right]
    have hge0 := hg_ge k
    rw [hsplit] at hge0
    have hrh_le : inner ℝ (g k) r_h ≤ ‖r_h‖ := by
      have := real_inner_le_norm (g k) r_h; rw [hg_norm k, one_mul] at this; exact this
    have hεk : 0 < ε (φ k) := hε_pos (φ k)
    constructor
    · nlinarith
    · have : 0 ≤ ε (φ k) * inner ℝ (g k) r_h := by
        have : 0 ≤ c * ‖P (g k)‖ := mul_nonneg hc.le (norm_nonneg _)
        linarith
      exact nonneg_of_mul_nonneg_right this hεk
  -- Extract convergent subsequence of `g k` on the unit sphere
  have hsphere_comp : IsCompact (Metric.sphere (0 : Euc (n + r)) 1) := isCompact_sphere _ _
  have hg_mem : ∀ k, g k ∈ Metric.sphere (0 : Euc (n + r)) 1 := fun k => by
    simp [Metric.mem_sphere, dist_eq_norm, hg_norm k]
  obtain ⟨g_lim, hg_lim_sph, ψ, hψ_mono, hg_tend⟩ := hsphere_comp.tendsto_subseq hg_mem
  have hg_lim_norm : ‖g_lim‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hg_lim_sph
  -- `P g_lim = 0`, so `g_lim ⊥ ker π`
  have hP_zero : P g_lim = 0 := by
    have hP_tend : Tendsto (fun m => ‖P (g (ψ m))‖) atTop (𝓝 ‖P g_lim‖) :=
      ((P.continuous.tendsto g_lim).comp hg_tend).norm
    have hP_to0 : Tendsto (fun m => ‖P (g (ψ m))‖) atTop (𝓝 0) := by
      have hε_sub : Tendsto (fun m => ε (φ (ψ m)) * ‖r_h‖ / c) atTop (𝓝 0) := by
        have h1 := hε_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
        simpa using (h1.mul_const ‖r_h‖).div_const c
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hε_sub
      rw [le_div_iff₀ hc]
      linarith [(hker_bound (ψ m)).1]
    exact norm_eq_zero.mp (tendsto_nhds_unique hP_tend hP_to0)
  have hg_ker0 : ∀ v ∈ LinearMap.ker π, inner ℝ g_lim v = 0 := by
    intro v hv
    rw [← hP_inner g_lim ⟨v, hv⟩, hP_zero, inner_zero_left]
  -- `g_lim` is an outward normal to `K` at `z_lim`
  have hg_lim_max : ∀ y ∈ K, inner ℝ g_lim y ≤ inner ℝ g_lim z_lim := by
    intro y hy
    have hsub_z : Tendsto (fun m => z (φ (ψ m))) atTop (𝓝 z_lim) :=
      hz_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto (hg_tend.inner tendsto_const_nhds)
      (hg_tend.inner hsub_z) (Eventually.of_forall fun m => hg_max (ψ m) y hy)
  have hg_lim_rh : 0 ≤ inner ℝ g_lim r_h :=
    ge_of_tendsto (hg_tend.inner tendsto_const_nhds)
      (Eventually.of_forall fun m => (hker_bound (ψ m)).2)
  -- Descend `g_lim` to a nonzero outward normal `Nbar` of `B = π '' K` at `π z_lim`
  obtain ⟨σ, hσ⟩ := exists_rightInverse_of_surjective_linear π hπ
  let Nbar : Euc n →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (Euc (n + r)) g_lim).toLinearMap.comp σ
  have hNbar_pi : ∀ x : Euc (n + r), Nbar (π x) = inner ℝ g_lim x := by
    intro x
    change inner ℝ g_lim (σ (π x)) = inner ℝ g_lim x
    have hker : σ (π x) - x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
    have h0 := hg_ker0 _ hker
    rw [inner_sub_right] at h0
    linarith
  have hNbar_out : IsOutwardNormal (π '' K) (π z_lim) Nbar := by
    have hz_K : z_lim ∈ K := hK.isClosed.mem_of_tendsto hz_tend
      (Eventually.of_forall fun j => hK.frontier_subset (hz_fr j))
    refine ⟨⟨z_lim, hz_K, rfl⟩, ?_, ?_⟩
    · intro h0
      have h1 : Nbar (π g_lim) = 0 := congrArg (fun f : Euc n →ₗ[ℝ] ℝ => f (π g_lim)) h0
      rw [hNbar_pi, real_inner_self_eq_norm_sq, hg_lim_norm, one_pow] at h1
      norm_num at h1
    · rintro _ ⟨y, hyK, rfl⟩
      rw [hNbar_pi, hNbar_pi]
      exact hg_lim_max y hyK
  have hB_body : IsConvexBody (π '' K) :=
    ⟨hK.convex.linear_image π, hK.isCompact.image π.continuous_of_finiteDimensional,
      let ⟨y, hy⟩ := hK.interior_nonempty; ⟨π y, interior_image_of_surjective_linear π hπ hy⟩⟩
  by_cases hint : π z_lim ∈ interior (π '' K)
  · exact not_isOutwardNormal_of_mem_interior hint hNbar_out
  · have hfr : π z_lim ∈ frontier (π '' K) := by
      rw [hB_body.frontier_eq_sdiff]; exact ⟨hNbar_out.1, hint⟩
    have hlt := (illuminates_iff_forall_outwardNormal_neg hB_body hfr hh.1).mp hh Nbar hNbar_out
    rw [← hr_h, hNbar_pi] at hlt
    linarith

/-! ## Theorem 3: Relative Fiber Tilt -/

/-- **Lemma 10.3(b) part 2 (Relative fiber tilt for arbitrary fiber dimension):**
If `z₀ ∈ fiber π K p`, `y ∈ interior K`, `r_p = y - z₀`, and `d ∈ ker π` relatively illuminates
`z ∈ fiber π K p` inside `fiber π K p`, then for all sufficiently small `ε > 0`,
`(d : Euc (n + r)) + ε • r_p` illuminates a relative neighborhood of `z` in `fiber π K p` in `K`. -/
theorem inward_tilt_relative_fiber {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ y z : Euc (n + r)}
    (hz₀ : z₀ ∈ fiber π K p) (hy : y ∈ interior K) (hz : z ∈ fiber π K p)
    {d : LinearMap.ker π} (hd : RelIlluminates (fiber π K p) (d : Euc (n + r)) z) :
    ∃ (U : Set (Euc (n + r))) (ε₀ : ℝ),
      IsOpen U ∧ z ∈ U ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ w ∈ fiber π K p ∩ U, Illuminates K ((d : Euc (n + r)) + ε • (y - z₀)) w := by
  rcases hd with ⟨hd_ne, s, hs, hzs_int⟩
  obtain ⟨⟨q₀, hq₀_span⟩, hq₀_int, hq₀_eq⟩ := hzs_int
  have hq₀_eq' : q₀ = z + s • (d : Euc (n + r)) := hq₀_eq
  -- Open set `V` in ambient space around `z + s • d` whose intersection with `affineSpan (fiber)` lies in `fiber`
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hq₀_int
  obtain ⟨V, hV_nhds, hV_sub⟩ := hq₀_int
  obtain ⟨rV, hrV_pos, hballV⟩ := Metric.mem_nhds_iff.mp hV_nhds
  -- `q(w, ε) = w + (s / (1 - s*ε)) • d + ((s*ε) / (1 - s*ε)) • (w - z₀)` is continuous at `(z, 0)`
  -- with value `z + s • d = q₀`.
  let qfun : Euc (n + r) × ℝ → Euc (n + r) := fun x =>
    x.1 + (s / (1 - s * x.2)) • (d : Euc (n + r)) + ((s * x.2) / (1 - s * x.2)) • (x.1 - z₀)
  have hcont_at : ContinuousAt qfun (z, 0) := by
    have hdenom : 1 - s * (0 : ℝ) ≠ 0 := by norm_num
    have h1 : ContinuousAt (fun x : Euc (n + r) × ℝ => 1 - s * x.2) (z, 0) :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_snd)
    have h2 : ContinuousAt (fun x : Euc (n + r) × ℝ => s / (1 - s * x.2)) (z, 0) :=
      continuousAt_const.div h1 hdenom
    have h3 : ContinuousAt (fun x : Euc (n + r) × ℝ => (s * x.2) / (1 - s * x.2)) (z, 0) :=
      (continuousAt_const.mul continuousAt_snd).div h1 hdenom
    exact (continuousAt_fst.add (h2.smul continuousAt_const)).add
      (h3.smul (continuousAt_fst.sub continuousAt_const))
  have hq_val : qfun (z, 0) = q₀ := by
    dsimp [qfun]; simp [hq₀_eq']
  have hnhds_prod : qfun ⁻¹' Metric.ball q₀ rV ∈ 𝓝 (z, (0 : ℝ)) :=
    hcont_at.preimage_mem_nhds (hq_val ▸ Metric.ball_mem_nhds q₀ hrV_pos)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_prod
  obtain ⟨U₁, hU₁_nhds, I₁, hI₁_nhds, hprod_sub⟩ := hnhds_prod
  obtain ⟨rU, hrU_pos, hUball⟩ := Metric.mem_nhds_iff.mp hU₁_nhds
  obtain ⟨rI, hrI_pos, hIball⟩ := Metric.mem_nhds_iff.mp hI₁_nhds
  let ε₀ : ℝ := min (min rI (1 / (2 * s))) (‖(d : Euc (n + r))‖ / (2 * (‖y - z₀‖ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hrI_pos (by positivity))
    (div_pos (norm_pos_iff.mpr hd_ne) (by positivity))
  refine ⟨Metric.ball z rU, ε₀, Metric.isOpen_ball, Metric.mem_ball_self hrU_pos, hε₀_pos,
    fun ε hε_pos hε_lt w ⟨hw_fib, hw_U⟩ => ?_⟩
  have hε_rI : ε < rI := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_s : s * ε < 1 / 2 := by
    have : ε < 1 / (2 * s) := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))
    have hmul := mul_lt_mul_of_pos_left this hs
    have hcalc : s * (1 / (2 * s)) = 1 / 2 := by field_simp [hs.ne']
    linarith
  have h1ms_pos : 0 < 1 - s * ε := by linarith
  -- `d + ε • (y - z₀) ≠ 0`
  have hv_ne : (d : Euc (n + r)) + ε • (y - z₀) ≠ 0 := by
    intro h0
    have hnorm : ‖(d : Euc (n + r))‖ = ε * ‖y - z₀‖ := by
      have : (d : Euc (n + r)) = -(ε • (y - z₀)) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hε_bnd : ε < ‖(d : Euc (n + r))‖ / (2 * (‖y - z₀‖ + 1)) :=
      lt_of_lt_of_le hε_lt (min_le_right _ _)
    have h1 : ε * (2 * (‖y - z₀‖ + 1)) < ‖(d : Euc (n + r))‖ :=
      (lt_div_iff₀ (by positivity)).mp hε_bnd
    nlinarith [norm_nonneg (y - z₀)]
  -- `qfun (w, ε) ∈ affineSpan ℝ (fiber π K p)`
  have hq_span : qfun (w, ε) ∈ affineSpan ℝ (fiber π K p) := by
    have hz_sp : z ∈ affineSpan ℝ (fiber π K p) := subset_affineSpan ℝ _ hz
    have hw_sp : w ∈ affineSpan ℝ (fiber π K p) := subset_affineSpan ℝ _ hw_fib
    have hz₀_sp : z₀ ∈ affineSpan ℝ (fiber π K p) := subset_affineSpan ℝ _ hz₀
    have hq₀_sp : z + s • (d : Euc (n + r)) ∈ affineSpan ℝ (fiber π K p) := hq₀_eq' ▸ hq₀_span
    have hd_dir : (d : Euc (n + r)) ∈ (affineSpan ℝ (fiber π K p)).direction := by
      have h1 : (z + s • (d : Euc (n + r))) -ᵥ z ∈ (affineSpan ℝ (fiber π K p)).direction :=
        AffineSubspace.vsub_mem_direction hq₀_sp hz_sp
      have h2 : s⁻¹ • ((z + s • (d : Euc (n + r))) -ᵥ z) = (d : Euc (n + r)) := by
        simp [vsub_eq_sub, smul_smul, inv_mul_cancel₀ hs.ne']
      rw [← h2]
      exact Submodule.smul_mem _ s⁻¹ h1
    have hwz₀_dir : w - z₀ ∈ (affineSpan ℝ (fiber π K p)).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hw_sp hz₀_sp
    have hcomb_dir : (s / (1 - s * ε)) • (d : Euc (n + r)) +
        ((s * ε) / (1 - s * ε)) • (w - z₀) ∈ (affineSpan ℝ (fiber π K p)).direction :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hd_dir) (Submodule.smul_mem _ _ hwz₀_dir)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hcomb_dir hw_sp
    have heq : ((s / (1 - s * ε)) • (d : Euc (n + r)) +
        ((s * ε) / (1 - s * ε)) • (w - z₀)) +ᵥ w = qfun (w, ε) := by
      dsimp [qfun]; abel
    rwa [heq] at hmem
  have hq_ball : qfun (w, ε) ∈ Metric.ball q₀ rV :=
    hprod_sub ⟨hUball hw_U, hIball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_rI)⟩
  have hq_fib : qfun (w, ε) ∈ fiber π K p := by
    have hmemV : (⟨qfun (w, ε), hq_span⟩ : affineSpan ℝ (fiber π K p)) ∈
        Subtype.val ⁻¹' V := hballV hq_ball
    exact hV_sub hmemV
  -- Finally `w + s • (d + ε • (y - z₀)) = (1 - s * ε) • qfun (w, ε) + (s * ε) • y ∈ interior K`
  refine ⟨hv_ne, s, hs, ?_⟩
  have hseg : w + s • ((d : Euc (n + r)) + ε • (y - z₀)) ∈ openSegment ℝ y (qfun (w, ε)) := by
    refine ⟨s * ε, 1 - s * ε, mul_pos hs hε_pos, h1ms_pos, by ring, ?_⟩
    dsimp [qfun]
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1ms_pos.ne',
      mul_div_cancel₀ _ h1ms_pos.ne', smul_add, smul_smul, smul_sub, smul_sub, sub_smul, one_smul]
    abel
  exact hK.convex.openSegment_interior_closure_subset_interior hy (subset_closure hq_fib.1) hseg

/-! ## Theorem 4: Vertex Inward Lift -/

/-- Every vertex `p ∈ vertSet B` of a projected polytope `B = π(K)` admits an inward lift
`r_p = y - z₀` (`z₀ ∈ fiber π K p`, `y ∈ interior K`) whose projection illuminates `p` in `B`.
Moreover, if `p` lies in `minExposedFace B x` (`x ∈ B`), then `π r_p` illuminates `x` in `B`. -/
theorem exists_vertex_inward_lift {n r : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {p : Euc n} (hp : p ∈ vertSet (π '' K)) :
    ∃ z₀ ∈ fiber π K p, ∃ y ∈ interior K,
      Illuminates (π '' K) (π (y - z₀)) p ∧
      ∀ x ∈ π '' K, p ∈ minExposedFace (π '' K) x → Illuminates (π '' K) (π (y - z₀)) x := by
  have hpB : p ∈ π '' K := hp.1
  obtain ⟨z₀, hz₀K, hz₀π⟩ := hpB
  obtain ⟨y, hyint⟩ := hK.interior_nonempty
  have hπy : π y ∈ interior (π '' K) := interior_image_of_surjective_linear π hπ hyint
  have : Nontrivial (Euc n) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc n => v ⟨0, hn⟩) h
    simp at h0
  have hp_fr : p ∈ frontier (π '' K) := hB_body.extremePoints_subset_frontier hp
  have hne : π (y - z₀) ≠ 0 := by
    intro h0
    rw [map_sub, hz₀π] at h0
    have heq : π y = p := sub_eq_zero.mp h0
    exact hp_fr.2 (heq ▸ hπy)
  have hill_p : Illuminates (π '' K) (π (y - z₀)) p :=
    ⟨hne, 1, one_pos, by rw [one_smul, map_sub, hz₀π, add_sub_cancel]; exact hπy⟩
  refine ⟨z₀, ⟨hz₀K, hz₀π⟩, y, hyint, hill_p, fun x hxB hp_face => ?_⟩
  by_cases hxint : x ∈ interior (π '' K)
  · exact illuminates_of_mem_interior hne hxint
  · have hxfr : x ∈ frontier (π '' K) := by rw [hB_body.frontier_eq_sdiff]; exact ⟨hxB, hxint⟩
    rw [illuminates_iff_forall_outwardNormal_neg hB_body hxfr hne]
    intro N hN
    let F_N : Set (Euc n) := {z ∈ π '' K | ∀ w ∈ π '' K, N w ≤ N z}
    have hF_exp : IsExposedFace (π '' K) F_N := ⟨fun _ hz => hz.1, N, rfl⟩
    have hxF : x ∈ F_N := ⟨hxB, hN.2.2⟩
    have hpF : p ∈ F_N := hp_face F_N ⟨hF_exp, hxF⟩
    exact (illuminates_iff_forall_outwardNormal_neg hB_body hp_fr hne).mp hill_p N
      ⟨hp.1, hN.2.1, hpF.2⟩

/-! ## Theorem 5: Edge in Minimal Exposed Face -/

lemma exposedFace_of_exposedFace_polytope {n : ℕ} {B F G : Set (Euc n)}
    (hB_poly : IsPolytope B) (hF : IsExposedFace B F) (hG : IsExposedFace F G) :
    IsExposedFace B G := by
  have hB_comp : IsCompact B := hB_poly.isCompact
  have hB_conv : Convex ℝ B := hB_poly.convex
  obtain ⟨hFB, f, hf_eq⟩ := hF
  obtain ⟨hGF, g, hg_eq⟩ := hG
  obtain ⟨S, hS⟩ := hB_poly
  have hSB : ∀ s ∈ S, s ∈ B := fun s hs => hS ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hs)
  by_cases hGne : G.Nonempty
  · obtain ⟨x₀, hx₀G⟩ := hGne
    have hx₀F : x₀ ∈ F := hGF hx₀G
    have hx₀B : x₀ ∈ B := hFB hx₀F
    have hfx₀ : ∀ y ∈ B, f y ≤ f x₀ := by
      have : x₀ ∈ {x ∈ B | ∀ y ∈ B, f y ≤ f x} := hf_eq ▸ hx₀F
      exact this.2
    have hgx₀ : ∀ y ∈ F, g y ≤ g x₀ := by
      have : x₀ ∈ {x ∈ F | ∀ y ∈ F, g y ≤ g x} := hg_eq ▸ hx₀G
      exact this.2
    let S_off : Finset (Euc n) := S.filter (fun s => f s < f x₀)
    -- Pick `M > 0` large enough that `M * (f x₀ - f s) > g s - g x₀` for every `s ∈ S_off`
    have hM_ex : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ S_off, g s - g x₀ < M * (f x₀ - f s) := by
      by_cases hoff : S_off.Nonempty
      · let ratio : Euc n → ℝ := fun s => (g s - g x₀) / (f x₀ - f s)
        refine ⟨max 1 (S_off.sup' hoff ratio + 1), by positivity, fun s hs => ?_⟩
        have hpos : 0 < f x₀ - f s := sub_pos.mpr (Finset.mem_filter.mp hs).2
        have hle : ratio s ≤ S_off.sup' hoff ratio := Finset.le_sup' ratio hs
        have hlt : ratio s < max 1 (S_off.sup' hoff ratio + 1) :=
          lt_of_le_of_lt hle (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
        exact (div_lt_iff₀ hpos).mp hlt
      · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hoff⟩
    obtain ⟨M, hMpos, hM⟩ := hM_ex
    let h : Euc n →ₗ[ℝ] ℝ := M • f + g
    refine ⟨hGF.trans hFB, h, ?_⟩
    -- Check `∀ s ∈ S, h s ≤ h x₀` with strict inequality whenever `s ∉ F`
    have hs_le : ∀ s ∈ S, h s ≤ h x₀ ∧ (s ∉ F → h s < h x₀) := by
      intro s hs
      by_cases hsF : s ∈ F
      · have hfs : f s = f x₀ := le_antisymm (hfx₀ s (hSB s hs))
          ((hf_eq ▸ hsF : s ∈ {x ∈ B | ∀ y ∈ B, f y ≤ f x}).2 x₀ hx₀B)
        have hgs : g s ≤ g x₀ := hgx₀ s hsF
        refine ⟨?_, fun hab => absurd hsF hab⟩
        simp only [h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfs]
        linarith
      · have hfs_lt : f s < f x₀ := lt_of_le_of_ne (hfx₀ s (hSB s hs)) fun heq =>
          hsF (hf_eq ▸ ⟨hSB s hs, fun y hy => heq.symm ▸ hfx₀ y hy⟩)
        have hs_off : s ∈ S_off := Finset.mem_filter.mpr ⟨hs, hfs_lt⟩
        have hlt : h s < h x₀ := by
          simp only [h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          linarith [hM s hs_off]
        exact ⟨hlt.le, fun _ => hlt⟩
    -- Extend `h y ≤ h x₀` to all `y ∈ B = convexHull S`, with equality iff `y ∈ G`
    have hB_le : ∀ y ∈ B, h y ≤ h x₀ := by
      intro y hy
      rw [hS] at hy
      exact convexHull_min (fun s hs => (hs_le s (Finset.mem_coe.mp hs)).1)
        (convex_halfSpace_le (h.isLinear) (h x₀)) hy
    ext x; constructor
    · intro hxG
      have hxF : x ∈ F := hGF hxG
      have hfx : f x = f x₀ := le_antisymm (hfx₀ x (hFB hxF))
        ((hf_eq ▸ hxF : x ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z}).2 x₀ hx₀B)
      have hgx : g x = g x₀ := le_antisymm (hgx₀ x hxF)
        ((hg_eq ▸ hxG : x ∈ {z ∈ F | ∀ y ∈ F, g y ≤ g z}).2 x₀ hx₀F)
      refine ⟨hFB hxF, fun y hy => ?_⟩
      have hhx : h x = h x₀ := by
        simp only [h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfx, hgx]
      rw [hhx]; exact hB_le y hy
    · rintro ⟨hxB, hx_max⟩
      have hhx : h x = h x₀ := le_antisymm (hB_le x hxB) (hx_max x₀ hx₀B)
      -- First prove `x ∈ F` (i.e., `f x = f x₀`)
      have hxF : x ∈ F := by
        have hx_ch : x ∈ convexHull ℝ (S : Set (Euc n)) := hS ▸ hxB
        rw [_root_.convexHull_eq] at hx_ch
        obtain ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩ := hx_ch
        have hsum_eq : ∑ i ∈ t, w i * (h x₀ - h (z i)) = 0 := by
          have h1 : ∑ i ∈ t, w i * (h x₀ - h (z i)) = h x₀ - h (t.centerMass w z) := by
            rw [Finset.centerMass, hw1, inv_one, one_smul, map_sum]
            simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
              ← Finset.sum_mul, hw1, one_mul]
          rw [h1, hhx, sub_self]
        have hterm_nn : ∀ i ∈ t, 0 ≤ w i * (h x₀ - h (z i)) := fun i hi =>
          mul_nonneg (hw0 i hi) (sub_nonneg.mpr (hs_le (z i) (Finset.mem_coe.mp (hzS i hi))).1)
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq
        have hfz_eq : ∀ i ∈ t, w i ≠ 0 → z i ∈ F := by
          intro i hi hwi
          by_contra hnotF
          have hlt := (hs_le (z i) (Finset.mem_coe.mp (hzS i hi))).2 hnotF
          have hpos : 0 < w i * (h x₀ - h (z i)) :=
            mul_pos (lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi)) (sub_pos.mpr hlt)
          linarith [hall0 i hi]
        have hF_conv : Convex ℝ F := by
          rw [hf_eq]; intro a ha b hb α β hα hβ hαβ
          refine ⟨hB_conv ha.1 hb.1 hα hβ hαβ, fun y hy => ?_⟩
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have h1 : f y ≤ f a := ha.2 y hy
          have h2 : f y ≤ f b := hb.2 y hy
          have h3 : (α + β) * f y = f y := by rw [hαβ, one_mul]
          nlinarith
        let t' := t.filter (fun i => w i ≠ 0)
        have hw1' : ∑ i ∈ t', w i = 1 := by
          rw [← hw1]
          exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => by
            simp only [t', Finset.mem_filter, not_and, not_not] at hni; exact hni hi
        have heq_cm : t.centerMass w z = t'.centerMass w z := by
          rw [Finset.centerMass, Finset.centerMass, hw1, hw1', inv_one, one_smul, one_smul]
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni => by
            simp only [t', Finset.mem_filter, not_and, not_not] at hni; simp [hni hi]
        rw [heq_cm]
        exact hF_conv.centerMass_mem (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
          (by linarith) (fun i hi => hfz_eq i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      -- Now `f x = f x₀` and `h x = h x₀` give `g x = g x₀`, hence `x ∈ G`!
      have hfx : f x = f x₀ := le_antisymm (hfx₀ x hxB)
        ((hf_eq ▸ hxF : x ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z}).2 x₀ hx₀B)
      have hgx : g x = g x₀ := by
        simp only [h, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfx] at hhx
        linarith
      rw [hg_eq]
      exact ⟨hxF, fun y hyF => hgx.symm ▸ hgx₀ y hyF⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hGne
    subst hGne
    by_cases hBne : B.Nonempty
    · exfalso
      by_cases hFne : F.Nonempty
      · have hFcomp : IsCompact F := by
          rw [hf_eq]
          refine hB_comp.of_isClosed_subset ?_ (fun _ hx => hx.1)
          have : {x ∈ B | ∀ y ∈ B, f y ≤ f x} = B ∩ ⋂ y ∈ B, {x | f y ≤ f x} := by
            ext x; simp
          rw [this]
          exact hB_comp.isClosed.inter (isClosed_biInter fun y _ =>
            isClosed_le continuous_const f.continuous_of_finiteDimensional)
        obtain ⟨z, hzF, hzMax⟩ :=
          hFcomp.exists_isMaxOn hFne g.continuous_of_finiteDimensional.continuousOn
        have : z ∈ (∅ : Set (Euc n)) := hg_eq ▸ ⟨hzF, fun y hy => hzMax hy⟩
        exact this
      · rw [Set.not_nonempty_iff_eq_empty] at hFne
        obtain ⟨z, hzB, hzMax⟩ :=
          hB_comp.exists_isMaxOn hBne f.continuous_of_finiteDimensional.continuousOn
        have : z ∈ (∅ : Set (Euc n)) := hFne ▸ hf_eq ▸ ⟨hzB, fun y hy => hzMax hy⟩
        exact this
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      subst hBne
      exact ⟨Set.Subset.rfl, 0, by simp⟩

private lemma isExposedFace_inter {n : ℕ} {B F₁ F₂ : Set (Euc n)}
    (h₁ : IsExposedFace B F₁) (h₂ : IsExposedFace B F₂) (hne : (F₁ ∩ F₂).Nonempty) :
    IsExposedFace B (F₁ ∩ F₂) := by
  obtain ⟨_, f₁, hf₁⟩ := h₁
  obtain ⟨_, f₂, hf₂⟩ := h₂
  obtain ⟨x₀, hx₁, hx₂⟩ := hne
  have h1x₀ : ∀ y ∈ B, f₁ y ≤ f₁ x₀ := (hf₁ ▸ hx₁ : x₀ ∈ {x ∈ B | ∀ y ∈ B, f₁ y ≤ f₁ x}).2
  have h2x₀ : ∀ y ∈ B, f₂ y ≤ f₂ x₀ := (hf₂ ▸ hx₂ : x₀ ∈ {x ∈ B | ∀ y ∈ B, f₂ y ≤ f₂ x}).2
  refine ⟨Set.inter_subset_left.trans (by rw [hf₁]; exact fun _ h => h.1), f₁ + f₂, ?_⟩
  ext z; constructor
  · rintro ⟨hz₁, hz₂⟩
    have hz₁' : z ∈ {x ∈ B | ∀ y ∈ B, f₁ y ≤ f₁ x} := hf₁ ▸ hz₁
    have hz₂' : z ∈ {x ∈ B | ∀ y ∈ B, f₂ y ≤ f₂ x} := hf₂ ▸ hz₂
    refine ⟨hz₁'.1, fun y hy => ?_⟩
    simp only [LinearMap.add_apply]
    linarith [hz₁'.2 y hy, hz₂'.2 y hy]
  · rintro ⟨hzB, hz_max⟩
    have hsum : f₁ z + f₂ z = f₁ x₀ + f₂ x₀ :=
      le_antisymm (by linarith [h1x₀ z hzB, h2x₀ z hzB]) (by simpa using hz_max x₀ (by rw [hf₁] at hx₁; exact hx₁.1))
    have h1z : f₁ z = f₁ x₀ := by linarith [h1x₀ z hzB, h2x₀ z hzB]
    have h2z : f₂ z = f₂ x₀ := by linarith [h1x₀ z hzB, h2x₀ z hzB]
    exact ⟨hf₁ ▸ ⟨hzB, fun y hy => h1z.symm ▸ h1x₀ y hy⟩,
      hf₂ ▸ ⟨hzB, fun y hy => h2z.symm ▸ h2x₀ y hy⟩⟩

lemma exposedFace_isPolytope_and_verts {n : ℕ} {B F : Set (Euc n)}
    (hB_poly : IsPolytope B) (hF : IsExposedFace B F) :
    F = convexHull ℝ (vertSet B ∩ F) ∧ vertSet F = vertSet B ∩ F := by
  obtain ⟨hFB, f, hf_eq⟩ := hF
  have hF_conv : Convex ℝ F := by
    rw [hf_eq]; intro a ha b hb α β hα hβ hαβ
    refine ⟨hB_poly.convex ha.1 hb.1 hα hβ hαβ, fun y hy => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : f y ≤ f a := ha.2 y hy
    have h2 : f y ≤ f b := hb.2 y hy
    have h3 : (α + β) * f y = f y := by rw [hαβ, one_mul]
    nlinarith
  have hF_comp : IsCompact F := by
    rw [hf_eq]
    refine IsCompact.of_isClosed_subset hB_poly.isCompact ?_ (fun _ hx => hx.1)
    have : {x ∈ B | ∀ y ∈ B, f y ≤ f x} = B ∩ ⋂ y ∈ B, {x | f y ≤ f x} := by ext x; simp
    rw [this]
    exact hB_poly.isCompact.isClosed.inter (isClosed_biInter fun y _ =>
      isClosed_le continuous_const f.continuous_of_finiteDimensional)
  have hv_eq : vertSet F = vertSet B ∩ F := by
    ext x; constructor
    · rintro ⟨hxF, hx_ext⟩
      refine ⟨⟨hFB hxF, fun a ha b hb hab => ?_⟩, hxF⟩
      obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hab
      have hfx : ∀ y ∈ B, f y ≤ f x := (hf_eq ▸ hxF : x ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z}).2
      have hf_eq_ab : t * f a + s * f b = f x := by
        have := congrArg f hcomb; simpa [map_add, map_smul, smul_eq_mul] using this
      have h1 : f a ≤ f x := hfx a ha
      have h2 : f b ≤ f x := hfx b hb
      have hsum : t * (f x - f a) + s * (f x - f b) = 0 := by
        rw [mul_sub, mul_sub]
        have hts_f : t * f x + s * f x = f x := by rw [← add_mul, hts, one_mul]
        linarith
      have hfa : f a = f x := by
        have hnn1 : 0 ≤ t * (f x - f a) := mul_nonneg ht.le (sub_nonneg.mpr h1)
        have hnn2 : 0 ≤ s * (f x - f b) := mul_nonneg hs.le (sub_nonneg.mpr h2)
        have : t * (f x - f a) = 0 := by linarith
        rcases mul_eq_zero.mp this with ht0 | hdiff
        · exact absurd ht0 ht.ne'
        · linarith
      have hfb : f b = f x := by
        have hnn1 : 0 ≤ t * (f x - f a) := mul_nonneg ht.le (sub_nonneg.mpr h1)
        have hnn2 : 0 ≤ s * (f x - f b) := mul_nonneg hs.le (sub_nonneg.mpr h2)
        have : s * (f x - f b) = 0 := by linarith
        rcases mul_eq_zero.mp this with hs0 | hdiff
        · exact absurd hs0 hs.ne'
        · linarith
      have haF : a ∈ F := hf_eq ▸ ⟨ha, fun y hy => hfa.symm ▸ hfx y hy⟩
      have hbF : b ∈ F := hf_eq ▸ ⟨hb, fun y hy => hfb.symm ▸ hfx y hy⟩
      exact hx_ext haF hbF ⟨t, s, ht, hs, hts, hcomb⟩
    · rintro ⟨⟨_, hx_ext⟩, hxF⟩
      exact ⟨hxF, fun a ha b hb hab => hx_ext (hFB ha) (hFB hb) hab⟩
  have hfin : (vertSet B ∩ F).Finite := hB_poly.extremePoints_finite.subset Set.inter_subset_left
  have hcl := closure_convexHull_extremePoints hF_comp hF_conv
  rw [← hv_eq] at hfin
  have hch_comp : IsCompact (convexHull ℝ (vertSet F)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  rw [hv_eq] at hch_comp
  change closure (convexHull ℝ (vertSet F)) = F at hcl
  rw [hv_eq, hch_comp.isClosed.closure_eq] at hcl
  exact ⟨hcl.symm, hv_eq⟩

lemma minExposedFace_isExposedFace {n : ℕ} {B : Set (Euc n)}
    (hB_poly : IsPolytope B) {x : Euc n} (hx : x ∈ B) :
    IsExposedFace B (minExposedFace B x) := by
  let Vfin : Finset (Euc n) := hB_poly.extremePoints_finite.toFinset
  have hB_exp : IsExposedFace B B := ⟨Set.Subset.rfl, 0, by simp⟩
  let ℱ : Set (Set (Euc n)) := {F | IsExposedFace B F ∧ x ∈ F}
  have hB_mem : B ∈ ℱ := ⟨hB_exp, hx⟩
  -- Each `F ∈ ℱ` is uniquely determined by `F ∩ vertSet B`, a subset of `Vfin`.
  let proj : Set (Euc n) → Finset (Euc n) := fun F => Vfin.filter (fun v => v ∈ F)
  let imgs : Finset (Finset (Euc n)) := Vfin.powerset.filter (fun A => ∃ F ∈ ℱ, proj F = A)
  have himgs_ne : imgs.Nonempty := ⟨proj B, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), B, hB_mem, rfl⟩⟩
  have hchoose : ∀ A ∈ imgs, ∃ F ∈ ℱ, proj F = A := fun A hA => (Finset.mem_filter.mp hA).2
  -- Prove by induction on any nonempty `T ⊆ imgs` that `⋂ A ∈ T, rep A` is in `ℱ`
  have hrep_ex : ∀ A : Finset (Euc n), A ∈ imgs → ∃ F ∈ ℱ, proj F = A := hchoose
  choose rep hrep_mem hrep_proj using fun (A : {A // A ∈ imgs}) => hrep_ex A.1 A.2
  have hfin_inter : ∀ (T : Finset {A // A ∈ imgs}), T.Nonempty →
      (⋂ a ∈ T, rep a) ∈ ℱ := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a =>
      have : (⋂ b ∈ ({a} : Finset _), rep b) = rep a := by simp
      rw [this]; exact hrep_mem a
    | cons a s ha hs ih =>
      have : (⋂ b ∈ s.cons a ha, rep b) = rep a ∩ (⋂ b ∈ s, rep b) := by
        ext z; simp
      rw [this]
      exact ⟨isExposedFace_inter (hrep_mem a).1 ih.1 ⟨x, (hrep_mem a).2, ih.2⟩,
        ⟨(hrep_mem a).2, ih.2⟩⟩
  have huniv_ne : (Finset.univ : Finset {A // A ∈ imgs}).Nonempty := by
    obtain ⟨A, hA⟩ := himgs_ne; exact ⟨⟨A, hA⟩, Finset.mem_univ _⟩
  have hbig := hfin_inter Finset.univ huniv_ne
  have heq : minExposedFace B x = ⋂ a ∈ (Finset.univ : Finset {A // A ∈ imgs}), rep a := by
    apply Set.Subset.antisymm
    · intro z hz
      simp only [Set.mem_iInter]
      intro a _
      exact hz (rep a) (hrep_mem a)
    · intro z hz F hF
      have hA_mem : proj F ∈ imgs := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), F, hF, rfl⟩
      let a : {A // A ∈ imgs} := ⟨proj F, hA_mem⟩
      have hz_rep : z ∈ rep a := (Set.mem_iInter.mp hz a) |> fun h => Set.mem_iInter.mp h (Finset.mem_univ a)
      -- `rep a = F` because both are exposed faces with the same vertex set!
      have hv_same : vertSet B ∩ rep a = vertSet B ∩ F := by
        ext v
        have hv_mem : v ∈ vertSet B ↔ v ∈ Vfin := hB_poly.extremePoints_finite.mem_toFinset.symm
        have hproj_eq : proj (rep a) = proj F := hrep_proj a
        constructor
        · rintro ⟨hvB, hvR⟩
          have : v ∈ proj (rep a) := Finset.mem_filter.mpr ⟨hv_mem.mp hvB, hvR⟩
          rw [hproj_eq, Finset.mem_filter] at this
          exact ⟨hvB, this.2⟩
        · rintro ⟨hvB, hvF⟩
          have : v ∈ proj F := Finset.mem_filter.mpr ⟨hv_mem.mp hvB, hvF⟩
          rw [← hproj_eq, Finset.mem_filter] at this
          exact ⟨hvB, this.2⟩
      have hF_eq : rep a = F := by
        rw [(exposedFace_isPolytope_and_verts hB_poly (hrep_mem a).1).1,
            (exposedFace_isPolytope_and_verts hB_poly hF.1).1, hv_same]
      exact hF_eq ▸ hz_rep
  exact heq ▸ hbig.1

lemma exists_edge_in_exposedFace_of_two_verts {n : ℕ} {B : Set (Euc n)}
    (hB_poly : IsPolytope B) :
    ∀ k : ℕ, ∀ F : Set (Euc n), IsExposedFace B F →
      (vertSet B ∩ F).ncard = k → 2 ≤ k →
      ∃ p q : vertSet B, (polytopeGraph B).Adj p q ∧ p.1 ∈ F ∧ q.1 ∈ F := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F hF hk_card hk2
    have hF_fin : (vertSet B ∩ F).Finite :=
      hB_poly.extremePoints_finite.subset Set.inter_subset_left
    let VF : Finset (Euc n) := hF_fin.toFinset
    have hVF_coe : (VF : Set (Euc n)) = vertSet B ∩ F := hF_fin.coe_toFinset
    have hVF_card : VF.card = k := by
      rw [← Set.ncard_coe_finset VF, hVF_coe, hk_card]
    have hF_ch : F = convexHull ℝ (VF : Set (Euc n)) := by
      rw [hVF_coe]; exact (exposedFace_isPolytope_and_verts hB_poly hF).1
    have hF_veq : vertSet F = (VF : Set (Euc n)) := by
      rw [hVF_coe]; exact (exposedFace_isPolytope_and_verts hB_poly hF).2
    have hVF_two : ∃ p ∈ VF, ∃ q ∈ VF, p ≠ q := by
      have : 1 < VF.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp this
      exact ⟨p, hp, q, hq, hpq⟩
    obtain ⟨p₀, hp₀VF, q₀, hq₀VF, hpq₀⟩ := hVF_two
    have hp₀F : p₀ ∈ F := (hVF_coe ▸ Finset.mem_coe.mpr hp₀VF).2
    have hq₀F : q₀ ∈ F := (hVF_coe ▸ Finset.mem_coe.mpr hq₀VF).2
    have hdim_ge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
      have hne0 : q₀ - p₀ ≠ 0 := sub_ne_zero.mpr hpq₀.symm
      have hmem : q₀ - p₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hq₀F hp₀F
      by_contra h0
      have hdim0 : Module.finrank ℝ (vectorSpan ℝ F) = 0 := by omega
      have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hdim0
      rw [hbot, Submodule.mem_bot] at hmem
      exact hne0 hmem
    by_cases hdim1 : Module.finrank ℝ (vectorSpan ℝ F) = 1
    · -- `F` is a 1D compact convex polytope, hence `F = segment ℝ p q` for its two extreme points!
      have hdir_span : vectorSpan ℝ F = ℝ ∙ (q₀ - p₀) := by
        have hsub : (ℝ ∙ (q₀ - p₀)) ≤ vectorSpan ℝ F :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hq₀F hp₀F))
        have hdim_line : Module.finrank ℝ (ℝ ∙ (q₀ - p₀)) = 1 :=
          finrank_span_singleton (sub_ne_zero.mpr hpq₀.symm)
        exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm
      -- Project `F` onto `ℝ` along `q₀ - p₀`: `t(x) = inner (q₀ - p₀) (x - p₀) / ‖q₀ - p₀‖^2`
      let u : Euc n := q₀ - p₀
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hpq₀.symm
      have hline : ∀ x ∈ F, ∃ t : ℝ, x = p₀ + t • u := by
        intro x hx
        have hmem : x - p₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hp₀F
        rw [hdir_span, Submodule.mem_span_singleton] at hmem
        obtain ⟨t, ht⟩ := hmem
        exact ⟨t, by dsimp [u]; rw [ht]; abel⟩
      let coord : Euc n → ℝ := fun x => inner ℝ u (x - p₀) / ‖u‖ ^ 2
      have hcoord_eq : ∀ x ∈ F, x = p₀ + coord x • u := by
        intro x hx
        obtain ⟨t, rfl⟩ := hline x hx
        have : coord (p₀ + t • u) = t := by
          dsimp [coord]
          rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
          have hns : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
          field_simp [hns]
        rw [this]
      have hVF_ne : VF.Nonempty := ⟨p₀, hp₀VF⟩
      obtain ⟨a, haVF, haMin⟩ := Finset.exists_min_image VF coord hVF_ne
      obtain ⟨b, hbVF, hbMax⟩ := Finset.exists_max_image VF coord hVF_ne
      have hab : a ≠ b := by
        intro heq
        have hmin_le : coord a ≤ coord p₀ := haMin p₀ hp₀VF
        have hmax_ge : coord q₀ ≤ coord b := hbMax q₀ hq₀VF
        have hp0 : coord p₀ = 0 := by simp [coord]
        have hq0 : coord q₀ = 1 := by
          dsimp [coord, u]
          rw [real_inner_self_eq_norm_sq]
          exact div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
        have hmin_ge : coord a ≤ coord q₀ := haMin q₀ hq₀VF
        have hmax_le : coord p₀ ≤ coord b := hbMax p₀ hp₀VF
        rw [heq] at hmin_le; linarith
      have hF_seg : F = segment ℝ a b := by
        have haF : a ∈ F := (hVF_coe ▸ Finset.mem_coe.mpr haVF).2
        have hbF : b ∈ F := (hVF_coe ▸ Finset.mem_coe.mpr hbVF).2
        have hca_lt : coord a < coord b := by
          by_contra hle; push Not at hle
          have heq_c : coord a = coord b := le_antisymm (haMin b hbVF) hle
          have ha_eq := hcoord_eq a haF
          have hb_eq := hcoord_eq b hbF
          rw [heq_c] at ha_eq
          exact hab (ha_eq.trans hb_eq.symm)
        apply Set.Subset.antisymm
        · intro x hx
          rw [hF_ch] at hx
          have hcx_lo : coord a ≤ coord x := by
            have hsub : (VF : Set (Euc n)) ⊆ {z : Euc n | coord a ≤ coord z} :=
              fun z hz => haMin z (Finset.mem_coe.mp hz)
            have hconv : Convex ℝ {z : Euc n | coord a ≤ coord z} := by
              intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
              have hz₁' : coord a ≤ coord z₁ := hz₁
              have hz₂' : coord a ≤ coord z₂ := hz₂
              show coord a ≤ coord (α • z₁ + β • z₂)
              have h1 : coord (α • z₁ + β • z₂) = α * coord z₁ + β * coord z₂ := by
                dsimp [coord]
                have hcomb : α • z₁ + β • z₂ - p₀ = α • (z₁ - p₀) + β • (z₂ - p₀) := by
                  have hp : α • p₀ + β • p₀ = p₀ := by rw [← add_smul, hαβ, one_smul]
                  calc α • z₁ + β • z₂ - p₀ = α • z₁ + β • z₂ - (α • p₀ + β • p₀) := by rw [hp]
                    _ = α • z₁ - α • p₀ + (β • z₂ - β • p₀) := by abel
                    _ = α • (z₁ - p₀) + β • (z₂ - p₀) := by rw [smul_sub, smul_sub]
                rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
                ring
              rw [h1]
              have : (α + β) * coord a = coord a := by rw [hαβ, one_mul]
              nlinarith
            exact convexHull_min hsub hconv hx
          have hcx_hi : coord x ≤ coord b := by
            have hsub : (VF : Set (Euc n)) ⊆ {z : Euc n | coord z ≤ coord b} :=
              fun z hz => hbMax z (Finset.mem_coe.mp hz)
            have hconv : Convex ℝ {z : Euc n | coord z ≤ coord b} := by
              intro z₁ hz₁ z₂ hz₂ α β hα hβ hαβ
              have hz₁' : coord z₁ ≤ coord b := hz₁
              have hz₂' : coord z₂ ≤ coord b := hz₂
              show coord (α • z₁ + β • z₂) ≤ coord b
              have h1 : coord (α • z₁ + β • z₂) = α * coord z₁ + β * coord z₂ := by
                dsimp [coord]
                have hcomb : α • z₁ + β • z₂ - p₀ = α • (z₁ - p₀) + β • (z₂ - p₀) := by
                  have hp : α • p₀ + β • p₀ = p₀ := by rw [← add_smul, hαβ, one_smul]
                  calc α • z₁ + β • z₂ - p₀ = α • z₁ + β • z₂ - (α • p₀ + β • p₀) := by rw [hp]
                    _ = α • z₁ - α • p₀ + (β • z₂ - β • p₀) := by abel
                    _ = α • (z₁ - p₀) + β • (z₂ - p₀) := by rw [smul_sub, smul_sub]
                rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
                ring
              rw [h1]
              have : (α + β) * coord b = coord b := by rw [hαβ, one_mul]
              nlinarith
            exact convexHull_min hsub hconv hx
          let t : ℝ := (coord x - coord a) / (coord b - coord a)
          have hden : 0 < coord b - coord a := sub_pos.mpr hca_lt
          refine ⟨1 - t, t, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
            div_nonneg (sub_nonneg.mpr hcx_lo) hden.le, by ring, ?_⟩
          rw [hcoord_eq a haF, hcoord_eq b hbF, hcoord_eq x (hF_ch ▸ hx)]
          have htc : (1 - t) * coord a + t * coord b = coord x := by
            dsimp [t]; field_simp [hden.ne']; ring
          calc (1 - t) • (p₀ + coord a • u) + t • (p₀ + coord b • u)
              = ((1 - t) + t) • p₀ + ((1 - t) * coord a + t * coord b) • u := by
                  rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
            _ = p₀ + coord x • u := by rw [sub_add_cancel, one_smul, htc]
        · have hF_conv : Convex ℝ F := hF_ch ▸ convex_convexHull ℝ _
          exact hF_conv.segment_subset haF hbF
      obtain ⟨_, f, hf_eq⟩ := hF
      refine ⟨⟨a, (hVF_coe ▸ Finset.mem_coe.mpr haVF).1⟩,
        ⟨b, (hVF_coe ▸ Finset.mem_coe.mpr hbVF).1⟩,
        ⟨hab, f, hf_eq.symm.trans hF_seg⟩,
        (hVF_coe ▸ Finset.mem_coe.mpr haVF).2,
        (hVF_coe ▸ Finset.mem_coe.mpr hbVF).2⟩
    · -- `dim(vectorSpan F) ≥ 2`: tilt a strict vertex-separating functional at `p₀` to hit a second vertex!
      have hdim_ge2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by omega
      -- Strictly separate `p₀` from `convexHull (VF.erase p₀)`
      have hp₀_not : p₀ ∉ convexHull ℝ ((VF.erase p₀ : Finset (Euc n)) : Set (Euc n)) := by
        have hp₀_ext : p₀ ∈ F.extremePoints ℝ := by
          change p₀ ∈ vertSet F; rw [hF_veq]; exact Finset.mem_coe.mpr hp₀VF
        rw [hF_ch, (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at hp₀_ext
        intro hmem
        apply hp₀_ext.2
        refine convexHull_mono (fun y hy => ?_) hmem
        rw [Finset.mem_coe, Finset.mem_erase] at hy
        exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hy.2), hy.1⟩
      obtain ⟨f₀_c, u₀, hf₀_lt, hu₀_lt⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ _) ((VF.erase p₀).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hp₀_not
      let g₀ : Euc n →ₗ[ℝ] ℝ := f₀_c.toLinearMap
      have hg₀_lt : ∀ s ∈ VF.erase p₀, g₀ s < g₀ p₀ := fun s hs =>
        lt_trans (hf₀_lt s (subset_convexHull ℝ _ (Finset.mem_coe.mpr hs))) hu₀_lt
      -- Pick a nonzero `w ∈ ker g₀ ∩ vectorSpan ℝ F`
      have hker_nontriv : ∃ w : Euc n, w ∈ vectorSpan ℝ F ∧ g₀ w = 0 ∧ w ≠ 0 := by
        let φ : vectorSpan ℝ F →ₗ[ℝ] ℝ := g₀.comp (vectorSpan ℝ F).subtype
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
            have := Submodule.finrank_le (LinearMap.range φ)
            simpa using this
          omega
        have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot => by
          rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨⟨w, hw_sp⟩, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact ⟨w, hw_sp, hw_ker, fun h0 => hw_ne (Subtype.ext h0)⟩
      obtain ⟨w₀, hw₀_sp, hw₀_g0, hw₀_ne⟩ := hker_nontriv
      -- `w₀` is not orthogonal to all `s - p₀` (`s ∈ VF`) because `w₀ ∈ vectorSpan F ≤ span (VF -ᵥ p₀)`
      have hnot_orth : ∃ s ∈ VF, inner ℝ w₀ (s - p₀) ≠ 0 := by
        by_contra hall; push Not at hall
        have hvspan : vectorSpan ℝ F ≤ Submodule.span ℝ ((· - p₀) '' (VF : Set (Euc n))) := by
          have h1 : vectorSpan ℝ F ≤ vectorSpan ℝ (VF : Set (Euc n)) := by
            rw [hF_ch, vectorSpan_def, Submodule.span_le]
            rintro _ ⟨x, hx, y, hy, rfl⟩
            have hsub := convexHull_subset_affineSpan (𝕜 := ℝ) (VF : Set (Euc n))
            rw [← direction_affineSpan]
            exact AffineSubspace.vsub_mem_direction (hsub hx) (hsub hy)
          rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hp₀VF)] at h1
          exact h1
        have h0 : inner ℝ w₀ w₀ = 0 := by
          have hw_mem : w₀ ∈ Submodule.span ℝ ((· - p₀) '' (VF : Set (Euc n))) := hvspan hw₀_sp
          refine Submodule.span_induction (p := fun v _ => inner ℝ w₀ v = 0) ?_ ?_ ?_ ?_ hw_mem
          · rintro _ ⟨s, hs, rfl⟩; exact hall s (Finset.mem_coe.mp hs)
          · exact inner_zero_right w₀
          · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
          · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
        rw [real_inner_self_eq_norm_sq] at h0
        exact hw₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      obtain ⟨s_pos, hs_posVF, hs_pos_ne⟩ := hnot_orth
      let w : Euc n := if 0 < inner ℝ w₀ (s_pos - p₀) then w₀ else -w₀
      have hw_sp : w ∈ vectorSpan ℝ F := by
        dsimp [w]; split_ifs; exact hw₀_sp; exact Submodule.neg_mem _ hw₀_sp
      have hw_g0 : g₀ w = 0 := by
        dsimp [w]; split_ifs; exact hw₀_g0; rw [map_neg, hw₀_g0, neg_zero]
      have hw_ne : w ≠ 0 := by
        dsimp [w]; split_ifs; exact hw₀_ne; exact neg_ne_zero.mpr hw₀_ne
      let g₁ : Euc n →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc n) w).toLinearMap
      have hs_pos_gt : g₁ p₀ < g₁ s_pos := by
        change inner ℝ w p₀ < inner ℝ w s_pos
        have hpos : 0 < inner ℝ w (s_pos - p₀) := by
          dsimp [w]; split_ifs with h
          · exact h
          · rw [inner_neg_left]; push Not at h; exact neg_pos.mpr (lt_of_le_of_ne h hs_pos_ne)
        rw [inner_sub_right] at hpos; linarith
      let S_gt : Finset (Euc n) := (VF.erase p₀).filter (fun s => g₁ p₀ < g₁ s)
      have hSgt_ne : S_gt.Nonempty := by
        refine ⟨s_pos, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hs_posVF⟩, hs_pos_gt⟩⟩
        intro heq; rw [heq] at hs_pos_gt; exact lt_irrefl _ hs_pos_gt
      let ratio : Euc n → ℝ := fun s => (g₀ p₀ - g₀ s) / (g₁ s - g₁ p₀)
      obtain ⟨s_star, hs_star_mem, hs_star_min⟩ := Finset.exists_min_image S_gt ratio hSgt_ne
      let t_star : ℝ := ratio s_star
      have ht_star_pos : 0 < t_star := by
        have h1 := (Finset.mem_filter.mp hs_star_mem).1
        have h2 := (Finset.mem_filter.mp hs_star_mem).2
        exact div_pos (sub_pos.mpr (hg₀_lt s_star h1)) (sub_pos.mpr h2)
      let g : Euc n →ₗ[ℝ] ℝ := g₀ + t_star • g₁
      let G : Set (Euc n) := {x ∈ F | ∀ y ∈ F, g y ≤ g x}
      have hGF : IsExposedFace F G := ⟨fun _ hx => hx.1, g, rfl⟩
      have hGB : IsExposedFace B G := exposedFace_of_exposedFace_polytope hB_poly hF hGF
      -- Every `s ∈ VF` satisfies `g s ≤ g p₀`, with equality at `p₀` and `s_star`
      have hg_le_VF : ∀ s ∈ VF, g s ≤ g p₀ := by
        intro s hs
        by_cases hsp : s = p₀
        · rw [hsp]
        · have hs_er : s ∈ VF.erase p₀ := Finset.mem_erase.mpr ⟨hsp, hs⟩
          by_cases hgt : g₁ p₀ < g₁ s
          · have hs_gt : s ∈ S_gt := Finset.mem_filter.mpr ⟨hs_er, hgt⟩
            have hle : t_star ≤ ratio s := hs_star_min s hs_gt
            have hden : 0 < g₁ s - g₁ p₀ := sub_pos.mpr hgt
            have hmul : t_star * (g₁ s - g₁ p₀) ≤ g₀ p₀ - g₀ s := (le_div_iff₀ hden).mp hle
            simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
          · push Not at hgt
            have hlt0 : g₀ s < g₀ p₀ := hg₀_lt s hs_er
            simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            nlinarith
      have hg_le_F : ∀ y ∈ F, g y ≤ g p₀ := by
        intro y hy
        rw [hF_ch] at hy
        exact convexHull_min (fun s hs => hg_le_VF s (Finset.mem_coe.mp hs))
          (convex_halfSpace_le g.isLinear (g p₀)) hy
      have hp₀G : p₀ ∈ G := ⟨hp₀F, hg_le_F⟩
      have hs_star_F : s_star ∈ F :=
        (hVF_coe ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hs_star_mem).1).2).2
      have hs_star_G : s_star ∈ G := by
        refine ⟨hs_star_F, fun y hy => ?_⟩
        have hgs : g s_star = g p₀ := by
          have hden : g₁ s_star - g₁ p₀ ≠ 0 := (sub_pos.mpr (Finset.mem_filter.mp hs_star_mem).2).ne'
          simp only [g, t_star, ratio, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          have hcalc : (g₀ p₀ - g₀ s_star) / (g₁ s_star - g₁ p₀) * (g₁ s_star - g₁ p₀) = g₀ p₀ - g₀ s_star :=
            div_mul_cancel₀ _ hden
          linarith
        rw [hgs]; exact hg_le_F y hy
      -- `G` is a PROPER subset of `F` because `g w = t_star * ‖w‖^2 > 0` while `w ∈ vectorSpan F`!
      have hG_strict : (vertSet B ∩ G).ncard < k := by
        have hsub : vertSet B ∩ G ⊆ vertSet B ∩ F :=
          Set.inter_subset_inter_right _ (fun _ hx => hx.1)
        have hssub : vertSet B ∩ G ⊂ vertSet B ∩ F := by
          rw [Set.ssubset_iff_subset_ne]
          refine ⟨hsub, fun heq => ?_⟩
          have hGF_eq : G = F := by
            rw [(exposedFace_isPolytope_and_verts hB_poly hGB).1,
                (exposedFace_isPolytope_and_verts hB_poly hF).1, heq]
          have hg_const : ∀ y ∈ F, g y = g p₀ := fun y hy =>
            le_antisymm (hg_le_F y hy) ((hGF_eq ▸ hy : y ∈ G).2 p₀ hp₀F)
          have hgw0 : g w = 0 := by
            have hvspan : vectorSpan ℝ F = Submodule.span ℝ ((· - p₀) '' F) :=
              vectorSpan_eq_span_vsub_set_right ℝ hp₀F
            refine Submodule.span_induction (p := fun v _ => g v = 0) ?_ ?_ ?_ ?_ (hvspan ▸ hw_sp)
            · rintro _ ⟨y, hy, rfl⟩; rw [map_sub, hg_const y hy, sub_self]
            · exact map_zero g
            · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
            · intro r x _ hx; rw [map_smul, hx, smul_zero]
          have hgw_pos : 0 < g w := by
            simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw_g0, zero_add]
            change 0 < t_star * inner ℝ w w
            rw [real_inner_self_eq_norm_sq]
            exact mul_pos ht_star_pos (pow_pos (norm_pos_iff.mpr hw_ne) 2)
          linarith
        rw [← hk_card]
        exact Set.ncard_lt_ncard hssub hF_fin
      have hG_ge2 : 2 ≤ (vertSet B ∩ G).ncard := by
        have hp₀_mem : p₀ ∈ vertSet B ∩ G := ⟨(hVF_coe ▸ Finset.mem_coe.mpr hp₀VF).1, hp₀G⟩
        have hs_mem : s_star ∈ vertSet B ∩ G :=
          ⟨(hVF_coe ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hs_star_mem).1).2).1, hs_star_G⟩
        have hne : p₀ ≠ s_star := (Finset.mem_erase.mp (Finset.mem_filter.mp hs_star_mem).1).1.symm
        have hpair : ({p₀, s_star} : Set (Euc n)) ⊆ vertSet B ∩ G :=
          Set.pair_subset hp₀_mem hs_mem
        have h2 : ({p₀, s_star} : Set (Euc n)).ncard = 2 := Set.ncard_pair hne
        rw [← h2]
        exact Set.ncard_le_ncard hpair (hF_fin.subset (Set.inter_subset_inter_right _ (fun _ hx => hx.1)))
      obtain ⟨p, q, hadj, hpG, hqG⟩ := ih _ hG_strict G hGB rfl hG_ge2
      exact ⟨p, q, hadj, hpG.1, hqG.1⟩

/-- Every nonvertex `x ∈ B \ vertSet B` of an `n`-polytope `B` has an edge `p q` of
`polytopeGraph B` contained in `minExposedFace B x`. -/
theorem exists_edge_in_minExposedFace {n : ℕ} {B : Set (Euc n)}
    (hB_body : IsConvexBody B) (hB_poly : IsPolytope B)
    {x : Euc n} (hx : x ∈ B) (hx_nv : x ∉ vertSet B) :
    ∃ p q : vertSet B, (polytopeGraph B).Adj p q ∧
      p.1 ∈ minExposedFace B x ∧ q.1 ∈ minExposedFace B x := by
  let F := minExposedFace B x
  have hF : IsExposedFace B F := minExposedFace_isExposedFace hB_poly hx
  have hxF : x ∈ F := fun _ h => h.2
  have hF_ch := (exposedFace_isPolytope_and_verts hB_poly hF).1
  have hge2 : 2 ≤ (vertSet B ∩ F).ncard := by
    by_contra hlt
    have hfin : (vertSet B ∩ F).Finite := hB_poly.extremePoints_finite.subset Set.inter_subset_left
    have hle1 : (vertSet B ∩ F).ncard ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hemp : vertSet B ∩ F = ∅ := (Set.ncard_eq_zero hfin).mp h0
      rw [hemp, convexHull_empty] at hF_ch
      rw [hF_ch] at hxF; exact hxF
    · obtain ⟨v, hv⟩ := (Set.ncard_eq_one (s := vertSet B ∩ F)).mp h1
      rw [hv, convexHull_singleton] at hF_ch
      have hxv : x = v := Set.mem_singleton_iff.mp (hF_ch ▸ hxF)
      have hvB : v ∈ vertSet B := (Set.mem_inter_iff _ _ _ |>.mp (hv ▸ Set.mem_singleton v)).1
      exact hx_nv (hxv ▸ hvB)
  exact exists_edge_in_exposedFace_of_two_verts hB_poly _ F hF rfl hge2

/-! ## Theorem 6: Unified Global Inward-Tilt Criterion -/

private lemma fiber_normal_margin_of_full {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    {p : Euc n} (hfull : HasFullFiber π K p)
    {z : Euc (n + r)} (hz : z ∈ fiber π K p)
    {d : Euc r} (hd_norm : ‖d‖ = 1)
    (hd_rel : RelIlluminates (fiber π K p) (ι d : Euc (n + r)) z) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ a : LinearMap.ker π, ‖a‖ = 1 →
        (∀ w ∈ fiber π K p, inner ℝ (a : Euc (n + r)) (w - z) ≤ 0) →
        inner ℝ a (ι d) ≤ -c₁ := by
  obtain ⟨z₀, hz₀, hbody⟩ := hfull
  let F : Set (LinearMap.ker π) := fiberInKer π K z₀
  let x : LinearMap.ker π := ⟨z - z₀, by
    rw [LinearMap.mem_ker, map_sub, show π z = p from hz.2, show π z₀ = p from hz₀.2, sub_self]⟩
  have hF_eq : fiber π K p = (fun v : LinearMap.ker π => z₀ + (v : Euc (n + r))) '' F := by
    ext w; constructor
    · rintro ⟨hwK, hwπ⟩
      have hker : w - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hwπ, show π z₀ = p from hz₀.2, sub_self]
      exact ⟨⟨w - z₀, hker⟩, by simpa [F, fiberInKer] using hwK, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, show π (z₀ + (v : Euc (n + r))) = p by rw [map_add, v.2, add_zero]; exact hz₀.2⟩
  -- `ι d` illuminates `x` in `F`
  have hx_ill : Illuminates F (ι d) x := by
    -- Translate `RelIlluminates (fiber π K p) (ι d) z` into `RelIlluminates F (ι d) x`, then use
    -- `relIlluminates_iff_illuminates_of_isConvexBody hbody`
    rcases hd_rel with ⟨hd_ne, s, hs, hzs_int⟩
    obtain ⟨⟨q₀, hq₀_sp⟩, hq₀_int, hq₀_eq⟩ := hzs_int
    have hq₀_eq' : q₀ = z + s • (ι d : Euc (n + r)) := hq₀_eq
    rw [mem_interior_iff_mem_nhds, nhds_induced] at hq₀_int
    obtain ⟨V, hV_nhds, hV_sub⟩ := hq₀_int
    obtain ⟨rV, hrV_pos, hballV⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨by intro h0; apply hd_ne; simp [h0], s, hs, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨rV, hrV_pos, fun v hv => ?_⟩
    have hv_dist : dist (z₀ + (v : Euc (n + r))) q₀ < rV := by
      have h1 : (z₀ + (v : Euc (n + r))) - q₀ = ((v - (x + s • ι d) : LinearMap.ker π) : Euc (n + r)) := by
        rw [hq₀_eq']; simp [x]; abel
      rw [dist_eq_norm, h1]
      simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hv_span : z₀ + (v : Euc (n + r)) ∈ affineSpan ℝ (fiber π K p) := by
      -- Since `F` is a convex body in `ker π`, `affineSpan ℝ F = ⊤`, so `affineSpan (fiber) = z₀ + ker π`!
      obtain ⟨v₀, hv₀⟩ := hbody.interior_nonempty
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hv₀
      obtain ⟨r₀, hr₀, hball₀⟩ := hv₀
      have hv₀_fib : z₀ + (v₀ : Euc (n + r)) ∈ fiber π K p :=
        ⟨hball₀ (Metric.mem_ball_self hr₀),
          show π (z₀ + (v₀ : Euc (n + r))) = p by rw [map_add, v₀.2, add_zero]; exact hz₀.2⟩
      by_cases hveq : v = v₀
      · rw [hveq]; exact subset_affineSpan ℝ _ hv₀_fib
      · have hpos : 0 < ‖v - v₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
        let t : ℝ := r₀ / (2 * ‖v - v₀‖)
        have ht : 0 < t := by positivity
        let w : LinearMap.ker π := v₀ + t • (v - v₀)
        have hw_fib : z₀ + (w : Euc (n + r)) ∈ fiber π K p := by
          refine ⟨hball₀ ?_, show π (z₀ + (w : Euc (n + r))) = p by
            rw [map_add, w.2, add_zero]; exact hz₀.2⟩
          rw [Metric.mem_ball, dist_eq_norm]
          simp only [w, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
          have : t * ‖v - v₀‖ = r₀ / 2 := by
            dsimp [t]
            have hne : ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖ ≠ 0 :=
              norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hveq (Subtype.ext h))
            change (r₀ / (2 * ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖)) *
              ‖(v : Euc (n + r)) - (v₀ : Euc (n + r))‖ = r₀ / 2
            field_simp [hne]
          linarith
        have hcomb : z₀ + (v : Euc (n + r)) =
            t⁻¹ • ((z₀ + (w : Euc (n + r))) -ᵥ (z₀ + (v₀ : Euc (n + r)))) +ᵥ (z₀ + (v₀ : Euc (n + r))) := by
          simp only [w, vsub_eq_sub, vadd_eq_add, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_sub]
          have hsub : z₀ + ((v₀ : Euc (n + r)) + t • ((v : Euc (n + r)) - (v₀ : Euc (n + r)))) -
              (z₀ + (v₀ : Euc (n + r))) = t • ((v : Euc (n + r)) - (v₀ : Euc (n + r))) := by abel
          rw [hsub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
        rw [hcomb]
        exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (fiber π K p)) t⁻¹
          (subset_affineSpan ℝ _ hw_fib) (subset_affineSpan ℝ _ hv₀_fib)
          (subset_affineSpan ℝ _ hv₀_fib)
    have hmem : z₀ + (v : Euc (n + r)) ∈ fiber π K p :=
      hV_sub (show (⟨z₀ + (v : Euc (n + r)), hv_span⟩ : affineSpan ℝ (fiber π K p)) ∈ Subtype.val ⁻¹' V from
        hballV hv_dist)
    exact hmem.1
  -- By compactness of the unit outward normal set of `F` at `x`, `inner a (ι d) ≤ -c₁`
  let S_n : Set (LinearMap.ker π) :=
    {a | ‖a‖ = 1 ∧ ∀ w ∈ fiber π K p, inner ℝ (a : Euc (n + r)) (w - z) ≤ 0}
  by_cases hSne : S_n.Nonempty
  · have hScomp : IsCompact S_n := by
      refine (isCompact_sphere (0 : LinearMap.ker π) 1).of_isClosed_subset ?_ (fun a ha => by
        simp [Metric.mem_sphere, dist_eq_norm, ha.1])
      have : S_n = Metric.sphere (0 : LinearMap.ker π) 1 ∩
          ⋂ w ∈ fiber π K p, {a : LinearMap.ker π | inner ℝ (a : Euc (n + r)) (w - z) ≤ 0} := by
        ext a; simp [S_n, Metric.mem_sphere, dist_eq_norm]
      rw [this]
      exact Metric.isClosed_sphere.inter (isClosed_biInter fun w _ =>
        isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const)
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ :=
      hScomp.exists_isMaxOn hSne
        (Continuous.continuousOn (f := fun a : LinearMap.ker π => inner ℝ a (ι d))
          (continuous_id.inner continuous_const))
    have hneg : inner ℝ a₀ (ι d) < 0 := by
      let N : LinearMap.ker π →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ (LinearMap.ker π) a₀).toLinearMap
      have hNout : IsOutwardNormal F x N := by
        refine ⟨by simpa [F, fiberInKer, x] using hz.1, ?_, fun v hv => ?_⟩
        · intro h0
          have := congrArg (fun f : LinearMap.ker π →ₗ[ℝ] ℝ => f a₀) h0
          simp only [N, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
            real_inner_self_eq_norm_sq, ha₀_mem.1, one_pow, LinearMap.zero_apply] at this
          norm_num at this
        · change inner ℝ a₀ v ≤ inner ℝ a₀ x
          have hsub : inner ℝ a₀ (v - x) ≤ 0 := by
            have hw : z₀ + (v : Euc (n + r)) ∈ fiber π K p :=
              ⟨hv, show π (z₀ + (v : Euc (n + r))) = p by rw [map_add, v.2, add_zero]; exact hz₀.2⟩
            have h1 := ha₀_mem.2 (z₀ + (v : Euc (n + r))) hw
            have hdiff : z₀ + (v : Euc (n + r)) - z = ((v - x : LinearMap.ker π) : Euc (n + r)) := by
              simp [x]; abel
            rw [hdiff] at h1; exact h1
          rw [inner_sub_right] at hsub; linarith
      by_cases hxint : x ∈ interior F
      · exact False.elim (not_isOutwardNormal_of_mem_interior hxint hNout)
      · have hxfr : x ∈ frontier F := by
          rw [hbody.frontier_eq_sdiff]; exact ⟨hNout.1, hxint⟩
        exact (illuminates_iff_forall_outwardNormal_neg hbody hxfr hx_ill.1).mp hx_ill N hNout
    exact ⟨-inner ℝ a₀ (ι d), neg_pos.mpr hneg, fun a ha1 ha2 => by
      have hle : inner ℝ a (ι d) ≤ inner ℝ a₀ (ι d) := ha₀_max ⟨ha1, ha2⟩
      linarith⟩
  · exact ⟨1, one_pos, fun a ha1 ha2 => absurd ⟨a, ha1, ha2⟩ hSne⟩

/-- Helper: for a polytope `B`, if `x_j ∈ B` converges to `x_lim ∈ B`, then eventually
`minExposedFace B x_lim ⊆ minExposedFace B (x_j)`. -/
private lemma minExposedFace_eventually_subset {n : ℕ} {B : Set (Euc n)}
    (hB_poly : IsPolytope B) {x : ℕ → Euc n} {x_lim : Euc n}
    (hxB : ∀ j, x j ∈ B) (hx_tend : Tendsto x atTop (𝓝 x_lim)) :
    ∀ᶠ j in atTop, minExposedFace B x_lim ⊆ minExposedFace B (x j) := by
  let Vfin : Finset (Euc n) := hB_poly.extremePoints_finite.toFinset
  let ℱ_bad : Set (Set (Euc n)) := {F | IsExposedFace B F ∧ x_lim ∉ F}
  let proj : Set (Euc n) → Finset (Euc n) := fun F => Vfin.filter (fun v => v ∈ F)
  let bad_imgs : Finset (Finset (Euc n)) := Vfin.powerset.filter (fun A => ∃ F ∈ ℱ_bad, proj F = A)
  have hrep : ∀ A : {A // A ∈ bad_imgs}, ∃ F ∈ ℱ_bad, proj F = A.1 := fun A =>
    (Finset.mem_filter.mp A.2).2
  choose rep hrep_bad hrep_proj using hrep
  have hrep_ev : ∀ A : {A // A ∈ bad_imgs}, ∀ᶠ j in atTop, x j ∉ rep A := by
    intro A
    obtain ⟨hF_exp, hnot⟩ := hrep_bad A
    obtain ⟨_, f, hf_eq⟩ := hF_exp
    have hclosed : IsClosed (rep A) := by
      rw [hf_eq]
      have : {z ∈ B | ∀ y ∈ B, f y ≤ f z} = B ∩ ⋂ y ∈ B, {z | f y ≤ f z} := by ext z; simp
      rw [this]
      exact hB_poly.isCompact.isClosed.inter (isClosed_biInter fun y _ =>
        isClosed_le continuous_const f.continuous_of_finiteDimensional)
    exact hx_tend.eventually (hclosed.isOpen_compl.mem_nhds hnot)
  have hall_ev : ∀ᶠ j in atTop, ∀ A : {A // A ∈ bad_imgs}, x j ∉ rep A :=
    Filter.eventually_all.mpr hrep_ev
  filter_upwards [hall_ev] with j hj
  intro z hz F ⟨hF_exp, hxjF⟩
  have hxlimF : x_lim ∈ F := by
    by_contra hnot
    have hA_mem : proj F ∈ bad_imgs := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), F, ⟨hF_exp, hnot⟩, rfl⟩
    let A : {A // A ∈ bad_imgs} := ⟨proj F, hA_mem⟩
    have hv_same : vertSet B ∩ rep A = vertSet B ∩ F := by
      ext v
      have hv_mem : v ∈ vertSet B ↔ v ∈ Vfin := hB_poly.extremePoints_finite.mem_toFinset.symm
      have hpeq : proj (rep A) = proj F := hrep_proj A
      constructor
      · rintro ⟨hvB, hvR⟩
        have : v ∈ proj (rep A) := Finset.mem_filter.mpr ⟨hv_mem.mp hvB, hvR⟩
        rw [hpeq, Finset.mem_filter] at this; exact ⟨hvB, this.2⟩
      · rintro ⟨hvB, hvF⟩
        have : v ∈ proj F := Finset.mem_filter.mpr ⟨hv_mem.mp hvB, hvF⟩
        rw [← hpeq, Finset.mem_filter] at this; exact ⟨hvB, this.2⟩
    have hFeq : rep A = F := by
      rw [(exposedFace_isPolytope_and_verts hB_poly (hrep_bad A).1).1,
          (exposedFace_isPolytope_and_verts hB_poly hF_exp).1, hv_same]
    exact hj A (hFeq.symm ▸ hxjF)
  exact hz F ⟨hF_exp, hxlimF⟩

/-- **Lemma 2.3(b) / Unified Global Inward-Tilt Criterion (with optional fixed lights and
compatible matching, full vertex fibers).** -/
theorem inward_tilt_global_matching {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    {m : ℕ} (pM qM : Fin m → Euc n) (hm : IsCompatibleMatching (π '' K) pM qM)
    (L_M : Fin m → Finset (Euc r))
    (hLM_unit : ∀ i, ∀ d ∈ L_M i, ‖d‖ = 1)
    (hLM_rel : ∀ i,
      (∀ z ∈ fiber π K (pM i), ∃ d ∈ L_M i, RelIlluminates (fiber π K (pM i)) (ι d) z) ∧
      (∀ z ∈ fiber π K (qM i), ∃ d ∈ L_M i, RelIlluminates (fiber π K (qM i)) (ι d) z))
    (L_u : Euc n → Finset (Euc r)) (W_u : Euc n → Finset (Euc (n + r)))
    (hLu_unit : ∀ p ∈ unmatchedVerts (π '' K) pM qM, ∀ d ∈ L_u p, ‖d‖ = 1)
    (hLu_rel : ∀ p ∈ unmatchedVerts (π '' K) pM qM, ∀ z ∈ fiber π K p,
      (∃ w ∈ W_u p, Illuminates K w z) ∨
      (∃ d ∈ L_u p, RelIlluminates (fiber π K p) (ι d) z))
    {c : ℝ} (hc : 0 < c)
    (hmargin : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      ∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        p.1 ∈ minExposedFace (π '' K) (π z) → q.1 ∈ minExposedFace (π '' K) (π z) →
        ∃ v ∈ ({p.1, q.1} : Set (Euc n)),
          (∃ i : Fin m, (v = pM i ∨ v = qM i) ∧
            ∃ d ∈ L_M i, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) ∨
          (v ∈ unmatchedVerts (π '' K) pM qM ∧
            ∃ d ∈ L_u v, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c)) :
    illuminationNumber K ≤
      (∑ i : Fin m, (L_M i).card) +
      ∑ p ∈ (hB_poly.extremePoints_finite.subset
          (Set.sdiff_subset : unmatchedVerts (π '' K) pM qM ⊆ vertSet (π '' K))).toFinset,
        ((L_u p).card + (W_u p).card) := by
  let S_unm : Finset (Euc n) :=
    (hB_poly.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts (π '' K) pM qM ⊆ vertSet (π '' K))).toFinset
  have hSunm_mem : ∀ p, p ∈ S_unm ↔ p ∈ unmatchedVerts (π '' K) pM qM := fun p =>
    (hB_poly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset
  have hM_lift : ∀ i : Fin m, ∃ r_M : Euc (n + r),
      Illuminates (π '' K) (π r_M) (pM i) ∧ Illuminates (π '' K) (π r_M) (qM i) ∧
      ∀ x ∈ π '' K, (pM i ∈ minExposedFace (π '' K) x ∨ qM i ∈ minExposedFace (π '' K) x) →
        Illuminates (π '' K) (π r_M) x := by
    intro i
    obtain ⟨h_i, hp_ill, hq_ill⟩ := (hm.1 i).2.2
    obtain ⟨r_M, hr_M⟩ := hπ h_i
    refine ⟨r_M, hr_M.symm ▸ hp_ill, hr_M.symm ▸ hq_ill, fun x hxB hpq => ?_⟩
    have : Nontrivial (Euc n) := by
      refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ)), fun h => ?_⟩⟩
      have h0 := congrArg (fun v : Euc n => v ⟨0, hn⟩) h; simp at h0
    by_cases hxint : x ∈ interior (π '' K)
    · exact illuminates_of_mem_interior (hr_M.symm ▸ hp_ill.1) hxint
    · have hxfr : x ∈ frontier (π '' K) := by rw [hB_body.frontier_eq_sdiff]; exact ⟨hxB, hxint⟩
      rw [illuminates_iff_forall_outwardNormal_neg hB_body hxfr (hr_M.symm ▸ hp_ill.1)]
      intro N hN
      let F_N : Set (Euc n) := {z ∈ π '' K | ∀ w ∈ π '' K, N w ≤ N z}
      have hF_exp : IsExposedFace (π '' K) F_N := ⟨fun _ hz => hz.1, N, rfl⟩
      have hxF : x ∈ F_N := ⟨hxB, hN.2.2⟩
      rcases hpq with hp_face | hq_face
      · have hpF : pM i ∈ F_N := hp_face F_N ⟨hF_exp, hxF⟩
        have hp_fr := hB_body.extremePoints_subset_frontier (hm.1 i).1
        exact (illuminates_iff_forall_outwardNormal_neg hB_body hp_fr (hr_M.symm ▸ hp_ill.1)).mp
          (hr_M.symm ▸ hp_ill) N ⟨(hm.1 i).1.1, hN.2.1, hpF.2⟩
      · have hqF : qM i ∈ F_N := hq_face F_N ⟨hF_exp, hxF⟩
        have hq_fr := hB_body.extremePoints_subset_frontier (hm.1 i).2.1
        exact (illuminates_iff_forall_outwardNormal_neg hB_body hq_fr (hr_M.symm ▸ hq_ill.1)).mp
          (hr_M.symm ▸ hq_ill) N ⟨(hm.1 i).2.1.1, hN.2.1, hqF.2⟩
  choose r_M hrM_p hrM_q hrM_face using hM_lift
  have hU_lift : ∀ p : {p // p ∈ S_unm}, ∃ z₀ ∈ fiber π K p.1, ∃ y ∈ interior K,
      Illuminates (π '' K) (π (y - z₀)) p.1 ∧
      ∀ x ∈ π '' K, p.1 ∈ minExposedFace (π '' K) x → Illuminates (π '' K) (π (y - z₀)) x :=
    fun p => exists_vertex_inward_lift hn π hπ hK hB_body hB_poly ((hSunm_mem p.1).mp p.2).1
  choose z₀_u hz₀_u y_u hy_u hru_p hru_face using hU_lift
  let U : ℝ → Finset (Euc (n + r)) := fun ε =>
    (Finset.univ.biUnion fun i : Fin m =>
      (L_M i).image fun d => (ι d : Euc (n + r)) + ε • r_M i) ∪
    (S_unm.attach.biUnion fun p =>
      ((L_u p.1).image fun d => (ι d : Euc (n + r)) + ε • (y_u p - z₀_u p)) ∪ W_u p.1)
  have hU_card : ∀ ε, (U ε).card ≤
      (∑ i : Fin m, (L_M i).card) + ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) := by
    intro ε
    calc (U ε).card
        ≤ (Finset.univ.biUnion fun i : Fin m =>
            (L_M i).image fun d => (ι d : Euc (n + r)) + ε • r_M i).card +
          (S_unm.attach.biUnion fun p =>
            ((L_u p.1).image fun d => (ι d : Euc (n + r)) + ε • (y_u p - z₀_u p)) ∪ W_u p.1).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ i : Fin m, ((L_M i).image fun d => (ι d : Euc (n + r)) + ε • r_M i).card) +
          ∑ p ∈ S_unm.attach,
            (((L_u p.1).image fun d => (ι d : Euc (n + r)) + ε • (y_u p - z₀_u p)) ∪ W_u p.1).card :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ i : Fin m, (L_M i).card) +
          ∑ p ∈ S_unm.attach, ((L_u p.1).card + (W_u p.1).card) := by
          refine Nat.add_le_add (Finset.sum_le_sum fun i _ => Finset.card_image_le)
            (Finset.sum_le_sum fun p _ => (Finset.card_union_le _ _).trans
              (Nat.add_le_add_right Finset.card_image_le _))
      _ = (∑ i : Fin m, (L_M i).card) + ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) := by
          congr 1; exact Finset.sum_attach S_unm (fun p => (L_u p).card + (W_u p).card)
  suffices hEx : ∃ ε : ℝ, 0 < ε ∧ IlluminatesSet K (U ε) (K.extremePoints ℝ) by
    obtain ⟨ε, _, hUill⟩ := hEx
    exact (illuminationNumber_le_of_illuminates_extremePoints hK hUill).trans (hU_card ε)
  by_contra hno
  push Not at hno
  have hchoose_z : ∀ j : ℕ, ∃ z ∈ K.extremePoints ℝ,
      ∀ v ∈ U (1 / ((j : ℝ) + 1)), ¬ Illuminates K v z := by
    intro j
    have hnot_all := hno (1 / ((j : ℝ) + 1)) (by positivity)
    unfold IlluminatesSet at hnot_all
    push Not at hnot_all
    exact hnot_all
  choose z hz_ext hz_unlit using hchoose_z
  have : Nontrivial (Euc (n + r)) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc (n + r) => v ⟨0, by omega⟩) h; simp at h0
  have hz_fr : ∀ j, z j ∈ frontier K := fun j => hK.extremePoints_subset_frontier (hz_ext j)
  have hFcomp : IsCompact (frontier K) :=
    hK.isCompact.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨z_lim, hz_lim_fr, φ, hφ_mono, hz_tend⟩ := hFcomp.tendsto_subseq hz_fr
  let ε : ℕ → ℝ := fun k => 1 / ((φ k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hπz_lim : π z_lim ∈ π '' K := ⟨z_lim, hK.frontier_subset hz_lim_fr, rfl⟩
  have hcase_vertex_ray : ∀ (q : Euc n) (hq : q ∈ vertSet (π '' K)) (hz_q : z_lim ∈ fiber π K q)
      (d : Euc r) (hd_norm : ‖d‖ = 1) (hd_rel : RelIlluminates (fiber π K q) (ι d : Euc (n + r)) z_lim)
      (r_q : Euc (n + r)) (hr_q : Illuminates (π '' K) (π r_q) q)
      (hmem_U : ∀ k, (ι d : Euc (n + r)) + ε k • r_q ∈ U (ε k)), False := by
    intro q hq hz_q d hd_norm hd_rel r_q hr_q hmem_U
    obtain ⟨c₁, hc₁_pos, hc₁⟩ := fiber_normal_margin_of_full π ι hK (hfull q hq) hz_q hd_norm hd_rel
    have hmar : ∀ᶠ k in atTop, ∀ u ∈ restrictedNormals π K (z (φ k)), inner ℝ u (ι d) ≤ -(c₁ / 2) := by
      by_contra hnot_mar
      have hfreq : ∃ᶠ k in atTop, ∃ u ∈ restrictedNormals π K (z (φ k)), -(c₁ / 2) < inner ℝ u (ι d) := by
        have := Filter.not_eventually.mp hnot_mar
        exact this.mono fun k hk => by push Not at hk; exact hk
      obtain ⟨ψ, hψ_mono, hψ⟩ := Filter.extraction_of_frequently_atTop hfreq
      choose u hu_mem hu_gt using hψ
      have hsph : IsCompact (Metric.sphere (0 : LinearMap.ker π) 1) := isCompact_sphere _ _
      have hu_sph : ∀ t, u t ∈ Metric.sphere (0 : LinearMap.ker π) 1 := fun t => by
        simp [Metric.mem_sphere, dist_eq_norm, (hu_mem t).1]
      obtain ⟨a_lim, _, ρ, hρ_mono, ha_tend⟩ := hsph.tendsto_subseq hu_sph
      have hlim := fiber_normal_limit π hK hB_poly hq (fun s => hz_fr (φ (ψ (ρ s))))
        (hz_tend.comp (hψ_mono.tendsto_atTop.comp hρ_mono.tendsto_atTop)) hz_q
        (fun s => hu_mem (ρ s)) ha_tend
      have hle := hc₁ a_lim hlim.1 hlim.2
      have hge : -(c₁ / 2) ≤ inner ℝ a_lim (ι d) :=
        ge_of_tendsto (ha_tend.inner tendsto_const_nhds) (Eventually.of_forall fun s => (hu_gt (ρ s)).le)
      linarith
    have hev_ill := inward_tilt_limit_test π hπ hK (fun k => hz_fr (φ k)) hz_tend
      (show Illuminates (π '' K) (π r_q) (π z_lim) by rw [hz_q.2]; exact hr_q) rfl
      (fun _ => by rw [ι.norm_map]; exact hd_norm) (half_pos hc₁_pos) hmar hε_pos hε_tend
    obtain ⟨k, hk⟩ := hev_ill.exists
    exact hz_unlit (φ k) _ (hmem_U k) hk
  by_cases hvert : π z_lim ∈ vertSet (π '' K)
  · set q : Euc n := π z_lim
    have hz_q : z_lim ∈ fiber π K q := ⟨hK.frontier_subset hz_lim_fr, rfl⟩
    by_cases hmatched : q ∈ Set.range pM ∪ Set.range qM
    · rcases hmatched with ⟨i, hi⟩ | ⟨i, hi⟩
      · obtain ⟨d, hdL, hd_rel⟩ := (hLM_rel i).1 z_lim (hi.symm ▸ hz_q)
        exact hcase_vertex_ray q hvert hz_q d (hLM_unit i d hdL) (hi ▸ hd_rel) (r_M i)
          (hi ▸ hrM_p i) (fun k => Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩))
      · obtain ⟨d, hdL, hd_rel⟩ := (hLM_rel i).2 z_lim (hi.symm ▸ hz_q)
        exact hcase_vertex_ray q hvert hz_q d (hLM_unit i d hdL) (hi ▸ hd_rel) (r_M i)
          (hi ▸ hrM_q i) (fun k => Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩))
    · have hq_unm : q ∈ unmatchedVerts (π '' K) pM qM := ⟨hvert, hmatched⟩
      let q_sub : {p // p ∈ S_unm} := ⟨q, (hSunm_mem q).mpr hq_unm⟩
      rcases hLu_rel q hq_unm z_lim hz_q with ⟨w, hwW, hw_ill⟩ | ⟨d, hdL, hd_rel⟩
      · have hev := hz_tend.eventually ((isOpen_illuminated_points K w).mem_nhds hw_ill)
        obtain ⟨k, hk⟩ := hev.exists
        have hw_mem : w ∈ U (ε k) := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q_sub, Finset.mem_attach _ _, Finset.mem_union_right _ hwW⟩)
        exact hz_unlit (φ k) w hw_mem hk
      · exact hcase_vertex_ray q hvert hz_q d (hLu_unit q hq_unm d hdL) hd_rel
          (y_u q_sub - z₀_u q_sub) (hru_p q_sub) (fun k => Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨q_sub, Finset.mem_attach _ _,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hdL)⟩))
  · have hVclosed : IsClosed (vertSet (π '' K)) := hB_poly.extremePoints_finite.isClosed
    have hπ_tend : Tendsto (fun k => π (z (φ k))) atTop (𝓝 (π z_lim)) :=
      (π.continuous_of_finiteDimensional.tendsto z_lim).comp hz_tend
    have hev_nv : ∀ᶠ k in atTop, π (z (φ k)) ∉ vertSet (π '' K) :=
      hπ_tend.eventually (hVclosed.isOpen_compl.mem_nhds hvert)
    have hev_face : ∀ᶠ k in atTop,
        minExposedFace (π '' K) (π z_lim) ⊆ minExposedFace (π '' K) (π (z (φ k))) :=
      minExposedFace_eventually_subset hB_poly (fun k => ⟨z (φ k), hK.frontier_subset (hz_fr _), rfl⟩) hπ_tend
    obtain ⟨p₀, q₀, hpq₀_adj, hp₀_face, hq₀_face⟩ :=
      exists_edge_in_minExposedFace hB_body hB_poly hπz_lim hvert
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_nv.and hev_face)
    let z' : ℕ → Euc (n + r) := fun t => z (φ (t + N₀))
    let ε' : ℕ → ℝ := fun t => ε (t + N₀)
    have hz'_tend : Tendsto z' atTop (𝓝 z_lim) := hz_tend.comp (tendsto_add_atTop_nat N₀)
    have hε'_tend : Tendsto ε' atTop (𝓝 0) := hε_tend.comp (tendsto_add_atTop_nat N₀)
    let Cand := (Σ i : Fin m, {d // d ∈ L_M i}) ⊕ (Σ p : {p // p ∈ S_unm}, {d // d ∈ L_u p.1})
    letI : Fintype Cand := inferInstance
    have hpick : ∀ t, ∃ x : Cand,
        (match x with
          | Sum.inl ⟨i, d⟩ =>
              (pM i ∈ minExposedFace (π '' K) (π z_lim) ∨ qM i ∈ minExposedFace (π '' K) (π z_lim)) ∧
              ∀ u ∈ restrictedNormals π K (z' t), inner ℝ u (ι d.1) ≤ -c
          | Sum.inr ⟨p, d⟩ =>
              p.1 ∈ minExposedFace (π '' K) (π z_lim) ∧
              ∀ u ∈ restrictedNormals π K (z' t), inner ℝ u (ι d.1) ≤ -c) := by
      intro t
      have ht := hN₀ (t + N₀) (Nat.le_add_left N₀ t)
      obtain ⟨v, hv_pq, hcase⟩ := hmargin (z' t) (hz_ext _) ht.1 p₀ q₀ hpq₀_adj
        (ht.2 hp₀_face) (ht.2 hq₀_face)
      have hv_face : v ∈ minExposedFace (π '' K) (π z_lim) := by
        rcases hv_pq with rfl | rfl; exact hp₀_face; exact hq₀_face
      rcases hcase with ⟨i, hv_iq, d, hdL, hmar⟩ | ⟨hv_unm, d, hdL, hmar⟩
      · refine ⟨Sum.inl ⟨i, ⟨d, hdL⟩⟩, ?_, hmar⟩
        rcases hv_iq with rfl | rfl; exact Or.inl hv_face; exact Or.inr hv_face
      · exact ⟨Sum.inr ⟨⟨v, (hSunm_mem v).mpr hv_unm⟩, ⟨d, hdL⟩⟩, hv_face, hmar⟩
    choose pick hpick_spec using hpick
    have hex_inf : ∃ x₀ : Cand, ∃ᶠ t in atTop, pick t = x₀ := by
      by_contra hnone; push Not at hnone
      have hev : ∀ᶠ t in atTop, ∀ x : Cand, pick t ≠ x := Filter.eventually_all.mpr hnone
      obtain ⟨t, ht⟩ := hev.exists
      exact ht (pick t) rfl
    obtain ⟨x₀, hx₀_freq⟩ := hex_inf
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := Filter.extraction_of_frequently_atTop hx₀_freq
    rcases x₀ with ⟨i, ⟨d, hdL⟩⟩ | ⟨p, ⟨d, hdL⟩⟩
    · have hspec : ∀ s, (pM i ∈ minExposedFace (π '' K) (π z_lim) ∨ qM i ∈ minExposedFace (π '' K) (π z_lim)) ∧
          ∀ u ∈ restrictedNormals π K (z' (ρ s)), inner ℝ u (ι d) ≤ -c := fun s => by
        have h := hpick_spec (ρ s); rw [hρ_eq s] at h; exact h
      have hev_ill := inward_tilt_limit_test π hπ hK (fun s => hz_fr (φ (ρ s + N₀)))
        (hz'_tend.comp hρ_mono.tendsto_atTop)
        (hrM_face i (π z_lim) hπz_lim (hspec 0).1) rfl
        (fun _ => by rw [ι.norm_map]; exact hLM_unit i d hdL) hc
        (Eventually.of_forall fun s => (hspec s).2)
        (fun s => hε_pos (ρ s + N₀)) (hε'_tend.comp hρ_mono.tendsto_atTop)
      obtain ⟨s, hs⟩ := hev_ill.exists
      have hmem : (ι d : Euc (n + r)) + ε' (ρ s) • r_M i ∈ U (ε' (ρ s)) :=
        Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hdL⟩)
      exact hz_unlit (φ (ρ s + N₀)) _ hmem hs
    · have hspec : ∀ s, p.1 ∈ minExposedFace (π '' K) (π z_lim) ∧
          ∀ u ∈ restrictedNormals π K (z' (ρ s)), inner ℝ u (ι d) ≤ -c := fun s => by
        have h := hpick_spec (ρ s); rw [hρ_eq s] at h; exact h
      have hev_ill := inward_tilt_limit_test π hπ hK (fun s => hz_fr (φ (ρ s + N₀)))
        (hz'_tend.comp hρ_mono.tendsto_atTop)
        (hru_face p (π z_lim) hπz_lim (hspec 0).1) rfl
        (fun _ => by rw [ι.norm_map]; exact hLu_unit p.1 ((hSunm_mem p.1).mp p.2) d hdL) hc
        (Eventually.of_forall fun s => (hspec s).2)
        (fun s => hε_pos (ρ s + N₀)) (hε'_tend.comp hρ_mono.tendsto_atTop)
      obtain ⟨s, hs⟩ := hev_ill.exists
      have hmem : (ι d : Euc (n + r)) + ε' (ρ s) • (y_u p - z₀_u p) ∈ U (ε' (ρ s)) :=
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach _ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hdL)⟩)
      exact hz_unlit (φ (ρ s + N₀)) _ hmem hs

end HadwigerChromatic
