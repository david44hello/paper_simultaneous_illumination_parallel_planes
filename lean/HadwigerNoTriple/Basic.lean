-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Defs
public import HadwigerNoTriple.Comb
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Shared Convex Body, Illumination, Parallelotope, and Envelope Toolkit

Provides the common geometric and measure-theoretic lemmas used across all proof tracks
of version 2 of the paper:
- Convex body closure, frontier, interior volume, and products.
- Illumination step shortening, open convex light cones, compatibility vs. antipodality,
  compactness finite covers, `minLights` attainment and monotonicity, `NoLitTriple.finite`,
  and matching reduction `minLights K X = X.card - maxMatchingCard (compatGraph K X)`.
- Polytope vertex illumination sufficiency and parallelotope illumination number `2^d`.
- Volume ratio bounds, `K + X = 2 • K` at equality, `translateEnvelope` Radon–Nikodym
  characterization, and `volRatio = translateEnvelope` for uniform interior Lebesgue measure.
- Compiled non-vacuous witnesses on `unitCube 3`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple

section ConvexBodyBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsConvexBody.convex {K : Set E} (hK : IsConvexBody K) : Convex ℝ K := hK.1
theorem IsConvexBody.isCompact {K : Set E} (hK : IsConvexBody K) : IsCompact K := hK.2.1
theorem IsConvexBody.isClosed {K : Set E} (hK : IsConvexBody K) : IsClosed K := hK.2.1.isClosed
theorem IsConvexBody.interior_nonempty {K : Set E} (hK : IsConvexBody K) :
    (interior K).Nonempty := hK.2.2

theorem IsConvexBody.nonempty {K : Set E} (hK : IsConvexBody K) : K.Nonempty :=
  hK.2.2.mono interior_subset

theorem IsConvexBody.frontier_eq_sdiff {K : Set E} (hK : IsConvexBody K) :
    frontier K = K \ interior K := by
  rw [frontier, hK.isClosed.closure_eq]

theorem IsConvexBody.frontier_subset {K : Set E} (hK : IsConvexBody K) :
    frontier K ⊆ K := by
  rw [hK.frontier_eq_sdiff]; exact Set.sdiff_subset

theorem IsConvexBody.prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) : IsConvexBody (K₁ ×ˢ K₂) :=
  ⟨hK₁.1.prod hK₂.1, hK₁.2.1.prod hK₂.2.1, by rw [interior_prod_eq]; exact hK₁.2.2.prod hK₂.2.2⟩

theorem IsConvexBody.pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {K : ∀ i, Set (F i)} (hK : ∀ i, IsConvexBody (K i)) :
    IsConvexBody (Set.univ.pi K) :=
  ⟨convex_pi (fun i _ => (hK i).1), isCompact_univ_pi (fun i => (hK i).2.1), by
    rw [interior_pi_set Set.finite_univ]
    exact ⟨fun i => (hK i).2.2.some, fun i _ => (hK i).2.2.some_mem⟩⟩

theorem IsConvexBody.extremePoints_subset_frontier {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    K.extremePoints ℝ ⊆ frontier K := by
  intro x hx
  rw [hK.frontier_eq_sdiff]
  refine ⟨hx.1, fun hxint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  let v : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have hv : v ≠ 0 := by
    intro h0
    have := congr_fun h0 ⟨0, hd⟩
    simp [v] at this
  have hvnorm : ‖v‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have h1 : x + ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
      hvnorm, mul_one]
    exact half_lt_self hr
  have h2 : x - ε • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le, hvnorm, mul_one]
    exact half_lt_self hr
  have hmem : x ∈ openSegment ℝ (x + ε • v) (x - ε • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    ring
  have heq := hx.2 h1 h2 hmem
  have : ε • v = 0 := by
    have := sub_eq_zero.mpr heq.symm
    simpa using this
  rcases smul_eq_zero.mp this with hε0 | hv0
  · exact hε.ne' hε0
  · exact hv hv0

theorem IsConvexBody.volume_frontier_zero {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    volume (frontier K) = 0 :=
  hK.1.addHaar_frontier volume

theorem IsConvexBody.volume_interior_eq {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    volume (interior K) = volume K := by
  have hF : volume (frontier K) = 0 := hK.volume_frontier_zero
  rw [← measure_sdiff_null (μ := volume) (s := K) hF]
  congr 1
  rw [hK.frontier_eq_sdiff, sdiff_sdiff_cancel_left interior_subset]

theorem IsConvexBody.volume_pos {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    0 < volume K := by
  rw [← hK.volume_interior_eq]
  exact isOpen_interior.measure_pos volume hK.2.2

theorem IsConvexBody.volume_lt_top {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    volume K < ⊤ :=
  hK.2.1.measure_lt_top

theorem IsConvexBody.volume_toReal_pos {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    0 < (volume K).toReal :=
  ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne

end ConvexBodyBasics

section IlluminationBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Illuminates.mono {K : Set E} (hconv : Convex ℝ K) {x u : E} {s t : ℝ}
    (hx : x ∈ K) (hs : 0 < s) (hxs : x + s • u ∈ interior K) (ht0 : 0 < t) (hts : t ≤ s) :
    x + t • u ∈ interior K := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact hxs
  · have hmem : x + t • u ∈ openSegment ℝ (x + s • u) x := by
      refine ⟨t / s, 1 - t / s, div_pos ht0 hs, sub_pos.mpr ((div_lt_one hs).mpr hlt),
        by ring, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ t hs.ne']
      module
    exact hconv.openSegment_interior_closure_subset_interior hxs (subset_closure hx) hmem

theorem isOpen_illuminated_points (K : Set E) (u : E) :
    IsOpen {x : E | Illuminates K u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hu, s, hs, hxs⟩
  have hcont : Continuous fun y : E => y + s • u := continuous_id.add continuous_const
  have hopen : IsOpen ((fun y : E => y + s • u) ⁻¹' interior K) := isOpen_interior.preimage hcont
  exact Filter.mem_of_superset (hopen.mem_nhds hxs) fun y hy => ⟨hu, s, hs, hy⟩

theorem isOpen_illuminating_dirs (K : Set E) (x : E) :
    IsOpen {u : E | Illuminates K u x} := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu, s, hs, hxs⟩
  have h1 : IsOpen ({v : E | v ≠ 0} : Set E) := isOpen_ne
  have h2 : IsOpen ((fun v : E => x + s • v) ⁻¹' interior K) :=
    isOpen_interior.preimage (continuous_const.add (continuous_const.smul continuous_id))
  exact Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨hu, hxs⟩) fun v hv => ⟨hv.1, s, hs, hv.2⟩

theorem convex_illuminating_dirs {K : Set E} (hconv : Convex ℝ K) {x : E}
    (hx : x ∈ frontier K) (hK : IsClosed K) :
    Convex ℝ {u : E | Illuminates K u x} := by
  have hxK : x ∈ K := by rw [frontier, hK.closure_eq] at hx; exact hx.1
  have hxnot : x ∉ interior K := hx.2
  rintro u₁ ⟨_, s₁, hs₁, h₁⟩ u₂ ⟨_, s₂, hs₂, h₂⟩ a b ha hb hab
  let s := min s₁ s₂
  have hs : 0 < s := lt_min hs₁ hs₂
  have h₁' : x + s • u₁ ∈ interior K := Illuminates.mono hconv hxK hs₁ h₁ hs (min_le_left _ _)
  have h₂' : x + s • u₂ ∈ interior K := Illuminates.mono hconv hxK hs₂ h₂ hs (min_le_right _ _)
  have hcomb : x + s • (a • u₁ + b • u₂) ∈ interior K := by
    have : x + s • (a • u₁ + b • u₂) = a • (x + s • u₁) + b • (x + s • u₂) := by
      calc x + s • (a • u₁ + b • u₂)
          = (a + b) • x + (a • (s • u₁) + b • (s • u₂)) := by
              rw [hab, one_smul, smul_add, smul_comm s a u₁, smul_comm s b u₂]
        _ = a • (x + s • u₁) + b • (x + s • u₂) := by
              rw [add_smul, smul_add, smul_add]; abel
    rw [this]
    exact hconv.interior h₁' h₂' ha hb hab
  refine ⟨?_, s, hs, hcomb⟩
  intro h0
  rw [h0, smul_zero, add_zero] at hcomb
  exact hxnot hcomb

theorem illuminates_smul_pos {K : Set E} {u x : E} {c : ℝ} (hc : 0 < c)
    (h : Illuminates K u x) : Illuminates K (c • u) x := by
  rcases h with ⟨hu, s, hs, hxs⟩
  refine ⟨smul_ne_zero hc.ne' hu, s / c, div_pos hs hc, ?_⟩
  rw [smul_smul, div_mul_cancel₀ s hc.ne']
  exact hxs

theorem illuminates_of_mem_interior {K : Set E} {u x : E} (hu : u ≠ 0) (hx : x ∈ interior K) :
    Illuminates K u x := by
  have hcont : Continuous (fun s : ℝ => x + s • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun s : ℝ => x + s • u) ⁻¹' interior K) := isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => x + s • u) ⁻¹' interior K := by simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨hu, ε / 2, half_pos hε, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem illuminates_sub_of_mem_interior {K : Set E} {x t : E} (hxt : x ≠ t)
    (ht : t ∈ interior K) : Illuminates K (t - x) x := by
  exact ⟨sub_ne_zero.mpr hxt.symm, 1, one_pos, by simpa using ht⟩

theorem illuminates_add_closure {K : Set E} (hconv : Convex ℝ K) {x u v : E}
    (hx : x ∈ frontier K) (hK : IsClosed K)
    (hu : Illuminates K u x) (hv : v ∈ closure {w : E | Illuminates K w x}) :
    Illuminates K (u + v) x := by
  have hopen : IsOpen {w : E | Illuminates K w x} := isOpen_illuminating_dirs K x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u hu
  have hv_mem := Metric.mem_closure_iff.mp hv ε hε
  obtain ⟨w, hw, hdist⟩ := hv_mem
  have hu' : u + (v - w) ∈ {z : E | Illuminates K z x} := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rwa [dist_eq_norm] at hdist
  have hhalf := convex_illuminating_dirs hconv hx hK hu' hw (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := illuminates_smul_pos (c := (2 : ℝ)) (by norm_num) hhalf
  have heq : (2 : ℝ) • ((1 / 2 : ℝ) • (u + (v - w)) + (1 / 2 : ℝ) • w) = u + v := by
    rw [smul_add, smul_smul, smul_smul]
    norm_num
    abel
  rwa [heq] at h2

theorem areCompatible_iff_sub_mem_interior_sub {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    AreCompatible K x y ↔ x - y ∈ interior K - interior K := by
  constructor
  · rintro ⟨_, u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
    let s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have h₁' := Illuminates.mono hK.1 hx hs₁ h₁ hs (min_le_left _ _)
    have h₂' := Illuminates.mono hK.1 hy hs₂ h₂ hs (min_le_right _ _)
    exact Set.mem_sub.mpr ⟨x + s • u, h₁', y + s • u, h₂', by abel⟩
  · intro hsub
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp hsub
    refine ⟨hxy, ?_⟩
    by_cases hpx : p = x
    · subst hpx
      have hqy : q = y := by
        have := congr_arg (fun z => p - z) hpq
        simpa using this
      subst hqy
      exact ⟨p - q, illuminates_of_mem_interior (sub_ne_zero.mpr hxy) hp,
        illuminates_of_mem_interior (sub_ne_zero.mpr hxy) hq⟩
    · refine ⟨p - x, ⟨sub_ne_zero.mpr hpx, 1, one_pos, by simpa using hp⟩,
        ⟨sub_ne_zero.mpr hpx, 1, one_pos, ?_⟩⟩
      have : y + (1 : ℝ) • (p - x) = q := by
        rw [one_smul]
        have := eq_add_of_sub_eq hpq
        have h1 : p - x = q - y := by
          have h2 : p - q = x - y := hpq
          calc p - x = (p - q) + (q - x) := by abel
            _ = (x - y) + (q - x) := by rw [h2]
            _ = q - y := by abel
        rw [h1]
        abel
      rw [this]
      exact hq

theorem areCompatible_iff_inter_interior_nonempty {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    AreCompatible K x y ↔ ((fun t => t + x) '' interior K ∩ (fun t => t + y) '' interior K).Nonempty := by
  rw [areCompatible_iff_sub_mem_interior_sub hK hx hy hxy]
  constructor
  · intro h
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp h
    refine ⟨q + x, ⟨q, hq, rfl⟩, ⟨p, hp, ?_⟩⟩
    calc p + y = (p - q) + q + y := by abel
      _ = (x - y) + q + y := by rw [hpq]
      _ = q + x := by abel
  · rintro ⟨z, ⟨q, hq, hqx⟩, ⟨p, hp, hpy⟩⟩
    refine Set.mem_sub.mpr ⟨p, hp, q, hq, ?_⟩
    have h1 : q + x = p + y := hqx.trans hpy.symm
    calc p - q = (p + y) - (q + x) + (x - y) := by abel
      _ = 0 + (x - y) := by rw [h1, sub_self]
      _ = x - y := zero_add _

theorem not_areCompatible_of_areAntipodal {K : Set E} {x y : E}
    (h : AreAntipodal K x y) : ¬ AreCompatible K x y := by
  rcases h with ⟨_, _, ℓ, hlt, hbound⟩
  rintro ⟨_, u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
  -- For any interior point `p`, `ℓ x < ℓ p < ℓ y`
  have hstrict : ∀ p ∈ interior K, ℓ x < ℓ p ∧ ℓ p < ℓ y := by
    intro p hp
    have hdiff : ℓ (y - x) ≠ 0 := by rw [map_sub]; linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hvne : y - x ≠ 0 := fun h0 => hdiff (by rw [h0, map_zero])
    let ε := r / (2 * ‖y - x‖)
    have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hvne))
    have hplus : p + ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by
        dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
      rw [this]; exact half_lt_self hr
    have hminus : p - ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by
        dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
      rw [this]; exact half_lt_self hr
    have h1 := (hbound _ hplus).2
    have h2 := (hbound _ hminus).1
    rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
    rw [map_sub, map_smul, map_sub, smul_eq_mul] at h2
    have hpos : 0 < ε * (ℓ y - ℓ x) := mul_pos hε (sub_pos.mpr hlt)
    exact ⟨by linarith, by linarith⟩
  have h1' := (hstrict _ h₁).1
  have h2' := (hstrict _ h₂).2
  rw [map_add, map_smul, smul_eq_mul] at h1' h2'
  have hu1 : 0 < ℓ u := by nlinarith
  have hu2 : ℓ u < 0 := by nlinarith
  linarith

theorem not_areCompatible_iff_areAntipodal [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsConvexBody K) {x y : E} (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hxy : x ≠ y) :
    ¬ AreCompatible K x y ↔ AreAntipodal K x y := by
  constructor
  · intro hnot
    have hxK : x ∈ K := hK.frontier_subset hx
    have hyK : y ∈ K := hK.frontier_subset hy
    have hdisj : x - y ∉ interior K - interior K := by
      rwa [← areCompatible_iff_sub_mem_interior_sub hK hxK hyK hxy]
    have hconv_sub : Convex ℝ (interior K - interior K) := hK.1.interior.sub hK.1.interior
    have hopen_sub : IsOpen (interior K - interior K) := by
      have : interior K - interior K = ⋃ b ∈ interior K, (fun a => a - b) '' interior K := by
        ext z
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact Set.mem_biUnion hb ⟨a, ha, rfl⟩
        · intro hz
          obtain ⟨b, hb, a, ha, rfl⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
      rw [this]
      exact isOpen_biUnion fun b _ => (Homeomorph.subRight b).isOpenMap _ isOpen_interior
    obtain ⟨ℓ, hlt⟩ := geometric_hahn_banach_open_point hconv_sub hopen_sub hdisj
    have hcl : closure (interior K) = K := by
      apply Set.Subset.antisymm
      · exact hK.isClosed.closure_subset_iff.mpr interior_subset
      · intro z hz
        obtain ⟨p₀, hp₀⟩ := hK.2.2
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (1 / 2 : ℝ) (ε / (2 * (‖p₀ - z‖ + 1)))
        have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨(1 - δ) • z + δ • p₀, ?_, ?_⟩
        · have hseg : (1 - δ) • z + δ • p₀ ∈ openSegment ℝ p₀ z :=
            ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
          exact hK.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hz) hseg
        · rw [dist_eq_norm]
          have hsub : z - ((1 - δ) • z + δ • p₀) = (-δ) • (p₀ - z) := by
            rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
          rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
          calc δ * ‖p₀ - z‖ ≤ (ε / (2 * (‖p₀ - z‖ + 1))) * ‖p₀ - z‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
            _ < (ε / (2 * (‖p₀ - z‖ + 1))) * (‖p₀ - z‖ + 1) := by
                gcongr; linarith
            _ = ε / 2 := by field_simp [show ‖p₀ - z‖ + 1 ≠ 0 by positivity]
            _ < ε := half_lt_self hε
    have hle_K : ∀ p ∈ K, ∀ q ∈ K, ℓ (p - q) ≤ ℓ (x - y) := by
      intro p hp q hq
      have hcont : Continuous fun z : E × E => ℓ (z.1 - z.2) :=
        ℓ.continuous.comp (continuous_fst.sub continuous_snd)
      have hmem : (p, q) ∈ closure (interior K ×ˢ interior K) := by
        rw [closure_prod_eq, hcl]; exact ⟨hp, hq⟩
      have hsub : (interior K ×ˢ interior K) ⊆ {z : E × E | ℓ (z.1 - z.2) ≤ ℓ (x - y)} := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact (hlt (a - b) (Set.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩)).le
      exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hsub hmem
    refine ⟨hxK, hyK, (-ℓ).toLinearMap, ?_, ?_⟩
    · obtain ⟨p₀, hp₀⟩ := hK.2.2
      have hpos : 0 < ℓ (x - y) := by
        have h0 := hlt (p₀ - p₀) (Set.mem_sub.mpr ⟨p₀, hp₀, p₀, hp₀, rfl⟩)
        simpa using h0
      rw [map_sub] at hpos
      change -ℓ x < -ℓ y
      linarith
    · intro z hz
      have h1 := hle_K x hxK z hz
      have h2 := hle_K z hz y hyK
      rw [map_sub, map_sub] at h1 h2
      change -ℓ x ≤ -ℓ z ∧ -ℓ z ≤ -ℓ y
      exact ⟨by linarith, by linarith⟩
  · exact not_areCompatible_of_areAntipodal

theorem minLights_le_of_illuminatesSet {K X : Set E} {U : Finset E}
    (h : IlluminatesSet K U X) : minLights K X ≤ U.card :=
  Nat.sInf_le ⟨U, le_rfl, h⟩

theorem exists_finset_illuminates_subset [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, IlluminatesSet K U X := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hFcomp : IsCompact (frontier K) := hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset
  have hne : ∃ v : E, v ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Subsingleton E := subsingleton_iff.mpr (fun a b => by rw [hall a, hall b])
    have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hcover : frontier K ⊆ ⋃ x ∈ frontier K, {y : E | Illuminates K (p - x) y} := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    have hxp : x ≠ p := fun h => hx.2 (h ▸ hp)
    exact illuminates_sub_of_mem_interior hxp hp
  obtain ⟨t, _, htfin, htcov⟩ := hFcomp.elim_finite_subcover_image
    (fun x _ => isOpen_illuminated_points K (p - x)) hcover
  refine ⟨insert v₀ (htfin.toFinset.image (fun x => p - x)), ?_⟩
  intro x hx
  have hxK := hX hx
  by_cases hxint : x ∈ interior K
  · exact ⟨v₀, Finset.mem_insert_self _ _, illuminates_of_mem_interior hv₀ hxint⟩
  · have hxF : x ∈ frontier K := by rw [hK.frontier_eq_sdiff]; exact ⟨hxK, hxint⟩
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (htcov hxF)
    exact ⟨p - y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (htfin.mem_toFinset.mpr hy)), hyx⟩

theorem exists_finset_illuminates_frontier {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) :
    ∃ U : Finset (Fin d → ℝ), IlluminatesSet K U (frontier K) :=
  exists_finset_illuminates_subset (by simp; omega) hK hK.frontier_subset

theorem exists_minLights_attained [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, U.card = minLights K X ∧ IlluminatesSet K U X := by
  obtain ⟨U₀, hU₀⟩ := exists_finset_illuminates_subset hdim hK hX
  have hne : {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}.Nonempty :=
    ⟨U₀.card, U₀, le_rfl, hU₀⟩
  obtain ⟨U, hUle, hUill⟩ := Nat.sInf_mem hne
  have hge : minLights K X ≤ U.card := minLights_le_of_illuminatesSet hUill
  exact ⟨U, le_antisymm hUle hge, hUill⟩

theorem minLights_mono [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {K X₁ X₂ : Set E} (hK : IsConvexBody K) (hX₂ : X₂ ⊆ K) (h12 : X₁ ⊆ X₂) :
    minLights K X₁ ≤ minLights K X₂ := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hdim hK hX₂
  rw [← hcard]
  exact minLights_le_of_illuminatesSet (fun x hx => hU x (h12 hx))

theorem minLights_empty (K : Set E) : minLights K ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact minLights_le_of_illuminatesSet (U := ∅) (fun _ h => h.elim)

theorem NoLitTriple.finite {d : ℕ} (hd : 1 ≤ d) {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ frontier K) (hNoT : NoLitTriple K X) :
    X.Finite := by
  obtain ⟨U, hU⟩ := exists_finset_illuminates_frontier hd hK
  have hsub : X ⊆ ⋃ u ∈ (U : Set (Fin d → ℝ)), {x ∈ X | Illuminates K u x} := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := hU x (hX hx)
    exact Set.mem_biUnion hu ⟨hx, hux⟩
  refine (U.finite_toSet.biUnion fun u _ => ?_).subset hsub
  -- Each fiber has size at most 2
  by_cases h1 : ({x ∈ X | Illuminates K u x}).Nonempty
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ({x ∈ X | Illuminates K u x ∧ x ≠ a}).Nonempty
    · obtain ⟨b, hb⟩ := h2
      have hsub2 : {x ∈ X | Illuminates K u x} ⊆ {a, b} := by
        intro c hc
        rcases hNoT u a ha.1 b hb.1 c hc.1 ha.2 hb.2.1 hc.2 with hab | hac | hbc
        · exact absurd hab.symm hb.2.2
        · exact Or.inl hac.symm
        · exact Or.inr hbc.symm
      exact (Set.toFinite ({a, b} : Set (Fin d → ℝ))).subset hsub2
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      have hsub1 : {x ∈ X | Illuminates K u x} ⊆ {a} := by
        intro c hc
        by_contra hca
        have : c ∈ ({x ∈ X | Illuminates K u x ∧ x ≠ a}) := ⟨hc.1, hc.2, hca⟩
        rw [h2] at this
        exact this
      exact (Set.finite_singleton a).subset hsub1
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    rw [h1]; exact Set.finite_empty

theorem minLights_eq_card_of_pairwise_antipodal [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    {X : Finset E} (hX : (X : Set E) ⊆ frontier K)
    (hAnt : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal K x y) :
    minLights K (X : Set E) = X.card := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hK.2.2
    refine le_trans (minLights_le_of_illuminatesSet (U := X.image (fun x => p - x)) ?_)
      Finset.card_image_le
    intro x hx
    refine ⟨p - x, Finset.mem_image_of_mem _ hx, ?_⟩
    have hxp : x ≠ p := fun h => (hX hx).2 (h ▸ hp)
    exact illuminates_sub_of_mem_interior hxp hp
  · obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hdim hK (hX.trans hK.frontier_subset)
    rw [← hcard]
    have hch : ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x := fun x hx => hU x hx
    choose f hfU hfill using hch
    have hinj : Set.InjOn (fun x => if hx : x ∈ X then f x hx else 0) (X : Set E) := by
      intro x hx y hy hxy
      have hx' : x ∈ X := hx
      have hy' : y ∈ X := hy
      simp only [hx', hy', ↓reduceDIte] at hxy
      by_contra hne
      have hnot := not_areCompatible_of_areAntipodal (hAnt x hx' y hy' hne)
      exact hnot ⟨hne, f x hx', hfill x hx', hxy ▸ hfill y hy'⟩
    have himg : (X.image (fun x => if hx : x ∈ X then f x hx else 0)) ⊆ U := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      simp only [hx, ↓reduceDIte]; exact hfU x hx
    calc X.card = (X.image (fun x => if hx : x ∈ X then f x hx else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ U.card := Finset.card_le_card himg

theorem minLights_eq_sub_maxMatchingCard [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    {X : Finset E} (hX : (X : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (X : Set E)) :
    minLights K (X : Set E) = X.card - Comb.maxMatchingCard (compatGraph K X) := by
  let G := compatGraph K X
  have hle : minLights K (X : Set E) ≤ X.card - Comb.maxMatchingCard G := by
    obtain ⟨M, hM, hMcard⟩ := Comb.exists_maxMatching G
    have hMsub : ∀ e ∈ M, ∃ u : E, ∀ x : X, x ∈ e → Illuminates K u x.1 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := hM.1 _ he
        obtain ⟨u, hua, hub⟩ := hadj.2
        refine ⟨u, fun x hx => ?_⟩
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hua
        · exact hub
    choose f hf using hMsub
    let Mverts : Finset X := Finset.univ.filter fun x => ∃ e ∈ M, x ∈ e
    have hMverts_card : Mverts.card = 2 * M.card := by
      have hdisj : (M : Set (Sym2 X)).PairwiseDisjoint (fun e => Finset.univ.filter (fun x : X => x ∈ e)) := by
        intro e₁ he₁ e₂ he₂ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hM.2 e₁ he₁ e₂ he₂ hne x (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      have hunion : Mverts = M.biUnion (fun e => Finset.univ.filter (fun x : X => x ∈ e)) := by
        ext x; simp [Mverts]
      rw [hunion, Finset.card_biUnion hdisj]
      have h2 : ∀ e ∈ M, (Finset.univ.filter (fun x : X => x ∈ e)).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => (hM.1 _ he).1 (congr_arg Subtype.val h)
          have : Finset.univ.filter (fun x : X => x ∈ s(a, b)) = {a, b} := by
            ext x; simp [Sym2.mem_iff]
          rw [this, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    let unmatched : Finset X := Finset.univ \ Mverts
    have hunm_card : unmatched.card = X.card - 2 * M.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe, hMverts_card]
    obtain ⟨p, hp⟩ := hK.2.2
    let U₁ : Finset E := M.attach.image (fun e => f e.1 e.2)
    let U₂ : Finset E := unmatched.image (fun x => p - x.1)
    have hUill : IlluminatesSet K (U₁ ∪ U₂) (X : Set E) := by
      intro x hx
      let x' : X := ⟨x, hx⟩
      by_cases hm : x' ∈ Mverts
      · obtain ⟨e, heM, hxe⟩ := (Finset.mem_filter.mp hm).2
        refine ⟨f e heM, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨e, heM⟩, Finset.mem_attach _ _, rfl⟩),
          hf e heM x' hxe⟩
      · have hunm : x' ∈ unmatched := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩
        have hxp : x ≠ p := fun h => (hX hx).2 (h ▸ hp)
        exact ⟨p - x, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x', hunm, rfl⟩),
          illuminates_sub_of_mem_interior hxp hp⟩
    have hcard_le : (U₁ ∪ U₂).card ≤ X.card - M.card := by
      have h1 : U₁.card ≤ M.card := (Finset.card_image_le).trans (by simp)
      have h2 : U₂.card ≤ unmatched.card := Finset.card_image_le
      have h2M : 2 * M.card ≤ X.card := by
        rw [← hMverts_card, ← Fintype.card_coe (s := X)]
        exact Finset.card_le_univ Mverts
      have hu := Finset.card_union_le U₁ U₂
      omega
    rw [← hMcard]
    exact le_trans (minLights_le_of_illuminatesSet hUill) hcard_le
  have hge : X.card - Comb.maxMatchingCard G ≤ minLights K (X : Set E) := by
    obtain ⟨U, hUcard, hU⟩ := exists_minLights_attained hdim hK (hX.trans hK.frontier_subset)
    have hch : ∀ x : X, ∃ u ∈ U, Illuminates K u x.1 := fun x => hU x.1 x.2
    choose g hgU hgill using hch
    let fib (u : E) : Finset X := Finset.univ.filter (fun x : X => g x = u)
    have hfib_le2 : ∀ u : E, (fib u).card ≤ 2 := by
      intro u
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hc' := (Finset.mem_filter.mp hc).2
      rcases hNoT u a.1 a.2 b.1 b.2 c.1 c.2 (ha' ▸ hgill a) (hb' ▸ hgill b) (hc' ▸ hgill c) with h | h | h
      · exact hab (Subtype.ext h)
      · exact hac (Subtype.ext h)
      · exact hbc (Subtype.ext h)
    let U2 : Finset E := U.filter (fun u => (fib u).card = 2)
    have hpair : ∀ u ∈ U2, ∃ e : Sym2 X, e ∈ G.edgeSet ∧ ∀ x : X, x ∈ e ↔ x ∈ fib u := by
      intro u hu
      have hc2 : (fib u).card = 2 := (Finset.mem_filter.mp hu).2
      obtain ⟨a, b, hab, hfib_eq⟩ := Finset.card_eq_two.mp hc2
      have ha : a ∈ fib u := by rw [hfib_eq]; simp
      have hb : b ∈ fib u := by rw [hfib_eq]; simp
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      refine ⟨s(a, b), ?_, fun x => by rw [hfib_eq, Sym2.mem_iff]; simp⟩
      show G.Adj a b
      exact ⟨fun h => hab (Subtype.ext h), u, ha' ▸ hgill a, hb' ▸ hgill b⟩
    choose eOf heOf_edge heOf_mem using hpair
    let M : Finset (Sym2 X) := U2.attach.image (fun u => eOf u.1 u.2)
    have hM_match : Comb.IsGraphMatching G M := by
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp he
        exact heOf_edge u hu
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        obtain ⟨⟨u₁, hu₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨⟨u₂, hu₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
        have hx₁' := (Finset.mem_filter.mp ((heOf_mem u₁ hu₁ x).mp hx₁)).2
        have hx₂' := (Finset.mem_filter.mp ((heOf_mem u₂ hu₂ x).mp hx₂)).2
        have hu12 : u₁ = u₂ := hx₁'.symm.trans hx₂'
        subst hu12
        exact hne rfl
    have hM_card : M.card = U2.card := by
      have hinj : Set.InjOn (fun u : U2 => eOf u.1 u.2) (U2.attach : Set U2) := by
        intro u₁ _ u₂ _ heq
        dsimp only at heq
        have hc2 : (fib u₁.1).card = 2 := (Finset.mem_filter.mp u₁.2).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (fib u₁.1).card)
        have hx1 : x ∈ eOf u₁.1 u₁.2 := (heOf_mem u₁.1 u₁.2 x).mpr hx
        rw [heq] at hx1
        have hx2 : x ∈ fib u₂.1 := (heOf_mem u₂.1 u₂.2 x).mp hx1
        have hg1 := (Finset.mem_filter.mp hx).2
        have hg2 := (Finset.mem_filter.mp hx2).2
        exact Subtype.ext (hg1.symm.trans hg2)
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
    have hsum : X.card = ∑ u ∈ U, (fib u).card := by
      have hdisj : (U : Set E).PairwiseDisjoint fib := by
        intro u₁ _ u₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      have h1 : (Finset.univ : Finset X).card = ∑ u ∈ U, (fib u).card := by
        rw [← Finset.card_biUnion hdisj]
        congr 1; ext x; simp [fib, hgU x]
      simpa [Fintype.card_coe] using h1
    have hbound : ∑ u ∈ U, (fib u).card ≤ U.card + U2.card := by
      have hsplit : ∑ u ∈ U, (fib u).card =
          ∑ u ∈ U2, (fib u).card + ∑ u ∈ U \ U2, (fib u).card := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hsplit]
      have hA : ∑ u ∈ U2, (fib u).card = 2 * U2.card := by
        rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2), Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hB : ∑ u ∈ U \ U2, (fib u).card ≤ (U \ U2).card := by
        calc ∑ u ∈ U \ U2, (fib u).card ≤ ∑ _u ∈ U \ U2, 1 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have hle2 := hfib_le2 u
              have hne2 : (fib u).card ≠ 2 := by
                intro h2
                exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h2⟩)
              omega
          _ = (U \ U2).card := by simp
      have hU2le : U2.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hsdiff : (U \ U2).card = U.card - U2.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      omega
    have hMle : M.card ≤ Comb.maxMatchingCard G := Comb.card_le_maxMatchingCard hM_match
    omega
  exact le_antisymm hle hge

end IlluminationBasics

section PolytopeAndParallelotope

theorem IsPolytope.convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : IsPolytope K) : Convex ℝ K := by
  rcases h with ⟨S, rfl⟩; exact convex_convexHull ℝ (S : Set E)

theorem IsPolytope.isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : IsPolytope K) : IsCompact K := by
  rcases h with ⟨S, rfl⟩; exact S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem IsPolytope.extremePoints_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (h : IsPolytope K) : (K.extremePoints ℝ).Finite := by
  rcases h with ⟨S, rfl⟩
  exact S.finite_toSet.subset (extremePoints_convexHull_subset)

theorem IsPolytope.convexHull_extremePoints {d : ℕ} {K : Set (Fin d → ℝ)}
    (h : IsPolytope K) : convexHull ℝ (K.extremePoints ℝ) = K := by
  have hcl := closure_convexHull_extremePoints h.isCompact h.convex
  have hfin := h.extremePoints_finite
  have hcomp : IsCompact (convexHull ℝ (K.extremePoints ℝ)) := hfin.isCompact_convexHull (𝕜 := ℝ)
  rw [← hcomp.isClosed.closure_eq, hcl]

theorem minLights_extremePoints_eq_illuminationNumber {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hPoly : IsPolytope K) :
    minLights K (K.extremePoints ℝ) = illuminationNumber K := by
  apply le_antisymm
  · exact minLights_mono (by simp; omega) hK hK.frontier_subset (hK.extremePoints_subset_frontier hd)
  · obtain ⟨U, hcard, hU⟩ := exists_minLights_attained (by simp; omega) hK
      ((hK.extremePoints_subset_frontier hd).trans hK.frontier_subset)
    rw [← hcard]
    refine minLights_le_of_illuminatesSet fun x hx => ?_
    have hxK : x ∈ K := hK.frontier_subset hx
    rw [← hPoly.convexHull_extremePoints] at hxK
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hxK
    have hpos : ∃ i, 0 < w i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw₀ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    obtain ⟨u, huU, hu_ne, s, hs, hs_int⟩ := hU (z i₀) (hz i₀)
    refine ⟨u, huU, hu_ne, w i₀ * s, mul_pos hi₀ hs, ?_⟩
    -- Write `x + (w i₀ * s) • u` as convex combo of `z i₀ + s • u ∈ interior K` and rest in `K`
    by_cases hw1 : w i₀ = 1
    · have hrest : ∀ i, i ≠ i₀ → w i = 0 := by
        intro i hi
        have hle : w i₀ + w i ≤ ∑ j, w j := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := Finset.univ)
            (Finset.subset_univ _) (fun j _ _ => hw₀ j)
          rwa [Finset.sum_pair hi.symm] at this
        linarith [hw₀ i]
      have hx_eq : x = z i₀ := by
        rw [← hsum]
        calc ∑ i, w i • z i = w i₀ • z i₀ :=
              Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi, zero_smul])
                (fun h => absurd (Finset.mem_univ i₀) h)
          _ = z i₀ := by rw [hw1, one_smul]
      rw [hx_eq, hw1, one_mul]; exact hs_int
    · have hwlt : w i₀ < 1 := lt_of_le_of_ne
        (by calc w i₀ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw₀ i) (Finset.mem_univ i₀)
              _ = 1 := hw₁) hw1
      have h1m : 0 < 1 - w i₀ := sub_pos.mpr hwlt
      let y : Fin d → ℝ := (1 - w i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i
      have hyK : y ∈ K := by
        have hsum_er : ∑ i ∈ Finset.univ.erase i₀, (1 - w i₀)⁻¹ * w i = 1 := by
          rw [← Finset.mul_sum]
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
          have : ∑ i ∈ Finset.univ.erase i₀, w i = 1 - w i₀ := by linarith
          rw [this, inv_mul_cancel₀ h1m.ne']
        have hy_eq : y = ∑ i ∈ Finset.univ.erase i₀, ((1 - w i₀)⁻¹ * w i) • z i := by
          dsimp [y]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul]
        rw [hy_eq]
        exact hK.1.sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw₀ i)) hsum_er
          (fun i _ => extremePoints_subset (hz i))
      have hseg : x + (w i₀ * s) • u ∈ openSegment ℝ (z i₀ + s • u) y := by
        refine ⟨w i₀, 1 - w i₀, hi₀, h1m, by ring, ?_⟩
        have hsum' := Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)
        dsimp [y]
        rw [smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, ← hsum]
        rw [← hsum']
        abel
      exact hK.1.openSegment_interior_closure_subset_interior hs_int (subset_closure hyK) hseg

theorem unitCube_isConvexBody (d : ℕ) : IsConvexBody (unitCube d) := by
  have hpi : unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
  rw [hpi]
  refine ⟨convex_pi fun _ _ => convex_Icc 0 1, isCompact_univ_pi fun _ => isCompact_Icc, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  refine ⟨fun _ => (1 / 2 : ℝ), fun _ _ => ?_⟩
  dsimp only
  rw [interior_Icc]
  exact ⟨by norm_num, by norm_num⟩

theorem unitCube_isParallelotope (d : ℕ) : IsParallelotope (unitCube d) :=
  ⟨AffineEquiv.refl ℝ _, by simp⟩

theorem unitCube_isPolytope (d : ℕ) : IsPolytope (unitCube d) := by
  refine ⟨(Finset.univ : Finset (Fin d → Bool)).image (fun b i => if b i then (1 : ℝ) else 0), ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    -- Express `x ∈ [0, 1]^d` as convex combination of `{0, 1}^d` with weights `∏ i, (if b i then x i else 1 - x i)`
    let w : (Fin d → Bool) → ℝ := fun b => ∏ i : Fin d, if b i then x i else 1 - x i
    have hw_nn : ∀ b, 0 ≤ w b := fun b =>
      Finset.prod_nonneg fun i _ => by split_ifs; exact (hx i).1; linarith [(hx i).2]
    have hw_sum : ∑ b : Fin d → Bool, w b = 1 := by
      have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) => if t then x i else 1 - x i)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
        Finset.prod_const_one] at h
      exact h.symm
    have hw_pt : ∑ b : Fin d → Bool, w b • (fun i => if b i then (1 : ℝ) else 0) = x := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
      have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) =>
        (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1))
      have hL : (∏ i : Fin d, ∑ t : Bool,
          (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1)) = x j := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hL] at h
      rw [h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hw_pt]
    exact (convex_convexHull ℝ _).sum_mem (fun b _ => hw_nn b) hw_sum fun b _ =>
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  · refine convexHull_min ?_ (unitCube_isConvexBody d).1
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨b, _, rfl⟩ := hz
    intro i; dsimp only; split_ifs <;> simp

theorem unitCube_isVertexGenerated (d : ℕ) : IsVertexGenerated (unitCube d) := by
  have hvert : ∀ b : Fin d → Bool, (fun i => if b i then (1 : ℝ) else 0) ∈ (unitCube d).extremePoints ℝ := by
    intro b
    refine ⟨fun i => by dsimp only; split_ifs <;> simp, ?_⟩
    intro x hx y hy hmem
    obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hmem
    ext i
    have hi := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hx0 := (hx i).1; have hx1 := (hx i).2
    have hy0 := (hy i).1; have hy1 := (hy i).2
    by_cases hbi : b i = true
    · simp [hbi] at hi ⊢; nlinarith
    · simp [hbi] at hi ⊢; nlinarith
  apply Set.Subset.antisymm
  · rintro z ⟨k, hk, v, hv, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (k + v), ?_, ?_⟩
    · have hvK : v ∈ unitCube d := extremePoints_subset hv
      intro i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact ⟨by linarith [(hk i).1, (hvK i).1], by linarith [(hk i).2, (hvK i).2]⟩
    · dsimp only
      rw [smul_smul]; norm_num
  · rintro z ⟨y, hy, rfl⟩
    let b : Fin d → Bool := fun i => decide (1 ≤ 2 * y i)
    let v : Fin d → ℝ := fun i => if b i then 1 else 0
    let k : Fin d → ℝ := (2 : ℝ) • y - v
    refine ⟨k, ?_, v, hvert b, sub_add_cancel ((2 : ℝ) • y) v⟩
    intro i
    simp only [k, v, b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := (hy i).1; have h1 := (hy i).2
    by_cases h : 1 ≤ 2 * y i
    · simp only [h, decide_true, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨by linarith, by linarith⟩

private theorem unitCube_extremePoints_eq (d : ℕ) :
    (unitCube d).extremePoints ℝ = Set.range (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0) := by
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
      let y := Function.update x i (x i + ε)
      let z := Function.update x i (x i - ε)
      have hy : y ∈ unitCube d := by
        intro j; dsimp [y]; by_cases hj : j = i
        · subst hj; simp; exact ⟨by linarith [min_le_left (x j) (1 - x j)], by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp [hj]; exact hxK j
      have hz : z ∈ unitCube d := by
        intro j; dsimp [z]; by_cases hj : j = i
        · subst hj; simp; exact ⟨by linarith [min_le_left (x j) (1 - x j)], by linarith [min_le_right (x j) (1 - x j)]⟩
        · simp [hj]; exact hxK j
      have hseg : x ∈ openSegment ℝ y z := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j; dsimp [y, z]; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]; ring
      have heq := hx.2 hy hz hseg
      have hi := congr_fun heq i
      simp [y] at hi
      linarith
    refine ⟨fun i => decide (x i = 1), ?_⟩
    ext i
    rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro _ ⟨b, rfl⟩
    refine ⟨fun i => by dsimp only; split_ifs <;> simp, ?_⟩
    intro x hx y hy hmem
    obtain ⟨a, c, ha, hc, hac, hcomb⟩ := hmem
    ext i
    have hi := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hx0 := (hx i).1; have hx1 := (hx i).2
    have hy0 := (hy i).1; have hy1 := (hy i).2
    by_cases hbi : b i = true
    · simp [hbi] at hi ⊢; nlinarith
    · simp [hbi] at hi ⊢; nlinarith

theorem unitCube_illuminationNumber {d : ℕ} (hd : 1 ≤ d) :
    illuminationNumber (unitCube d) = 2 ^ d := by
  rw [← minLights_extremePoints_eq_illuminationNumber hd (unitCube_isConvexBody d) (unitCube_isPolytope d)]
  let V : Finset (Fin d → ℝ) := Finset.univ.image (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0)
  have hVeq : (V : Set (Fin d → ℝ)) = (unitCube d).extremePoints ℝ := by
    rw [unitCube_extremePoints_eq]; ext x; simp [V]
  rw [← hVeq]
  have hVcard : V.card = 2 ^ d := by
    have hinj : Function.Injective (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0) := by
      intro b₁ b₂ h
      ext i
      have hi := congr_fun h i
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [minLights_eq_card_of_pairwise_antipodal (by simp; omega) (unitCube_isConvexBody d)
    (hVeq ▸ (unitCube_isConvexBody d).extremePoints_subset_frontier hd)]
  · exact hVcard
  · intro x hx y hy hxy
    rw [← Finset.mem_coe, hVeq, unitCube_extremePoints_eq] at hx hy
    obtain ⟨bx, rfl⟩ := hx
    obtain ⟨by_, rfl⟩ := hy
    have hdiff : ∃ i, bx i ≠ by_ i := by
      by_contra hall; push Not at hall
      exact hxy (funext fun i => by dsimp only; rw [hall i])
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨fun j => by dsimp only; split_ifs <;> simp, fun j => by dsimp only; split_ifs <;> simp, ?_⟩
    cases hbx : bx i <;> cases hby : by_ i
    · exact absurd (hbx.trans hby.symm) hi
    · refine ⟨LinearMap.proj i, ?_, fun z hz => ?_⟩
      · simp [hbx, hby]
      · simp [hbx, hby]; exact hz i
    · refine ⟨-LinearMap.proj i, ?_, fun z hz => ?_⟩
      · simp [hbx, hby]
      · simp [hbx, hby]; exact ⟨(hz i).2, (hz i).1⟩
    · exact absurd (hbx.trans hby.symm) hi

private def affineEquivHomeo {d : ℕ} (e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_of_finiteDimensional
  continuous_invFun := e.symm.continuous_of_finiteDimensional

theorem IsParallelotope.isConvexBody {d : ℕ} {K : Set (Fin d → ℝ)}
    (h : IsParallelotope K) : IsConvexBody K := by
  obtain ⟨e, rfl⟩ := h
  have hcb := unitCube_isConvexBody d
  refine ⟨hcb.1.affine_image e.toAffineMap, hcb.2.1.image e.continuous_of_finiteDimensional, ?_⟩
  obtain ⟨p, hp⟩ := hcb.2.2
  refine ⟨e p, ?_⟩
  have hopen := (affineEquivHomeo e).isOpenMap _ (isOpen_interior (s := unitCube d))
  exact interior_maximal (Set.image_mono interior_subset) hopen ⟨p, hp, rfl⟩

theorem IsParallelotope.isPolytope {d : ℕ} {K : Set (Fin d → ℝ)}
    (h : IsParallelotope K) : IsPolytope K := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨S, hS⟩ := unitCube_isPolytope d
  refine ⟨S.image e, ?_⟩
  rw [Finset.coe_image, hS]
  exact e.toAffineMap.image_convexHull (S : Set (Fin d → ℝ))

theorem IsParallelotope.illuminationNumber {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (h : IsParallelotope K) : HadwigerNoTriple.illuminationNumber K = 2 ^ d := by
  obtain ⟨e, rfl⟩ := h
  have he_int : interior (e '' unitCube d) = e '' interior (unitCube d) :=
    ((affineEquivHomeo e).image_interior (unitCube d)).symm
  have he_fr : frontier (e '' unitCube d) = e '' frontier (unitCube d) :=
    ((affineEquivHomeo e).image_frontier (unitCube d)).symm
  have hill_iff : ∀ u x, Illuminates (e '' unitCube d) (e.linear u) (e x) ↔ Illuminates (unitCube d) u x := by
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
  have heq : HadwigerNoTriple.illuminationNumber (e '' unitCube d) = HadwigerNoTriple.illuminationNumber (unitCube d) := by
    unfold HadwigerNoTriple.illuminationNumber minLights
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
  rw [heq, unitCube_illuminationNumber hd]

theorem IsParallelotope.extremePoints_pairwise_antipodal {d : ℕ} (_hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (h : IsParallelotope K) :
    (K.extremePoints ℝ).ncard = 2 ^ d ∧
    ∀ x ∈ K.extremePoints ℝ, ∀ y ∈ K.extremePoints ℝ, x ≠ y → AreAntipodal K x y := by
  obtain ⟨e, rfl⟩ := h
  have hline : ∀ (s t : ℝ) (a b : Fin d → ℝ), s + t = 1 → e (s • a + t • b) = s • e a + t • e b := by
    intro s t a b hst
    have hs : s = 1 - t := by linarith
    subst hs
    have h1 := e.toAffineMap.apply_lineMap a b t
    simpa [AffineMap.lineMap_apply_module, add_comm] using h1
  have he_ext : (e '' unitCube d).extremePoints ℝ = e '' (unitCube d).extremePoints ℝ := by
    apply Set.Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hmem⟩
      refine ⟨x, ⟨hx, fun a ha b hb hab => ?_⟩, rfl⟩
      have hseg : e x ∈ openSegment ℝ (e a) (e b) := by
        obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hab
        exact ⟨s, t, hs, ht, hst, by rw [← hcomb, hline s t a b hst]⟩
      exact e.injective (hmem (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) hseg)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨Set.mem_image_of_mem e hx.1, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
      have hab : x ∈ openSegment ℝ a b := by
        obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
        refine ⟨s, t, hs, ht, hst, e.injective ?_⟩
        rw [hline s t a b hst, hcomb]
      exact congr_arg e (hx.2 ha hb hab)
  constructor
  · rw [he_ext, Set.ncard_image_of_injective _ e.injective, unitCube_extremePoints_eq]
    have hinj : Function.Injective (fun (b : Fin d → Bool) (i : Fin d) => if b i then (1 : ℝ) else 0) := by
      intro b₁ b₂ h; ext i; have hi := congr_fun h i
      cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi ⊢
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  · intro x hx y hy hxy
    rw [he_ext] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hxy0 : x₀ ≠ y₀ := fun h => hxy (congr_arg e h)
    rw [unitCube_extremePoints_eq] at hx₀ hy₀
    obtain ⟨bx, rfl⟩ := hx₀
    obtain ⟨by_, rfl⟩ := hy₀
    have hdiff : ∃ i, bx i ≠ by_ i := by
      by_contra hall; push Not at hall
      exact hxy0 (funext fun i => by dsimp only; rw [hall i])
    obtain ⟨i, hi⟩ := hdiff
    have hmemx : e (fun j => if bx j then 1 else 0) ∈ e '' unitCube d :=
      Set.mem_image_of_mem e (fun j => by split_ifs <;> simp)
    have hmemy : e (fun j => if by_ j then 1 else 0) ∈ e '' unitCube d :=
      Set.mem_image_of_mem e (fun j => by split_ifs <;> simp)
    refine ⟨hmemx, hmemy, ?_⟩
    have hsub : ∀ (a b : Fin d → ℝ),
        ((LinearMap.proj i).comp e.linear.symm.toLinearMap) (e b) -
        ((LinearMap.proj i).comp e.linear.symm.toLinearMap) (e a) = b i - a i := by
      intro a b
      rw [← map_sub]
      have h1 : e b - e a = e.linear (b - a) := (e.toAffineMap.linear_apply_vsub b a).symm
      rw [h1]; simp
    cases hbx : bx i <;> cases hby : by_ i
    · exact absurd (hbx.trans hby.symm) hi
    · let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp e.linear.symm.toLinearMap
      refine ⟨ℓ, ?_, ?_⟩
      · have h1 := hsub (fun j => if bx j then 1 else 0) (fun j => if by_ j then 1 else 0)
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at h1
        change ℓ _ < ℓ _; linarith
      · rintro _ ⟨z, hz, rfl⟩
        have h1 := hsub (fun j => if bx j then 1 else 0) z
        have h2 := hsub z (fun j => if by_ j then 1 else 0)
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at h1 h2
        change ℓ _ ≤ ℓ _ ∧ ℓ _ ≤ ℓ _
        exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
    · let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := -((LinearMap.proj i).comp e.linear.symm.toLinearMap)
      refine ⟨ℓ, ?_, ?_⟩
      · have h1 := hsub (fun j => if bx j then 1 else 0) (fun j => if by_ j then 1 else 0)
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at h1
        change -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _ <
               -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _
        linarith
      · rintro _ ⟨z, hz, rfl⟩
        have h1 := hsub (fun j => if bx j then 1 else 0) z
        have h2 := hsub z (fun j => if by_ j then 1 else 0)
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at h1 h2
        change -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _ ≤
               -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _ ∧
               -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _ ≤
               -((LinearMap.proj i).comp e.linear.symm.toLinearMap) _
        exact ⟨by linarith [(hz i).2], by linarith [(hz i).1]⟩
    · exact absurd (hbx.trans hby.symm) hi

end PolytopeAndParallelotope

section VolumeAndEnvelope

theorem volRatio_empty {d : ℕ} (K : Set (Fin d → ℝ)) : volRatio K ∅ = 0 := by
  simp [volRatio]

theorem volRatio_le_two_pow {d : ℕ} {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ K) :
    volRatio K X ≤ (2 : ℝ) ^ d := by
  have hsub : K + X ⊆ (2 : ℝ) • K := by
    intro z hz
    obtain ⟨k, hk, x, hx, rfl⟩ := Set.mem_add.mp hz
    refine ⟨(1 / 2 : ℝ) • (k + x), ?_, ?_⟩
    · have := hK.convex hk (hX hx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    · dsimp only; rw [smul_smul]; norm_num
  have hvol2 : volume ((2 : ℝ) • K) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume K := by
    rw [Measure.addHaar_smul]
    simp
  have hle : volume (K + X) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * volume K :=
    (measure_mono hsub).trans hvol2.le
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ d) * volume K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.volume_lt_top.ne
  have hleR : (volume (K + X)).toReal ≤ (2 : ℝ) ^ d * (volume K).toReal := by
    have := ENNReal.toReal_mono hfin hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  unfold volRatio
  rw [div_le_iff₀ hK.volume_toReal_pos]
  exact hleR

theorem volRatio_eq_two_pow_imp_add_eq {d : ℕ} {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hXfin : X.Finite) (hX : X ⊆ K)
    (heq : volRatio K X = (2 : ℝ) ^ d) :
    K + X = (2 : ℝ) • K := by
  have hsub : K + X ⊆ (2 : ℝ) • K := by
    intro z hz
    obtain ⟨k, hk, x, hx, rfl⟩ := Set.mem_add.mp hz
    refine ⟨(1 / 2 : ℝ) • (k + x), ?_, ?_⟩
    · have := hK.convex hk (hX hx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    · dsimp only; rw [smul_smul]; norm_num
  apply Set.Subset.antisymm hsub
  have hcomp : IsCompact (K + X) := hK.2.1.add hXfin.isCompact
  have hclosed : IsClosed (K + X) := hcomp.isClosed
  have hvol2 : volume ((2 : ℝ) • K) = ENNReal.ofReal ((2 : ℝ) ^ d) * volume K := by
    rw [Measure.addHaar_smul]
    simp
  have hvol_eq : volume (K + X) = volume ((2 : ℝ) • K) := by
    have hKpos := hK.volume_toReal_pos
    have hR : (volume (K + X)).toReal = (2 : ℝ) ^ d * (volume K).toReal := by
      unfold volRatio at heq
      rwa [div_eq_iff hKpos.ne'] at heq
    have h2R : (volume ((2 : ℝ) • K)).toReal = (2 : ℝ) ^ d * (volume K).toReal := by
      rw [hvol2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hfin2 : volume ((2 : ℝ) • K) ≠ ⊤ := by
      rw [hvol2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.volume_lt_top.ne
    exact (ENNReal.toReal_eq_toReal_iff' hcomp.measure_lt_top.ne hfin2).mp (hR.trans h2R.symm)
  have hopen_diff : IsOpen (interior ((2 : ℝ) • K) \ (K + X)) :=
    isOpen_interior.sdiff hclosed
  have hmeas0 : volume (interior ((2 : ℝ) • K) \ (K + X)) = 0 := by
    have hsub1 : interior ((2 : ℝ) • K) \ (K + X) ⊆ ((2 : ℝ) • K) \ (K + X) :=
      Set.sdiff_subset_sdiff interior_subset Set.Subset.rfl
    have hmeas_diff : volume (((2 : ℝ) • K) \ (K + X)) = 0 := by
      rw [measure_sdiff hsub hclosed.nullMeasurableSet hcomp.measure_lt_top.ne, hvol_eq, tsub_self]
    exact measure_mono_null hsub1 hmeas_diff
  have hint_sub : interior ((2 : ℝ) • K) ⊆ K + X := by
    intro z hz
    by_contra hnot
    have hne : (interior ((2 : ℝ) • K) \ (K + X)).Nonempty := ⟨z, hz, hnot⟩
    exact (hopen_diff.measure_pos volume hne).ne' hmeas0
  have h2K_cb : IsConvexBody ((2 : ℝ) • K) := by
    refine ⟨hK.1.smul 2, hK.2.1.image (continuous_const_smul 2), ?_⟩
    obtain ⟨p, hp⟩ := hK.2.2
    refine ⟨(2 : ℝ) • p, ?_⟩
    have hopen : IsOpen ((2 : ℝ) • interior K) :=
      (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isOpenMap _ isOpen_interior
    exact interior_maximal (Set.smul_set_mono interior_subset) hopen ⟨p, hp, rfl⟩
  intro z hz
  have hcl : z ∈ closure (interior ((2 : ℝ) • K)) := by
    obtain ⟨p₀, hp₀⟩ := h2K_cb.2.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (1 / 2 : ℝ) (ε / (2 * (‖p₀ - z‖ + 1)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - δ) • z + δ • p₀, ?_, ?_⟩
    · have hseg : (1 - δ) • z + δ • p₀ ∈ openSegment ℝ p₀ z :=
        ⟨δ, 1 - δ, hδpos, sub_pos.mpr hδlt1, by ring, by abel⟩
      exact h2K_cb.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hz) hseg
    · rw [dist_eq_norm]
      have hsub' : z - ((1 - δ) • z + δ • p₀) = (-δ) • (p₀ - z) := by
        rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
      rw [hsub', norm_smul, norm_neg, Real.norm_of_nonneg hδpos.le]
      calc δ * ‖p₀ - z‖ ≤ (ε / (2 * (‖p₀ - z‖ + 1))) * ‖p₀ - z‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < (ε / (2 * (‖p₀ - z‖ + 1))) * (‖p₀ - z‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp [show ‖p₀ - z‖ + 1 ≠ 0 by positivity]
        _ < ε := half_lt_self hε
  exact hclosed.closure_subset_iff.mpr hint_sub hcl

theorem translateEnvelope_empty {E : Type*} [MeasurableSpace E] [Add E] (μ : Measure E) :
    translateEnvelope μ ∅ = 0 := by
  unfold translateEnvelope
  have h0 : (0 : ℝ≥0∞) ∈ {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ x ∈ (∅ : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} :=
    ⟨0, fun _ h => h.elim, rfl⟩
  have hle : sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ x ∈ (∅ : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = 0 :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) h0) bot_le
  rw [hle, ENNReal.toReal_zero]

private theorem finset_sum_measure_apply {E α : Type*} [MeasurableSpace E]
    (S : Finset α) (f : α → Measure E) (s : Set E) :
    (∑ x ∈ S, f x) s = ∑ x ∈ S, f x s := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

private theorem single_le_finset_sum_measure {E α : Type*} [MeasurableSpace E]
    (S : Finset α) (f : α → Measure E) {a : α} (ha : a ∈ S) :
    f a ≤ ∑ x ∈ S, f x :=
  Measure.le_iff'.mpr fun s => by
    rw [finset_sum_measure_apply]
    exact Finset.single_le_sum (f := fun x => f x s) (fun _ _ => bot_le) ha

theorem translateEnvelope_mono {E : Type*} [MeasurableSpace E] [Add E]
    (μ : Measure E) [IsProbabilityMeasure μ] {Y₁ Y₂ : Set E}
    (h12 : Y₁ ⊆ Y₂) (hY₂ : Y₂.Finite) :
    translateEnvelope μ Y₁ ≤ translateEnvelope μ Y₂ := by
  unfold translateEnvelope
  let S₁ := {r : ℝ≥0∞ | ∃ ν : Measure E, (∀ x ∈ Y₁, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}
  let S₂ := {r : ℝ≥0∞ | ∃ ν : Measure E, (∀ x ∈ Y₂, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}
  have hS : S₂ ⊆ S₁ := fun r ⟨ν, hν, hr⟩ => ⟨ν, fun x hx => hν x (h12 hx), hr⟩
  have hle : sInf S₁ ≤ sInf S₂ := sInf_le_sInf hS
  let F := hY₂.toFinset
  let ν₀ : Measure E := ∑ x ∈ F, translateMeasure μ x
  have hν₀_mem : ν₀ Set.univ ∈ S₂ := by
    refine ⟨ν₀, fun x hx => ?_, rfl⟩
    exact single_le_finset_sum_measure F (fun y => translateMeasure μ y) (hY₂.mem_toFinset.mpr hx)
  have hν₀_fin : ν₀ Set.univ ≠ ⊤ := by
    rw [finset_sum_measure_apply]
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun x _ => ?_)
    have hfm : IsFiniteMeasure (translateMeasure μ x) := Measure.isFiniteMeasure_map μ (fun t => t + x)
    exact hfm.measure_univ_lt_top
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hν₀_fin (sInf_le hν₀_mem)) hle

/-- Radon–Nikodym characterization of `translateEnvelope μ Y` for finite nonempty `Y` and
probability measure `μ`: `V_μ(Y) = ∫ max_{x ∈ Y} (dμ_x / dλ) dλ` where `λ = ∑_{x ∈ Y} μ_x`. -/
theorem translateEnvelope_eq_lintegral_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (Y : Finset E) :
    translateEnvelope μ (Y : Set E) =
      (∫⁻ u, Y.sup (fun x => (translateMeasure μ x).rnDeriv (sumTranslates μ Y) u)
        ∂(sumTranslates μ Y)).toReal := by
  let lam := sumTranslates μ Y
  have hlam_fin : IsFiniteMeasure lam := ⟨by
    change (∑ x ∈ Y, translateMeasure μ x) Set.univ < ⊤
    rw [finset_sum_measure_apply]
    refine ENNReal.sum_lt_top.mpr fun x _ => ?_
    have hfm : IsFiniteMeasure (translateMeasure μ x) := Measure.isFiniteMeasure_map μ (fun t => t + x)
    exact hfm.measure_univ_lt_top⟩
  let g : E → ℝ≥0∞ := fun u => Y.sup (fun x => (translateMeasure μ x).rnDeriv lam u)
  have h_ac : ∀ x ∈ Y, translateMeasure μ x ≪ lam := fun x hx =>
    Measure.absolutelyContinuous_of_le (single_le_finset_sum_measure Y (fun y => translateMeasure μ y) hx)
  have h_eq_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ x ∈ (Y : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = ∫⁻ u, g u ∂lam := by
    apply le_antisymm
    · refine sInf_le ⟨lam.withDensity g, fun x hx => ?_, ?_⟩
      · have hfm : IsFiniteMeasure (translateMeasure μ x) := Measure.isFiniteMeasure_map μ (fun t => t + x)
        calc translateMeasure μ x = lam.withDensity ((translateMeasure μ x).rnDeriv lam) :=
              (Measure.withDensity_rnDeriv_eq (translateMeasure μ x) lam (h_ac x hx)).symm
          _ ≤ lam.withDensity g :=
              withDensity_mono (Filter.Eventually.of_forall fun u =>
                Finset.le_sup (f := fun y => (translateMeasure μ y).rnDeriv lam u) hx)
      · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      by_cases hνtop : ν Set.univ = ⊤
      · rw [hνtop]; exact le_top
      have hν_fin : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνtop⟩
      have hle_ae : ∀ x ∈ Y, (translateMeasure μ x).rnDeriv lam ≤ᵐ[lam] ν.rnDeriv lam := by
        intro x hx
        have hfm : IsFiniteMeasure (translateMeasure μ x) := Measure.isFiniteMeasure_map μ (fun t => t + x)
        obtain ⟨A, hAm, hAsing, hAlam⟩ := ν.mutuallySingular_singularPart lam
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
          fun s hs _ => ?_
        have h1 : ∫⁻ u in s, (translateMeasure μ x).rnDeriv lam u ∂lam = translateMeasure μ x s :=
          Measure.setLIntegral_rnDeriv (h_ac x hx) s
        have h2 : translateMeasure μ x s = translateMeasure μ x (s ∩ A) := by
          have hdiff : translateMeasure μ x (s \ A) = 0 :=
            measure_mono_null (Set.sdiff_subset_compl s A) (h_ac x hx hAlam)
          have hunion : s = (s ∩ A) ∪ (s \ A) := (Set.inter_union_sdiff s A).symm
          conv_lhs => rw [hunion]
          rw [measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) (hs.diff hAm),
            hdiff, add_zero]
        have h3 : translateMeasure μ x (s ∩ A) ≤ ν (s ∩ A) := hν x hx (s ∩ A)
        have h4 : ν (s ∩ A) = ∫⁻ u in s ∩ A, ν.rnDeriv lam u ∂lam := by
          have hdec := ν.haveLebesgueDecomposition_add lam
          conv_lhs => rw [hdec]
          simp only [add_apply]
          have h0 : ν.singularPart lam (s ∩ A) = 0 := measure_mono_null Set.inter_subset_right hAsing
          rw [h0, zero_add, withDensity_apply _ (hs.inter hAm)]
        rw [h1, h2]
        exact h3.trans (h4.le.trans (lintegral_mono_set Set.inter_subset_left))
      have hg_ae : g ≤ᵐ[lam] ν.rnDeriv lam := by
        have hall : ∀ᵐ u ∂lam, ∀ x ∈ Y, (translateMeasure μ x).rnDeriv lam u ≤ ν.rnDeriv lam u :=
          (ae_ball_iff Y.countable_toSet).mpr hle_ae
        filter_upwards [hall] with u hu
        exact Finset.sup_le hu
      calc ∫⁻ u, g u ∂lam ≤ ∫⁻ u, ν.rnDeriv lam u ∂lam := lintegral_mono_ae hg_ae
        _ ≤ ν Set.univ := Measure.lintegral_rnDeriv_le
  unfold translateEnvelope
  rw [h_eq_enn]

/-- Normalized Lebesgue measure on `interior K` is an interior Borel probability measure whose
translate envelope equals `volRatio K X` for every finite `X`. -/
theorem exists_uniform_measure_eq_volRatio {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) :
    ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧ μ (interior K) = 1 ∧
      ∀ X : Finset (Fin d → ℝ), translateEnvelope μ (X : Set (Fin d → ℝ)) = volRatio K (X : Set (Fin d → ℝ)) := by
  let c : ℝ≥0∞ := (volume K)⁻¹
  let μ : Measure (Fin d → ℝ) := c • volume.restrict (interior K)
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, c, hK.volume_interior_eq, ENNReal.inv_mul_cancel hK.volume_pos.ne' hK.volume_lt_top.ne]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_int : μ (interior K) = 1 := by
    simp [μ, c, Measure.restrict_apply isOpen_interior.measurableSet, hK.volume_interior_eq,
      ENNReal.inv_mul_cancel hK.volume_pos.ne' hK.volume_lt_top.ne]
  refine ⟨μ, hμ_prob, hμ_int, fun X => ?_⟩
  have hvol_img_add : ∀ (v : Fin d → ℝ) (s : Set (Fin d → ℝ)),
      volume ((fun t => t + v) '' s) = volume s := by
    intro v s
    have hpre : (fun t => t + v) '' s = (fun t => t + (-v)) ⁻¹' s := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩; simpa using ht
      · intro hz; exact ⟨z + (-v), hz, by abel⟩
    rw [hpre, measure_preimage_add_right]
  have htr : ∀ x : Fin d → ℝ, translateMeasure μ x = c • volume.restrict ((fun t => t + x) '' interior K) := by
    intro x
    ext s hs
    have hcont : Continuous (fun t : Fin d → ℝ => t + x) := continuous_id.add continuous_const
    rw [translateMeasure, Measure.map_apply hcont.measurable hs]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage hcont.measurable),
      Measure.restrict_apply hs]
    congr 1
    have hpre : (fun t => t + x) ⁻¹' s ∩ interior K = (fun t => t + (-x)) '' (s ∩ (fun t => t + x) '' interior K) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨ht1, ht2⟩; exact ⟨t + x, ⟨ht1, ⟨t, ht2, rfl⟩⟩, by abel⟩
      · rintro ⟨u, ⟨hu1, ⟨t', ht', rfl⟩⟩, htu⟩
        have : t' = t := by simpa using htu
        subst this; exact ⟨hu1, ht'⟩
    rw [hpre, hvol_img_add]
  have h_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Fin d → ℝ),
      (∀ x ∈ (X : Set (Fin d → ℝ)), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} =
      c * volume (interior K + (X : Set (Fin d → ℝ))) := by
    have hunion : interior K + (X : Set (Fin d → ℝ)) = ⋃ x ∈ X, (fun t => t + x) '' interior K := by
      ext z
      simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨k, hk, x, hx, rfl⟩; exact ⟨x, hx, k, hk, rfl⟩
      · rintro ⟨x, hx, k, hk, rfl⟩; exact ⟨k, hk, x, hx, rfl⟩
    apply le_antisymm
    · refine sInf_le ⟨c • volume.restrict (interior K + (X : Set (Fin d → ℝ))), fun x hx => ?_, ?_⟩
      · rw [htr x]
        refine Measure.le_iff'.mpr fun s => ?_
        simp only [smul_apply, smul_eq_mul]
        refine mul_le_mul_right (Measure.restrict_mono ?_ le_rfl s) c
        rw [hunion]; exact Set.subset_biUnion_of_mem (u := fun y => (fun t => t + y) '' interior K) (Finset.mem_coe.mp hx)
      · simp
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      have hle_union : ∀ S : Finset (Fin d → ℝ), (∀ x ∈ S, translateMeasure μ x ≤ ν) →
          c * volume (⋃ x ∈ S, (fun t => t + x) '' interior K) ≤ ν (⋃ x ∈ S, (fun t => t + x) '' interior K) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          have hS' : ∀ x ∈ S, translateMeasure μ x ≤ ν := fun x hx => hS x (Finset.mem_insert_of_mem hx)
          have hA_meas : MeasurableSet ((fun t => t + a) '' interior K) :=
            ((Homeomorph.addRight a).isOpenMap _ isOpen_interior).measurableSet
          have hB_meas : MeasurableSet (⋃ x ∈ S, (fun t => t + x) '' interior K) :=
            Finset.measurableSet_biUnion S fun x _ =>
              ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
          let A := (fun t => t + a) '' interior K
          let B := ⋃ x ∈ S, (fun t => t + x) '' interior K
          have hEq : (⋃ x ∈ insert a S, (fun t => t + x) '' interior K) = (A \ B) ∪ B := by
            rw [Finset.set_biUnion_insert, Set.sdiff_union_self]
          rw [hEq, measure_union disjoint_sdiff_left hB_meas, measure_union disjoint_sdiff_left hB_meas,
            mul_add]
          refine add_le_add ?_ (ih hS')
          have h1 := hS a (Finset.mem_insert_self _ _) (A \ B)
          rw [htr a, smul_apply, smul_eq_mul, Measure.restrict_apply (hA_meas.diff hB_meas),
            Set.inter_eq_left.mpr Set.sdiff_subset] at h1
          exact h1
      rw [hunion]
      exact (hle_union X (fun x hx => hν x hx)).trans (measure_mono (Set.subset_univ _))
  have hvol_eq : volume (interior K + (X : Set (Fin d → ℝ))) = volume (K + (X : Set (Fin d → ℝ))) := by
    apply le_antisymm
    · exact measure_mono (Set.add_subset_add interior_subset Set.Subset.rfl)
    · have hsub : K + (X : Set (Fin d → ℝ)) ⊆ (interior K + (X : Set (Fin d → ℝ))) ∪
          ⋃ x ∈ X, (fun t => t + x) '' frontier K := by
        intro z hz
        obtain ⟨k, hk, x, hx, rfl⟩ := Set.mem_add.mp hz
        by_cases hki : k ∈ interior K
        · exact Or.inl (Set.add_mem_add hki hx)
        · refine Or.inr (Set.mem_biUnion hx ⟨k, ?_, rfl⟩)
          rw [hK.frontier_eq_sdiff]; exact ⟨hk, hki⟩
      have hnull : volume (⋃ x ∈ X, (fun t => t + x) '' frontier K) = 0 := by
        refine (measure_biUnion_null_iff X.countable_toSet).mpr fun x _ => ?_
        rw [hvol_img_add, hK.volume_frontier_zero]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  unfold translateEnvelope volRatio
  rw [h_enn, hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

theorem translateEnvelope_eq_card_of_pairwise_antipodal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {X : Finset E} (hX : (X : Set E) ⊆ K)
    (hAnt : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal K x y)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    translateEnvelope μ (X : Set E) = (X.card : ℝ) := by
  have hdisj : (X : Set E).PairwiseDisjoint (fun x => (fun t => t + x) '' interior K) := by
    intro x hx y hy hxy
    show Disjoint _ _
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : ((fun t => t + x) '' interior K ∩ (fun t => t + y) '' interior K).Nonempty :=
      Set.ne_empty_iff_nonempty.mp hne
    have hcomp := (areCompatible_iff_inter_interior_nonempty hK (hX hx) (hX hy) hxy).mpr hne'
    exact not_areCompatible_of_areAntipodal (hAnt x hx y hy hxy) hcomp
  have h_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ x ∈ (X : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = (X.card : ℝ≥0∞) := by
    apply le_antisymm
    · refine sInf_le ⟨sumTranslates μ X, fun x hx =>
          single_le_finset_sum_measure X (fun y => translateMeasure μ y) hx, ?_⟩
      change (∑ x ∈ X, translateMeasure μ x) Set.univ = (X.card : ℝ≥0∞)
      rw [finset_sum_measure_apply]
      have h1 : ∀ x ∈ X, translateMeasure μ x Set.univ = 1 := fun x _ => by
        have hcont : Continuous (fun t : E => t + x) := continuous_id.add continuous_const
        rw [translateMeasure, Measure.map_apply hcont.measurable MeasurableSet.univ]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      have hmeas : ∀ x ∈ X, MeasurableSet ((fun t => t + x) '' interior K) := fun x _ =>
        ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
      calc (X.card : ℝ≥0∞) = ∑ _x ∈ X, (1 : ℝ≥0∞) := by simp
        _ = ∑ x ∈ X, translateMeasure μ x ((fun t => t + x) '' interior K) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hcont : Continuous (fun t : E => t + x) := continuous_id.add continuous_const
            rw [translateMeasure, Measure.map_apply hcont.measurable (hmeas x hx)]
            have hpre : (fun t => t + x) ⁻¹' ((fun t => t + x) '' interior K) = interior K :=
              Set.preimage_image_eq _ (add_left_injective x)
            rw [hpre, hμ]
        _ ≤ ∑ x ∈ X, ν ((fun t => t + x) '' interior K) := Finset.sum_le_sum fun x hx => hν x hx _
        _ = ν (⋃ x ∈ X, (fun t => t + x) '' interior K) := (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  unfold translateEnvelope
  rw [h_enn, ENNReal.toReal_natCast]

/-- Non-vacuous witness: `unitCube 3` satisfies all core geometric predicates simultaneously. -/
theorem witness_unitCube3 :
    IsConvexBody (unitCube 3) ∧
    IsParallelotope (unitCube 3) ∧
    IsPolytope (unitCube 3) ∧
    IsVertexGenerated (unitCube 3) :=
  ⟨unitCube_isConvexBody 3, unitCube_isParallelotope 3,
   unitCube_isPolytope 3, unitCube_isVertexGenerated 3⟩

end VolumeAndEnvelope

end HadwigerNoTriple
