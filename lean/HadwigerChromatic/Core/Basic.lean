-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Core Convex Body, Illumination, Outward Normal, and Parallelotope Toolkit

Proves Lemma 2.1(a) / Lemma 10.1(a) and the shared convex-geometry foundations used across
both Part I (planar kernels) and Part II (3D and higher-dimensional kernels):
- Basic convex body properties (`closure_interior_eq`, `extremePoints_subset_frontier`).
- Illumination cones, openness, convex combinations (`illuminates_convexComb`), and reduction
  to extreme points (`illuminationNumber_le_of_illuminates_extremePoints`).
- Outward supporting linear functional characterization (`illuminates_iff_forall_outwardNormal_neg`).
- Compatibility vs. antipodality (`not_areCompatible_iff_areAntipodal`) and antipodal lower bound
  (`card_le_illuminationNumber_of_pairwise_antipodal`).
- Polytope and parallelotope illumination (`unitCube_illuminationNumber`,
  `IsParallelotope.illuminationNumber`, `IsParallelotope.extremePoints_pairwise_antipodal`).
-/

open Set Finset
open scoped Pointwise BigOperators Classical

@[expose] public section

namespace HadwigerChromatic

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

theorem IsConvexBody.closure_interior_eq {K : Set E} (hK : IsConvexBody K) :
    closure (interior K) = K := by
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

theorem IsConvexBody.prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) : IsConvexBody (K₁ ×ˢ K₂) :=
  ⟨hK₁.1.prod hK₂.1, hK₁.2.1.prod hK₂.2.1, by rw [interior_prod_eq]; exact hK₁.2.2.prod hK₂.2.2⟩

theorem IsConvexBody.extremePoints_subset_frontier [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) :
    K.extremePoints ℝ ⊆ frontier K := by
  intro x hx
  rw [hK.frontier_eq_sdiff]
  refine ⟨hx.1, fun hxint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := ‖v₀‖⁻¹ • v₀
  have hvnorm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have hv : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hvnorm; norm_num at hvnorm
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
    module
  have heq := hx.2 h1 h2 hmem
  have : ε • v = 0 := by
    have := sub_eq_zero.mpr heq.symm
    simpa using this
  rcases smul_eq_zero.mp this with hε0 | hv0
  · exact hε.ne' hε0
  · exact hv hv0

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

theorem isOpen_illuminates_prod (K : Set E) :
    IsOpen {p : E × E | Illuminates K p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨u, x⟩ ⟨hu, s, hs, hxs⟩
  have h1 : IsOpen {p : E × E | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have h2 : IsOpen ((fun p : E × E => p.2 + s • p.1) ⁻¹' interior K) :=
    isOpen_interior.preimage (continuous_snd.add (continuous_const.smul continuous_fst))
  exact Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨hu, hxs⟩) fun p hp => ⟨hp.1, s, hs, hp.2⟩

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

/-- **Lemma 2.1(a) / 10.1(a) (convex combinations):** If `z = ∑ w_i x_i` is a finite convex
combination of points of `K` and `u` illuminates a summand with strictly positive weight, then
`u` illuminates `z`. -/
theorem illuminates_convexComb {K : Set E} (hconv : Convex ℝ K) {ι : Type*} [Fintype ι]
    {w : ι → ℝ} {z : ι → E} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hz : ∀ i, z i ∈ K) {i₀ : ι} (hi₀ : 0 < w i₀) {u : E} (hu : Illuminates K u (z i₀)) :
    Illuminates K u (∑ i, w i • z i) := by
  rcases hu with ⟨hu_ne, s, hs, hs_int⟩
  refine ⟨hu_ne, w i₀ * s, mul_pos hi₀ hs, ?_⟩
  by_cases hw1 : w i₀ = 1
  · have hrest : ∀ i, i ≠ i₀ → w i = 0 := by
      intro i hi
      have hle : w i₀ + w i ≤ ∑ j, w j := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := Finset.univ)
          (Finset.subset_univ _) (fun j _ _ => hw₀ j)
        rwa [Finset.sum_pair hi.symm] at this
      linarith [hw₀ i]
    have hx_eq : ∑ i, w i • z i = z i₀ := by
      calc ∑ i, w i • z i = w i₀ • z i₀ :=
            Finset.sum_eq_single i₀ (fun i _ hi => by rw [hrest i hi, zero_smul])
              (fun h => absurd (Finset.mem_univ i₀) h)
        _ = z i₀ := by rw [hw1, one_smul]
    rw [hx_eq, hw1, one_mul]; exact hs_int
  · have hwlt : w i₀ < 1 := lt_of_le_of_ne
      (by calc w i₀ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => hw₀ i) (Finset.mem_univ i₀)
            _ = 1 := hw₁) hw1
    have h1m : 0 < 1 - w i₀ := sub_pos.mpr hwlt
    let y : E := (1 - w i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i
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
      exact hconv.sum_mem (fun i _ => mul_nonneg (inv_nonneg.mpr h1m.le) (hw₀ i)) hsum_er
        (fun i _ => hz i)
    have hseg : (∑ i, w i • z i) + (w i₀ * s) • u ∈ openSegment ℝ (z i₀ + s • u) y := by
      refine ⟨w i₀, 1 - w i₀, hi₀, h1m, by ring, ?_⟩
      have hsum' := Finset.add_sum_erase Finset.univ (fun i => w i • z i) (Finset.mem_univ i₀)
      dsimp [y]
      rw [smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, ← hsum']
      abel
    exact hconv.openSegment_interior_closure_subset_interior hs_int (subset_closure hyK) hseg

/-- **Lemma 2.1(a) / 10.1(a) (outward supporting functionals):** A nonzero vector `v` illuminates
`x ∈ ∂K` iff `N v < 0` for every outward supporting linear functional `N` of `K` at `x`. -/
theorem illuminates_iff_forall_outwardNormal_neg [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x : E} (hx : x ∈ frontier K) {v : E} (hv : v ≠ 0) :
    Illuminates K v x ↔ ∀ N : E →ₗ[ℝ] ℝ, IsOutwardNormal K x N → N v < 0 := by
  constructor
  · rintro ⟨_, s, hs, hxs⟩ N ⟨_, hNne, hNmax⟩
    obtain ⟨w, hw⟩ : ∃ w : E, N w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hNne (LinearMap.ext fun y => by simp [hall y])
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + s • v) hxs
    let w' : E := if 0 < N w then w else -w
    have hw'_pos : 0 < N w' := by
      dsimp [w']; split_ifs with h
      · exact h
      · rw [map_neg]; push Not at h; exact neg_pos.mpr (lt_of_le_of_ne h hw)
    have hw'_ne : w' ≠ 0 := fun h0 => by rw [h0, map_zero] at hw'_pos; linarith
    let t : ℝ := r / (2 * ‖w'‖)
    have ht : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw'_ne))
    have hmem : (x + s • v) + t • w' ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖w'‖ = r / 2 := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hw'_ne]
      rw [this]; exact half_lt_self hr
    have hle := hNmax _ hmem
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
    have : 0 < t * N w' := mul_pos ht hw'_pos
    nlinarith
  · intro hall
    by_contra hnot
    let R : Set E := {y | ∃ s : ℝ, 0 ≤ s ∧ y = x + s • v}
    have hRconv : Convex ℝ R := by
      rintro y₁ ⟨s₁, hs₁, rfl⟩ y₂ ⟨s₂, hs₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α * s₁ + β * s₂, by positivity, ?_⟩
      calc α • (x + s₁ • v) + β • (x + s₂ • v)
          = (α + β) • x + (α * s₁ + β * s₂) • v := by
            rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
        _ = x + (α * s₁ + β * s₂) • v := by rw [hαβ, one_smul]
    have hdisj : Disjoint (interior K) R := by
      rw [Set.disjoint_left]
      rintro y hyint ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs with rfl | hspos
      · rw [zero_smul, add_zero] at hyint; exact hx.2 hyint
      · exact hnot ⟨hv, s, hspos, hyint⟩
    obtain ⟨f, u, hf_int, hf_R⟩ :=
      geometric_hahn_banach_open hK.1.interior isOpen_interior hRconv hdisj
    have hfx : u ≤ f x := hf_R x ⟨0, le_rfl, by simp⟩
    have hf_ne : f.toLinearMap ≠ 0 := by
      intro h0
      obtain ⟨p₀, hp₀⟩ := hK.2.2
      have h1 := hf_int p₀ hp₀
      have hfp : f p₀ = 0 := congrArg (fun g : E →ₗ[ℝ] ℝ => g p₀) h0
      have hfx0 : f x = 0 := congrArg (fun g : E →ₗ[ℝ] ℝ => g x) h0
      linarith
    have hf_le_K : ∀ z ∈ K, f z ≤ f x := by
      intro z hz
      have hmem : z ∈ closure (interior K) := by rw [hK.closure_interior_eq]; exact hz
      have hsub : interior K ⊆ {w | f w ≤ u} := fun w hw => (hf_int w hw).le
      have hzu : f z ≤ u :=
        (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hsub hmem
      linarith
    have hfv : 0 ≤ f v := by
      by_contra hneg
      push Not at hneg
      let s : ℝ := (f x - u + 1) / (-f v)
      have hspos : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hle := hf_R (x + s • v) ⟨s, hspos, rfl⟩
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hcalc : s * f v = -(f x - u + 1) := by
        dsimp [s]; have hne : f v ≠ 0 := by linarith
        field_simp [hne]
      linarith
    have hlt : f v < 0 := hall f.toLinearMap ⟨hK.frontier_subset hx, hf_ne, hf_le_K⟩
    linarith

theorem areCompatible_iff_sub_mem_interior_sub {K : Set E} (hK : IsConvexBody K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    AreCompatible K x y ↔ x - y ∈ interior K - interior K := by
  constructor
  · rintro ⟨u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
    let s := min s₁ s₂
    have hs : 0 < s := lt_min hs₁ hs₂
    have h₁' := Illuminates.mono hK.1 hx hs₁ h₁ hs (min_le_left _ _)
    have h₂' := Illuminates.mono hK.1 hy hs₂ h₂ hs (min_le_right _ _)
    exact Set.mem_sub.mpr ⟨x + s • u, h₁', y + s • u, h₂', by abel⟩
  · intro hsub
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp hsub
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
        have h1 : p - x = q - y := by
          calc p - x = (p - q) + (q - x) := by abel
            _ = (x - y) + (q - x) := by rw [hpq]
            _ = q - y := by abel
        rw [h1]; abel
      rw [this]; exact hq

theorem not_areCompatible_of_areAntipodal {K : Set E} {x y : E}
    (h : AreAntipodal K x y) : ¬ AreCompatible K x y := by
  rcases h with ⟨_, _, ℓ, hlt, hbound⟩
  rintro ⟨u, ⟨_, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
  have hstrict : ∀ p ∈ interior K, ℓ x < ℓ p ∧ ℓ p < ℓ y := by
    intro p hp
    have hdiff : ℓ (y - x) ≠ 0 := by rw [map_sub]; linarith
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hvne : y - x ≠ 0 := fun h0 => hdiff (by rw [h0, map_zero])
    let ε := r / (2 * ‖y - x‖)
    have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hvne))
    have hplus : p + ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
      rw [this]; exact half_lt_self hr
    have hminus : p - ε • (y - x) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      have : ε * ‖y - x‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hvne]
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

/-- **Lemma 2.1(a) / 10.1(a) (incompatibility vs. antipodality):** Two distinct boundary points
are incompatible in `K` iff they are antipodal (lie on opposite parallel supporting hyperplanes). -/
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
    have hle_K : ∀ p ∈ K, ∀ q ∈ K, ℓ (p - q) ≤ ℓ (x - y) := by
      intro p hp q hq
      have hcont : Continuous fun z : E × E => ℓ (z.1 - z.2) :=
        ℓ.continuous.comp (continuous_fst.sub continuous_snd)
      have hmem : (p, q) ∈ closure (interior K ×ˢ interior K) := by
        rw [closure_prod_eq, hK.closure_interior_eq]; exact ⟨hp, hq⟩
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

theorem exists_finset_illuminates_subset [Nontrivial E]
    {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, IlluminatesSet K U X := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hFcomp : IsCompact (frontier K) :=
    hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hcov : frontier K ⊆ ⋃ x ∈ frontier K, {y : E | Illuminates K (p - x) y} := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    have hpx : x ≠ p := fun h => hx.2 (h ▸ hp)
    exact ⟨sub_ne_zero.mpr hpx.symm, 1, one_pos, by simpa using hp⟩
  obtain ⟨S, _, hSfin, hScov⟩ :=
    hFcomp.elim_finite_subcover_image (fun x _ => isOpen_illuminated_points K (p - x)) hcov
  refine ⟨insert v₀ (hSfin.toFinset.image (fun x => p - x)), fun y hy => ?_⟩
  by_cases hyint : y ∈ interior K
  · exact ⟨v₀, Finset.mem_insert_self _ _, illuminates_of_mem_interior hv₀ hyint⟩
  · have hyF : y ∈ frontier K := by rw [hK.frontier_eq_sdiff]; exact ⟨hX hy, hyint⟩
    obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp (hScov hyF)
    exact ⟨p - x, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hSfin.mem_toFinset.mpr hxS)), hxy⟩

theorem exists_minLights_attained [Nontrivial E]
    {K X : Set E} (hK : IsConvexBody K) (hX : X ⊆ K) :
    ∃ U : Finset E, U.card = minLights K X ∧ IlluminatesSet K U X := by
  obtain ⟨U₀, hU₀⟩ := exists_finset_illuminates_subset hK hX
  have hne : {m : ℕ | ∃ U : Finset E, U.card ≤ m ∧ IlluminatesSet K U X}.Nonempty :=
    ⟨U₀.card, U₀, le_rfl, hU₀⟩
  obtain ⟨U, hUle, hUill⟩ := Nat.sInf_mem hne
  have hle : minLights K X ≤ U.card := minLights_le_of_illuminatesSet hUill
  exact ⟨U, le_antisymm hUle hle, hUill⟩

theorem minLights_mono [Nontrivial E]
    {K X Y : Set E} (hK : IsConvexBody K) (hY : Y ⊆ K) (hXY : X ⊆ Y) :
    minLights K X ≤ minLights K Y := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hK hY
  rw [← hcard]
  exact minLights_le_of_illuminatesSet fun x hx => hU x (hXY hx)

theorem card_le_minLights_of_pairwise_antipodal [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {A : Finset E}
    (hAsub : (A : Set E) ⊆ K)
    (hAntip : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal K x y) :
    A.card ≤ minLights K (A : Set E) := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hK hAsub
  rw [← hcard]
  have hchoose : ∀ x : ↥A, ∃ u : ↥U, Illuminates K u.1 x.1 := fun x => by
    obtain ⟨u, huU, hu⟩ := hU x.1 x.2
    exact ⟨⟨u, huU⟩, hu⟩
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hval : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hcomp : AreCompatible K x.1 y.1 := ⟨(f x).1, hf x, hxy ▸ hf y⟩
    exact not_areCompatible_of_areAntipodal (hAntip x.1 x.2 y.1 y.2 hval) hcomp
  simpa using Fintype.card_le_of_injective f hinj

theorem card_le_illuminationNumber_of_pairwise_antipodal [Nontrivial E]
    {K : Set E} (hK : IsConvexBody K) {A : Finset E}
    (hAsub : (A : Set E) ⊆ frontier K)
    (hAntip : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal K x y) :
    A.card ≤ illuminationNumber K :=
  (card_le_minLights_of_pairwise_antipodal hK (hAsub.trans hK.frontier_subset) hAntip).trans
    (minLights_mono hK hK.frontier_subset hAsub)

/-- **Lemma 2.1(a) / 10.1(a) (extreme points suffice):**
If a finite set `U` illuminates every extreme point of a convex body `K` in a finite-dimensional
inner product space, then `U` illuminates all of `K`. (Proof: if `S = K \ O` is nonempty, a point
`y ∈ S` maximizing `‖y‖^2` must be an extreme point of `K` by strict convexity of the norm and
`illuminates_convexComb`, contradicting `hU`.) -/
theorem illuminates_of_illuminates_extremePoints
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hK : IsConvexBody K) {U : Finset F}
    (hU : IlluminatesSet K U (K.extremePoints ℝ)) :
    IlluminatesSet K U K := by
  let O : Set F := ⋃ u ∈ U, {x : F | Illuminates K u x}
  have hO_open : IsOpen O := isOpen_biUnion fun u _ => isOpen_illuminated_points K u
  let S : Set F := K \ O
  have hS_comp : IsCompact S := hK.isCompact.diff hO_open
  by_contra hnot
  have hS_ne : S.Nonempty := by
    by_contra hsemp
    rw [Set.not_nonempty_iff_eq_empty] at hsemp
    apply hnot
    intro x hx
    have hxO : x ∈ O := by
      by_contra hxnot
      have : x ∈ S := ⟨hx, hxnot⟩
      rw [hsemp] at this
      exact this
    obtain ⟨u, huU, huill⟩ := Set.mem_iUnion₂.mp hxO
    exact ⟨u, huU, huill⟩
  obtain ⟨y, hyS, hyMax⟩ := hS_comp.exists_isMaxOn hS_ne (continuous_norm.pow 2).continuousOn
  have hy_ext : y ∈ K.extremePoints ℝ := by
    refine ⟨hyS.1, fun a ha b hb hab => ?_⟩
    obtain ⟨t, s, ht, hs, hts, hy_eq⟩ := hab
    have haS : a ∈ S := by
      refine ⟨ha, fun haO => hyS.2 ?_⟩
      obtain ⟨u, huU, huill⟩ := Set.mem_iUnion₂.mp haO
      refine Set.mem_iUnion₂.mpr ⟨u, huU, ?_⟩
      have hcomb := illuminates_convexComb hK.convex (ι := Fin 2)
        (w := ![t, s]) (z := ![a, b])
        (fun i => by fin_cases i <;> [exact ht.le; exact hs.le])
        (by simp [Fin.sum_univ_two, hts])
        (fun i => by fin_cases i <;> [exact ha; exact hb])
        (i₀ := 0) (by simpa using ht) (by simpa using huill)
      simpa [Fin.sum_univ_two, hy_eq] using hcomb
    have hbS : b ∈ S := by
      refine ⟨hb, fun hbO => hyS.2 ?_⟩
      obtain ⟨u, huU, huill⟩ := Set.mem_iUnion₂.mp hbO
      refine Set.mem_iUnion₂.mpr ⟨u, huU, ?_⟩
      have hcomb := illuminates_convexComb hK.convex (ι := Fin 2)
        (w := ![t, s]) (z := ![a, b])
        (fun i => by fin_cases i <;> [exact ht.le; exact hs.le])
        (by simp [Fin.sum_univ_two, hts])
        (fun i => by fin_cases i <;> [exact ha; exact hb])
        (i₀ := 1) (by simpa using hs) (by simpa using huill)
      simpa [Fin.sum_univ_two, hy_eq] using hcomb
    have ha_le : ‖a‖ ^ 2 ≤ ‖y‖ ^ 2 := hyMax haS
    have hb_le : ‖b‖ ^ 2 ≤ ‖y‖ ^ 2 := hyMax hbS
    -- Identity: ‖t•a + s•b‖^2 + t*s*‖a - b‖^2 = t*‖a‖^2 + s*‖b‖^2
    have hid : ‖t • a + s • b‖ ^ 2 + t * s * ‖a - b‖ ^ 2 = t * ‖a‖ ^ 2 + s * ‖b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hs.le,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have : t * t = t - t * s := by nlinarith
      have : s * s = s - t * s := by nlinarith
      nlinarith
    rw [hy_eq] at hid
    have hnorm_ab : ‖a - b‖ ^ 2 = 0 := by
      have h1 : t * ‖a‖ ^ 2 + s * ‖b‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith
      have h2 : 0 ≤ t * s * ‖a - b‖ ^ 2 := by positivity
      have h3 : t * s * ‖a - b‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hts0 | hab0
      · exfalso; exact (mul_pos ht hs).ne' hts0
      · exact hab0
    have hab_eq : a = b := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_ab))
    rw [hab_eq, ← add_smul, hts, one_smul] at hy_eq
    exact hab_eq.trans hy_eq
  obtain ⟨u, huU, huill⟩ := hU y hy_ext
  exact hyS.2 (Set.mem_iUnion₂.mpr ⟨u, huU, huill⟩)

theorem illuminationNumber_le_of_illuminates_extremePoints
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hK : IsConvexBody K) {U : Finset F}
    (hU : IlluminatesSet K U (K.extremePoints ℝ)) :
    illuminationNumber K ≤ U.card :=
  minLights_le_of_illuminatesSet fun x hx =>
    illuminates_of_illuminates_extremePoints hK hU x (hK.frontier_subset hx)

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
  exact S.finite_toSet.subset extremePoints_convexHull_subset

theorem IsPolytope.convexHull_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (h : IsPolytope K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  have hcl := closure_convexHull_extremePoints h.isCompact h.convex
  have hcomp : IsCompact (convexHull ℝ (K.extremePoints ℝ)) :=
    h.extremePoints_finite.isCompact_convexHull (𝕜 := ℝ)
  rw [← hcomp.isClosed.closure_eq, hcl]

theorem unitCube_isPolytope (d : ℕ) : IsPolytope (unitCube d) := by
  let corner : (Fin d → Bool) → Euc d := fun b =>
    WithLp.toLp 2 (fun i => if b i then (1 : ℝ) else 0)
  refine ⟨Finset.univ.image corner, ?_⟩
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
    have hw_pt : ∑ b : Fin d → Bool, w b • corner b = x := by
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        corner]
      have h := Fintype.prod_sum (fun (i : Fin d) (t : Bool) =>
        (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1))
      have hL : (∏ i : Fin d, ∑ t : Bool,
          (if t then x i else 1 - x i) * (if i = j then (if t then (1 : ℝ) else 0) else 1)) =
          x j := by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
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
  · refine convexHull_min ?_ (by
      intro x hx y hy a b ha hb hab i
      change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
      constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2])
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨b, _, rfl⟩ := hz
    intro i; change (if b i then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1; split_ifs <;> simp

end PolytopeAndParallelotope

end HadwigerChromatic
