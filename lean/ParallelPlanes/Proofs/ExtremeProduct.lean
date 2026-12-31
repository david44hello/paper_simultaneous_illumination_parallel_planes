-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

section ExtremePoints

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mul_tendsto_zero (c : ℝ) :
    Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun t : ℝ => t * c) := by fun_prop
  simpa using h.tendsto 0

/-- The directions in which a small two-sided segment through `x` lies in `K`. -/
private def localDirections {K : Set E} (hc : Convex ℝ K)
    {x : E} (hx : x ∈ K) : Submodule ℝ E where
  carrier := {v | ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K}
  zero_mem' := by
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (0 : E) ∈ K
    filter_upwards with t
    simpa using hx
  add_mem' := by
    intro u v hu hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ K at hu
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (u + v) ∈ K
    filter_upwards [(mul_tendsto_zero 2).eventually hu,
      (mul_tendsto_zero 2).eventually hv] with t hut hvt
    have he : x + t • (u + v) =
        (1 / 2 : ℝ) • (x + (t * 2) • u) +
        (1 / 2 : ℝ) • (x + (t * 2) • v) := by
      module
    rw [he]
    exact hc hut hvt (by norm_num) (by norm_num) (by norm_num)
  smul_mem' := by
    intro c v hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K at hv
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (c • v) ∈ K
    filter_upwards [(mul_tendsto_zero c).eventually hv] with t ht
    rw [smul_smul]
    exact ht

private lemma localDirections_le {K : Set E} (hc : Convex ℝ K)
    {x y z : E} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hseg : x ∈ openSegment ℝ y z) :
    localDirections hc hy ≤ localDirections hc hx := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  intro v hv
  change ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ K at hv
  change ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K
  filter_upwards [(mul_tendsto_zero a⁻¹).eventually hv] with t ht
  have h := hc ht hz ha.le hb.le hab
  change a • (y + (t * a⁻¹) • v) + b • z ∈ K at h
  have hmul : a * (t * a⁻¹) = t := by
    rw [mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one]
  rw [smul_add, smul_smul, hmul, add_right_comm, he] at h
  exact h

private lemma small_positive {P : ℝ → Prop}
    (h : ∀ᶠ t : ℝ in 𝓝 0, P t) {R : ℝ} (hR : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ t < R ∧ P t := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (show {t : ℝ | P t} ∈ 𝓝 (0 : ℝ) from h)
  obtain ⟨t, ht, hlt⟩ := exists_between (lt_min hR hε)
  obtain ⟨htR, htε⟩ := lt_min_iff.mp hlt
  refine ⟨t, ht, htR, hsub (show t ∈ Metric.ball (0 : ℝ) ε from ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact htε

/-- Compactness gives a last point of the body along each nonzero local direction. -/
private lemma ray_endpoint {K : Set E} (hK : IsCompact K)
    {x v : E} (hx : x ∈ K) (hv : v ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K) :
    ∃ r : ℝ, 0 < r ∧ x + r • v ∈ K ∧
      ¬ (∀ᶠ t : ℝ in 𝓝 0, x + r • v + t • v ∈ K) := by
  obtain ⟨p, hp, hmax⟩ :=
    hK.exists_isMaxOn ⟨x, hx⟩ continuous_norm.continuousOn
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R : ℝ := (‖p‖ + ‖x‖ + 1) / ‖v‖
  have hR : 0 < R := by
    unfold R
    positivity
  have hout : x + R • v ∉ K := by
    intro hin
    have hbound : ‖x + R • v‖ ≤ ‖p‖ := hmax hin
    have htriangle := norm_sub_le (x + R • v) x
    rw [show x + R • v - x = R • v by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR] at htriangle
    have he : R * ‖v‖ = ‖p‖ + ‖x‖ + 1 :=
      div_mul_cancel₀ _ hvpos.ne'
    linarith
  let T : Set ℝ := Icc (0 : ℝ) R ∩ (fun t : ℝ => x + t • v) ⁻¹' K
  have hcont : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hT : IsCompact T :=
    (show IsCompact (Icc (0 : ℝ) R) from isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.inter (hK.isClosed.preimage hcont)) inter_subset_left
  obtain ⟨t, ht, htR, hxt⟩ := small_positive h hR
  have htT : t ∈ T := ⟨⟨ht.le, htR.le⟩, hxt⟩
  obtain ⟨r, hr, hrmax⟩ :=
    hT.exists_isMaxOn ⟨t, htT⟩ continuousOn_id
  have htr : t ≤ r := hrmax htT
  have hrpos : 0 < r := ht.trans_le htr
  have hrR : r < R := by
    apply lt_of_le_of_ne hr.1.2
    intro he
    apply hout
    rw [← he]
    exact hr.2
  refine ⟨r, hrpos, hr.2, ?_⟩
  intro hh
  obtain ⟨s, hs, hsR, hxs⟩ := small_positive hh (sub_pos.mpr hrR)
  have hmem : r + s ∈ T := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change x + (r + s) • v ∈ K
    rw [add_smul, ← add_assoc]
    exact hxs
  have hle : r + s ≤ r := hrmax hmem
  linarith

private lemma between_opposite (x v : E) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    x ∈ openSegment ℝ (x + r • v) (x + s • (-v)) := by
  have hsum : s / (r + s) + r / (r + s) = 1 := by
    rw [← add_div, add_comm s r, div_self (by positivity : r + s ≠ 0)]
  have hprod : s / (r + s) * r = r / (r + s) * s := by ring
  refine ⟨s / (r + s), r / (r + s), by positivity, by positivity, hsum, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, hprod,
    add_add_add_comm, ← add_smul, hsum, one_smul, add_neg_cancel, add_zero]

/-- Among points outside `C`, minimize the dimension of the local direction space.
Both endpoints of a nontrivial chord through a minimizing point must lie in `C`. -/
lemma subset_of_extremePoints_subset [FiniteDimensional ℝ E]
    {K C : Set E} (hK : IsCompact K) (hcK : Convex ℝ K)
    (hcC : Convex ℝ C) (he : K.extremePoints ℝ ⊆ C) : K ⊆ C := by
  intro x₀ hx₀
  by_contra hout₀
  have hex : ∃ m : ℕ, ∃ x : E, ∃ hx : x ∈ K, x ∉ C ∧
      Module.finrank ℝ (localDirections hcK hx) = m :=
    ⟨_, x₀, hx₀, hout₀, rfl⟩
  obtain ⟨x, hx, hout, hdim⟩ := Nat.find_spec hex
  have hforcing {p q v : E} (hp : p ∈ K) (hq : q ∈ K)
      (hseg : x ∈ openSegment ℝ p q)
      (hd : v ∈ localDirections hcK hx)
      (hstop : ¬ (∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ K)) : p ∈ C := by
    by_contra hpc
    have hle : localDirections hcK hp ≤ localDirections hcK hx :=
      localDirections_le hcK hx hp hq hseg
    have hfin : Module.finrank ℝ (localDirections hcK hx) ≤
        Module.finrank ℝ (localDirections hcK hp) := by
      rw [hdim]
      exact Nat.find_min' hex ⟨p, hp, hpc, rfl⟩
    have heq := Submodule.eq_of_le_of_finrank_le hle hfin
    apply hstop
    change v ∈ localDirections hcK hp
    rw [heq]
    exact hd
  apply hout
  apply he
  refine ⟨hx, ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  by_cases hyz : y = z
  · subst z
    rw [← add_smul, hab, one_smul] at heq
    simp [heq]
  have hd : y - z ∈ localDirections hcK hx := by
    change ∀ᶠ t : ℝ in 𝓝 0, x + t • (y - z) ∈ K
    filter_upwards [Ioo_mem_nhds (show -a < 0 by linarith) hb] with t ht
    obtain ⟨hta, htb⟩ := (show -a < t ∧ t < b from ht)
    rw [← heq]
    have hv : a • y + b • z + t • (y - z) =
        (a + t) • y + (b - t) • z := by
      module
    rw [hv]
    exact hcK hy hz (by linarith) (by linarith) (by linarith)
  have hneg : -(y - z) ∈ localDirections hcK hx :=
    (localDirections hcK hx).neg_mem hd
  obtain ⟨r, hr, hrK, hrstop⟩ :=
    ray_endpoint hK hx (sub_ne_zero.mpr hyz) hd
  obtain ⟨s, hs, hsK, hsstop⟩ :=
    ray_endpoint hK hx (neg_ne_zero.mpr (sub_ne_zero.mpr hyz)) hneg
  have hmid := between_opposite x (y - z) hr hs
  have hrC := hforcing hrK hsK hmid hd hrstop
  have hsC := hforcing hsK hrK (by
    rw [openSegment_symm]
    exact hmid) hneg hsstop
  obtain ⟨c, d, hc, hd', hcd, hcomb⟩ := hmid
  have hxC := hcC hrC hsC hc.le hd'.le hcd
  rw [hcomb] at hxC
  exact (hout hxC).elim

lemma convexHull_extremePoints_eq [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hcK : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ hx => hx.1) hcK
  · exact subset_of_extremePoints_subset hK hcK
      (convex_convexHull ℝ (K.extremePoints ℝ))
      (subset_convexHull ℝ (K.extremePoints ℝ))

private lemma illuminates_openSegment {K : Set E} (hc : Convex ℝ K)
    {x y z u : E} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ openSegment ℝ x y) (hu : Illuminates K u x) :
    Illuminates K u z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hw : ∀ i : Fin 2, 0 ≤ ![a, b] i := by
    intro i
    fin_cases i
    · exact ha.le
    · exact hb.le
  have hw₁ : ∑ i : Fin 2, ![a, b] i = 1 := by
    simpa [Fin.sum_univ_two] using hab
  have hxy : ∀ i : Fin 2, ![x, y] i ∈ K := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hl := illuminates_convexComb hc (w := ![a, b]) (z := ![x, y])
    hw hw₁ hxy (i₀ := (0 : Fin 2)) ha hu
  simpa [Fin.sum_univ_two] using hl

private lemma illuminates_all_of_extremePoints {K : Set E}
    (hK : IsConvexBody K) {U : Finset E}
    (hU : IlluminatesSet K U (K.extremePoints ℝ)) :
    IlluminatesSet K U K := by
  let O : Set E := ⋃ u ∈ U, {x : E | Illuminates K u x}
  have hO : IsOpen O :=
    isOpen_iUnion fun u => isOpen_iUnion fun _ =>
      isOpen_illuminated_points K u
  have hmem (x : E) : x ∈ O ↔ ∃ u ∈ U, Illuminates K u x := by
    simp [O]
  let S : Set E := K ∩ Oᶜ
  have hS : IsCompact S :=
    hK.isCompact.of_isClosed_subset
      (hK.isClosed.inter hO.isClosed_compl) inter_subset_left
  have hleft {x y z : E} (hx : x ∈ S) (hy : y ∈ K) (hz : z ∈ K)
      (hseg : x ∈ openSegment ℝ y z) : y ∈ S := by
    refine ⟨hy, ?_⟩
    intro hyo
    obtain ⟨u, hu, hl⟩ := (hmem y).mp hyo
    exact hx.2 ((hmem x).mpr
      ⟨u, hu, illuminates_openSegment hK.convex hy hz hseg hl⟩)
  intro x hx
  apply (hmem x).mp
  by_contra hxo
  have hne : S.Nonempty := ⟨x, hx, hxo⟩
  obtain ⟨p, hp⟩ := hS.extremePoints_nonempty hne
  have hpK : p ∈ K.extremePoints ℝ := by
    refine ⟨hp.1.1, ?_⟩
    intro y hy z hz hseg
    have hyS : y ∈ S := hleft hp.1 hy hz hseg
    have hzS : z ∈ S := hleft hp.1 hz hy (by
      rw [openSegment_symm]
      exact hseg)
    exact @hp.2 y hyS z hzS hseg
  exact hp.1.2 ((hmem p).mpr (hU p hpK))

end ExtremePoints

theorem extreme_product {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (he : Prod.fst '' K.extremePoints ℝ ⊆ H) :
    convexHull ℝ H = B ∧ illuminationNumber K ≤ minLights K (aboveSet K H) := by
  have hB : IsConvexBody B := h.1
  have hK : IsConvexBody K := h.2.1
  constructor
  · apply Set.Subset.antisymm (convexHull_min hs hB.convex)
    let C : Set (Space n) := Prod.fst ⁻¹' convexHull ℝ H
    have hconv : Convex ℝ C := by
      intro x hx y hy a b ha hb hab
      exact (convex_convexHull ℝ H)
        (show x.1 ∈ convexHull ℝ H from hx)
        (show y.1 ∈ convexHull ℝ H from hy) ha hb hab
    have heC : K.extremePoints ℝ ⊆ C := by
      intro x hx
      exact subset_convexHull ℝ H (he ⟨x, hx, rfl⟩)
    have hKC : K ⊆ C := by
      calc
        K = convexHull ℝ (K.extremePoints ℝ) :=
          (convexHull_extremePoints_eq hK.isCompact hK.convex).symm
        _ ⊆ C := convexHull_min heC hconv
    rw [← h.2.2]
    rintro _ ⟨x, hx, rfl⟩
    exact hKC hx
  · have hsub : aboveSet K H ⊆ K := fun _ hx => hx.1
    obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hK hsub
    have heU : IlluminatesSet K U (K.extremePoints ℝ) := by
      intro x hx
      exact hU x ⟨hx.1, he ⟨x, hx, rfl⟩⟩
    have hall : IlluminatesSet K U K :=
      illuminates_all_of_extremePoints hK heU
    have hfront : IlluminatesSet K U (frontier K) := by
      intro x hx
      exact hall x (hK.frontier_subset hx)
    rw [← hcard]
    exact minLights_le_of_illuminatesSet hfront

end ParallelPlanes
