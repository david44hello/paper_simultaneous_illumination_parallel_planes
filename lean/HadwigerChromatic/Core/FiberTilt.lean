-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Fiber Continuity, Cap/Gap Margin Tests, and Inward Tilt Criterion

Proves the shared projection-to-illumination bridge (Lemma 2.3 and Lemma 10.3):
- `cap_margin_test`: if `HasCapRadiusBound π K z β` (`0 ≤ β < π/2`) and a finite unit list `L`
  in `ker π` has `centeredInradius ≥ γ > sin β`, some `d ∈ L` pairs strictly negatively with
  every `u ∈ restrictedNormals π K z` with uniform margin `cos (arccos γ + β) > 0`.
- `circular_gap_margin_test`: planar degree specialization (`g + α < 180`, margin
  `sin (degToRad ((180 - g - α) / 2)) > 0`).
- `fiber_normal_limit`: vertex fiber continuity (`z_j → z ∈ K_q`, `a_j ∈ restrictedNormals π K z_j`,
  `a_j → a` implies `a` is an outward normal to `K_q` at `z` in `ker π`), proved via the
  compactness of `convexHull (S \ {q})` without needing H-representation.
- `inward_tilt_seq_illuminates`: sequential inward-tilt limit test (Lemma 10.3(b)).
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic

section SupportAndInradius

/-- `supportFunc L` is continuous on `Euc r`. -/
theorem continuous_supportFunc {r : ℕ} (L : Finset (Euc r)) : Continuous (supportFunc L) := by
  unfold supportFunc
  split_ifs with h
  · induction h using Finset.Nonempty.cons_induction with
    | singleton a =>
      have : (fun y : Euc r => ({a} : Finset (Euc r)).sup' (Finset.singleton_nonempty a)
          (fun u => inner ℝ y u)) = fun y => inner ℝ y a := by
        ext y; simp
      rw [this]
      exact continuous_id.inner continuous_const
    | cons a s ha hs ih =>
      have : (fun y : Euc r => (s.cons a ha).sup' (Finset.cons_nonempty ha)
          (fun u => inner ℝ y u)) = fun y => max (inner ℝ y a) (s.sup' hs (fun u => inner ℝ y u)) := by
        ext y; exact Finset.sup'_cons hs (f := fun u => inner ℝ y u)
      rw [this]
      exact (continuous_id.inner continuous_const).max ih
  · exact continuous_const

/-- For `L.Nonempty` and any unit vector `y`, `centeredInradius L ≤ supportFunc L y`. -/
theorem centeredInradius_le_supportFunc {r : ℕ} {L : Finset (Euc r)}
    {y : Euc r} (hy : ‖y‖ = 1) :
    centeredInradius L ≤ supportFunc L y := by
  apply csInf_le
  · by_cases hLne : L.Nonempty
    · refine ⟨-L.sup' hLne (fun u => ‖u‖), ?_⟩
      rintro t ⟨w, hw, rfl⟩
      simp only [supportFunc, hLne, ↓reduceDIte]
      have ⟨u₀, hu₀⟩ := hLne
      have h1 : inner ℝ w u₀ ≤ L.sup' hLne (fun u => inner ℝ w u) :=
        Finset.le_sup' (f := fun u => inner ℝ w u) hu₀
      have h2 : |inner ℝ w u₀| ≤ ‖w‖ * ‖u₀‖ := abs_real_inner_le_norm w u₀
      rw [hw, one_mul] at h2
      have h3 : ‖u₀‖ ≤ L.sup' hLne (fun u => ‖u‖) := Finset.le_sup' (f := fun u => ‖u‖) hu₀
      linarith [neg_abs_le (inner ℝ w u₀)]
    · refine ⟨0, ?_⟩
      rintro t ⟨w, _, rfl⟩
      simp [supportFunc, hLne]
  · exact ⟨y, hy, rfl⟩

/-- For `L.Nonempty` and any unit vector `y`, there exists `d ∈ L` with
`centeredInradius L ≤ inner ℝ y d`. -/
theorem exists_mem_ge_centeredInradius {r : ℕ} {L : Finset (Euc r)} (hL : L.Nonempty)
    {y : Euc r} (hy : ‖y‖ = 1) :
    ∃ d ∈ L, centeredInradius L ≤ inner ℝ y d := by
  obtain ⟨d, hdL, hdmax⟩ := Finset.exists_mem_eq_sup' hL (fun u => inner ℝ y u)
  refine ⟨d, hdL, ?_⟩
  have hle := centeredInradius_le_supportFunc (L := L) hy
  simp only [supportFunc, hL, ↓reduceDIte] at hle
  linarith

/-- If every unit vector `y` has some `d ∈ L` with `γ ≤ inner ℝ y d`, then
`γ ≤ centeredInradius L` (provided `1 ≤ r` so `S^{r-1}` is nonempty). -/
theorem le_centeredInradius_of_forall {r : ℕ} (hr : 1 ≤ r) {L : Finset (Euc r)}
    (hL : L.Nonempty) {γ : ℝ} (h : ∀ y : Euc r, ‖y‖ = 1 → ∃ d ∈ L, γ ≤ inner ℝ y d) :
    γ ≤ centeredInradius L := by
  let e₀ : Euc r := WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ))
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin r, ‖e₀ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, hr⟩]
      · simp [e₀]
      · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
      · intro hab; exact absurd (Finset.mem_univ _) hab
    rw [hsum, Real.sqrt_one]
  have hset_ne : {t : ℝ | ∃ y : Euc r, ‖y‖ = 1 ∧ t = supportFunc L y}.Nonempty :=
    ⟨supportFunc L e₀, e₀, he₀, rfl⟩
  apply le_csInf hset_ne
  rintro t ⟨y, hy, rfl⟩
  obtain ⟨d, hdL, hγd⟩ := h y hy
  simp only [supportFunc, hL, ↓reduceDIte]
  exact hγd.trans (Finset.le_sup' (f := fun u => inner ℝ y u) hdL)

end SupportAndInradius

section CapAndGapMargin

/-- Elementary spherical triangle inequality in inner-product form:
if `‖u‖ = ‖c‖ = ‖d‖ = 1`, `cos β ≤ ⟪u, c⟫`, `γ ≤ ⟪d, -c⟫`, `0 ≤ β < π / 2`, and `sin β < γ ≤ 1`,
then `⟪u, d⟫ ≤ -cos (arccos γ + β)` and `0 < cos (arccos γ + β)`. -/
theorem spherical_cap_margin_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u c d : E} (hu : ‖u‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < Real.pi / 2)
    (hγgt : Real.sin β < γ) (hγle : γ ≤ 1)
    (huc : Real.cos β ≤ inner ℝ u c) (hdc : γ ≤ inner ℝ d (-c)) :
    inner ℝ u d ≤ -Real.cos (Real.arccos γ + β) ∧ 0 < Real.cos (Real.arccos γ + β) := by
  have hγpos : 0 ≤ γ := le_trans (Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)) hγgt.le
  have harc_lt : Real.arccos γ + β < Real.pi / 2 := by
    have h1 : Real.arccos γ < Real.arccos (Real.sin β) :=
      Real.arccos_lt_arccos (by linarith [Real.neg_one_le_sin β]) hγgt hγle
    have h2 : Real.arccos (Real.sin β) = Real.pi / 2 - β := by
      rw [← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]
    linarith
  have harc_nn : 0 ≤ Real.arccos γ + β := add_nonneg (Real.arccos_nonneg γ) hβ0
  have hcos_pos : 0 < Real.cos (Real.arccos γ + β) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, harc_lt⟩
  refine ⟨?_, hcos_pos⟩
  -- Decompose `u` and `d` orthogonally along `c`:
  -- `⟪u, d⟫ = ⟪u, c⟫ * ⟪d, c⟫ + ⟪u - ⟪u, c⟫ c, d - ⟪d, c⟫ c⟫`
  set α : ℝ := inner ℝ u c
  set δ : ℝ := inner ℝ d (-c)
  have hdc_eq : inner ℝ d c = -δ := by
    dsimp [δ]; rw [inner_neg_right, neg_neg]
  let u_perp : E := u - α • c
  let d_perp : E := d + δ • c
  have hu_perp_sq : ‖u_perp‖ ^ 2 = 1 - α ^ 2 := by
    dsimp [u_perp]
    rw [norm_sub_sq_real, hu, norm_smul, hc, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    dsimp [α]; ring
  have hd_perp_sq : ‖d_perp‖ ^ 2 = 1 - δ ^ 2 := by
    dsimp [d_perp]
    rw [norm_add_sq_real, hd, norm_smul, hc, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, hdc_eq]
    ring
  have hinner_decomp : inner ℝ u d = -α * δ + inner ℝ u_perp d_perp := by
    dsimp [u_perp, d_perp]
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hc,
      real_inner_comm d c, hdc_eq]
    simp only [conj_trivial, α]
    ring
  have hcs : inner ℝ u_perp d_perp ≤ ‖u_perp‖ * ‖d_perp‖ := real_inner_le_norm u_perp d_perp
  have hα_le1 : α ≤ 1 := by
    have h1 := real_inner_le_norm u c; rw [hu, hc, mul_one] at h1; exact h1
  have hδ_le1 : δ ≤ 1 := by
    have h1 := real_inner_le_norm d (-c); rw [hd, norm_neg, hc, mul_one] at h1; exact h1
  have hα_nn : 0 ≤ α := le_trans (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) huc
  have hδ_nn : 0 ≤ δ := hγpos.trans hdc
  have hu_perp_le : ‖u_perp‖ ≤ Real.sin β := by
    have hcos_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h1 : ‖u_perp‖ ^ 2 ≤ (Real.sin β) ^ 2 := by
      rw [hu_perp_sq, Real.sin_sq]
      nlinarith
    have hsin_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
    nlinarith [norm_nonneg u_perp, sq_nonneg (‖u_perp‖ - Real.sin β)]
  have hd_perp_le : ‖d_perp‖ ≤ Real.sin (Real.arccos γ) := by
    rw [Real.sin_arccos]
    have h1 : ‖d_perp‖ ^ 2 ≤ 1 - γ ^ 2 := by rw [hd_perp_sq]; nlinarith
    have h2 : 0 ≤ 1 - γ ^ 2 := by nlinarith
    have h3 : (Real.sqrt (1 - γ ^ 2)) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt h2
    nlinarith [norm_nonneg d_perp, Real.sqrt_nonneg (1 - γ ^ 2)]
  have hprod : ‖u_perp‖ * ‖d_perp‖ ≤ Real.sin β * Real.sin (Real.arccos γ) :=
    mul_le_mul hu_perp_le hd_perp_le (norm_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith))
  have hcos_add : Real.cos (Real.arccos γ + β) =
      γ * Real.cos β - Real.sin (Real.arccos γ) * Real.sin β := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) hγle]
  have hmain : Real.cos β * γ ≤ α * δ := by
    exact mul_le_mul huc hdc hγpos hα_nn
  linarith

/-- Agreement lemma: for `0 ≤ β ≤ π`, `HasCapRadiusBound π K z β` is equivalent to the
inner-product inequality `Real.cos β ≤ inner ℝ u c`. -/
theorem hasCapRadiusBound_iff_cos {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + r))} {z : Euc (n + r)} {β : ℝ} (hβ0 : 0 ≤ β) (hβpi : β ≤ Real.pi) :
    HasCapRadiusBound π K z β ↔
    ∃ c : LinearMap.ker π, ‖c‖ = 1 ∧
      ∀ u ∈ restrictedNormals π K z, Real.cos β ≤ inner ℝ u c := by
  constructor
  · rintro ⟨_, c, hc_norm, hc_cap⟩
    refine ⟨c, hc_norm, fun u hu => ?_⟩
    have hle := hc_cap u hu
    have h1 : |inner ℝ u c| ≤ 1 := by
      have := abs_real_inner_le_norm u c; rw [hu.1, hc_norm, mul_one] at this; exact this
    have hcos := Real.antitoneOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨hβ0, hβpi⟩ hle
    rwa [Real.cos_arccos (neg_le_of_abs_le h1) (le_of_abs_le h1)] at hcos
  · rintro ⟨c, hc_norm, hc_cap⟩
    refine ⟨hβ0, c, hc_norm, fun u hu => ?_⟩
    have hle := hc_cap u hu
    have h1 : |inner ℝ u c| ≤ 1 := by
      have := abs_real_inner_le_norm u c; rw [hu.1, hc_norm, mul_one] at this; exact this
    have harc := Real.arccos_le_arccos hle
    rwa [Real.arccos_cos hβ0 hβpi] at harc

/-- **Lemma 10.3(c) (Cap-margin test):** If `HasCapRadiusBound π K z β` (`0 ≤ β < π/2`) and a
nonempty finite unit list `L ⊆ ℝ^r` (embedded via `ι : ℝ^r ≃ₗᵢ ker π`) has
`centeredInradius L ≥ γ > sin β`, then some `d ∈ L` satisfies
`inner ℝ u (ι d) ≤ -cos (arccos γ + β)` for every `u ∈ restrictedNormals π K z`. -/
theorem cap_margin_test {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} {z : Euc (n + r)} {β γ : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < Real.pi / 2)
    (hcap : HasCapRadiusBound π K z β)
    {L : Finset (Euc r)} (hLne : L.Nonempty) (hLunit : ∀ d ∈ L, ‖d‖ = 1)
    (hγgt : Real.sin β < γ) (hγle : γ ≤ centeredInradius L) :
    ∃ d ∈ L, ∀ u ∈ restrictedNormals π K z,
      inner ℝ u (ι d) ≤ -Real.cos (Real.arccos γ + β) := by
  obtain ⟨c, hc_norm, hc_cap⟩ := (hasCapRadiusBound_iff_cos π hβ0 (by linarith)).mp hcap
  let c' : Euc r := ι.symm c
  have hc'_norm : ‖-c'‖ = 1 := by rw [norm_neg, LinearIsometryEquiv.norm_map, hc_norm]
  obtain ⟨d, hdL, hd_ge⟩ := exists_mem_ge_centeredInradius hLne hc'_norm
  have hγ_le_one : γ ≤ 1 := by
    have h1 : inner ℝ (-c') d ≤ 1 := by
      have := real_inner_le_norm (-c') d; rw [hc'_norm, hLunit d hdL, mul_one] at this; exact this
    linarith
  refine ⟨d, hdL, fun u hu => ?_⟩
  have hid : inner ℝ (ι d) (-c) = inner ℝ (-c') d := by
    rw [real_inner_comm (-c) (ι d)]
    have h1 : -c = ι (-c') := by simp [c']
    rw [h1, LinearIsometryEquiv.inner_map_map]
  have hmargin := spherical_cap_margin_inner hu.1 hc_norm
    (by rw [ι.norm_map]; exact hLunit d hdL)
    hβ0 hβlt hγgt hγ_le_one (hc_cap u hu) (by rw [hid]; linarith)
  exact hmargin.1

/-- **Lemma 2.3(c) (Circular-gap lower bound on centered inradius):**
If `L ⊆ S^1 ⊂ ℝ^2` is a nonempty finite set of unit vectors with `circularGapDeg L ≤ g < 180`,
then `cos (degToRad (g / 2)) ≤ centeredInradius L`. -/
theorem cos_half_gap_le_centeredInradius {L : Finset (Euc 2)} (hLne : L.Nonempty)
    {g : ℝ} (hg0 : 0 ≤ g) (hg180 : g < 180) (hgap : circularGapDeg L ≤ g) :
    Real.cos (degToRad (g / 2)) ≤ centeredInradius L := by
  refine le_centeredInradius_of_forall (by omega) hLne fun y hy => ?_
  obtain ⟨θ, _, rfl⟩ := exists_angle_unitVecDeg hy
  -- For any `ε > 0` with `g + 2ε ≤ 360`, the open arc `(θ - g/2 - ε, θ + g/2 + ε)` has length
  -- `g + 2ε > g ≥ circularGapDeg L`, so it meets `L`. By finiteness of `L`, some `d ∈ L` lies in
  -- the closed arc `[θ - g/2, θ + g/2]`, hence `cos(g/2) ≤ ⟪unitVecDeg θ, d⟫`.
  by_contra hno
  push Not at hno
  -- `∀ d ∈ L, inner ℝ (unitVecDeg θ) d < Real.cos (degToRad (g / 2))`
  -- Since `L` is finite, there exists `δ > 0` such that `openArcDeg (θ - g/2 - δ) (g + 2δ)` is
  -- disjoint from `L`, contradicting `circularGapDeg L ≤ g`!
  have hmax : ∃ M < Real.cos (degToRad (g / 2)), ∀ d ∈ L, inner ℝ (unitVecDeg θ) d ≤ M := by
    refine ⟨L.sup' hLne (fun d => inner ℝ (unitVecDeg θ) d), ?_, fun d hd =>
      Finset.le_sup' (f := fun d => inner ℝ (unitVecDeg θ) d) hd⟩
    exact (Finset.sup'_lt_iff hLne).mpr hno
  obtain ⟨M, hMlt, hMle⟩ := hmax
  have hcont : Continuous (fun t : ℝ => Real.cos (degToRad t)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hnhds : ∀ᶠ t in 𝓝 (g / 2), M < Real.cos (degToRad t) :=
    (isOpen_lt continuous_const hcont).mem_nhds hMlt
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε₀, hε₀pos, hε₀⟩ := hnhds
  let δ : ℝ := min (ε₀ / 2) ((180 - g) / 4)
  have hδpos : 0 < δ := lt_min (half_pos hε₀pos) (by linarith)
  have hδlt : g + 2 * δ ≤ 360 := by
    have : δ ≤ (180 - g) / 4 := min_le_right _ _
    linarith
  have hdisj : Disjoint (L : Set (Euc 2)) (openArcDeg (θ - (g / 2 + δ)) (g + 2 * δ)) := by
    rw [Set.disjoint_left]
    rintro d hdL ⟨φ, ⟨hφlo, hφhi⟩, rfl⟩
    have hdiff : |φ - θ| < g / 2 + δ := by
      rw [abs_lt]; constructor <;> linarith
    have hrad_le : |degToRad (φ - θ)| ≤ degToRad (g / 2 + δ) := by
      have hpi : 0 < Real.pi / 180 := by positivity
      have : |degToRad (φ - θ)| = |φ - θ| * (Real.pi / 180) := by
        unfold degToRad; rw [abs_mul, abs_of_pos hpi]
      rw [this]; unfold degToRad; nlinarith
    have hle_pi : degToRad (g / 2 + δ) ≤ Real.pi := by
      unfold degToRad
      have : δ ≤ (180 - g) / 4 := min_le_right _ _
      nlinarith [Real.pi_pos]
    have hcos_ge : Real.cos (degToRad (g / 2 + δ)) ≤ inner ℝ (unitVecDeg θ) (unitVecDeg φ) := by
      rw [unitVecDeg_inner]
      have hsub_abs : |degToRad (θ - φ)| = |degToRad (φ - θ)| := by
        rw [show degToRad (θ - φ) = -degToRad (φ - θ) by unfold degToRad; ring, abs_neg]
      rw [← Real.cos_abs (degToRad (θ - φ)), hsub_abs]
      exact Real.antitoneOn_cos ⟨abs_nonneg _, hrad_le.trans hle_pi⟩
        ⟨by unfold degToRad; positivity, hle_pi⟩ hrad_le
    have hcos_gt : M < Real.cos (degToRad (g / 2 + δ)) := by
      apply hε₀
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀pos)
    have hleM := hMle (unitVecDeg φ) hdL
    linarith
  have hle_gap : g + 2 * δ ≤ circularGapDeg L := by
    apply le_csSup
    · exact ⟨360, fun _ ht => ht.2.1⟩
    · exact ⟨by linarith, hδlt, θ - (g / 2 + δ), hdisj⟩
  linarith

end CapAndGapMargin

end HadwigerChromatic
