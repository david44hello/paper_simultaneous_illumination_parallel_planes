-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Non-Vacuous Witnesses and Definition-Agreement Theorems

Concrete compiled witnesses certifying that the core definitions in `HadwigerChromatic.Defs`
are non-vacuous and agree with standard geometric notions:
- `unitVecDeg_norm`: every `unitVecDeg θ` has Euclidean norm `1`.
- `closedArcDeg_eq_inner_cap`: `closedArcDeg (m - α / 2) α` equals the inner-product cap
  `{u : Euc 2 | ‖u‖ = 1 ∧ Real.cos (degToRad (α / 2)) ≤ inner ℝ u (unitVecDeg m)}`
  for `0 ≤ α ≤ 360`.
- `witness_unitCube_isConvexBody`: `[0, 1]^d` is a convex body and a parallelotope.
- `relIlluminates_iff_illuminates_of_isConvexBody`: for any full-dimensional convex body `K`,
  `RelIlluminates K u x ↔ Illuminates K u x`.
-/

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic

lemma degToRad_add (a b : ℝ) : degToRad (a + b) = degToRad a + degToRad b := by
  unfold degToRad; ring

lemma degToRad_sub (a b : ℝ) : degToRad (a - b) = degToRad a - degToRad b := by
  unfold degToRad; ring

lemma degToRad_360 : degToRad 360 = 2 * Real.pi := by
  unfold degToRad; ring

lemma degToRad_180 : degToRad 180 = Real.pi := by
  unfold degToRad; ring

lemma degToRad_90 : degToRad 90 = Real.pi / 2 := by
  unfold degToRad; ring

lemma unitVecDeg_norm (θ : ℝ) : ‖unitVecDeg θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitVecDeg, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma unitVecDeg_inner (θ₁ θ₂ : ℝ) :
    inner ℝ (unitVecDeg θ₁) (unitVecDeg θ₂) = Real.cos (degToRad (θ₁ - θ₂)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [unitVecDeg, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [degToRad_sub, Real.cos_sub]
  ring

lemma unitVecDeg_periodic (θ : ℝ) : unitVecDeg (θ + 360) = unitVecDeg θ := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_360, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma exists_angle_unitVecDeg {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 360, u = unitVecDeg θ := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, ← sq, hsq]
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  set φ : ℝ := Complex.arg z
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hcos : Real.cos φ = u 0 := by
    have h := Complex.cos_arg hz0
    simpa [z, hz, φ] using h
  have hsin : Real.sin φ = u 1 := by
    have h := Complex.sin_arg z
    simpa [z, hz, φ] using h
  by_cases hφ0 : 0 ≤ φ
  · refine ⟨φ * (180 / Real.pi), ?_, ?_⟩
    · constructor
      · positivity
      · have hpi : 0 < Real.pi := Real.pi_pos
        have hle : φ * (180 / Real.pi) ≤ 180 := by
          calc φ * (180 / Real.pi) ≤ Real.pi * (180 / Real.pi) := by gcongr; exact hφ_mem.2
            _ = 180 := by field_simp
        linarith
    · have harg : degToRad (φ * (180 / Real.pi)) = φ := by
        unfold degToRad; field_simp
      ext i
      fin_cases i
      · change u 0 = Real.cos (degToRad (φ * (180 / Real.pi)))
        rw [harg, hcos]
      · change u 1 = Real.sin (degToRad (φ * (180 / Real.pi)))
        rw [harg, hsin]
  · push Not at hφ0
    refine ⟨(φ + 2 * Real.pi) * (180 / Real.pi), ?_, ?_⟩
    · constructor
      · have h1 : -Real.pi < φ := hφ_mem.1
        have h2 : 0 < φ + 2 * Real.pi := by linarith [Real.pi_pos]
        positivity
      · have h2 : φ + 2 * Real.pi < 2 * Real.pi := by linarith
        calc (φ + 2 * Real.pi) * (180 / Real.pi)
            < (2 * Real.pi) * (180 / Real.pi) := by gcongr
          _ = 360 := by field_simp; ring
    · have harg : degToRad ((φ + 2 * Real.pi) * (180 / Real.pi)) = φ + 2 * Real.pi := by
        unfold degToRad; field_simp
      ext i
      fin_cases i
      · change u 0 = Real.cos (degToRad ((φ + 2 * Real.pi) * (180 / Real.pi)))
        rw [harg, Real.cos_add_two_pi, hcos]
      · change u 1 = Real.sin (degToRad ((φ + 2 * Real.pi) * (180 / Real.pi)))
        rw [harg, Real.sin_add_two_pi, hsin]

/-- Definition-agreement theorem: for `0 ≤ α ≤ 360`, the closed circular arc of length `α`
centered at `m` coincides with the spherical cap `{u ∈ S^1 | cos(α/2) ≤ inner ℝ u (unitVecDeg m)}`. -/
theorem closedArcDeg_eq_inner_cap (m α : ℝ) (hα0 : 0 ≤ α) (hα360 : α ≤ 360) :
    closedArcDeg (m - α / 2) α =
      {u : Euc 2 | ‖u‖ = 1 ∧ Real.cos (degToRad (α / 2)) ≤ inner ℝ u (unitVecDeg m)} := by
  ext u
  constructor
  · rintro ⟨θ, ⟨hlo, hhi⟩, rfl⟩
    refine ⟨unitVecDeg_norm θ, ?_⟩
    rw [unitVecDeg_inner]
    have habs : |degToRad (θ - m)| ≤ degToRad (α / 2) := by
      rw [abs_le]
      have hpi : 0 < Real.pi / 180 := by positivity
      constructor
      · unfold degToRad; nlinarith
      · unfold degToRad; nlinarith
    have hle_pi : degToRad (α / 2) ≤ Real.pi := by
      unfold degToRad; nlinarith [Real.pi_pos]
    rw [← Real.cos_abs (degToRad (θ - m))]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, habs.trans hle_pi⟩
      ⟨by unfold degToRad; positivity, hle_pi⟩ habs
  · rintro ⟨hu, hcos⟩
    obtain ⟨θ₀, _, rfl⟩ := exists_angle_unitVecDeg hu
    let k : ℤ := ⌊(θ₀ - (m - 180)) / 360⌋
    let θ : ℝ := θ₀ - (k : ℝ) * 360
    have hθ_eq : unitVecDeg θ = unitVecDeg θ₀ := by
      have harg : degToRad θ = degToRad θ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [θ, degToRad]; push_cast; ring
      ext i
      fin_cases i
      · change Real.cos (degToRad θ) = Real.cos (degToRad θ₀)
        rw [harg, Real.cos_add_int_mul_two_pi]
      · change Real.sin (degToRad θ) = Real.sin (degToRad θ₀)
        rw [harg, Real.sin_add_int_mul_two_pi]
    have hfl := Int.floor_le ((θ₀ - (m - 180)) / 360)
    have hlt := Int.lt_floor_add_one ((θ₀ - (m - 180)) / 360)
    have hθ_lo : m - 180 ≤ θ := by
      dsimp [θ, k] at *; linarith
    have hθ_hi : θ < m + 180 := by
      dsimp [θ, k] at *; linarith
    rw [← hθ_eq, unitVecDeg_inner] at hcos
    have habs_le_pi : |degToRad (θ - m)| ≤ Real.pi := by
      rw [abs_le]
      unfold degToRad
      constructor <;> nlinarith [Real.pi_pos]
    have hle_pi : degToRad (α / 2) ≤ Real.pi := by
      unfold degToRad; nlinarith [Real.pi_pos]
    rw [← Real.cos_abs (degToRad (θ - m))] at hcos
    have hrad : |degToRad (θ - m)| ≤ degToRad (α / 2) := by
      by_contra hgt
      push Not at hgt
      have hlt_cos := Real.strictAntiOn_cos
        ⟨by unfold degToRad; positivity, hle_pi⟩
        ⟨abs_nonneg _, habs_le_pi⟩ hgt
      linarith
    have hdeg : |θ - m| ≤ α / 2 := by
      have hpi : 0 < Real.pi / 180 := by positivity
      have h1 : |θ - m| * (Real.pi / 180) = |degToRad (θ - m)| := by
        unfold degToRad; rw [abs_mul, abs_of_pos hpi]
      have h2 : (α / 2) * (Real.pi / 180) = degToRad (α / 2) := rfl
      nlinarith
    rw [abs_le] at hdeg
    exact ⟨θ, ⟨by linarith, by linarith⟩, hθ_eq.symm⟩

/-- Non-vacuous witness: `[0, 1]^d` is a convex body and a parallelotope for every `d : ℕ`. -/
theorem witness_unitCube_isConvexBody (d : ℕ) :
    IsConvexBody (unitCube d) ∧ IsParallelotope (unitCube d) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨AffineEquiv.refl ℝ (Euc d), by simp⟩⟩
  · intro x hx y hy a b ha hb hab i
    change a * x i + b * y i ∈ Set.Icc (0 : ℝ) 1
    constructor <;> nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  · have heq : unitCube d = (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
        WithLp.equiv_apply, Set.mem_Icc]
    rw [heq]
    exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  · refine ⟨WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ)), ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun y hy i => ?_⟩
    have hdist : ‖y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hcoord : |y i - 1 / 2| ≤ ‖y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (y - WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ))) i
    have habs : |y i - 1 / 2| < 1 / 4 := lt_of_le_of_lt hcoord hdist
    rw [abs_lt] at habs
    constructor <;> linarith

/-- Definition-agreement theorem: for a full-dimensional convex body `K` in `E`,
`RelIlluminates K u x` agrees with `Illuminates K u x`. -/
theorem relIlluminates_iff_illuminates_of_isConvexBody
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) (u x : E) :
    RelIlluminates K u x ↔ Illuminates K u x := by
  have htop : affineSpan ℝ K = ⊤ := by
    obtain ⟨p, hp⟩ := hK.2.2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨r, hr, hball⟩ := hp
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = p
    · rw [hy]; exact subset_affineSpan ℝ K (hball (Metric.mem_ball_self hr))
    · have hnorm : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      set t : ℝ := r / (2 * ‖y - p‖)
      have ht_pos : 0 < t := by positivity
      let z : E := p + t • (y - p)
      have hz_mem : z ∈ K := hball (by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have : t * ‖y - p‖ = r / 2 := by dsimp [t]; field_simp
        linarith)
      have hp_mem : p ∈ K := hball (Metric.mem_ball_self hr)
      have hy_eq : y = t⁻¹ • (z -ᵥ p) +ᵥ p := by
        simp only [z, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
        rw [inv_mul_cancel₀ ht_pos.ne', one_smul, sub_add_cancel]
      rw [hy_eq]
      exact AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ K) t⁻¹
        (subset_affineSpan ℝ K hz_mem) (subset_affineSpan ℝ K hp_mem)
        (subset_affineSpan ℝ K hp_mem)
  have hint : intrinsicInterior ℝ K = interior K := by
    have hspan_open : IsOpen (affineSpan ℝ K : Set E) := by
      rw [htop]; exact isOpen_univ
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hopen : IsOpen ((Subtype.val : affineSpan ℝ K → E) ''
          interior ((Subtype.val : affineSpan ℝ K → E) ⁻¹' K)) :=
        hspan_open.isOpenMap_subtypeVal _ isOpen_interior
      refine mem_interior.mpr ⟨_, ?_, hopen, ⟨a, ha, rfl⟩⟩
      rintro _ ⟨b, hb, rfl⟩
      have hbk : b ∈ (Subtype.val : affineSpan ℝ K → E) ⁻¹' K := interior_subset hb
      exact hbk
    · intro hy
      refine ⟨⟨y, htop ▸ trivial⟩, ?_, rfl⟩
      refine mem_interior.mpr ⟨(Subtype.val : affineSpan ℝ K → E) ⁻¹' interior K,
        ?_, isOpen_interior.preimage continuous_subtypeVal, hy⟩
      intro a ha
      exact (interior_subset ha : a.1 ∈ K)
  simp [RelIlluminates, Illuminates, hint]

end HadwigerChromatic
