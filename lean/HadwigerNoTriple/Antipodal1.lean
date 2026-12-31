-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic

/-!
# Sections 6–7: Volume Increment, Caps, Polytopality, and Face Counts

Proves Sections 7–8 of version 2 of the paper:
- `lemma_increment` (Lemma 7.1): for compact `X ⊆ ∂K`, finite `Q`, compact `T`,
  `|(X + T) \ (Q + K)| ≥ |{t ∈ T : U(t) ≠ ∅}|`.
- `lemma_poly` (Lemma 7.1): under `d ≥ 3`, `Q ⊆ K` of size `2^d - 1` pairwise antipodal in `K`,
  and `I(K) ≥ 2^d`, `K` is a polytope.
- `lemma_counts` (Lemma 8.2): after replacing each mark by a vertex of its smallest face,
  every `j`-face `F` of `K` containing an unmarked vertex has exactly `2^j - 1` marks
  (including `F = K`).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.Antipodal1

/-- The set `U(t)` of points in `X` not illuminated by any `t - q` (`q ∈ Q`). -/
def unlitAt {d : ℕ} (K X : Set (Fin d → ℝ)) (Q : Finset (Fin d → ℝ))
    (t : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x ∈ X | ∀ q ∈ Q, ¬ Illuminates K (t - q) x}

section Helpers

private lemma closure_interior_eq_of_isConvexBody {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) : closure (interior K) = K := by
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
        _ < (ε / (2 * (‖p₀ - z‖ + 1))) * (‖p₀ - z‖ + 1) := by gcongr; linarith
        _ = ε / 2 := by field_simp [show ‖p₀ - z‖ + 1 ≠ 0 by positivity]
        _ < ε := half_lt_self hε

private lemma volume_image_add_right {d : ℕ} (v : Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    volume ((fun t => t + v) '' s) = volume s := by
  have hpre : (fun t => t + v) '' s = (fun t => t + (-v)) ⁻¹' s := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, rfl⟩; simpa using ht
    · intro hz; exact ⟨z + (-v), hz, by abel⟩
  rw [hpre, measure_preimage_add_right]

private lemma volume_image_add_left {d : ℕ} (v : Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    volume ((fun t => v + t) '' s) = volume s := by
  have : (fun t => v + t) = (fun t => t + v) := funext fun t => add_comm v t
  rw [this, volume_image_add_right]

private lemma abs_dotProduct_le {d : ℕ} (a v : Fin d → ℝ) :
    |dotProduct a v| ≤ (d : ℝ) * ‖a‖ * ‖v‖ := by
  calc |dotProduct a v| = |∑ i : Fin d, a i * v i| := rfl
    _ ≤ ∑ i : Fin d, |a i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |a i| * |v i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ _i : Fin d, ‖a‖ * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖a‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def dotProduct_linearMap {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x => dotProduct a x
    map_add' := fun x y => dotProduct_add a x y
    map_smul' := fun r x => by simp [dotProduct_smul, smul_eq_mul] }

private lemma linearMap_eq_dotProduct {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    f x = dotProduct (fun i => f (Pi.single i 1)) x := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma continuous_dotProduct_pair {d : ℕ} :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => dotProduct p.1 p.2) := by
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i ∈ s, p.1 i * p.2 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have h1 : (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ∑ j ∈ insert i s, p.1 j * p.2 j) =
          fun p => p.1 i * p.2 i + ∑ j ∈ s, p.1 j * p.2 j := by
        ext p; exact Finset.sum_insert hi
      rw [h1]
      exact (((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)).add ih
  exact hsum Finset.univ

private lemma continuous_dotProduct_left {d : ℕ} (z : Fin d → ℝ) :
    Continuous (fun a : Fin d → ℝ => dotProduct a z) :=
  continuous_dotProduct_pair.comp (continuous_id.prodMk continuous_const)

private lemma exists_coord_abs_eq_one {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ‖a‖ = 1) :
    ∃ i : Fin d, |a i| = 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin d => ‖a j‖₊)
  refine ⟨i, ?_⟩
  have hnorm : ‖a‖ = ((Finset.univ.sup' hne (fun j : Fin d => ‖a j‖₊) : NNReal) : ℝ) := by
    rw [Pi.norm_def]
    congr 1
    exact (Finset.sup'_eq_sup hne (fun j : Fin d => ‖a j‖₊)).symm
  rw [hnorm, hi] at ha
  simpa [Real.norm_eq_abs] using ha

private lemma exists_mem_ball_dotProduct_eq {d : ℕ} (hd : 1 ≤ d) {a c : Fin d → ℝ}
    (ha : ‖a‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball c r, dotProduct a z = dotProduct a c + r / 2 := by
  obtain ⟨i, hi⟩ := exists_coord_abs_eq_one hd ha
  let s : ℝ := if 0 ≤ a i then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsa : a i * s = 1 := by
    dsimp [s]
    split_ifs with h
    · rw [mul_one, ← abs_of_nonneg h, hi]
    · push Not at h
      rw [mul_neg, mul_one, ← abs_of_neg h, hi]
  let z := c + (r / 2 * s) • Pi.single i (1 : ℝ)
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    simp only [z, add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_mul, hs_abs, mul_one, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
    linarith [show a i * (r / 2 * s) = r / 2 by calc
      a i * (r / 2 * s) = (r / 2) * (a i * s) := by ring
      _ = r / 2 := by rw [hsa, mul_one]]

private def outwardNormals {d : ℕ} (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {a | ‖a‖ = 1 ∧ ∀ z ∈ K, dotProduct a z ≤ dotProduct a x}

private lemma isCompact_outwardNormals {d : ℕ} (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    IsCompact (outwardNormals K x) := by
  have hS : IsCompact ({a : Fin d → ℝ | ‖a‖ = 1}) := by
    have : ({a : Fin d → ℝ | ‖a‖ = 1}) = Metric.sphere (0 : Fin d → ℝ) 1 := by
      ext a; simp
    rw [this]; exact isCompact_sphere 0 1
  refine hS.of_isClosed_subset ?_ (fun _ ha => ha.1)
  have h1 : IsClosed ({a : Fin d → ℝ | ‖a‖ = 1}) := isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed (⋂ z ∈ K, {a : Fin d → ℝ | dotProduct a z ≤ dotProduct a x}) :=
    isClosed_biInter fun z _ =>
      isClosed_le (continuous_dotProduct_left z) (continuous_dotProduct_left x)
  have heq : outwardNormals K x =
      {a : Fin d → ℝ | ‖a‖ = 1} ∩ ⋂ z ∈ K, {a : Fin d → ℝ | dotProduct a z ≤ dotProduct a x} := by
    ext a; simp [outwardNormals]
  rw [heq]; exact h1.inter h2

private lemma not_illuminates_iff_exists_outwardNormal {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) {x : Fin d → ℝ} (hx : x ∈ frontier K)
    (v : Fin d → ℝ) :
    ¬ Illuminates K v x ↔ ∃ a ∈ outwardNormals K x, 0 ≤ dotProduct a v := by
  constructor
  · intro hnot
    let R : Set (Fin d → ℝ) := {y | ∃ s : ℝ, 0 ≤ s ∧ y = x + s • v}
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
      · by_cases hv : v = 0
        · rw [hv, smul_zero, add_zero] at hyint; exact hx.2 hyint
        · exact hnot ⟨hv, s, hspos, hyint⟩
    obtain ⟨f, u, hf_int, hf_R⟩ :=
      geometric_hahn_banach_open hK.1.interior isOpen_interior hRconv hdisj
    have hfx : u ≤ f x := hf_R x ⟨0, le_rfl, by simp⟩
    let a₀ : Fin d → ℝ := fun i => f (Pi.single i 1)
    have hf_dot : ∀ z, f z = dotProduct a₀ z := fun z => linearMap_eq_dotProduct f.toLinearMap z
    have ha₀_ne : a₀ ≠ 0 := by
      intro h0
      obtain ⟨p₀, hp₀⟩ := hK.2.2
      have h1 := hf_int p₀ hp₀
      rw [hf_dot p₀, h0, zero_dotProduct] at h1
      rw [hf_dot x, h0, zero_dotProduct] at hfx
      linarith
    have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
    let a : Fin d → ℝ := ‖a₀‖⁻¹ • a₀
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha₀_pos.ne']
    have hf_le_K : ∀ z ∈ K, f z ≤ f x := by
      intro z hz
      have hcl : closure (interior K) = K := closure_interior_eq_of_isConvexBody hK
      have hmem : z ∈ closure (interior K) := by rw [hcl]; exact hz
      have hsub : interior K ⊆ {w | f w ≤ u} := fun w hw => (hf_int w hw).le
      have hzu : f z ≤ u := (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hsub hmem
      linarith
    have hfv : 0 ≤ f v := by
      by_contra hneg
      push Not at hneg
      let s : ℝ := (f x - u + 1) / (-f v)
      have hspos : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hmem : x + s • v ∈ R := ⟨s, hspos, rfl⟩
      have hle := hf_R (x + s • v) hmem
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hcalc : s * f v = -(f x - u + 1) := by
        dsimp [s]
        have hne : f v ≠ 0 := by linarith
        field_simp [hne]
      linarith
    refine ⟨a, ⟨ha_norm, fun z hz => ?_⟩, ?_⟩
    · simp only [a, smul_dotProduct, smul_eq_mul, ← hf_dot]
      exact mul_le_mul_of_nonneg_left (hf_le_K z hz) (inv_nonneg.mpr ha₀_pos.le)
    · simp only [a, smul_dotProduct, smul_eq_mul, ← hf_dot]
      exact mul_nonneg (inv_nonneg.mpr ha₀_pos.le) hfv
  · rintro ⟨a, ⟨ha_norm, ha_max⟩, hav⟩ ⟨_, s, hs, hxs⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + s • v) hxs
    obtain ⟨z, hz_ball, hz_dot⟩ := exists_mem_ball_dotProduct_eq hd ha_norm hr
    have hzK : z ∈ K := interior_subset (hball hz_ball)
    have hle := ha_max z hzK
    rw [hz_dot, dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
    have hsv : 0 ≤ s * dotProduct a v := mul_nonneg hs.le hav
    linarith

private lemma volume_Q_add_K_eq_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (Q : Finset (Fin d → ℝ)) :
    volume ((Q : Set (Fin d → ℝ)) + interior K) = volume ((Q : Set (Fin d → ℝ)) + K) := by
  apply le_antisymm
  · exact measure_mono (Set.add_subset_add Set.Subset.rfl interior_subset)
  · have hsub : (Q : Set (Fin d → ℝ)) + K ⊆ ((Q : Set (Fin d → ℝ)) + interior K) ∪
        ⋃ q ∈ Q, (fun t => q + t) '' frontier K := by
      rintro z ⟨q, hq, k, hk, rfl⟩
      by_cases hki : k ∈ interior K
      · exact Or.inl (Set.add_mem_add hq hki)
      · refine Or.inr (Set.mem_biUnion (Finset.mem_coe.mp hq) ⟨k, ?_, rfl⟩)
        rw [hK.frontier_eq_sdiff]; exact ⟨hk, hki⟩
    have hnull : volume (⋃ q ∈ Q, (fun t => q + t) '' frontier K) = 0 := by
      refine (measure_biUnion_null_iff Q.countable_toSet).mpr fun q _ => ?_
      rw [volume_image_add_left, hK.volume_frontier_zero]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

private lemma volume_sdiff_Q_add_interior_eq {d : ℕ} {K A : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (Q : Finset (Fin d → ℝ)) :
    volume (A \ ((Q : Set (Fin d → ℝ)) + interior K)) =
      volume (A \ ((Q : Set (Fin d → ℝ)) + K)) := by
  apply le_antisymm
  · have hsub : A \ ((Q : Set (Fin d → ℝ)) + interior K) ⊆
        (A \ ((Q : Set (Fin d → ℝ)) + K)) ∪ ⋃ q ∈ Q, (fun t => q + t) '' frontier K := by
      rintro z ⟨hzA, hznot⟩
      by_cases hzQK : z ∈ (Q : Set (Fin d → ℝ)) + K
      · refine Or.inr ?_
        obtain ⟨q, hq, k, hk, rfl⟩ := Set.mem_add.mp hzQK
        have hknot : k ∉ interior K := fun hki => hznot (Set.add_mem_add hq hki)
        refine Set.mem_biUnion (Finset.mem_coe.mp hq) ⟨k, ?_, rfl⟩
        rw [hK.frontier_eq_sdiff]; exact ⟨hk, hknot⟩
      · exact Or.inl ⟨hzA, hzQK⟩
    have hnull : volume (⋃ q ∈ Q, (fun t => q + t) '' frontier K) = 0 := by
      refine (measure_biUnion_null_iff Q.countable_toSet).mpr fun q _ => ?_
      rw [volume_image_add_left, hK.volume_frontier_zero]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  · exact measure_mono (Set.sdiff_subset_sdiff Set.Subset.rfl
      (Set.add_subset_add Set.Subset.rfl interior_subset))

private lemma isOpen_illuminates_pair {d : ℕ} (K : Set (Fin d → ℝ)) (q : Fin d → ℝ) :
    IsOpen {p : (Fin d → ℝ) × (Fin d → ℝ) | Illuminates K (p.2 - q) p.1} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ ⟨hne, s, hs, hmem⟩
  have h1 : IsOpen {p : (Fin d → ℝ) × (Fin d → ℝ) | p.2 - q ≠ 0} :=
    isOpen_ne.preimage (continuous_snd.sub continuous_const)
  have hcont2 : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + s • (p.2 - q)) := by
    fun_prop
  have h2 : IsOpen {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 + s • (p.2 - q) ∈ interior K} :=
    isOpen_interior.preimage hcont2
  exact Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨hne, hmem⟩) fun p hp => ⟨hp.1, s, hs, hp.2⟩

end Helpers

/-- **Lemma 7.1 (`\label{increment}`):** Volume increment for unions of translates. -/
theorem lemma_increment {d : ℕ} (hd : 1 ≤ d) {K X T : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hXcomp : IsCompact X) (hXsub : X ⊆ frontier K)
    (Q : Finset (Fin d → ℝ)) (hTcomp : IsCompact T) :
    volume {t ∈ T | (unlitAt K X Q t).Nonempty} ≤
      volume ((X + T) \ ((Q : Set (Fin d → ℝ)) + K)) := by
  let E : Set (Fin d → ℝ) := {t ∈ T | (unlitAt K X Q t).Nonempty}
  by_cases hXempty : X = ∅
  · have hEempty : E = ∅ := by
      ext t; simp [E, unlitAt, hXempty]
    simp [E, hEempty]
  have hXne : X.Nonempty := Set.ne_empty_iff_nonempty.mp hXempty
  -- `E` is compact
  have hEcomp : IsCompact E := by
    let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      (X ×ˢ T) ∩ ⋂ q ∈ Q, {p | ¬ Illuminates K (p.2 - q) p.1}
    have hSclosed : IsClosed (⋂ q ∈ Q, {p : (Fin d → ℝ) × (Fin d → ℝ) | ¬ Illuminates K (p.2 - q) p.1}) :=
      isClosed_biInter fun q _ => (isOpen_illuminates_pair K q).isClosed_compl
    have hScomp : IsCompact S := (hXcomp.prod hTcomp).inter_right hSclosed
    have hEeq : E = Prod.snd '' S := by
      ext t
      simp only [E, S, unlitAt, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter,
        Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨ht, x, hxX, hxun⟩
        exact ⟨x, t, ⟨⟨hxX, ht⟩, hxun⟩, rfl⟩
      · rintro ⟨x, t', ⟨⟨hxX, ht'⟩, hxun⟩, rfl⟩
        exact ⟨ht', x, hxX, hxun⟩
    rw [hEeq]
    exact hScomp.image continuous_snd
  -- Inscribed ball `Metric.ball c r ⊆ interior K`
  obtain ⟨c, hc⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  -- Uniform bound `M` on `‖t - q‖` for `t ∈ T, q ∈ Q`
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, ∀ q ∈ Q, ‖t - q‖ ≤ M := by
    obtain ⟨MT, hMT⟩ := hTcomp.isBounded.subset_closedBall 0
    have hQcomp : IsCompact (Q : Set (Fin d → ℝ)) := Q.finite_toSet.isCompact
    obtain ⟨MQ, hMQ⟩ := hQcomp.isBounded.subset_closedBall 0
    refine ⟨max 0 MT + max 0 MQ, by positivity, fun t ht q hq => ?_⟩
    have ht' : ‖t‖ ≤ MT := by simpa [Metric.mem_closedBall, dist_eq_norm] using hMT ht
    have hq' : ‖q‖ ≤ MQ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hMQ hq
    calc ‖t - q‖ ≤ ‖t‖ + ‖q‖ := norm_sub_le t q
      _ ≤ max 0 MT + max 0 MQ := add_le_add (ht'.trans (le_max_right _ _)) (hq'.trans (le_max_right _ _))
  obtain ⟨M, hMnn, hMbound⟩ := hM_exists
  -- Shrunk bodies `K_shrunk δ = {c + (1 - δ) • (k - c) | k ∈ K}`
  let Kshr (δ : ℝ) : Set (Fin d → ℝ) := (fun k => c + (1 - δ) • (k - c)) '' K
  -- Key step: for every `0 < δ < 1`, `volume E ≤ volume ((X + T) \ (Q + Kshr δ))`
  have hstep : ∀ δ : ℝ, 0 < δ → δ < 1 →
      volume E ≤ volume ((X + T) \ ((Q : Set (Fin d → ℝ)) + Kshr δ)) := by
    intro δ hδ0 hδ1
    let ε : ℝ := δ * r / 4
    have hε : 0 < ε := by positivity
    let η : ℝ := ε / ((d : ℝ) * (M + 1))
    have hη : 0 < η := div_pos hε (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith))
    -- Cover unit sphere by finitely many balls of radius `η / 2`
    have hScomp : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1) := isCompact_sphere 0 1
    have hScov : Metric.sphere (0 : Fin d → ℝ) 1 ⊆
        ⋃ a ∈ Metric.sphere (0 : Fin d → ℝ) 1, Metric.ball a (η / 2) :=
      fun a ha => Set.mem_biUnion ha (Metric.mem_ball_self (half_pos hη))
    obtain ⟨C_set, _, hCfin, hCcov⟩ := hScomp.elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := η / 2)) hScov
    let C : Finset (Fin d → ℝ) := hCfin.toFinset
    -- Signature of `x ∈ X`
    let sig (x : Fin d → ℝ) : Finset (Fin d → ℝ) :=
      C.filter (fun a₀ => (outwardNormals K x ∩ Metric.ball a₀ (η / 2)).Nonempty)
    let sigs : Finset (Finset (Fin d → ℝ)) := C.powerset.filter (fun s => ∃ x ∈ X, sig x = s)
    have hrep : ∀ s ∈ sigs, ∃ x ∈ X, sig x = s := fun s hs => (Finset.mem_filter.mp hs).2
    choose rep hrepX hrepsig using hrep
    let Xfin : Finset (Fin d → ℝ) := sigs.attach.image (fun s => rep s.1 s.2)
    have hXfin_sub : ∀ x ∈ Xfin, x ∈ X := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      exact hrepX s.1 s.2
    -- Enumerate `Xfin` as `xs : Fin m → (Fin d → ℝ)`
    let m : ℕ := Xfin.card
    let equivX := Xfin.equivFin
    let xs : Fin m → (Fin d → ℝ) := fun i => (equivX.symm i).1
    have hxsX : ∀ i : Fin m, xs i ∈ X := fun i => hXfin_sub _ (equivX.symm i).2
    -- Approximating eligible sets `G i`
    let G (i : Fin m) : Set (Fin d → ℝ) :=
      {t ∈ E | ∀ q ∈ Q, ∃ a ∈ outwardNormals K (xs i), -ε ≤ dotProduct a (t - q)}
    have hGclosed : ∀ i : Fin m, IsClosed (G i) := by
      intro i
      have hEq : G i = E ∩ ⋂ q ∈ Q,
          Prod.snd '' ((outwardNormals K (xs i) ×ˢ E) ∩
            {p : (Fin d → ℝ) × (Fin d → ℝ) | -ε ≤ dotProduct p.1 (p.2 - q)}) := by
        ext t
        simp only [G, Set.mem_inter_iff, Set.mem_iInter, Set.mem_image, Set.mem_prod,
          Set.mem_ofPred_eq, Prod.exists]
        constructor
        · rintro ⟨htE, hq⟩
          refine ⟨htE, fun q hqQ => ?_⟩
          obtain ⟨a, ha, hdot⟩ := hq q hqQ
          exact ⟨a, t, ⟨⟨ha, htE⟩, hdot⟩, rfl⟩
        · rintro ⟨htE, hq⟩
          refine ⟨htE, fun q hqQ => ?_⟩
          obtain ⟨a, t', ⟨⟨ha, _⟩, hdot⟩, rfl⟩ := hq q hqQ
          exact ⟨a, ha, hdot⟩
      rw [hEq]
      refine hEcomp.isClosed.inter (isClosed_biInter fun q _ => ?_)
      have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => dotProduct p.1 (p.2 - q)) :=
        continuous_dotProduct_pair.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      have hcomp_sub : IsCompact ((outwardNormals K (xs i) ×ˢ E) ∩
          {p : (Fin d → ℝ) × (Fin d → ℝ) | -ε ≤ dotProduct p.1 (p.2 - q)}) :=
        ((isCompact_outwardNormals K (xs i)).prod hEcomp).inter_right
          (isClosed_le continuous_const hcont)
      exact (hcomp_sub.image continuous_snd).isClosed
    -- Every `t ∈ E` belongs to some `G i`
    have hEcov : E ⊆ ⋃ i : Fin m, G i := by
      intro t htE
      have ⟨htT, x, hxX, hxun⟩ := htE
      have hsig_mem : sig x ∈ sigs :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, hxX, rfl⟩
      let x' : Fin d → ℝ := rep (sig x) hsig_mem
      have hx'mem : x' ∈ Xfin :=
        Finset.mem_image.mpr ⟨⟨sig x, hsig_mem⟩, Finset.mem_attach _ _, rfl⟩
      let i : Fin m := equivX ⟨x', hx'mem⟩
      have hxsi : xs i = x' := by simp [xs, i]
      refine Set.mem_iUnion.mpr ⟨i, htE, fun q hqQ => ?_⟩
      obtain ⟨a, ha, hadot⟩ :=
        (not_illuminates_iff_exists_outwardNormal hd hK (hXsub hxX) (t - q)).mp (hxun q hqQ)
      have haS : a ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
        simp [ha.1]
      obtain ⟨c₀, hc₀C, hac₀⟩ := Set.mem_iUnion₂.mp (hCcov haS)
      have hc₀_in_C : c₀ ∈ C := hCfin.mem_toFinset.mpr hc₀C
      have hc₀_sig : c₀ ∈ sig x :=
        Finset.mem_filter.mpr ⟨hc₀_in_C, a, ha, hac₀⟩
      rw [← hrepsig (sig x) hsig_mem] at hc₀_sig
      obtain ⟨a', ha', ha'c₀⟩ := (Finset.mem_filter.mp hc₀_sig).2
      refine ⟨a', hxsi.symm ▸ ha', ?_⟩
      have hdist : ‖a' - a‖ < η := by
        calc ‖a' - a‖ = dist a' a := (dist_eq_norm a' a).symm
          _ ≤ dist a' c₀ + dist c₀ a := dist_triangle a' c₀ a
          _ = dist a' c₀ + dist a c₀ := by rw [dist_comm c₀ a]
          _ < η / 2 + η / 2 := add_lt_add ha'c₀ hac₀
          _ = η := add_halves η
      have hdiff : |dotProduct (a' - a) (t - q)| ≤ ε := by
        calc |dotProduct (a' - a) (t - q)| ≤ (d : ℝ) * ‖a' - a‖ * ‖t - q‖ := abs_dotProduct_le _ _
          _ ≤ (d : ℝ) * η * M := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg d))
                (hMbound t htT q hqQ) (norm_nonneg _) (by positivity)
          _ ≤ (d : ℝ) * η * (M + 1) := by
              refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := by
              dsimp [η]
              have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hMne : M + 1 ≠ 0 := by linarith
              field_simp [hdne, hMne]
      have hsub_dot : dotProduct a' (t - q) - dotProduct a (t - q) = dotProduct (a' - a) (t - q) := by
        rw [sub_dotProduct]
      have hge := (abs_le.mp hdiff).1
      linarith
    -- Disjointify `G i` into `P i`
    let P (i : Fin m) : Set (Fin d → ℝ) := G i \ ⋃ (j : Fin m) (_ : j < i), G j
    have hPmeas : ∀ i, MeasurableSet (P i) := fun i =>
      (hGclosed i).measurableSet.diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
        (hGclosed j).measurableSet)
    have hPdisj : Pairwise (Function.onFun Disjoint P) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact htj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hti.1⟩)
      · exact hti.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, htj.1⟩)
    have hPunion : ⋃ i : Fin m, P i = E := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun i => Set.sdiff_subset.trans fun t ht => ht.1
      · intro t htE
        have hex : ∃ n : ℕ, ∃ h : n < m, t ∈ G ⟨n, h⟩ := by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hEcov htE)
          exact ⟨i.val, i.isLt, hi⟩
        let n₀ := Nat.find hex
        have hn₀ := Nat.find_spec hex
        obtain ⟨hnm, hmem⟩ := hn₀
        refine Set.mem_iUnion.mpr ⟨⟨n₀, hnm⟩, hmem, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        intro j hji hjG
        exact Nat.find_min hex hji ⟨j.isLt, hjG⟩
    -- Translated pieces `(fun t => t + xs i) '' P i` are pairwise disjoint
    have hTdisj : Pairwise (Function.onFun Disjoint fun i : Fin m => (fun t => t + xs i) '' P i) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨t, htP, rfl⟩ ⟨t', ht'P, heq⟩
      have htG : t ∈ G i := htP.1
      have ht'G : t' ∈ G j := ht'P.1
      have h_t'_in_Gi : t' ∈ G i := by
        refine ⟨ht'G.1, fun q hqQ => ?_⟩
        obtain ⟨a, ha, hdot⟩ := htG.2 q hqQ
        refine ⟨a, ha, ?_⟩
        have hxsjK : xs j ∈ K := hK.frontier_subset (hXsub (hxsX j))
        have hax : dotProduct a (xs j) ≤ dotProduct a (xs i) := ha.2 (xs j) hxsjK
        have ht_rel : t' - q = (t - q) + (xs i - xs j) := by
          have : t' + xs j = t + xs i := heq
          calc t' - q = (t' + xs j) - xs j - q := by abel
            _ = (t + xs i) - xs j - q := by rw [this]
            _ = (t - q) + (xs i - xs j) := by abel
        rw [ht_rel, dotProduct_add, dotProduct_sub, dotProduct_sub]
        rw [dotProduct_sub] at hdot
        linarith
      have h_t_in_Gj : t ∈ G j := by
        refine ⟨htG.1, fun q hqQ => ?_⟩
        obtain ⟨a, ha, hdot⟩ := ht'G.2 q hqQ
        refine ⟨a, ha, ?_⟩
        have hxsiK : xs i ∈ K := hK.frontier_subset (hXsub (hxsX i))
        have hax : dotProduct a (xs i) ≤ dotProduct a (xs j) := ha.2 (xs i) hxsiK
        have ht_rel : t - q = (t' - q) + (xs j - xs i) := by
          have : t' + xs j = t + xs i := heq
          calc t - q = (t + xs i) - xs i - q := by abel
            _ = (t' + xs j) - xs i - q := by rw [this]
            _ = (t' - q) + (xs j - xs i) := by abel
        rw [ht_rel, dotProduct_add, dotProduct_sub, dotProduct_sub]
        rw [dotProduct_sub] at hdot
        linarith
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ht'P.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, h_t'_in_Gi⟩)
      · exact htP.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, h_t_in_Gj⟩)
    -- Each translated piece lies in `(X + T) \ (Q + Kshr δ)`
    have hTsub : ∀ i : Fin m,
        (fun t => t + xs i) '' P i ⊆ (X + T) \ ((Q : Set (Fin d → ℝ)) + Kshr δ) := by
      rintro i _ ⟨t, htP, rfl⟩
      refine ⟨?_, ?_⟩
      · exact Set.mem_add.mpr ⟨xs i, hxsX i, t, htP.1.1.1, add_comm _ _⟩
      · rintro ⟨q, hqQ, z, ⟨k, hkK, rfl⟩, heq⟩
        dsimp only at heq
        obtain ⟨a, ha, hdot⟩ := htP.1.2 q (Finset.mem_coe.mp hqQ)
        obtain ⟨z₀, hz₀_ball, hz₀_dot⟩ := exists_mem_ball_dotProduct_eq hd ha.1 hr
        have hz₀K : z₀ ∈ K := interior_subset (hball hz₀_ball)
        have hmax_c : dotProduct a c + r / 2 ≤ dotProduct a (xs i) := by
          rw [← hz₀_dot]; exact ha.2 z₀ hz₀K
        have hmax_k : dotProduct a k ≤ dotProduct a (xs i) := ha.2 k hkK
        have h_z_bound : dotProduct a (c + (1 - δ) • (k - c)) ≤ dotProduct a (xs i) - 2 * ε := by
          rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
          have h1 : (1 - δ) * (dotProduct a k - dotProduct a c) ≤
              (1 - δ) * (dotProduct a (xs i) - dotProduct a c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have h2 : δ * (r / 2) ≤ δ * (dotProduct a (xs i) - dotProduct a c) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ0.le
          have h3 : δ * (r / 2) = 2 * ε := by dsimp [ε]; ring
          linarith
        have h_lhs : dotProduct a (t + xs i - q) = dotProduct a (c + (1 - δ) • (k - c)) := by
          have : t + xs i - q = c + (1 - δ) • (k - c) := by
            calc t + xs i - q = (q + (c + (1 - δ) • (k - c))) - q := by rw [heq]
              _ = c + (1 - δ) • (k - c) := by abel
          rw [this]
        have h_rhs : dotProduct a (t + xs i - q) = dotProduct a (xs i) + dotProduct a (t - q) := by
          have : t + xs i - q = xs i + (t - q) := by abel
          rw [this, dotProduct_add]
        linarith
    have hTmeas : ∀ i : Fin m, MeasurableSet ((fun t => t + xs i) '' P i) := fun i =>
      (Homeomorph.addRight (xs i)).measurableEmbedding.measurableSet_image.mpr (hPmeas i)
    calc volume E = volume (⋃ i : Fin m, P i) := by rw [hPunion]
      _ = ∑' i : Fin m, volume (P i) := measure_iUnion hPdisj hPmeas
      _ = ∑' i : Fin m, volume ((fun t => t + xs i) '' P i) := by
          congr 1; ext i; exact (volume_image_add_right (xs i) (P i)).symm
      _ = volume (⋃ i : Fin m, (fun t => t + xs i) '' P i) :=
          (measure_iUnion hTdisj hTmeas).symm
      _ ≤ volume ((X + T) \ ((Q : Set (Fin d → ℝ)) + Kshr δ)) :=
          measure_mono (Set.iUnion_subset hTsub)
  -- Let `δ_n = 1 / (n + 2) → 0` and apply continuity of measure from above
  let δn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hδn_pos : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
  have hδn_lt1 : ∀ n, δn n < 1 := fun n => by
    dsimp [δn]; rw [div_lt_one (by positivity)]; linarith
  let Sn (n : ℕ) : Set (Fin d → ℝ) := (X + T) \ ((Q : Set (Fin d → ℝ)) + Kshr (δn n))
  have hKshr_mono : Monotone (fun n => Kshr (δn n)) := by
    intro m n hmn
    rintro _ ⟨k, hkK, rfl⟩
    have hδle : δn n ≤ δn m := by
      dsimp [δn]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    let t : ℝ := (1 - δn m) / (1 - δn n)
    have h1n : 0 < 1 - δn n := sub_pos.mpr (hδn_lt1 n)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hδn_lt1 m).le) h1n.le
    have ht1 : t ≤ 1 := (div_le_one h1n).mpr (by linarith)
    let k' : Fin d → ℝ := (1 - t) • c + t • k
    have hk'K : k' ∈ K := hK.1 (interior_subset hc) hkK (by linarith) ht0 (by ring)
    refine ⟨k', hk'K, ?_⟩
    dsimp only
    have hk'sub : k' - c = t • (k - c) := by
      dsimp [k']; module
    rw [hk'sub, smul_smul]
    have hmul : (1 - δn n) * t = 1 - δn m := mul_div_cancel₀ _ h1n.ne'
    rw [hmul]
  have hSn_anti : Antitone Sn := fun m n hmn =>
    Set.sdiff_subset_sdiff Set.Subset.rfl (Set.add_subset_add Set.Subset.rfl (hKshr_mono hmn))
  have hSn_meas : ∀ n, NullMeasurableSet (Sn n) volume := by
    intro n
    have hXT : IsCompact (X + T) := hXcomp.add hTcomp
    have hcont_shr : Continuous (fun k : Fin d → ℝ => c + (1 - δn n) • (k - c)) := by
      fun_prop
    have hKshr_comp : IsCompact (Kshr (δn n)) := hK.2.1.image hcont_shr
    have hQK : IsCompact ((Q : Set (Fin d → ℝ)) + Kshr (δn n)) := Q.finite_toSet.isCompact.add hKshr_comp
    exact (hXT.isClosed.measurableSet.diff hQK.isClosed.measurableSet).nullMeasurableSet
  have hSn_fin : volume (Sn 0) ≠ ⊤ :=
    ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt (hXcomp.add hTcomp).measure_lt_top)
  have hUnion_Kshr : (⋃ n : ℕ, Kshr (δn n)) = interior K := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n => ?_
      rintro _ ⟨k, hkK, rfl⟩
      have hseg : c + (1 - δn n) • (k - c) ∈ openSegment ℝ c k :=
        ⟨δn n, 1 - δn n, hδn_pos n, sub_pos.mpr (hδn_lt1 n), by ring, by module⟩
      exact hK.1.openSegment_interior_closure_subset_interior hc (subset_closure hkK) hseg
    · intro z hzint
      obtain ⟨ρ, hρ, hball_z⟩ := Metric.isOpen_iff.mp isOpen_interior z hzint
      obtain ⟨n, hn⟩ := exists_nat_gt ((‖z - c‖ + 1) / ρ)
      have hδ_small : δn n / (1 - δn n) * ‖z - c‖ < ρ := by
        have h1 : 1 - δn n = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
          dsimp [δn]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
        have h2 : δn n / (1 - δn n) = 1 / ((n : ℝ) + 1) := by
          rw [h1]; dsimp [δn]
          field_simp [show (n : ℝ) + 2 ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
        rw [h2, one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
        have h3 : (‖z - c‖ + 1) < (n : ℝ) * ρ := by
          rwa [div_lt_iff₀ hρ] at hn
        nlinarith [norm_nonneg (z - c)]
      let k : Fin d → ℝ := z + (δn n / (1 - δn n)) • (z - c)
      have hkK : k ∈ K := interior_subset <| hball_z <| by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (div_nonneg (hδn_pos n).le (sub_pos.mpr (hδn_lt1 n)).le)]
        exact hδ_small
      refine Set.mem_iUnion.mpr ⟨n, k, hkK, ?_⟩
      dsimp only
      have h1n : 1 - δn n ≠ 0 := (sub_pos.mpr (hδn_lt1 n)).ne'
      have hksub : k - c = (1 - δn n)⁻¹ • (z - c) := by
        dsimp [k]
        have hcoef : 1 + δn n / (1 - δn n) = (1 - δn n)⁻¹ := by
          field_simp [h1n]; ring
        calc z + (δn n / (1 - δn n)) • (z - c) - c
            = (1 : ℝ) • (z - c) + (δn n / (1 - δn n)) • (z - c) := by rw [one_smul]; abel
          _ = (1 + δn n / (1 - δn n)) • (z - c) := (add_smul _ _ _).symm
          _ = (1 - δn n)⁻¹ • (z - c) := by rw [hcoef]
      rw [hksub, smul_smul, mul_inv_cancel₀ h1n, one_smul]
      abel
  have hInter_Sn : (⋂ n : ℕ, Sn n) = (X + T) \ ((Q : Set (Fin d → ℝ)) + interior K) := by
    ext y
    simp only [Sn, Set.mem_iInter, Set.mem_sdiff, Set.mem_add]
    constructor
    · intro hy
      refine ⟨(hy 0).1, ?_⟩
      rintro ⟨q, hq, z, hzint, rfl⟩
      rw [← hUnion_Kshr] at hzint
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hzint
      exact (hy n).2 ⟨q, hq, z, hn, rfl⟩
    · rintro ⟨hyXT, hynot⟩ n
      refine ⟨hyXT, ?_⟩
      rintro ⟨q, hq, z, hz, rfl⟩
      exact hynot ⟨q, hq, z, hUnion_Kshr ▸ Set.mem_iUnion.mpr ⟨n, hz⟩, rfl⟩
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hSn_meas hSn_anti ⟨0, hSn_fin⟩
  rw [hInter_Sn, volume_sdiff_Q_add_interior_eq hK Q] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => hstep (δn n) (hδn_pos n) (hδn_lt1 n))

/-- Cap inequality `(7.2)` under `I(K) ≥ 2^d` and `2^d - 1` pairwise antipodal marks `Q ⊆ K`. -/
theorem cap_inequality {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hu : u ≠ 0) (h : ℝ)
    (hh : ∀ z ∈ K, u z ≤ h) (hh_att : ∃ z ∈ K, u z = h) {s : ℝ} (hs : 0 < s) :
    ((2 ^ d : ℕ) : ℝ≥0∞) * volume {z ∈ K | h - s / 2 < u z} ≤
      volume {z ∈ K | h - s < u z} +
        ∑ q ∈ Q, volume {z ∈ K | h - (s - h + u q) < u z} := by
  have _ := hu
  have _ := hh_att
  have _ := hs
  have hd1 : 1 ≤ d := by omega
  have hvol2K : volume ((2 : ℝ) • K) = ((2 ^ d : ℕ) : ℝ≥0∞) * volume K := by
    rw [Measure.addHaar_smul]
    simp [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2)]
  have hQK_sub_2K : (Q : Set (Fin d → ℝ)) + K ⊆ (2 : ℝ) • K := by
    rintro z ⟨q, hq, k, hk, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (q + k), ?_, ?_⟩
    · have := hK.1 (hQsub hq) hk (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    · dsimp only; rw [smul_smul]; norm_num
  have hQdisj : (Q : Set (Fin d → ℝ)).PairwiseDisjoint (fun q => (fun t => t + q) '' interior K) := by
    intro x hx y hy hxy
    show Disjoint _ _
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' := Set.ne_empty_iff_nonempty.mp hne
    exact not_areCompatible_of_areAntipodal (hAntip x hx y hy hxy)
      ((areCompatible_iff_inter_interior_nonempty hK (hQsub hx) (hQsub hy) hxy).mpr hne')
  have hvol_QK : volume ((Q : Set (Fin d → ℝ)) + K) = ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * volume K := by
    rw [← volume_Q_add_K_eq_interior hK Q]
    have hunion : (Q : Set (Fin d → ℝ)) + interior K =
        ⋃ q ∈ Q, (fun t => t + q) '' interior K := by
      ext z; simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨q, hq, k, hk, rfl⟩; exact ⟨q, hq, k, hk, add_comm k q⟩
      · rintro ⟨q, hq, k, hk, rfl⟩; exact ⟨q, hq, k, hk, add_comm q k⟩
    rw [hunion, measure_biUnion_finset hQdisj fun q _ =>
      ((Homeomorph.addRight q).isOpenMap _ isOpen_interior).measurableSet]
    have heq : ∀ q ∈ Q, volume ((fun t => t + q) '' interior K) = volume K := fun q _ => by
      rw [volume_image_add_right, hK.volume_interior_eq]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hQcard]
  have hvol_2K_diff_QK : volume (((2 : ℝ) • K) \ ((Q : Set (Fin d → ℝ)) + K)) = volume K := by
    have hQK_comp : IsCompact ((Q : Set (Fin d → ℝ)) + K) := Q.finite_toSet.isCompact.add hK.2.1
    rw [measure_sdiff hQK_sub_2K hQK_comp.isClosed.nullMeasurableSet hQK_comp.measure_lt_top.ne,
      hvol2K, hvol_QK]
    have hpow : (2 ^ d : ℕ) = (2 ^ d - 1 : ℕ) + 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    conv_lhs => rw [hpow]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hfin : ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * volume K ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK.volume_lt_top.ne
    exact ENNReal.add_sub_cancel_left hfin
  let C (r : ℝ) : Set (Fin d → ℝ) := {z ∈ K | h - r < u z}
  let T : Set (Fin d → ℝ) := {z ∈ K | u z ≤ h - s}
  have hu_cont : Continuous u := u.continuous_of_finiteDimensional
  have hTcomp : IsCompact T :=
    hK.2.1.of_isClosed_subset (hK.isClosed.inter (isClosed_le hu_cont continuous_const))
      (fun _ hz => hz.1)
  have hFcomp : IsCompact (frontier K) :=
    hK.2.1.of_isClosed_subset isClosed_frontier hK.frontier_subset
  have hall_unlit : ∀ t ∈ T, (unlitAt K (frontier K) Q t).Nonempty := by
    intro t _
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hill : IlluminatesSet K (Q.image (fun q => t - q)) (frontier K) := by
      intro x hx
      by_contra hnone
      push Not at hnone
      have hxun : x ∈ unlitAt K (frontier K) Q t := by
        refine ⟨hx, fun q hq => hnone (t - q) (Finset.mem_image_of_mem _ hq)⟩
      rw [hempty] at hxun
      exact hxun
    have hle : illuminationNumber K ≤ (Q.image (fun q => t - q)).card :=
      minLights_le_of_illuminatesSet hill
    have hcard : (Q.image (fun q => t - q)).card ≤ 2 ^ d - 1 :=
      Finset.card_image_le.trans hQcard.le
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hinc : volume T ≤ volume ((K + T) \ ((Q : Set (Fin d → ℝ)) + K)) := by
    have h1 := lemma_increment hd1 hK hFcomp Set.Subset.rfl Q hTcomp
    have heqT : {t ∈ T | (unlitAt K (frontier K) Q t).Nonempty} = T :=
      Set.ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, hall_unlit t ht⟩⟩
    rw [heqT] at h1
    exact h1.trans (measure_mono (Set.sdiff_subset_sdiff
      (Set.add_subset_add hK.frontier_subset Set.Subset.rfl) Set.Subset.rfl))
  have hdisj : Disjoint ((K + T) \ ((Q : Set (Fin d → ℝ)) + K))
      (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨k, hk, t, ht, rfl⟩, _⟩ ⟨⟨w, hw, hw2⟩, _⟩
    dsimp only at hw2
    have h1 : u (k + t) ≤ 2 * h - s := by
      rw [map_add]; linarith [hh k hk, ht.2]
    have h2 : 2 * h - s < u ((2 : ℝ) • w) := by
      rw [map_smul, smul_eq_mul]; linarith [hw.2]
    rw [hw2] at h2
    linarith
  have hsub_union : ((K + T) \ ((Q : Set (Fin d → ℝ)) + K)) ∪
      (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) ⊆
      ((2 : ℝ) • K) \ ((Q : Set (Fin d → ℝ)) + K) := by
    refine Set.union_subset ?_ ?_
    · refine Set.sdiff_subset_sdiff ?_ Set.Subset.rfl
      rintro z ⟨k, hk, t, ht, rfl⟩
      refine ⟨(1 / 2 : ℝ) • (k + t), ?_, ?_⟩
      · have := hK.1 hk ht.1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [smul_add] using this
      · dsimp only; rw [smul_smul]; norm_num
    · exact Set.sdiff_subset_sdiff (Set.smul_set_mono fun _ hw => hw.1) Set.Subset.rfl
  have hmeas_2C : MeasurableSet (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) := by
    have hCmeas : MeasurableSet (C (s / 2)) :=
      hK.isClosed.measurableSet.inter (isOpen_lt continuous_const hu_cont).measurableSet
    have h2Cmeas : MeasurableSet ((2 : ℝ) • C (s / 2)) :=
      (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).measurableEmbedding.measurableSet_image.mpr hCmeas
    exact h2Cmeas.diff (Q.finite_toSet.isCompact.add hK.2.1).isClosed.measurableSet
  have hK_split : volume K = volume T + volume (C s) := by
    have hunion : K = T ∪ C s := by
      ext z; simp only [T, C, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hz
        rcases le_or_gt (u z) (h - s) with hle | hgt
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, hgt⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hTC_disj : Disjoint T (C s) := by
      rw [Set.disjoint_left]; intro z hzT hzC; linarith [hzT.2, hzC.2]
    have hCmeas : MeasurableSet (C s) :=
      hK.isClosed.measurableSet.inter (isOpen_lt continuous_const hu_cont).measurableSet
    conv_lhs => rw [hunion]
    exact measure_union hTC_disj hCmeas
  have hbound_outside : volume (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) ≤ volume (C s) := by
    have hadd : volume T + volume (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) ≤
        volume T + volume (C s) := by
      calc volume T + volume (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K))
          ≤ volume ((K + T) \ ((Q : Set (Fin d → ℝ)) + K)) +
            volume (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) := add_le_add hinc le_rfl
        _ = volume (((K + T) \ ((Q : Set (Fin d → ℝ)) + K)) ∪
            (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K))) :=
            (measure_union hdisj hmeas_2C).symm
        _ ≤ volume (((2 : ℝ) • K) \ ((Q : Set (Fin d → ℝ)) + K)) := measure_mono hsub_union
        _ = volume K := hvol_2K_diff_QK
        _ = volume T + volume (C s) := hK_split
    have hTfin : volume T ≠ ⊤ := hTcomp.measure_lt_top.ne
    exact (ENNReal.add_le_add_iff_left hTfin).mp hadd
  have hcov : (2 : ℝ) • C (s / 2) ⊆
      (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) ∪
      ⋃ q ∈ Q, (fun k => q + k) '' C (s - h + u q) := by
    intro z hz
    by_cases hzQK : z ∈ (Q : Set (Fin d → ℝ)) + K
    · refine Or.inr ?_
      obtain ⟨q, hq, k, hk, rfl⟩ := Set.mem_add.mp hzQK
      refine Set.mem_biUnion (Finset.mem_coe.mp hq) ⟨k, ⟨hk, ?_⟩, rfl⟩
      obtain ⟨w, hw, hw2⟩ := hz
      dsimp only at hw2
      have h1 : u (q + k) = 2 * u w := by
        rw [← hw2, map_smul, smul_eq_mul]
      rw [map_add] at h1
      linarith [hw.2]
    · exact Or.inl ⟨hz, hzQK⟩
  have hvol_2Cs2 : volume ((2 : ℝ) • C (s / 2)) = ((2 ^ d : ℕ) : ℝ≥0∞) * volume (C (s / 2)) := by
    rw [Measure.addHaar_smul]
    simp [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2)]
  calc ((2 ^ d : ℕ) : ℝ≥0∞) * volume (C (s / 2))
      = volume ((2 : ℝ) • C (s / 2)) := hvol_2Cs2.symm
    _ ≤ volume ((((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) ∪
        ⋃ q ∈ Q, (fun k => q + k) '' C (s - h + u q)) := measure_mono hcov
    _ ≤ volume (((2 : ℝ) • C (s / 2)) \ ((Q : Set (Fin d → ℝ)) + K)) +
        volume (⋃ q ∈ Q, (fun k => q + k) '' C (s - h + u q)) := measure_union_le _ _
    _ ≤ volume (C s) + ∑ q ∈ Q, volume ((fun k => q + k) '' C (s - h + u q)) :=
        add_le_add hbound_outside (measure_biUnion_finset_le _ _)
    _ = volume (C s) + ∑ q ∈ Q, volume (C (s - h + u q)) := by
        congr 1; exact Finset.sum_congr rfl fun q _ => volume_image_add_left q _

section PolytopeAndFaceHelpers

/-- Every full-dimensional polytope in `ℝ^d` is a finite intersection of closed halfspaces
(Weyl–Minkowski V-to-H via Krein–Milman on the polar body). -/
private lemma polytope_eq_inter_halfspaces {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) :
    ∃ A : Finset ((Fin d → ℝ) × ℝ), K = {x | ∀ p ∈ A, dotProduct p.1 x ≤ p.2} := by
  obtain ⟨S, hS⟩ := hPoly
  obtain ⟨c, hc⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  -- Shifted set `S₀ = S - c` and `K₀ = K - c = conv S₀`, with `Metric.ball 0 r ⊆ K₀`
  let S₀ : Finset (Fin d → ℝ) := S.image (fun x => x - c)
  let K₀ : Set (Fin d → ℝ) := (fun x => x - c) '' K
  have hK₀_eq : K₀ = convexHull ℝ (S₀ : Set (Fin d → ℝ)) := by
    have haff : (fun x : Fin d → ℝ => x - c) '' convexHull ℝ (S : Set (Fin d → ℝ)) =
        convexHull ℝ ((fun x : Fin d → ℝ => x - c) '' (S : Set (Fin d → ℝ))) := by
      let f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
        { toFun := fun x => x - c
          linear := LinearMap.id
          map_vadd' := fun p v => by simp [vadd_eq_add]; abel }
      exact f.image_convexHull (S : Set (Fin d → ℝ))
    simp only [K₀, S₀, Finset.coe_image, hS, haff]
  have hK₀_ball : Metric.ball (0 : Fin d → ℝ) r ⊆ K₀ := by
    intro y hy
    refine ⟨y + c, interior_subset (hball ?_), by abel⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hK₀_conv : Convex ℝ K₀ := by rw [hK₀_eq]; exact convex_convexHull ℝ _
  have hK₀_comp : IsCompact K₀ := hK.2.1.image (continuous_id.sub continuous_const)
  -- Polar `D = {a | ∀ q ∈ S₀, dotProduct a q ≤ 1}`
  let D : Set (Fin d → ℝ) := {a | ∀ q ∈ S₀, dotProduct a q ≤ 1}
  have hD_conv : Convex ℝ D := by
    intro a ha b hb α β hα hβ hαβ q hq
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    nlinarith [ha q hq, hb q hq]
  have hD_closed : IsClosed D := by
    have : D = ⋂ q ∈ S₀, {a : Fin d → ℝ | dotProduct a q ≤ 1} := by ext a; simp [D]
    rw [this]
    exact isClosed_biInter fun q _ => isClosed_le (continuous_dotProduct_left q) continuous_const
  have hD_le_K₀ : ∀ a ∈ D, ∀ y ∈ K₀, dotProduct a y ≤ 1 := by
    intro a ha y hy
    rw [hK₀_eq] at hy
    have hconv_half : Convex ℝ {z : Fin d → ℝ | dotProduct a z ≤ 1} := by
      intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
      show dotProduct a (α • x₁ + β • x₂) ≤ 1
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [show dotProduct a x₁ ≤ 1 from hx₁, show dotProduct a x₂ ≤ 1 from hx₂]
    exact convexHull_min (fun q hq => ha q (Finset.mem_coe.mp hq)) hconv_half hy
  have hD_comp : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded hD_closed ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2 / r, fun a ha => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hp : (r / 2) • Pi.single i (1 : ℝ) ∈ K₀ := hK₀_ball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Pi.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hm : (-(r / 2)) • Pi.single i (1 : ℝ) ∈ K₀ := hK₀_ball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Pi.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have h1 := hD_le_K₀ a ha _ hp
    have h2 := hD_le_K₀ a ha _ hm
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at h1 h2
    have hrne : r ≠ 0 := hr.ne'
    constructor
    · rw [← neg_div, div_le_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith
  -- `D.extremePoints ℝ` is finite via injectivity into `S₀.powerset`
  have hExt_fin : (D.extremePoints ℝ).Finite := by
    let tight (a : Fin d → ℝ) : Finset (Fin d → ℝ) := S₀.filter (fun q => dotProduct a q = 1)
    have hinj : Set.InjOn tight (D.extremePoints ℝ) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      let v : Fin d → ℝ := a₁ - a₂
      have hv_tight : ∀ q ∈ tight a₁, dotProduct v q = 0 := by
        intro q hq
        have h1 : dotProduct a₁ q = 1 := (Finset.mem_filter.mp hq).2
        have hq2 : q ∈ tight a₂ := hEq ▸ hq
        have h2 : dotProduct a₂ q = 1 := (Finset.mem_filter.mp hq2).2
        dsimp [v]; rw [sub_dotProduct, h1, h2, sub_self]
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ S₀ \ tight a₁, ε * |dotProduct v q| ≤ 1 - dotProduct a₁ q := by
        let rem := S₀ \ tight a₁
        by_cases hrem : rem.Nonempty
        · let Mv : ℝ := 1 + rem.sup' hrem (fun q => |dotProduct v q|)
          have hMv : 0 < Mv := by
            have h0 : 0 ≤ rem.sup' hrem (fun q => |dotProduct v q|) := by
              obtain ⟨q₀, hq₀⟩ := hrem
              exact (abs_nonneg _).trans (Finset.le_sup' (fun q => |dotProduct v q|) hq₀)
            linarith
          let gap : ℝ := rem.inf' hrem (fun q => 1 - dotProduct a₁ q)
          have hgap : 0 < gap := by
            rw [Finset.lt_inf'_iff]
            intro q hq
            have hqS : q ∈ S₀ := (Finset.mem_sdiff.mp hq).1
            have hqnot : q ∉ tight a₁ := (Finset.mem_sdiff.mp hq).2
            have hle : dotProduct a₁ q ≤ 1 := ha₁.1 q hqS
            have hne : dotProduct a₁ q ≠ 1 := fun h1 => hqnot (Finset.mem_filter.mpr ⟨hqS, h1⟩)
            linarith [lt_of_le_of_ne hle hne]
          refine ⟨gap / Mv, div_pos hgap hMv, fun q hq => ?_⟩
          have h1 : |dotProduct v q| ≤ Mv := by
            have := Finset.le_sup' (fun q => |dotProduct v q|) hq
            dsimp [Mv]; linarith
          have h2 : gap ≤ 1 - dotProduct a₁ q := Finset.inf'_le (fun q => 1 - dotProduct a₁ q) hq
          calc (gap / Mv) * |dotProduct v q| ≤ (gap / Mv) * Mv :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg hgap.le hMv.le)
            _ = gap := div_mul_cancel₀ gap hMv.ne'
            _ ≤ 1 - dotProduct a₁ q := h2
        · refine ⟨1, one_pos, fun q hq => (hrem ⟨q, hq⟩).elim⟩
      obtain ⟨ε, hε, hεbound⟩ := hex_eps
      have hplus : a₁ + ε • v ∈ D := by
        intro q hq
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        by_cases hqt : q ∈ tight a₁
        · rw [(Finset.mem_filter.mp hqt).2, hv_tight q hqt, mul_zero, add_zero]
        · have hle := hεbound q (Finset.mem_sdiff.mpr ⟨hq, hqt⟩)
          have := (abs_le.mp (le_refl |dotProduct v q|)).2
          nlinarith [le_abs_self (dotProduct v q)]
      have hminus : a₁ - ε • v ∈ D := by
        intro q hq
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        by_cases hqt : q ∈ tight a₁
        · rw [(Finset.mem_filter.mp hqt).2, hv_tight q hqt, mul_zero, sub_zero]
        · have hle := hεbound q (Finset.mem_sdiff.mpr ⟨hq, hqt⟩)
          nlinarith [neg_abs_le (dotProduct v q)]
      have hseg : a₁ ∈ openSegment ℝ (a₁ + ε • v) (a₁ - ε • v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have heq := ha₁.2 hplus hminus hseg
      have hv0 : ε • v = 0 := by
        have := sub_eq_zero.mpr heq.symm
        simpa using this
      rcases smul_eq_zero.mp hv0 with hε0 | hv0'
      · exact absurd hε0 hε.ne'
      · exact sub_eq_zero.mp hv0'
    exact (S₀.powerset.finite_toSet.subset (fun s hs => by
      obtain ⟨a, _, rfl⟩ := hs
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)))).of_finite_image hinj
  -- `K₀ = {y | ∀ a ∈ D.extremePoints ℝ, dotProduct a y ≤ 1}`
  let E : Finset (Fin d → ℝ) := hExt_fin.toFinset
  have hD_eq_convE : D = convexHull ℝ (E : Set (Fin d → ℝ)) := by
    have hcl := closure_convexHull_extremePoints hD_comp hD_conv
    have hEeq : (E : Set (Fin d → ℝ)) = D.extremePoints ℝ := hExt_fin.coe_toFinset
    rw [hEeq, ← (hExt_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq, hcl]
  have hK₀_half : K₀ = {y | ∀ a ∈ E, dotProduct a y ≤ 1} := by
    apply Set.Subset.antisymm
    · intro y hy a ha
      have haD : a ∈ D := extremePoints_subset (hExt_fin.mem_toFinset.mp ha)
      exact hD_le_K₀ a haD y hy
    · intro y hy
      by_contra hynot
      obtain ⟨f, u, hfu, hfy⟩ := geometric_hahn_banach_point_closed hK₀_conv hK₀_comp.isClosed hynot
      -- Wait: `f y < u < f z` for `z ∈ K₀`; negate `f` so `f z < -u < f y`
      let g : (Fin d → ℝ) →ₗ[ℝ] ℝ := (-f).toLinearMap
      have hg_lt : ∀ z ∈ K₀, g z < -u := fun z hz => by
        change -f z < -u; linarith [hfy z hz]
      have hgy : -u < g y := by change -u < -f y; linarith
      have hg0 : g 0 = 0 := map_zero g
      have h0K₀ : (0 : Fin d → ℝ) ∈ K₀ := hK₀_ball (Metric.mem_ball_self hr)
      have hnegu_pos : 0 < -u := by linarith [hg_lt 0 h0K₀]
      let a : Fin d → ℝ := (-u)⁻¹ • (fun i => g (Pi.single i 1))
      have haD : a ∈ D := by
        intro q hq
        have hqK₀ : q ∈ K₀ := by rw [hK₀_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)
        simp only [a, smul_dotProduct, smul_eq_mul, ← linearMap_eq_dotProduct g]
        rw [inv_mul_le_iff₀ hnegu_pos, mul_one]
        exact (hg_lt q hqK₀).le
      have hay : 1 < dotProduct a y := by
        simp only [a, smul_dotProduct, smul_eq_mul, ← linearMap_eq_dotProduct g]
        rw [lt_inv_mul_iff₀ hnegu_pos, mul_one]
        exact hgy
      rw [hD_eq_convE] at haD
      have hconv_le : Convex ℝ {b : Fin d → ℝ | dotProduct b y ≤ 1} := by
        intro b₁ hb₁ b₂ hb₂ α β hα hβ hαβ
        show dotProduct (α • b₁ + β • b₂) y ≤ 1
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        nlinarith [show dotProduct b₁ y ≤ 1 from hb₁, show dotProduct b₂ y ≤ 1 from hb₂]
      have hle1 : dotProduct a y ≤ 1 :=
        convexHull_min (fun b hb => hy b (Finset.mem_coe.mp hb)) hconv_le haD
      linarith
  -- Shift back from `K₀` to `K`
  refine ⟨E.image (fun a => (a, 1 + dotProduct a c)), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_image]
  constructor
  · rintro hx p ⟨a, haE, rfl⟩
    have hx₀ : x - c ∈ K₀ := ⟨x, hx, rfl⟩
    rw [hK₀_half] at hx₀
    have hle := hx₀ a haE
    rw [dotProduct_sub] at hle
    linarith
  · intro hall
    have hx₀ : x - c ∈ K₀ := by
      rw [hK₀_half]
      intro a haE
      have hle := hall (a, 1 + dotProduct a c) ⟨a, haE, rfl⟩
      dsimp only at hle
      rw [dotProduct_sub]
      linarith
    obtain ⟨x', hx'K, hx'eq⟩ := hx₀
    have : x' = x := by
      have := congr_arg (· + c) hx'eq
      simpa using this
    exact this ▸ hx'K

/-- Every nonempty convex set `F ⊆ ℝ^d` has a relative interior point `x₀ ∈ F`:
a small ball in `vectorSpan ℝ F` around `0` translates by `x₀` into `F`. -/
private lemma exists_relint_point_of_convex {d : ℕ} {F : Set (Fin d → ℝ)}
    (hFconv : Convex ℝ F) (hFne : F.Nonempty) :
    ∃ x₀ ∈ F, ∃ r : ℝ, 0 < r ∧ ∀ v ∈ vectorSpan ℝ F, ‖v‖ < r → x₀ + v ∈ F := by
  obtain ⟨p₀, hp₀⟩ := hFne
  have hspan : vectorSpan ℝ F = Submodule.span ℝ ((fun x => x - p₀) '' F) := by
    simpa [vsub_eq_sub] using vectorSpan_eq_span_vsub_set_right ℝ hp₀
  obtain ⟨B, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ ((fun x => x - p₀) '' F)
  have hBfin : B.Finite := Set.Finite.of_finite_image (s := B) (f := id) (by
    have : Finite B := hBind.finite
    exact Set.toFinite _) (Function.injective_id.injOn)
  let Bf : Finset (Fin d → ℝ) := hBfin.toFinset
  let m : ℕ := Bf.card
  let eB := Bf.equivFin
  let b : Fin m → (Fin d → ℝ) := fun i => (eB.symm i).1
  have hb_mem : ∀ i : Fin m, b i ∈ (fun x => x - p₀) '' F := fun i =>
    hBsub (hBfin.mem_toFinset.mp (eB.symm i).2)
  have hy_ex : ∀ i : Fin m, ∃ y ∈ F, y - p₀ = b i := fun i => hb_mem i
  choose y hyF hyb using hy_ex
  have hb_range : Set.range b = B := by
    ext v
    simp only [Set.mem_range, b]
    constructor
    · rintro ⟨i, rfl⟩; exact hBfin.mem_toFinset.mp (eB.symm i).2
    · intro hv
      refine ⟨eB ⟨v, hBfin.mem_toFinset.mpr hv⟩, ?_⟩
      simp
  have hb_ind : LinearIndependent ℝ b := by
    have hinj : Function.Injective (fun i : Fin m => (⟨b i, hBfin.mem_toFinset.mp (eB.symm i).2⟩ : B)) := by
      intro i j hij
      have hval : b i = b j := congr_arg (Subtype.val : B → Fin d → ℝ) hij
      exact eB.symm.injective (Subtype.ext hval)
    exact hBind.comp _ hinj
  let V : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ F
  have hbV : ∀ i : Fin m, b i ∈ V := fun i => by
    dsimp [V]
    rw [hspan, ← hBspan]
    exact Submodule.subset_span (hBfin.mem_toFinset.mp (eB.symm i).2)
  let b' : Fin m → V := fun i => ⟨b i, hbV i⟩
  have hb'_ind : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff'] at hb_ind ⊢
    intro s g hg i hi
    apply hb_ind s g _ i hi
    have := congr_arg Subtype.val hg
    simpa [b'] using this
  have hb'_span : ⊤ ≤ Submodule.span ℝ (Set.range b') := by
    intro v _
    have hv : v.1 ∈ Submodule.span ℝ B := by
      have : v.1 ∈ vectorSpan ℝ F := v.2
      rwa [hspan, ← hBspan] at this
    rw [← hb_range] at hv
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (Set.range b')) =
        Submodule.span ℝ (Set.range b) := by
      rw [Submodule.map_span]
      congr 1; ext w; simp [b']
    rw [← hmap] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    have : w = v := Subtype.ext hwv
    exact this ▸ hw
  let bas : Module.Basis (Fin m) ℝ V := Module.Basis.mk hb'_ind hb'_span
  let e : V ≃ₗ[ℝ] (Fin m → ℝ) := bas.equivFun
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he0 : e 0 = 0 := map_zero e
  let δ : ℝ := 1 / (((m : ℝ) + 1) * ((m : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hball_e : ∃ r : ℝ, 0 < r ∧ ∀ w : V, ‖(w : Fin d → ℝ)‖ < r → ‖e w‖ < δ := by
    have hopen : IsOpen (e ⁻¹' Metric.ball 0 δ) := Metric.isOpen_ball.preimage he_cont
    have h0mem : (0 : V) ∈ e ⁻¹' Metric.ball 0 δ := by
      rw [Set.mem_preimage, he0]; exact Metric.mem_ball_self hδ
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    refine ⟨r, hr, fun w hw => ?_⟩
    have hw_ball : w ∈ Metric.ball (0 : V) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hw
    have := hbr hw_ball
    rwa [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at this
  obtain ⟨r, hr, hrbound⟩ := hball_e
  let x₀ : Fin d → ℝ := (1 / ((m : ℝ) + 1)) • p₀ + ∑ i : Fin m, (1 / ((m : ℝ) + 1)) • y i
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx₀F : x₀ ∈ F := by
    let ι := Option (Fin m)
    let w : ι → ℝ := fun _ => 1 / ((m : ℝ) + 1)
    let pts : ι → (Fin d → ℝ) := fun o => match o with | none => p₀ | some i => y i
    have hw_nn : ∀ o : ι, 0 ≤ w o := fun _ => by dsimp [w]; positivity
    have hw_sum : ∑ o : ι, w o = 1 := by
      simp [ι, w]
      field_simp [hm1_pos.ne']
    have hpts : ∀ o : ι, pts o ∈ F := fun o => by cases o <;> simp [pts, hp₀, hyF]
    have hx₀_eq : x₀ = ∑ o : ι, w o • pts o := by
      simp [ι, w, pts, Fintype.sum_option, x₀]
    rw [hx₀_eq]
    exact hFconv.sum_mem (fun o _ => hw_nn o) hw_sum (fun o _ => hpts o)
  refine ⟨x₀, hx₀F, r, hr, fun v hv hvn => ?_⟩
  let t : Fin m → ℝ := e ⟨v, hv⟩
  have ht_norm : ‖t‖ < δ := hrbound ⟨v, hv⟩ hvn
  have hv_repr : v = ∑ i : Fin m, t i • (y i - p₀) := by
    have h1 := bas.sum_repr ⟨v, hv⟩
    have h2 : ∀ i, bas.repr ⟨v, hv⟩ i = t i := fun _ => rfl
    have h3 : (∑ i : Fin m, t i • b i) = v := by
      have hcoe := congr_arg Subtype.val h1
      rw [Submodule.coe_sum] at hcoe
      dsimp only at hcoe
      rw [← hcoe]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SetLike.val_smul, h2 i]
      simp [bas, b']
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => by rw [hyb i]
  have ht_abs : ∀ i : Fin m, |t i| < δ := fun i =>
    lt_of_le_of_lt (norm_le_pi_norm t i) ht_norm
  let ι := Option (Fin m)
  let w : ι → ℝ := fun o => match o with
    | none => 1 / ((m : ℝ) + 1) - ∑ i : Fin m, t i
    | some i => 1 / ((m : ℝ) + 1) + t i
  let pts : ι → (Fin d → ℝ) := fun o => match o with | none => p₀ | some i => y i
  have hw_nn : ∀ o : ι, 0 ≤ w o := by
    intro o
    cases o with
    | none =>
      dsimp [w]
      have hsum_le : ∑ i : Fin m, t i ≤ (m : ℝ) * δ := by
        calc ∑ i : Fin m, t i ≤ ∑ i : Fin m, |t i| := Finset.sum_le_sum fun i _ => le_abs_self _
          _ ≤ ∑ _i : Fin m, δ := Finset.sum_le_sum fun i _ => (ht_abs i).le
          _ = (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      have hmd : (m : ℝ) * δ ≤ 1 / ((m : ℝ) + 1) := by
        dsimp [δ]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hm1_pos]
        nlinarith
      linarith
    | some i =>
      dsimp [w]
      have h1 : -δ < t i := (abs_lt.mp (ht_abs i)).1
      have h2 : δ ≤ 1 / ((m : ℝ) + 1) := by
        dsimp [δ]
        rw [div_le_div_iff₀ (by positivity) hm1_pos]
        nlinarith
      linarith
  have hw_sum : ∑ o : ι, w o = 1 := by
    simp only [ι, w, Fintype.sum_option, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : 1 / ((m : ℝ) + 1) - ∑ i : Fin m, t i + ((m : ℝ) * (1 / ((m : ℝ) + 1)) + ∑ i : Fin m, t i) =
        ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by ring
    rw [this, mul_one_div_cancel hm1_pos.ne']
  have hcomb : x₀ + v = ∑ o : ι, w o • pts o := by
    simp only [ι, w, pts, Fintype.sum_option, x₀, hv_repr]
    have hsplit : ∑ i : Fin m, t i • (y i - p₀) =
        (∑ i : Fin m, t i • y i) - (∑ i : Fin m, t i) • p₀ := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _
    rw [hsplit]
    have hsum2 : ∑ i : Fin m, (1 / ((m : ℝ) + 1) + t i) • y i =
        (∑ i : Fin m, (1 / ((m : ℝ) + 1)) • y i) + ∑ i : Fin m, t i • y i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
    rw [hsum2, sub_smul]
    abel
  rw [hcomb]
  exact hFconv.sum_mem (fun o _ => hw_nn o) hw_sum (fun o _ => by cases o <;> simp [pts, hp₀, hyF])

/-- Pairwise antipodal points in a compact convex set `F` of affine dimension `j`:
at most `2^j` of them, and at equality `F + S = 2 • F`. -/
private lemma card_le_two_pow_faceDim_of_pairwise_antipodal {d : ℕ} {F : Set (Fin d → ℝ)}
    (hFconv : Convex ℝ F) (hFcomp : IsCompact F) (hFne : F.Nonempty)
    {S : Finset (Fin d → ℝ)} (hSsub : (S : Set (Fin d → ℝ)) ⊆ F)
    (hAntip : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → AreAntipodal F x y) :
    S.card ≤ 2 ^ (Module.finrank ℝ (vectorSpan ℝ F)) ∧
    (S.card = 2 ^ (Module.finrank ℝ (vectorSpan ℝ F)) → F + (S : Set (Fin d → ℝ)) = (2 : ℝ) • F) := by
  let V := vectorSpan ℝ F
  let j := Module.finrank ℝ V
  obtain ⟨x₀, hx₀F, r, hr, hrelint⟩ := exists_relint_point_of_convex hFconv hFne
  by_cases hj : j = 0
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hj
    have hFsing : ∀ z ∈ F, z = x₀ := by
      intro z hz
      have hmem : z - x₀ ∈ V := by
        simpa [V, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hz hx₀F
      rw [hVbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    have hSsub_sing : S ⊆ {x₀} := fun z hz => Finset.mem_singleton.mpr (hFsing z (hSsub hz))
    have hcard_le : S.card ≤ 1 := (Finset.card_le_card hSsub_sing).trans (by simp)
    refine ⟨by change S.card ≤ 2 ^ j; simpa [hj] using hcard_le, fun heq => ?_⟩
    change S.card = 2 ^ j at heq
    rw [hj, pow_zero] at heq
    have hSeq : S = {x₀} := Finset.eq_of_subset_of_card_le hSsub_sing (by simp [heq])
    have hFeq : F = {x₀} := Set.Subset.antisymm (fun z hz => hFsing z hz) (Set.singleton_subset_iff.mpr hx₀F)
    rw [hFeq, hSeq]
    ext z
    simp only [Finset.coe_singleton, Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; rw [ha, hb]; exact ⟨x₀, rfl, by module⟩
    · rintro ⟨a, ha, rfl⟩; rw [ha]; exact ⟨x₀, rfl, x₀, rfl, by module⟩
  -- Now `j ≥ 1`: identify `V` with `Fin j → ℝ`
  let e : (Fin j → ℝ) ≃ₗ[ℝ] V := (LinearEquiv.ofFinrankEq (Fin j → ℝ) V (by simp [j]))
  let φ : (Fin j → ℝ) → (Fin d → ℝ) := fun t => x₀ + (e t : Fin d → ℝ)
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h =>
    e.injective (Subtype.ext (add_left_cancel h))
  let F₀ : Set (Fin j → ℝ) := φ ⁻¹' F
  have hF₀_img : φ '' F₀ = F := by
    apply Set.Subset.antisymm (Set.image_preimage_subset φ F)
    intro z hz
    have hv : z - x₀ ∈ V := by
      simpa [V, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hz hx₀F
    refine ⟨e.symm ⟨z - x₀, hv⟩, ?_, ?_⟩
    · show x₀ + (e (e.symm ⟨z - x₀, hv⟩) : Fin d → ℝ) ∈ F
      simpa using hz
    · show x₀ + (e (e.symm ⟨z - x₀, hv⟩) : Fin d → ℝ) = z
      simp
  have hF₀_conv : Convex ℝ F₀ := by
    intro t₁ ht₁ t₂ ht₂ α β hα hβ hαβ
    show x₀ + (e (α • t₁ + β • t₂) : Fin d → ℝ) ∈ F
    have hlin : x₀ + (e (α • t₁ + β • t₂) : Fin d → ℝ) = α • φ t₁ + β • φ t₂ := by
      simp only [φ, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc x₀ + (α • (e t₁ : Fin d → ℝ) + β • (e t₂ : Fin d → ℝ))
          = (α + β) • x₀ + (α • (e t₁ : Fin d → ℝ) + β • (e t₂ : Fin d → ℝ)) := by rw [hαβ, one_smul]
        _ = α • (x₀ + (e t₁ : Fin d → ℝ)) + β • (x₀ + (e t₂ : Fin d → ℝ)) := by module
    rw [hlin]
    exact hFconv ht₁ ht₂ hα hβ hαβ
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_subtypeVal.comp e.toLinearMap.continuous_of_finiteDimensional)
  have hF₀_comp : IsCompact F₀ := by
    -- `F₀ = e.symm '' ((fun z => ⟨z - x₀, ...⟩) ...)` is continuous image of compact `F`
    let g : V → (Fin j → ℝ) := e.symm
    have hg_cont : Continuous g := e.symm.toLinearMap.continuous_of_finiteDimensional
    let ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun z => z - x₀
    have hF_sub_V : ψ '' F ⊆ (V : Set (Fin d → ℝ)) := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [ψ, V, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hz hx₀F
    have hK_V : IsCompact ((Subtype.val : V → Fin d → ℝ) ⁻¹' (ψ '' F)) := by
      have hψF : IsCompact (ψ '' F) := hFcomp.image (continuous_id.sub continuous_const)
      have hclosed_V : IsClosed (V : Set (Fin d → ℝ)) := V.isClosed_of_finiteDimensional
      exact (Topology.IsClosedEmbedding.subtypeVal hclosed_V).isCompact_preimage hψF
    have hF₀_eq_img : F₀ = g '' ((Subtype.val : V → Fin d → ℝ) ⁻¹' (ψ '' F)) := by
      ext t
      simp only [F₀, Set.mem_preimage, Set.mem_image, g, ψ, φ]
      constructor
      · intro ht
        refine ⟨e t, ⟨x₀ + (e t : Fin d → ℝ), ht, by abel⟩, e.symm_apply_apply t⟩
      · rintro ⟨v, ⟨z, hz, hzv⟩, rfl⟩
        have : x₀ + (e (e.symm v) : Fin d → ℝ) = z := by
          rw [e.apply_symm_apply, ← hzv]; abel
        exact this ▸ hz
    rw [hF₀_eq_img]
    exact hK_V.image hg_cont
  have hF₀_int : (interior F₀).Nonempty := by
    have hcont_e : Continuous (fun t : Fin j → ℝ => (e t : Fin d → ℝ)) :=
      continuous_subtypeVal.comp e.toLinearMap.continuous_of_finiteDimensional
    have hopen : IsOpen ((fun t : Fin j → ℝ => (e t : Fin d → ℝ)) ⁻¹' Metric.ball 0 r) :=
      Metric.isOpen_ball.preimage hcont_e
    have h0 : (0 : Fin j → ℝ) ∈ (fun t : Fin j → ℝ => (e t : Fin d → ℝ)) ⁻¹' Metric.ball 0 r := by
      simp [Metric.mem_ball_self hr]
    refine ⟨0, interior_maximal ?_ hopen h0⟩
    intro t ht
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at ht
    exact hrelint (e t : Fin d → ℝ) (e t).2 ht
  have hF₀_cb : IsConvexBody F₀ := ⟨hF₀_conv, hF₀_comp, hF₀_int⟩
  -- Pull back `S` to `S₀ : Finset (Fin j → ℝ)`
  have hS_pre : ∀ q ∈ S, ∃ t ∈ F₀, φ t = q := fun q hq => by
    have hqF : q ∈ F := hSsub hq
    rw [← hF₀_img] at hqF
    exact hqF
  choose pre hpreF₀ hpre_eq using hS_pre
  let S₀ : Finset (Fin j → ℝ) := S.attach.image (fun q => pre q.1 q.2)
  have hS₀_card : S₀.card = S.card := by
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro a _ b _ hab
    dsimp only at hab
    exact Subtype.ext (by rw [← hpre_eq a.1 a.2, ← hpre_eq b.1 b.2, hab])
  have hS₀_sub : (S₀ : Set (Fin j → ℝ)) ⊆ F₀ := by
    intro t ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact hpreF₀ q.1 q.2
  have hS₀_img : φ '' (S₀ : Set (Fin j → ℝ)) = (S : Set (Fin d → ℝ)) := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, S₀, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rw [hpre_eq q hq]; exact hq
    · intro hz; exact ⟨pre z hz, ⟨z, hz, rfl⟩, hpre_eq z hz⟩
  have hS₀_antip : ∀ t₁ ∈ S₀, ∀ t₂ ∈ S₀, t₁ ≠ t₂ → AreAntipodal F₀ t₁ t₂ := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp ht₂
    have hqne : q₁.1 ≠ q₂.1 := fun h => hne (by cases Subtype.ext h; rfl)
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip q₁.1 q₁.2 q₂.1 q₂.2 hqne
    let ℓ₀ : (Fin j → ℝ) →ₗ[ℝ] ℝ := ℓ.comp (V.subtype.comp e.toLinearMap)
    refine ⟨hpreF₀ q₁.1 q₁.2, hpreF₀ q₂.1 q₂.2, ℓ₀, ?_, ?_⟩
    · have h1 : ℓ (φ (pre q₁.1 q₁.2)) = ℓ x₀ + ℓ₀ (pre q₁.1 q₁.2) := by
        simp [φ, ℓ₀, map_add]
      have h2 : ℓ (φ (pre q₂.1 q₂.2)) = ℓ x₀ + ℓ₀ (pre q₂.1 q₂.2) := by
        simp [φ, ℓ₀, map_add]
      rw [hpre_eq q₁.1 q₁.2] at h1
      rw [hpre_eq q₂.1 q₂.2] at h2
      linarith
    · intro t ht
      have hφt : φ t ∈ F := ht
      have ht_eq : ℓ (φ t) = ℓ x₀ + ℓ₀ t := by simp [φ, ℓ₀, map_add]
      have h1 : ℓ q₁.1 = ℓ x₀ + ℓ₀ (pre q₁.1 q₁.2) := by
        have := (show ℓ (φ (pre q₁.1 q₁.2)) = ℓ x₀ + ℓ₀ (pre q₁.1 q₁.2) by simp [φ, ℓ₀, map_add])
        rwa [hpre_eq q₁.1 q₁.2] at this
      have h2 : ℓ q₂.1 = ℓ x₀ + ℓ₀ (pre q₂.1 q₂.2) := by
        have := (show ℓ (φ (pre q₂.1 q₂.2)) = ℓ x₀ + ℓ₀ (pre q₂.1 q₂.2) by simp [φ, ℓ₀, map_add])
        rwa [hpre_eq q₂.1 q₂.2] at this
      have hb := hbound (φ t) hφt
      exact ⟨by linarith, by linarith⟩
  -- Use `volRatio` in `Fin j → ℝ`
  obtain ⟨μ, hμprob, hμint, hμeq⟩ := exists_uniform_measure_eq_volRatio hF₀_cb
  have hvol_card : volRatio F₀ (S₀ : Set (Fin j → ℝ)) = (S₀.card : ℝ) := by
    rw [← hμeq S₀]
    exact translateEnvelope_eq_card_of_pairwise_antipodal hF₀_cb hS₀_sub hS₀_antip μ hμint
  have hvol_le : volRatio F₀ (S₀ : Set (Fin j → ℝ)) ≤ (2 : ℝ) ^ j :=
    volRatio_le_two_pow hF₀_cb hS₀_sub
  rw [hvol_card, hS₀_card] at hvol_le
  have hcard_le : S.card ≤ 2 ^ j := by
    exact_mod_cast hvol_le
  refine ⟨hcard_le, fun heq => ?_⟩
  have hvol_eq : volRatio F₀ (S₀ : Set (Fin j → ℝ)) = (2 : ℝ) ^ j := by
    rw [hvol_card, hS₀_card, heq]; norm_cast
  have hadd_eq : F₀ + (S₀ : Set (Fin j → ℝ)) = (2 : ℝ) • F₀ :=
    volRatio_eq_two_pow_imp_add_eq hF₀_cb S₀.finite_toSet hS₀_sub hvol_eq
  -- Transport `F₀ + S₀ = 2 • F₀` back to `F + S = 2 • F`
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (a + b), ?_, ?_⟩
    · have := hFconv ha (hSsub hb) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    · dsimp only; rw [smul_smul]; norm_num
  · rintro ⟨a, ha, rfl⟩
    rw [← hF₀_img] at ha
    obtain ⟨t, htF₀, rfl⟩ := ha
    have h2t : (2 : ℝ) • t ∈ F₀ + (S₀ : Set (Fin j → ℝ)) := by
      rw [hadd_eq]; exact ⟨t, htF₀, rfl⟩
    obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := Set.mem_add.mp h2t
    refine ⟨φ t₁, hF₀_img ▸ Set.mem_image_of_mem φ ht₁,
      φ t₂, hS₀_img ▸ Set.mem_image_of_mem φ ht₂, ?_⟩
    simp only [φ]
    have hesum : (e t₁ : Fin d → ℝ) + (e t₂ : Fin d → ℝ) = (2 : ℝ) • (e t : Fin d → ℝ) := by
      have := congr_arg (fun w => (e w : Fin d → ℝ)) hsum
      simpa [map_add, map_smul] using this
    calc x₀ + (e t₁ : Fin d → ℝ) + (x₀ + (e t₂ : Fin d → ℝ))
        = (2 : ℝ) • x₀ + ((e t₁ : Fin d → ℝ) + (e t₂ : Fin d → ℝ)) := by module
      _ = (2 : ℝ) • x₀ + (2 : ℝ) • (e t : Fin d → ℝ) := by rw [hesum]
      _ = (2 : ℝ) • (x₀ + (e t : Fin d → ℝ)) := by module

end PolytopeAndFaceHelpers

/-- **Lemma 7.1 (`\label{poly}`):** Under the hypotheses of Section 7, `K` is a polytope. -/
theorem lemma_poly {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K) :
    IsPolytope K := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by
    have : 8 ≤ 2 ^ d := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega)
  -- Step 1: For any direction `a` whose max on `K` strictly exceeds its max on `Q`,
  -- the maximizer `z` is unique and remains the unique maximizer in an open neighborhood of `a`.
  have hstep1 : ∀ (a : Fin d → ℝ) (z : Fin d → ℝ),
      z ∈ K → (∀ x ∈ K, dotProduct a x ≤ dotProduct a z) →
      (∀ q ∈ Q, dotProduct a q < dotProduct a z) →
      (∀ w ∈ K, dotProduct a w = dotProduct a z → w = z) ∧
      ∃ U : Set (Fin d → ℝ), IsOpen U ∧ a ∈ U ∧
        ∀ b ∈ U, ∀ x ∈ K, x ≠ z → dotProduct b x < dotProduct b z := by
    intro a z hzK hmax hstrictQ
    let u : (Fin d → ℝ) →ₗ[ℝ] ℝ := dotProduct_linearMap a
    let h : ℝ := dotProduct a z
    have hmaxQ_lt : Q.sup' hQne (fun q => dotProduct a q) < h := by
      rw [Finset.sup'_lt_iff]; exact hstrictQ
    let s : ℝ := h - Q.sup' hQne (fun q => dotProduct a q)
    have hs : 0 < s := sub_pos.mpr hmaxQ_lt
    have hu_ne : u ≠ 0 := by
      intro h0
      obtain ⟨q₀, hq₀⟩ := hQne
      have h1 : u q₀ = 0 := by rw [h0]; rfl
      have h2 : u z = 0 := by rw [h0]; rfl
      change dotProduct a q₀ = 0 at h1
      change dotProduct a z = 0 at h2
      linarith [hstrictQ q₀ hq₀]
    let C (r : ℝ) : Set (Fin d → ℝ) := {x ∈ K | h - r < dotProduct a x}
    have hcap := cap_inequality hd hK hQsub hQcard hAntip hI u hu_ne h hmax ⟨z, hzK, rfl⟩ hs
    have hsum0 : ∑ q ∈ Q, volume {x ∈ K | h - (s - h + u q) < u x} = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqle : dotProduct a q ≤ Q.sup' hQne (fun q => dotProduct a q) :=
        Finset.le_sup' (fun q => dotProduct a q) hq
      have hempty : {x ∈ K | h - (s - h + u q) < u x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hxK
        have := hmax x hxK
        change dotProduct a x ≤ h - (s - h + dotProduct a q)
        dsimp [s, h] at hqle ⊢
        linarith
      rw [hempty, measure_empty]
    rw [hsum0, add_zero] at hcap
    -- For ANY maximizer `z' ∈ K` (`u z' = h`), `closure (H z') = closure (C (s/2))`
    have hcl_eq : ∀ z' ∈ K, dotProduct a z' = h →
        (fun w => (1 / 2 : ℝ) • z' + (1 / 2 : ℝ) • w) '' closure (C s) = closure (C (s / 2)) := by
      intro z' hz'K hz'h
      let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun w => (1 / 2 : ℝ) • z' + (1 / 2 : ℝ) • w
      let H : Set (Fin d → ℝ) := φ '' C s
      have hH_sub : H ⊆ C (s / 2) := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨hK.1 hz'K hw.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hz'h]
        linarith [hw.2]
      have hH_eq : H = (fun w => (1 / 2 : ℝ) • z' + w) '' ((1 / 2 : ℝ) • C s) := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨(1 / 2 : ℝ) • w, ⟨w, hw, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      have hvol_H : ((2 ^ d : ℕ) : ℝ≥0∞) * volume H = volume (C s) := by
        rw [hH_eq, volume_image_add_left, Measure.addHaar_smul]
        simp only [Module.finrank_pi, Fintype.card_fin, one_div, inv_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ d)⁻¹)]
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
          ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2)]
        have h2d : ((2 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 ^ d := by
          simp
        rw [h2d, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
      have hvol_eq : volume (C (s / 2)) = volume H := by
        apply le_antisymm
        · have hle : ((2 ^ d : ℕ) : ℝ≥0∞) * volume (C (s / 2)) ≤ ((2 ^ d : ℕ) : ℝ≥0∞) * volume H := by
            rw [hvol_H]; exact hcap
          have hne0 : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
          have hnetop : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).mp hle
        · exact measure_mono hH_sub
      have hC_conv : Convex ℝ (C (s / 2)) := by
        intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
        refine ⟨hK.1 hx₁.1 hx₂.1 hα hβ hαβ, ?_⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        rcases eq_or_lt_of_le hα with rfl | hαpos
        · have hβ1 : β = 1 := by linarith
          subst hβ1; linarith [hx₂.2]
        · have h1 : α * (h - s / 2) < α * dotProduct a x₁ := mul_lt_mul_of_pos_left hx₁.2 hαpos
          have h2 : β * (h - s / 2) ≤ β * dotProduct a x₂ := mul_le_mul_of_nonneg_left hx₂.2.le hβ
          have hsum : (α + β) * (h - s / 2) = h - s / 2 := by rw [hαβ, one_mul]
          linarith
      have hC_int_ne : (interior (C (s / 2))).Nonempty := by
        obtain ⟨p₀, hp₀⟩ := hK.2.2
        let t := min (1 / 2 : ℝ) (s / (4 * (|h - dotProduct a p₀| + 1)))
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hs (by positivity))
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let q := (1 - t) • z' + t • p₀
        have hq_intK : q ∈ interior K := by
          have hseg : q ∈ openSegment ℝ p₀ z' := ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, by dsimp [q]; abel⟩
          exact hK.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure hz'K) hseg
        have hq_gt : h - s / 2 < dotProduct a q := by
          dsimp [q]
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hz'h]
          have h1 : t * (h - dotProduct a p₀) ≤ t * |h - dotProduct a p₀| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
          have h2 : t * |h - dotProduct a p₀| < s / 4 := by
            calc t * |h - dotProduct a p₀|
                ≤ (s / (4 * (|h - dotProduct a p₀| + 1))) * |h - dotProduct a p₀| :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
              _ < (s / (4 * (|h - dotProduct a p₀| + 1))) * (|h - dotProduct a p₀| + 1) := by
                  gcongr; linarith
              _ = s / 4 := by field_simp [show |h - dotProduct a p₀| + 1 ≠ 0 by positivity]
          linarith
        have hopen : IsOpen (interior K ∩ {x | h - s / 2 < dotProduct a x}) :=
          isOpen_interior.inter (isOpen_lt continuous_const (dotProduct_linearMap a).continuous_of_finiteDimensional)
        have hsub_open : interior K ∩ {x | h - s / 2 < dotProduct a x} ⊆ C (s / 2) :=
          fun x hx => ⟨interior_subset hx.1, hx.2⟩
        refine ⟨q, interior_maximal hsub_open hopen ⟨hq_intK, hq_gt⟩⟩
      -- `interior (C (s/2)) ⊆ closure H`
      have hH_meas : MeasurableSet H := by
        have hCs_meas : MeasurableSet (C s) :=
          hK.isClosed.measurableSet.inter
            (isOpen_lt continuous_const (dotProduct_linearMap a).continuous_of_finiteDimensional).measurableSet
        rw [hH_eq]
        exact (Homeomorph.addLeft ((1 / 2 : ℝ) • z')).measurableEmbedding.measurableSet_image.mpr
          ((Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).measurableEmbedding.measurableSet_image.mpr hCs_meas)
      have hH_fin : volume H ≠ ⊤ :=
        ne_of_lt ((measure_mono (hH_sub.trans fun _ hx => hx.1)).trans_lt hK.volume_lt_top)
      have hdiff0 : volume (C (s / 2) \ H) = 0 := by
        rw [measure_sdiff hH_sub hH_meas.nullMeasurableSet hH_fin, hvol_eq, tsub_self]
      have hint_sub : interior (C (s / 2)) ⊆ closure H := by
        intro x hx
        by_contra hxnot
        have hopen : IsOpen (interior (C (s / 2)) \ closure H) := isOpen_interior.sdiff isClosed_closure
        have hpos : 0 < volume (interior (C (s / 2)) \ closure H) :=
          hopen.measure_pos volume ⟨x, hx, hxnot⟩
        have hsub0 : interior (C (s / 2)) \ closure H ⊆ C (s / 2) \ H :=
          Set.sdiff_subset_sdiff interior_subset subset_closure
        exact hpos.ne' (measure_mono_null hsub0 hdiff0)
      have hC_sub_clH : C (s / 2) ⊆ closure H := by
        intro x hx
        obtain ⟨p₀, hp₀⟩ := hC_int_ne
        have hmem : x ∈ closure (interior (C (s / 2))) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let δ := min (1 / 2 : ℝ) (ε / (2 * (‖p₀ - x‖ + 1)))
          have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
          have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          refine ⟨(1 - δ) • x + δ • p₀, ?_, ?_⟩
          · have hseg : (1 - δ) • x + δ • p₀ ∈ openSegment ℝ p₀ x :=
              ⟨δ, 1 - δ, hδ0, sub_pos.mpr hδ1, by ring, by abel⟩
            exact hC_conv.openSegment_interior_closure_subset_interior hp₀ (subset_closure hx) hseg
          · rw [dist_eq_norm]
            have hsub : x - ((1 - δ) • x + δ • p₀) = (-δ) • (p₀ - x) := by module
            rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hδ0.le]
            calc δ * ‖p₀ - x‖ ≤ (ε / (2 * (‖p₀ - x‖ + 1))) * ‖p₀ - x‖ :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
              _ < (ε / (2 * (‖p₀ - x‖ + 1))) * (‖p₀ - x‖ + 1) := by gcongr; linarith
              _ = ε / 2 := by field_simp [show ‖p₀ - x‖ + 1 ≠ 0 by positivity]
              _ < ε := half_lt_self hε
        exact isClosed_closure.closure_subset_iff.mpr hint_sub hmem
      have hcl_H_eq : closure H = closure (C (s / 2)) :=
        Set.Subset.antisymm (closure_mono hH_sub) (isClosed_closure.closure_subset_iff.mpr hC_sub_clH)
      let eφ : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
        (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans (Homeomorph.addLeft ((1 / 2 : ℝ) • z'))
      have heφ : (eφ : (Fin d → ℝ) → (Fin d → ℝ)) = φ := rfl
      rw [← hcl_H_eq]
      change (⇑eφ) '' closure (C s) = closure ((⇑eφ) '' C s)
      exact eφ.image_closure (C s)
    -- Uniqueness of maximizer `z`
    have huniq : ∀ w ∈ K, dotProduct a w = h → w = z := by
      intro w hwK hwh
      have h1 := hcl_eq z hzK rfl
      have h2 := hcl_eq w hwK hwh
      have htrans : ∀ y ∈ closure (C s), y + (z - w) ∈ closure (C s) := by
        intro y hy
        have hmem : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y ∈ closure (C (s / 2)) :=
          h1 ▸ Set.mem_image_of_mem _ hy
        rw [← h2] at hmem
        obtain ⟨y', hy', hy'eq⟩ := hmem
        have : y' = y + (z - w) := by
          have := congr_arg (fun v => (2 : ℝ) • v) hy'eq
          simp only [smul_add, smul_smul] at this
          norm_num at this
          calc y' = (w + y') - w := by abel
            _ = (z + y) - w := by rw [this]
            _ = y + (z - w) := by abel
        exact this ▸ hy'
      have hiter : ∀ n : ℕ, z + (n : ℝ) • (z - w) ∈ closure (C s) := by
        intro n
        induction n with
        | zero =>
          simp only [Nat.cast_zero, zero_smul, add_zero]
          exact subset_closure ⟨hzK, by linarith⟩
        | succ n ih =>
          have hstep := htrans _ ih
          have heq : z + (n : ℝ) • (z - w) + (z - w) = z + ((n + 1 : ℕ) : ℝ) • (z - w) := by
            push_cast; module
          exact heq ▸ hstep
      have hcl_sub_K : closure (C s) ⊆ K := hK.isClosed.closure_subset_iff.mpr fun _ hx => hx.1
      obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall 0
      by_contra hne
      have hdz : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      obtain ⟨n, hn⟩ := exists_nat_gt ((R + ‖z‖ + 1) / ‖z - w‖)
      have hmemK : z + (n : ℝ) • (z - w) ∈ K := hcl_sub_K (hiter n)
      have hnorm_le : ‖z + (n : ℝ) • (z - w)‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmemK
      have htri : (n : ℝ) * ‖z - w‖ - ‖z‖ ≤ ‖z + (n : ℝ) • (z - w)‖ := by
        have h1 := norm_sub_le (z + (n : ℝ) • (z - w)) z
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at h1
        linarith
      have hbig : R + ‖z‖ + 1 < (n : ℝ) * ‖z - w‖ := by
        rwa [div_lt_iff₀ hdz] at hn
      linarith
    -- Conical gap: `K ⊆ convexHull ℝ ({z} ∪ K_lo)` where `K_lo = {x ∈ K | dotProduct a x ≤ h - s/2}`
    let K_lo : Set (Fin d → ℝ) := {x ∈ K | dotProduct a x ≤ h - s / 2}
    have hK_lo_comp : IsCompact K_lo :=
      hK.2.1.of_isClosed_subset
        (hK.isClosed.inter (isClosed_le (dotProduct_linearMap a).continuous_of_finiteDimensional continuous_const))
        (fun _ hx => hx.1)
    have hK_sub_hull : K ⊆ convexHull ℝ (insert z K_lo) := by
      intro x hxK
      by_cases hxz : x = z
      · subst hxz; exact subset_convexHull ℝ _ (Set.mem_insert _ _)
      by_cases hxlo : dotProduct a x ≤ h - s / 2
      · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem z ⟨hxK, hxlo⟩)
      push Not at hxlo
      have hdep_pos : 0 < h - dotProduct a x := by
        have hle := hmax x hxK
        have hne : dotProduct a x ≠ h := fun heq => hxz (huniq x hxK heq)
        linarith [lt_of_le_of_ne hle hne]
      -- Double `x` away from `z`: `f k = z + 2^k • (x - z)`
      let xk (k : ℕ) : Fin d → ℝ := z + ((2 : ℝ) ^ k) • (x - z)
      have hdep_k : ∀ k : ℕ, h - dotProduct a (xk k) = (2 : ℝ) ^ k * (h - dotProduct a x) := by
        intro k
        dsimp [xk]
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        change h - (h + (2 : ℝ) ^ k * (dotProduct a x - h)) = _
        ring
      have hex_n : ∃ n : ℕ, s / 2 ≤ (2 : ℝ) ^ n * (h - dotProduct a x) := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((s / 2) / (h - dotProduct a x))
        refine ⟨n, ?_⟩
        have h1 : s / 2 < (n : ℝ) * (h - dotProduct a x) := (div_lt_iff₀ hdep_pos).mp hn
        have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
        nlinarith
      let n := Nat.find hex_n
      have hn_ge : s / 2 ≤ (2 : ℝ) ^ n * (h - dotProduct a x) := Nat.find_spec hex_n
      have hxk_in_K : ∀ k ≤ n, xk k ∈ K := by
        intro k
        induction k with
        | zero =>
          intro _; simp [xk, hxK]
        | succ k ih =>
          intro hk
          have hklt : k < n := Nat.lt_of_succ_le hk
          have hlt_s2 : (2 : ℝ) ^ k * (h - dotProduct a x) < s / 2 :=
            not_le.mp (Nat.find_min hex_n hklt)
          have hxkK : xk k ∈ K := ih hklt.le
          have hxk_in_C : xk k ∈ closure (C (s / 2)) :=
            subset_closure ⟨hxkK, by linarith [hdep_k k]⟩
          rw [← hcl_eq z hzK rfl] at hxk_in_C
          obtain ⟨w, hwcl, hweq⟩ := hxk_in_C
          have hw_eq : w = xk (k + 1) := by
            have h2 := congr_arg (fun v => (2 : ℝ) • v) hweq
            simp only [smul_add, smul_smul] at h2
            norm_num at h2
            dsimp [xk] at h2 ⊢
            rw [pow_succ']
            calc w = (z + w) - z := by abel
              _ = (2 : ℝ) • (z + (2 : ℝ) ^ k • (x - z)) - z := by rw [h2]
              _ = z + (2 * (2 : ℝ) ^ k) • (x - z) := by module
          rw [← hw_eq]
          exact hK.isClosed.closure_subset_iff.mpr (fun _ (hy : _ ∈ C s) => hy.1) hwcl
      have hxn_lo : xk n ∈ K_lo := ⟨hxk_in_K n le_rfl, by linarith [hdep_k n]⟩
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hx_comb : x = (1 - ((2 : ℝ) ^ n)⁻¹) • z + ((2 : ℝ) ^ n)⁻¹ • xk n := by
        dsimp [xk]
        rw [smul_add, smul_smul, inv_mul_cancel₀ h2n_pos.ne', one_smul]
        module
      rw [hx_comb]
      refine (convex_convexHull ℝ (insert z K_lo))
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem z hxn_lo))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ h2n_ge1))
        (inv_nonneg.mpr h2n_pos.le) (by ring)
    -- Open neighborhood `U = {b | ∀ w ∈ K_lo, dotProduct b w < dotProduct b z}`
    let U : Set (Fin d → ℝ) := {b | ∀ w ∈ K_lo, dotProduct b w < dotProduct b z}
    have hUopen : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro b hb
      by_cases hlo_ne : K_lo.Nonempty
      · have hcont : ContinuousOn (fun w => dotProduct b z - dotProduct b w) K_lo :=
          (continuous_const.sub (dotProduct_linearMap b).continuous_of_finiteDimensional).continuousOn
        obtain ⟨w₀, hw₀, hmin⟩ := hK_lo_comp.exists_isMinOn hlo_ne hcont
        let gap : ℝ := dotProduct b z - dotProduct b w₀
        have hgap : 0 < gap := sub_pos.mpr (hb w₀ hw₀)
        obtain ⟨R, hR⟩ := hK.2.1.isBounded.subset_closedBall 0
        have hRnn : 0 ≤ R := by
          have := hR hzK; rw [Metric.mem_closedBall, dist_zero_right] at this
          exact (norm_nonneg z).trans this
        let ρ : ℝ := gap / (2 * (d : ℝ) * (2 * R + 1))
        have hρ : 0 < ρ := div_pos hgap (by
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          positivity)
        refine Filter.mem_of_superset (Metric.ball_mem_nhds b hρ) fun b' hb' w hw => ?_
        have hdist : ‖b' - b‖ < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hb'
        have hwR : ‖w - z‖ ≤ 2 * R := by
          have hw1 : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw.1
          have hz1 : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzK
          calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
            _ ≤ R + R := add_le_add hw1 hz1
            _ = 2 * R := by ring
        have hdiff : |dotProduct (b' - b) (w - z)| < gap := by
          calc |dotProduct (b' - b) (w - z)| ≤ (d : ℝ) * ‖b' - b‖ * ‖w - z‖ := abs_dotProduct_le _ _
            _ ≤ (d : ℝ) * ‖b' - b‖ * (2 * R) :=
                mul_le_mul_of_nonneg_left hwR (by positivity)
            _ ≤ (d : ℝ) * ρ * (2 * R) := by
                have hdnn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                gcongr
            _ < (d : ℝ) * ρ * (2 * R + 1) := by
                have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
                gcongr; linarith
            _ = gap / 2 := by
                dsimp [ρ]
                have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hRne : 2 * R + 1 ≠ 0 := by positivity
                field_simp [hdne, hRne]
            _ < gap := half_lt_self hgap
        have hbw : gap ≤ dotProduct b z - dotProduct b w := hmin hw
        have hdot_eq : dotProduct b' w - dotProduct b' z =
            (dotProduct b w - dotProduct b z) + dotProduct (b' - b) (w - z) := by
          rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
        have hle := (abs_lt.mp hdiff).2
        linarith
      · have hUuniv : U = Set.univ := by
          ext b; simp only [U, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro w hw; exact (hlo_ne ⟨w, hw⟩).elim
        rw [hUuniv]; exact Filter.univ_mem
    have haU : a ∈ U := fun w hw => by linarith [hw.2]
    refine ⟨huniq, U, hUopen, haU, fun b hb x hxK hxz => ?_⟩
    have hx_hull : x ∈ convexHull ℝ (insert z K_lo) := hK_sub_hull hxK
    obtain ⟨ι, _, w, y, hw0, hw1, hy, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx_hull
    have hex_lo : ∃ i : ι, 0 < w i ∧ y i ∈ K_lo := by
      by_contra hnone
      push Not at hnone
      have hallz : ∀ i : ι, w i • y i = w i • z := by
        intro i
        rcases eq_or_lt_of_le (hw0 i) with h0 | hpos
        · rw [← h0, zero_smul, zero_smul]
        · rcases hy i with rfl | hlo
          · rfl
          · exact (hnone i hpos hlo).elim
      have hx_eq : x = z := by
        rw [← hsum]
        calc ∑ i, w i • y i = ∑ i, w i • z := Finset.sum_congr rfl fun i _ => hallz i
          _ = (∑ i, w i) • z := Finset.sum_smul.symm
          _ = z := by rw [hw1, one_smul]
      exact hxz hx_eq
    obtain ⟨i₀, hi₀pos, hi₀lo⟩ := hex_lo
    have hdot_sum : dotProduct b x = ∑ i : ι, w i * dotProduct b (y i) := by
      rw [← hsum, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
    rw [hdot_sum]
    have hlt_sum : ∑ i : ι, w i * dotProduct b (y i) < ∑ i : ι, w i * dotProduct b z := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rcases hy i with rfl | hlo
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (hb (y i) hlo).le (hw0 i)
      · exact mul_lt_mul_of_pos_left (hb (y i₀) hi₀lo) hi₀pos
    rwa [← Finset.sum_mul, hw1, one_mul] at hlt_sum
  -- Step 2: `P = convexHull ℝ Q` is full-dimensional (hence `IsConvexBody P`), so admits a finite H-rep
  let P : Set (Fin d → ℝ) := convexHull ℝ (Q : Set (Fin d → ℝ))
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_comp : IsCompact P := Q.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hP_sub_K : P ⊆ K := convexHull_min hQsub hK.1
  have hP_ne : P.Nonempty := hQne.to_set.mono (subset_convexHull ℝ _)
  have hP_antip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal P x y := by
    intro x hx y hy hxy
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hx y hy hxy
    exact ⟨subset_convexHull ℝ _ hx, subset_convexHull ℝ _ hy, ℓ, hlt,
      fun z hz => hbound z (hP_sub_K hz)⟩
  have hQ_le_dim := (card_le_two_pow_faceDim_of_pairwise_antipodal hP_conv hP_comp hP_ne
    (subset_convexHull ℝ _) hP_antip).1
  rw [hQcard] at hQ_le_dim
  have hdimP_eq : Module.finrank ℝ (vectorSpan ℝ P) = d := by
    have hle : Module.finrank ℝ (vectorSpan ℝ P) ≤ d := by
      simpa using Submodule.finrank_le (vectorSpan ℝ P)
    by_contra hne
    have hlt : Module.finrank ℝ (vectorSpan ℝ P) ≤ d - 1 := by omega
    have hpow1 : 2 ^ Module.finrank ℝ (vectorSpan ℝ P) ≤ 2 ^ (d - 1) :=
      Nat.pow_le_pow_right (by norm_num) hlt
    have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow3 : 2 ≤ 2 ^ (d - 1) := by
      have : 1 ≤ d - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hVtop : vectorSpan ℝ P = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hdimP_eq)
  have hP_int : (interior P).Nonempty := by
    obtain ⟨p₀, _, r, hr, hrel⟩ := exists_relint_point_of_convex hP_conv hP_ne
    refine ⟨p₀, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
    intro x hx
    have hmem : x - p₀ ∈ vectorSpan ℝ P := by rw [hVtop]; trivial
    have hnorm : ‖x - p₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    simpa [add_sub_cancel] using hrel (x - p₀) hmem hnorm
  have hP_cb : IsConvexBody P := ⟨hP_conv, hP_comp, hP_int⟩
  obtain ⟨A, hAeq⟩ := polytope_eq_inter_halfspaces hP_cb ⟨Q, rfl⟩
  -- Step 3: Every strict maximizer `z` above `max_Q` is the unique maximizer of some `p.1` (`p ∈ A`)
  let Z : Set (Fin d → ℝ) :=
    {z ∈ K | ∃ a : Fin d → ℝ, (∀ x ∈ K, dotProduct a x ≤ dotProduct a z) ∧
      (∀ q ∈ Q, dotProduct a q < dotProduct a z)}
  have hZ_to_A : ∀ z ∈ Z, ∃ p ∈ A, (∀ x ∈ K, dotProduct p.1 x ≤ dotProduct p.1 z) ∧
      (∀ w ∈ K, dotProduct p.1 w = dotProduct p.1 z → w = z) := by
    rintro z ⟨hzK, a, ha_max, ha_Q⟩
    have hznotP : z ∉ P := by
      intro hzP
      have hconv_lt : Convex ℝ {y : Fin d → ℝ | dotProduct a y < dotProduct a z} := by
        intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
        show dotProduct a (α • y₁ + β • y₂) < dotProduct a z
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : dotProduct a y₁ < dotProduct a z := hy₁
        have h2 : dotProduct a y₂ < dotProduct a z := hy₂
        rcases eq_or_lt_of_le hα with rfl | hαpos
        · have hβ1 : β = 1 := by linarith
          subst hβ1; linarith
        · have h1' : α * dotProduct a y₁ < α * dotProduct a z := mul_lt_mul_of_pos_left h1 hαpos
          have h2' : β * dotProduct a y₂ ≤ β * dotProduct a z := mul_le_mul_of_nonneg_left h2.le hβ
          have hsum : (α + β) * dotProduct a z = dotProduct a z := by rw [hαβ, one_mul]
          linarith
      have hlt : dotProduct a z < dotProduct a z :=
        convexHull_min (fun q hq => ha_Q q (Finset.mem_coe.mp hq)) hconv_lt hzP
      exact lt_irrefl _ hlt
    have hex_p : ∃ p ∈ A, p.2 < dotProduct p.1 z := by
      by_contra hall
      push Not at hall
      exact hznotP (hAeq.symm ▸ hall)
    obtain ⟨p, hpA, hpz⟩ := hex_p
    -- Open convex cone `O_z = {b | ∀ q ∈ Q, dotProduct b q < dotProduct b z}`
    let Oz : Set (Fin d → ℝ) := {b | ∀ q ∈ Q, dotProduct b q < dotProduct b z}
    have hOz_conv : Convex ℝ Oz := by
      intro b₁ hb₁ b₂ hb₂ α β hα hβ hαβ q hq
      show dotProduct (α • b₁ + β • b₂) q < dotProduct (α • b₁ + β • b₂) z
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h1 := hb₁ q hq
      have h2 := hb₂ q hq
      rcases eq_or_lt_of_le hα with rfl | hαpos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; linarith
      · nlinarith
    have hOz_open : IsOpen Oz := by
      have : Oz = ⋂ q ∈ Q, {b : Fin d → ℝ | dotProduct b q < dotProduct b z} := by ext b; simp [Oz]
      rw [this]
      exact isOpen_biInter_finset fun q _ =>
        isOpen_lt (continuous_dotProduct_left q) (continuous_dotProduct_left z)
    have haOz : a ∈ Oz := ha_Q
    have hpOz : p.1 ∈ Oz := fun q hq => by
      have hqP : q ∈ P := subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)
      rw [hAeq] at hqP
      exact lt_of_le_of_lt (hqP p hpA) hpz
    -- Partition `Oz` into two disjoint open sets: maximizer `= z` vs maximizer `≠ z`
    let Uz : Set (Fin d → ℝ) := {b ∈ Oz | ∀ x ∈ K, dotProduct b x ≤ dotProduct b z}
    let Vz : Set (Fin d → ℝ) := {b ∈ Oz | ∃ w ∈ K, w ≠ z ∧ ∀ x ∈ K, dotProduct b x ≤ dotProduct b w}
    have hUz_open : IsOpen Uz := by
      rw [isOpen_iff_mem_nhds]
      rintro b ⟨hbOz, hbmax⟩
      obtain ⟨_, U, hUopen, hbU, hUprop⟩ := hstep1 b z hzK hbmax hbOz
      exact Filter.mem_of_superset ((hOz_open.inter hUopen).mem_nhds ⟨hbOz, hbU⟩) fun b' hb' =>
        ⟨hb'.1, fun x hxK => by
          by_cases hxz : x = z
          · subst hxz; exact le_rfl
          · exact (hUprop b' hb'.2 x hxK hxz).le⟩
    have hVz_open : IsOpen Vz := by
      rw [isOpen_iff_mem_nhds]
      rintro b ⟨hbOz, w, hwK, hwz, hbmax⟩
      have hstrictQ : ∀ q ∈ Q, dotProduct b q < dotProduct b w := fun q hq =>
        lt_of_lt_of_le (hbOz q hq) (hbmax z hzK)
      obtain ⟨_, U, hUopen, hbU, hUprop⟩ := hstep1 b w hwK hbmax hstrictQ
      exact Filter.mem_of_superset ((hOz_open.inter hUopen).mem_nhds ⟨hbOz, hbU⟩) fun b' hb' =>
        ⟨hb'.1, w, hwK, hwz, fun x hxK => by
          by_cases hxw : x = w
          · subst hxw; exact le_rfl
          · exact (hUprop b' hb'.2 x hxK hxw).le⟩
    have hUV_disj : Disjoint Uz Vz := by
      rw [Set.disjoint_left]
      rintro b ⟨hbOz, hbmax_z⟩ ⟨_, w, hwK, hwz, hbmax_w⟩
      have huniq := (hstep1 b z hzK hbmax_z hbOz).1
      exact hwz (huniq w hwK (le_antisymm (hbmax_z w hwK) (hbmax_w z hzK)))
    have hOz_sub : Oz ⊆ Uz ∪ Vz := by
      intro b hbOz
      obtain ⟨w, hwK, hwmax⟩ := hK.2.1.exists_isMaxOn hK.nonempty
        (dotProduct_linearMap b).continuous_of_finiteDimensional.continuousOn
      by_cases hwz : w = z
      · subst hwz; exact Or.inl ⟨hbOz, fun x hx => isMaxOn_iff.mp hwmax x hx⟩
      · exact Or.inr ⟨hbOz, w, hwK, hwz, fun x hx => isMaxOn_iff.mp hwmax x hx⟩
    have hOz_sub_Uz : Oz ⊆ Uz :=
      hOz_conv.isPreconnected.subset_left_of_subset_union hUz_open hVz_open hUV_disj hOz_sub
        ⟨a, haOz, haOz, ha_max⟩
    have hpUz : p.1 ∈ Uz := hOz_sub_Uz hpOz
    refine ⟨p, hpA, hpUz.2, (hstep1 p.1 z hzK hpUz.2 hpOz).1⟩
  -- Hence `Z` is finite (embeds into `A`)
  have hZ_fin : Z.Finite := by
    choose f hfA hfmax hfuniq using hZ_to_A
    let g : (Fin d → ℝ) → (Fin d → ℝ) × ℝ := fun z =>
      if hz : z ∈ Z then f z hz else (0, 0)
    have hinj : Set.InjOn g Z := by
      intro z₁ hz₁ z₂ hz₂ hEq
      simp only [g, hz₁, hz₂, ↓reduceDIte] at hEq
      have h1 := hfmax z₁ hz₁ z₂ hz₂.1
      have h2 := hfmax z₂ hz₂ z₁ hz₁.1
      rw [hEq] at h1
      exact hfuniq z₂ hz₂ z₁ hz₁.1 (le_antisymm h2 h1)
    have himg : g '' Z ⊆ (A : Set ((Fin d → ℝ) × ℝ)) := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [g, hz, ↓reduceDIte]
      exact Finset.mem_coe.mpr (hfA z hz)
    exact (A.finite_toSet.subset himg).of_finite_image hinj
  -- Step 4: `K = convexHull ℝ (Q ∪ Z_fin)`
  let S : Finset (Fin d → ℝ) := Q ∪ hZ_fin.toFinset
  refine ⟨S, Set.Subset.antisymm ?_ (convexHull_min ?_ hK.1)⟩
  · intro x hxK
    by_contra hxnot
    have hSconv : Convex ℝ (convexHull ℝ (S : Set (Fin d → ℝ))) := convex_convexHull ℝ _
    have hScomp : IsCompact (convexHull ℝ (S : Set (Fin d → ℝ))) :=
      S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu, hfS⟩ := geometric_hahn_banach_point_closed hSconv hScomp.isClosed hxnot
    let a : Fin d → ℝ := fun i => (-f) (Pi.single i 1)
    have ha_eq : ∀ y, dotProduct a y = -f y := fun y => (linearMap_eq_dotProduct (-f).toLinearMap y).symm
    obtain ⟨z, hzK, hzmax⟩ := hK.2.1.exists_isMaxOn hK.nonempty
      (dotProduct_linearMap a).continuous_of_finiteDimensional.continuousOn
    have hzmax' : ∀ y ∈ K, dotProduct a y ≤ dotProduct a z := fun y hy => isMaxOn_iff.mp hzmax y hy
    have hzZ : z ∈ Z := by
      refine ⟨hzK, a, hzmax', fun q hq => ?_⟩
      have hqS : q ∈ convexHull ℝ (S : Set (Fin d → ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hq))
      have h1 : dotProduct a q < dotProduct a x := by
        rw [ha_eq, ha_eq]; linarith [hfS q hqS]
      exact lt_of_lt_of_le h1 (hzmax' x hxK)
    have hzS : z ∈ convexHull ℝ (S : Set (Fin d → ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (hZ_fin.mem_toFinset.mpr hzZ)))
    have hlt : dotProduct a z < dotProduct a x := by
      rw [ha_eq, ha_eq]; linarith [hfS z hzS]
    linarith [hzmax' x hxK]
  · intro y hy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hq | hz
    · exact hQsub hq
    · exact (hZ_fin.mem_toFinset.mp hz).1

/-- Replacing each mark by a vertex of its smallest face preserves cardinality and pairwise
antipodality. -/
theorem exists_vertex_marks {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y) :
    ∃ Q' : Finset (Fin d → ℝ),
      (Q' : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ ∧
      Q'.card = 2 ^ d - 1 ∧
      ∀ x ∈ Q', ∀ y ∈ Q', x ≠ y → AreAntipodal K x y := by
  have _ := hd
  have _ := hK
  have hpick : ∀ q ∈ Q, ∃ v ∈ K.extremePoints ℝ,
      ∀ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ,
        ((∀ z ∈ K, ℓ q ≤ ℓ z) → ℓ v = ℓ q) ∧
        ((∀ z ∈ K, ℓ z ≤ ℓ q) → ℓ v = ℓ q) := by
    intro q hq
    have hqK : q ∈ K := hQsub hq
    rw [← hPoly.convexHull_extremePoints] at hqK
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hqK
    have hex : ∃ i : ι, 0 < w i := by
      by_contra hall; push Not at hall
      have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨z i₀, hz i₀, fun ℓ => ⟨fun hmin => ?_, fun hmax => ?_⟩⟩
    · have hsum_eq : ∑ i, w i * (ℓ (z i) - ℓ q) = 0 := by
        have h1 : ℓ q = ∑ i, w i * ℓ (z i) := by
          rw [← hsum, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        calc ∑ i, w i * (ℓ (z i) - ℓ q)
            = (∑ i, w i * ℓ (z i)) - (∑ i, w i) * ℓ q := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = ℓ q - 1 * ℓ q := by rw [← h1, hw1]
          _ = 0 := by ring
      have hterm0 : w i₀ * (ℓ (z i₀) - ℓ q) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw0 i) (sub_nonneg.mpr (hmin (z i) (extremePoints_subset (hz i))))).mp
          hsum_eq i₀ (Finset.mem_univ i₀)
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · exact absurd h0 hi₀.ne'
      · exact sub_eq_zero.mp h0
    · have hsum_eq : ∑ i, w i * (ℓ q - ℓ (z i)) = 0 := by
        have h1 : ℓ q = ∑ i, w i * ℓ (z i) := by
          rw [← hsum, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        calc ∑ i, w i * (ℓ q - ℓ (z i))
            = (∑ i, w i) * ℓ q - ∑ i, w i * ℓ (z i) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 1 * ℓ q - ℓ q := by rw [← h1, hw1]
          _ = 0 := by ring
      have hterm0 : w i₀ * (ℓ q - ℓ (z i₀)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw0 i) (sub_nonneg.mpr (hmax (z i) (extremePoints_subset (hz i))))).mp
          hsum_eq i₀ (Finset.mem_univ i₀)
      rcases mul_eq_zero.mp hterm0 with h0 | h0
      · exact absurd h0 hi₀.ne'
      · exact (sub_eq_zero.mp h0).symm
  choose v hv_ext hv_prop using hpick
  let Q' : Finset (Fin d → ℝ) := Q.attach.image (fun q => v q.1 q.2)
  have hantip_pair : ∀ (a b : Q), a ≠ b → AreAntipodal K (v a.1 a.2) (v b.1 b.2) := by
    intro a b hab
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have ha_eq := (hv_prop a.1 a.2 ℓ).1 (fun z hz => (hbound z hz).1)
    have hb_eq := (hv_prop b.1 b.2 ℓ).2 (fun z hz => (hbound z hz).2)
    refine ⟨extremePoints_subset (hv_ext a.1 a.2), extremePoints_subset (hv_ext b.1 b.2), ℓ,
      by linarith, fun z hz => ⟨by linarith [(hbound z hz).1], by linarith [(hbound z hz).2]⟩⟩
  have hinj : Set.InjOn (fun q : Q => v q.1 q.2) (Q.attach : Set Q) := by
    intro a _ b _ hEq
    dsimp only at hEq
    by_contra hab
    obtain ⟨_, _, ℓ, hlt, _⟩ := hantip_pair a b hab
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Q', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hv_ext q.1 q.2
  · rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hQcard]
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact hantip_pair a b (fun h => hxy (congr_arg (fun q : Q => v q.1 q.2) h))

/-- An exposed face of `K`: `F = {z ∈ K | u z = max_K u}` for some linear functional `u`. -/
def IsExposedFace {d : ℕ} (K F : Set (Fin d → ℝ)) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧ ∃ (u : (Fin d → ℝ) →ₗ[ℝ] ℝ) (h : ℝ),
    (∀ z ∈ K, u z ≤ h) ∧ F = {z ∈ K | u z = h}

/-- Affine dimension of a set `F ⊆ ℝ^d`. -/
noncomputable def faceDim {d : ℕ} (F : Set (Fin d → ℝ)) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ F)

section CapRatioHelpers

private lemma volume_eq_smul_map_prod {j k d : ℕ}
    (L : ((Fin j → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ s : Set (Fin d → ℝ), MeasurableSet s →
        volume s = c * ((volume : Measure (Fin j → ℝ)).prod (volume : Measure (Fin k → ℝ))) (L ⁻¹' s) := by
  let μ : Measure ((Fin j → ℝ) × (Fin k → ℝ)) := volume.prod volume
  let ν : Measure (Fin d → ℝ) := Measure.map (⇑L) μ
  have : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  let K₀ : TopologicalSpace.PositiveCompacts (Fin d → ℝ) :=
    ⟨⟨unitCube d, (unitCube_isConvexBody d).2.1⟩, (unitCube_isConvexBody d).2.2⟩
  have hv_eq := Measure.addHaarMeasure_unique (volume : Measure (Fin d → ℝ)) K₀
  have hν_eq := Measure.addHaarMeasure_unique ν K₀
  have hν_pos : 0 < ν (K₀ : Set (Fin d → ℝ)) :=
    lt_of_lt_of_le (isOpen_interior.measure_pos ν K₀.interior_nonempty) (measure_mono interior_subset)
  have hν_fin : ν (K₀ : Set (Fin d → ℝ)) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have hv_pos : 0 < volume (K₀ : Set (Fin d → ℝ)) := (unitCube_isConvexBody d).volume_pos
  have hv_fin : volume (K₀ : Set (Fin d → ℝ)) ≠ ⊤ := (unitCube_isConvexBody d).volume_lt_top.ne
  let c : ℝ≥0∞ := volume (K₀ : Set (Fin d → ℝ)) * (ν (K₀ : Set (Fin d → ℝ)))⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero hv_pos.ne' (ENNReal.inv_ne_zero.mpr hν_fin)
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top hv_fin (ENNReal.inv_ne_top.mpr hν_pos.ne')
  refine ⟨c, hc0, hctop, fun s hs => ?_⟩
  have hvol_s : volume s = c * ν s := by
    conv_lhs => rw [hv_eq]
    rw [hν_eq]
    simp only [smul_apply, smul_eq_mul, c, mul_assoc]
    rw [← mul_assoc (ν ↑K₀)⁻¹, ENNReal.inv_mul_cancel hν_pos.ne' hν_fin, one_mul]
  rw [hvol_s, Measure.map_apply L.continuous.measurable hs]

end CapRatioHelpers

/-- **Lemma 8.2 (`\label{counts}`):** Every `j`-face `F` of `K` containing an unmarked vertex
has exactly `2^j - 1` marks (including `F = K`). -/
theorem lemma_counts {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K) {Q : Finset (Fin d → ℝ)}
    (hQvert : (Q : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y)
    (hI : 2 ^ d ≤ illuminationNumber K)
    {F : Set (Fin d → ℝ)} (hF : IsExposedFace K F)
    (hUnmarked : ∃ v ∈ F ∩ K.extremePoints ℝ, v ∉ Q) :
    (Q.filter (fun q => q ∈ F)).card = 2 ^ (faceDim F) - 1 := by
  have hQsub : (Q : Set (Fin d → ℝ)) ⊆ K := hQvert.trans extremePoints_subset
  rcases hF with ⟨hFsub, hFne, u, h, hh, hFeq⟩
  let QF : Finset (Fin d → ℝ) := Q.filter (fun q => q ∈ F)
  let j : ℕ := faceDim F
  have hFconv : Convex ℝ F := by
    rw [hFeq]
    intro x hx y hy α β hα hβ hαβ
    refine ⟨hK.1 hx.1 hy.1 hα hβ hαβ, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]
    calc α * h + β * h = (α + β) * h := by ring
      _ = h := by rw [hαβ, one_mul]
  have hFcomp : IsCompact F := by
    rw [hFeq]
    exact hK.2.1.of_isClosed_subset
      (hK.isClosed.inter (isClosed_eq u.continuous_of_finiteDimensional continuous_const))
      (fun _ hx => hx.1)
  -- Upper bound: `QF.card ≤ 2^j - 1`
  have hQF_antip : ∀ x ∈ QF, ∀ y ∈ QF, x ≠ y → AreAntipodal F x y := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hx'.1 y hy'.1 hxy
    exact ⟨hx'.2, hy'.2, ℓ, hlt, fun z hz => hbound z (hFsub hz)⟩
  have hQF_sub : (QF : Set (Fin d → ℝ)) ⊆ F := fun q hq => (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have hupper_pair := card_le_two_pow_faceDim_of_pairwise_antipodal hFconv hFcomp hFne hQF_sub hQF_antip
  have hQF_lt : QF.card < 2 ^ j := by
    rcases lt_or_eq_of_le hupper_pair.1 with hlt | heq
    · exact hlt
    · exfalso
      have hadd := hupper_pair.2 heq
      obtain ⟨v, ⟨hvF, hvExt⟩, hvnotQ⟩ := hUnmarked
      have h2v : (2 : ℝ) • v ∈ F + (QF : Set (Fin d → ℝ)) := by
        rw [hadd]; exact ⟨v, hvF, rfl⟩
      obtain ⟨z, hzF, q, hqQF, hzq⟩ := Set.mem_add.mp h2v
      have hv_seg : v ∈ openSegment ℝ z q := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        calc (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • q = (1 / 2 : ℝ) • (z + q) := (smul_add _ _ _).symm
          _ = (1 / 2 : ℝ) • ((2 : ℝ) • v) := by rw [hzq]
          _ = v := by rw [smul_smul]; norm_num
      have hvz := hvExt.2 (hFsub hzF) (hFsub (hQF_sub hqQF)) hv_seg
      have hvq : v = q := by
        rw [hvz] at hzq
        have := congr_arg (fun w => w - v) hzq
        simpa [two_smul] using this.symm
      exact hvnotQ (hvq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hqQF)).1)
  have hupper : QF.card ≤ 2 ^ j - 1 := Nat.le_sub_one_of_lt hQF_lt
  -- Lower bound: `2^j - 1 ≤ QF.card`
  apply le_antisymm hupper
  by_cases hu0 : u = 0
  · -- Full face `F = K`
    obtain ⟨z₀, hz₀⟩ := hFne
    have hh0 : h = 0 := by
      rw [hFeq] at hz₀
      have := hz₀.2; rw [hu0] at this; exact this.symm
    have hFK : F = K := by
      rw [hFeq, hu0, hh0]; ext z; simp
    have hj_eq : j = d := by
      dsimp [j, faceDim]
      rw [hFK]
      obtain ⟨p, hp⟩ := hK.2.2
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have htop : vectorSpan ℝ K = ⊤ := by
        rw [eq_top_iff]
        intro v _
        by_cases hv : v = 0
        · rw [hv]; exact Submodule.zero_mem _
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let t := r / (2 * ‖v‖)
          have ht : 0 < t := div_pos hr (by positivity)
          have hmem : p + t • v ∈ K := interior_subset <| hball <| by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
            have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hvpos.ne']
            rw [this]; exact half_lt_self hr
          have hsub : t • v ∈ vectorSpan ℝ K := by
            have := vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
            simpa [vsub_eq_sub] using this
          have := Submodule.smul_mem (vectorSpan ℝ K) t⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
      rw [htop]; simp
    have hQF_eq : QF = Q := by
      ext q; simp only [QF, Finset.mem_filter, hFK, and_iff_left_iff_imp]
      exact fun hq => hQsub hq
    rw [hQF_eq, hQcard, hj_eq]
  -- Proper face `u ≠ 0`
  by_cases hj0 : j = 0
  · rw [hj0]; simp
  have hj_pos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  -- Note `j < d` since `vectorSpan ℝ F ⊆ ker u` and `u ≠ 0`
  have hVF_ker : vectorSpan ℝ F ≤ LinearMap.ker u := by
    obtain ⟨p₀, hp₀⟩ := hFne
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
    rw [hFeq] at hz hp₀
    rw [hz.2, hp₀.2, sub_self]
  have hj_lt_d : j < d := by
    have hker_ne : LinearMap.ker u ≠ ⊤ := fun htop =>
      hu0 (LinearMap.ext fun x => by
        have : x ∈ LinearMap.ker u := by rw [htop]; trivial
        exact this)
    have hker_lt : Module.finrank ℝ (LinearMap.ker u) < d := by
      have := Submodule.finrank_lt hker_ne
      simpa using this
    exact lt_of_le_of_lt (Submodule.finrank_mono hVF_ker) hker_lt
  -- From `cap_inequality` for small `s > 0`, `2^d * vol(C(s/2)) ≤ (1 + QF.card) * vol(C(s))`
  let Qout : Finset (Fin d → ℝ) := Q \ QF
  have hsQ_ex : ∃ sQ : ℝ, 0 < sQ ∧ ∀ q ∈ Qout, sQ ≤ h - u q := by
    by_cases hne : Qout.Nonempty
    · refine ⟨Qout.inf' hne (fun q => h - u q), ?_, fun q hq => Finset.inf'_le _ hq⟩
      rw [Finset.lt_inf'_iff]
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
      have hqnotF : q ∉ F := fun hFmem =>
        (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqQ, hFmem⟩)
      have hle : u q ≤ h := hh q (hQsub hqQ)
      have hne_h : u q ≠ h := fun heq => hqnotF (hFeq.symm ▸ ⟨hQsub hqQ, heq⟩)
      linarith [lt_of_le_of_ne hle hne_h]
    · exact ⟨1, one_pos, fun q hq => (hne ⟨q, hq⟩).elim⟩
  obtain ⟨sQ, hsQ_pos, hsQ_le⟩ := hsQ_ex
  have hcap_small : ∀ s : ℝ, 0 < s → s < sQ →
      ((2 ^ d : ℕ) : ℝ≥0∞) * volume {z ∈ K | h - s / 2 < u z} ≤
      ((1 + QF.card : ℕ) : ℝ≥0∞) * volume {z ∈ K | h - s < u z} := by
    intro s hs hs_lt
    obtain ⟨z₀, hz₀⟩ := hFne
    have hz₀_att : ∃ z ∈ K, u z = h := by rw [hFeq] at hz₀; exact ⟨z₀, hz₀.1, hz₀.2⟩
    have hcap := cap_inequality hd hK hQsub hQcard hAntip hI u hu0 h hh hz₀_att hs
    have hsplit : ∑ q ∈ Q, volume {z ∈ K | h - (s - h + u q) < u z} =
        ((QF.card : ℕ) : ℝ≥0∞) * volume {z ∈ K | h - s < u z} := by
      have hpart : ∑ q ∈ Q, volume {z ∈ K | h - (s - h + u q) < u z} =
          (∑ q ∈ QF, volume {z ∈ K | h - (s - h + u q) < u z}) +
          ∑ q ∈ Qout, volume {z ∈ K | h - (s - h + u q) < u z} := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hpart]
      have hsum_in : ∑ q ∈ QF, volume {z ∈ K | h - (s - h + u q) < u z} =
          ((QF.card : ℕ) : ℝ≥0∞) * volume {z ∈ K | h - s < u z} := by
        have hcongr : ∀ q ∈ QF, volume {z ∈ K | h - (s - h + u q) < u z} =
            volume {z ∈ K | h - s < u z} := fun q hq => by
          have hqF : q ∈ F := (Finset.mem_filter.mp hq).2
          rw [hFeq] at hqF
          rw [hqF.2]; congr 1; ext z; simp [sub_add_cancel]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hsum_out : ∑ q ∈ Qout, volume {z ∈ K | h - (s - h + u q) < u z} = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hle := hsQ_le q hq
        have hempty : {z ∈ K | h - (s - h + u q) < u z} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro hzK; linarith [hh z hzK]
        rw [hempty, measure_empty]
      rw [hsum_in, hsum_out, add_zero]
    rw [hsplit] at hcap
    simpa [Nat.cast_add, add_mul, one_mul] using hcap
  -- Translate so `0` is in the relative interior of `F'`
  obtain ⟨x₀, hx₀F, rF, hrF, hrelint⟩ := exists_relint_point_of_convex hFconv hFne
  have hx₀_h : u x₀ = h := by rw [hFeq] at hx₀F; exact hx₀F.2
  let K' : Set (Fin d → ℝ) := (fun z => z - x₀) '' K
  let F' : Set (Fin d → ℝ) := (fun z => z - x₀) '' F
  have hK'_cb : IsConvexBody K' := by
    refine ⟨hK.1.translate (-x₀) |> fun hc => by
      convert hc using 1; ext z; simp [K', sub_eq_add_neg, add_comm],
      hK.2.1.image (continuous_id.sub continuous_const), ?_⟩
    obtain ⟨p, hp⟩ := hK.2.2
    refine ⟨p - x₀, interior_maximal (Set.image_mono interior_subset)
      ((Homeomorph.subRight x₀).isOpenMap _ isOpen_interior) ⟨p, hp, rfl⟩⟩
  have hK'_poly : IsPolytope K' := by
    obtain ⟨S, hS⟩ := hPoly
    refine ⟨S.image (fun z => z - x₀), ?_⟩
    rw [Finset.coe_image]
    let f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
      { toFun := fun z => z - x₀
        linear := LinearMap.id
        map_vadd' := fun p v => by simp [vadd_eq_add]; abel }
    change (fun z => z - x₀) '' K = convexHull ℝ ((fun z => z - x₀) '' (S : Set (Fin d → ℝ)))
    rw [hS]
    exact f.image_convexHull (S : Set (Fin d → ℝ))
  have hK'_u_le : ∀ z ∈ K', u z ≤ 0 := by
    rintro _ ⟨z, hzK, rfl⟩
    rw [map_sub, hx₀_h]; linarith [hh z hzK]
  have hF'_eq : F' = {z ∈ K' | u z = 0} := by
    ext z
    simp only [F', K', Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hwF, rfl⟩
      rw [hFeq] at hwF
      exact ⟨⟨w, hwF.1, rfl⟩, by rw [map_sub, hwF.2, hx₀_h, sub_self]⟩
    · rintro ⟨⟨w, hwK, rfl⟩, hu0'⟩
      refine ⟨w, hFeq.symm ▸ ⟨hwK, ?_⟩, rfl⟩
      rw [map_sub, hx₀_h] at hu0'; linarith
  have hvol_C_eq : ∀ s : ℝ, volume {z ∈ K | h - s < u z} = volume {z ∈ K' | -s < u z} := by
    intro s
    have himg : (fun z => z - x₀) '' {z ∈ K | h - s < u z} = {z ∈ K' | -s < u z} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, K']
      constructor
      · rintro ⟨w, ⟨hwK, hwgt⟩, rfl⟩
        exact ⟨⟨w, hwK, rfl⟩, by rw [map_sub, hx₀_h]; linarith⟩
      · rintro ⟨⟨w, hwK, rfl⟩, hwgt⟩
        rw [map_sub, hx₀_h] at hwgt
        exact ⟨w, ⟨hwK, by linarith⟩, rfl⟩
    rw [← himg]
    have : (fun z : Fin d → ℝ => z - x₀) = (fun z => z + (-x₀)) := funext fun z => sub_eq_add_neg z x₀
    rw [this, volume_image_add_right]
  -- H-representation of `K'`
  obtain ⟨A, hAeq⟩ := polytope_eq_inter_halfspaces hK'_cb hK'_poly
  have h0F' : (0 : Fin d → ℝ) ∈ F' := ⟨x₀, hx₀F, sub_self x₀⟩
  have h0K' : (0 : Fin d → ℝ) ∈ K' := by rw [hF'_eq] at h0F'; exact h0F'.1
  have hA_nn : ∀ p ∈ A, 0 ≤ p.2 := fun p hp => by
    have := (hAeq.subset h0K') p hp; simpa using this
  let A₀ : Finset ((Fin d → ℝ) × ℝ) := A.filter (fun p => p.2 = 0)
  let Apos : Finset ((Fin d → ℝ) × ℝ) := A.filter (fun p => 0 < p.2)
  have hA_split : ∀ p ∈ A, p ∈ A₀ ∨ p ∈ Apos := fun p hp => by
    rcases eq_or_lt_of_le (hA_nn p hp) with h0 | hpos
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h0.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hpos⟩)
  -- Subspace decomposition `ℝ^d = V ⊕ W` where `V = vectorSpan ℝ F` (`finrank = j`)
  let V : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ F
  have hV_rel : ∀ v ∈ V, ‖v‖ < rF → v ∈ F' := fun v hv hvn =>
    ⟨x₀ + v, hrelint v hv hvn, by abel⟩
  have hF'_sub_V : F' ⊆ (V : Set (Fin d → ℝ)) := by
    rintro _ ⟨w, hwF, rfl⟩
    simpa [V, vsub_eq_sub] using vsub_mem_vectorSpan ℝ hwF hx₀F
  -- Every `p ∈ A₀` vanishes identically on `V`
  have hA₀_zero_V : ∀ p ∈ A₀, ∀ v ∈ V, dotProduct p.1 v = 0 := by
    intro p hp v hv
    have hpA : p ∈ A := (Finset.mem_filter.mp hp).1
    have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp).2
    by_cases hv0 : v = 0
    · rw [hv0, dotProduct_zero]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t := rF / (2 * ‖v‖)
      have ht : 0 < t := div_pos hrF (by positivity)
      have htnorm : ‖t • v‖ < rF := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        have : t * ‖v‖ = rF / 2 := by dsimp [t]; field_simp [hvpos.ne']
        rw [this]; exact half_lt_self hrF
      have hp1 : t • v ∈ K' := by
        have := hV_rel (t • v) (Submodule.smul_mem V t hv) htnorm
        rw [hF'_eq] at this; exact this.1
      have hm1 : (-t) • v ∈ K' := by
        have hmnorm : ‖(-t) • v‖ < rF := by simpa [norm_smul] using htnorm
        have := hV_rel ((-t) • v) (Submodule.smul_mem V (-t) hv) hmnorm
        rw [hF'_eq] at this; exact this.1
      have h1 := (hAeq.subset hp1) p hpA
      have h2 := (hAeq.subset hm1) p hpA
      rw [hp2, dotProduct_smul, smul_eq_mul] at h1 h2
      have h1' : dotProduct p.1 v ≤ 0 := nonpos_of_mul_nonpos_right h1 ht
      have h2' : 0 ≤ dotProduct p.1 v := by nlinarith
      linarith
  -- Complementary subspace `W` of `V` with `finrank W = d - j`
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hW_dim : Module.finrank ℝ W = d - j := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVW
    simp only [Module.finrank_pi, Fintype.card_fin] at hsum
    have hj_eq : Module.finrank ℝ V = j := rfl
    omega
  let eV : (Fin j → ℝ) ≃ₗ[ℝ] V := LinearEquiv.ofFinrankEq (Fin j → ℝ) V (by rw [Module.finrank_fin_fun]; rfl)
  let eW : (Fin (d - j) → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq (Fin (d - j) → ℝ) W (by simp [hW_dim])
  let eSum : (V × W) ≃ₗ[ℝ] (Fin d → ℝ) := Submodule.prodEquivOfIsCompl V W hVW
  let Llin : ((Fin j → ℝ) × (Fin (d - j) → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (eV.prodCongr eW).trans eSum
  let L : ((Fin j → ℝ) × (Fin (d - j) → ℝ)) ≃L[ℝ] (Fin d → ℝ) := Llin.toContinuousLinearEquiv
  have hL_apply : ∀ (x : Fin j → ℝ) (y : Fin (d - j) → ℝ),
      L (x, y) = (eV x : Fin d → ℝ) + (eW y : Fin d → ℝ) := fun x y => rfl
  -- Cone `C_W = {y ∈ Fin (d - j) → ℝ | u (eW y) ≤ 0 ∧ ∀ p ∈ A₀, dotProduct p.1 (eW y) ≤ 0}`
  let CW : Set (Fin (d - j) → ℝ) :=
    {y | u (eW y : Fin d → ℝ) ≤ 0 ∧ ∀ p ∈ A₀, dotProduct p.1 (eW y : Fin d → ℝ) ≤ 0}
  have hCW_zero : ∀ y ∈ CW, u (eW y : Fin d → ℝ) = 0 → y = 0 := by
    intro y hy huy0
    let w : Fin d → ℝ := (eW y : Fin d → ℝ)
    -- Small positive `t` puts `t • w ∈ K'`
    have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ p ∈ Apos, t * dotProduct p.1 w ≤ p.2 := by
      by_cases hne : Apos.Nonempty
      · let M : ℝ := 1 + Apos.sup' hne (fun p => |dotProduct p.1 w|)
        have hM : 0 < M := by
          obtain ⟨p₀, hp₀⟩ := hne
          have := (abs_nonneg _).trans (Finset.le_sup' (fun p => |dotProduct p.1 w|) hp₀)
          linarith
        let m : ℝ := Apos.inf' hne (fun p => p.2)
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp => (Finset.mem_filter.mp hp).2
        refine ⟨m / M, div_pos hm hM, fun p hp => ?_⟩
        have h1 : dotProduct p.1 w ≤ M := by
          have := (le_abs_self _).trans (Finset.le_sup' (fun p => |dotProduct p.1 w|) hp)
          dsimp [M]; linarith
        have h2 : m ≤ p.2 := Finset.inf'_le (fun p => p.2) hp
        calc (m / M) * dotProduct p.1 w ≤ (m / M) * M :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hm.le hM.le)
          _ = m := div_mul_cancel₀ m hM.ne'
          _ ≤ p.2 := h2
      · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨t, ht, htbound⟩ := hex_t
    have htw_K' : t • w ∈ K' := by
      rw [hAeq]
      intro p hpA
      rcases hA_split p hpA with hp0 | hppos
      · have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp0).2
        rw [hp2, dotProduct_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le (hy.2 p hp0)
      · rw [dotProduct_smul, smul_eq_mul]
        exact htbound p hppos
    have htw_F' : t • w ∈ F' := hF'_eq.symm ▸ ⟨htw_K', by rw [map_smul, smul_eq_mul, huy0, mul_zero]⟩
    have htw_V : t • w ∈ V := hF'_sub_V htw_F'
    have htw_W : t • w ∈ W := Submodule.smul_mem W t (eW y).2
    have htw0 : t • w = 0 := by
      have hinf : V ⊓ W = ⊥ := hVW.inf_eq_bot
      have : t • w ∈ V ⊓ W := ⟨htw_V, htw_W⟩
      rwa [hinf, Submodule.mem_bot] at this
    rcases smul_eq_zero.mp htw0 with ht0 | hw0
    · exact absurd ht0 ht.ne'
    · exact eW.injective (Subtype.ext (by simpa [w] using hw0))
  -- Uniform lower bound `-u (eW y) ≥ c₀ * ‖eW y‖` on `CW`
  have hc₀_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y ∈ CW, c₀ * ‖(eW y : Fin d → ℝ)‖ ≤ -u (eW y : Fin d → ℝ) := by
    let S_W : Set (Fin (d - j) → ℝ) := CW ∩ Metric.sphere 0 1
    have hCW_closed : IsClosed CW := by
      have h1 : IsClosed {y : Fin (d - j) → ℝ | u (eW y : Fin d → ℝ) ≤ 0} :=
        isClosed_le (u.continuous_of_finiteDimensional.comp
          (continuous_subtypeVal.comp eW.toLinearMap.continuous_of_finiteDimensional)) continuous_const
      have h2 : IsClosed (⋂ p ∈ A₀, {y : Fin (d - j) → ℝ | dotProduct p.1 (eW y : Fin d → ℝ) ≤ 0}) :=
        isClosed_biInter fun p _ =>
          isClosed_le ((dotProduct_linearMap p.1).continuous_of_finiteDimensional.comp
            (continuous_subtypeVal.comp eW.toLinearMap.continuous_of_finiteDimensional)) continuous_const
      have heq : CW = {y | u (eW y : Fin d → ℝ) ≤ 0} ∩
          ⋂ p ∈ A₀, {y | dotProduct p.1 (eW y : Fin d → ℝ) ≤ 0} := by ext y; simp [CW]
      rw [heq]; exact h1.inter h2
    have hSW_comp : IsCompact S_W := (isCompact_sphere 0 1).inter_left hCW_closed
    by_cases hSW_ne : S_W.Nonempty
    · have hcont_u : Continuous (fun y : Fin (d - j) → ℝ => -u (eW y : Fin d → ℝ)) :=
        (u.continuous_of_finiteDimensional.comp
          (continuous_subtypeVal.comp eW.toLinearMap.continuous_of_finiteDimensional)).neg
      obtain ⟨y₁, hy₁, hmin_u⟩ := hSW_comp.exists_isMinOn hSW_ne hcont_u.continuousOn
      have hm_pos : 0 < -u (eW y₁ : Fin d → ℝ) := by
        have hle : u (eW y₁ : Fin d → ℝ) ≤ 0 := hy₁.1.1
        have hne : u (eW y₁ : Fin d → ℝ) ≠ 0 := fun h0 => by
          have hy10 := hCW_zero y₁ hy₁.1 h0
          have hnorm1 : ‖y₁‖ = 1 := by simpa [Metric.mem_sphere] using hy₁.2
          rw [hy10, norm_zero] at hnorm1; norm_num at hnorm1
        linarith [lt_of_le_of_ne hle hne]
      have hcont_n : Continuous (fun y : Fin (d - j) → ℝ => ‖(eW y : Fin d → ℝ)‖) :=
        continuous_norm.comp (continuous_subtypeVal.comp eW.toLinearMap.continuous_of_finiteDimensional)
      obtain ⟨y₂, hy₂, hmax_n⟩ := hSW_comp.exists_isMaxOn hSW_ne hcont_n.continuousOn
      let M_W : ℝ := ‖(eW y₂ : Fin d → ℝ)‖ + 1
      have hMW_pos : 0 < M_W := by dsimp [M_W]; positivity
      let c₀ : ℝ := (-u (eW y₁ : Fin d → ℝ)) / M_W
      refine ⟨c₀, div_pos hm_pos hMW_pos, fun y hy => ?_⟩
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let y' : Fin (d - j) → ℝ := ‖y‖⁻¹ • y
        have hy'_SW : y' ∈ S_W := by
          refine ⟨⟨?_, fun p hp => ?_⟩, ?_⟩
          · simp only [y', map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hyn.le) hy.1
          · simp only [y', map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hyn.le) (hy.2 p hp)
          · simp [y', norm_smul, inv_mul_cancel₀ hyn.ne']
        have h1 : -u (eW y₁ : Fin d → ℝ) ≤ -u (eW y' : Fin d → ℝ) := isMinOn_iff.mp hmin_u y' hy'_SW
        have h2 : ‖(eW y' : Fin d → ℝ)‖ ≤ M_W := by
          have := isMaxOn_iff.mp hmax_n y' hy'_SW; dsimp [M_W]; linarith
        have h3 : c₀ * ‖(eW y' : Fin d → ℝ)‖ ≤ -u (eW y' : Fin d → ℝ) := by
          calc c₀ * ‖(eW y' : Fin d → ℝ)‖ ≤ c₀ * M_W :=
                mul_le_mul_of_nonneg_left h2 (div_nonneg hm_pos.le hMW_pos.le)
            _ = -u (eW y₁ : Fin d → ℝ) := div_mul_cancel₀ _ hMW_pos.ne'
            _ ≤ -u (eW y' : Fin d → ℝ) := h1
        have hscale := mul_le_mul_of_nonneg_left h3 hyn.le
        have hL_eq : ‖y‖ * (c₀ * ‖(eW y' : Fin d → ℝ)‖) = c₀ * ‖(eW y : Fin d → ℝ)‖ := by
          simp only [y', map_smul, Submodule.coe_smul_of_tower, norm_smul, norm_inv, norm_norm]
          have : ‖y‖ * (c₀ * (‖y‖⁻¹ * ‖(eW y : Fin d → ℝ)‖)) =
              (‖y‖ * ‖y‖⁻¹) * (c₀ * ‖(eW y : Fin d → ℝ)‖) := by ring
          rw [this, mul_inv_cancel₀ hyn.ne', one_mul]
        have hR_eq : ‖y‖ * (-u (eW y' : Fin d → ℝ)) = -u (eW y : Fin d → ℝ) := by
          simp only [y', map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]
          have : ‖y‖ * -(‖y‖⁻¹ * u (eW y : Fin d → ℝ)) = -(‖y‖ * ‖y‖⁻¹) * u (eW y : Fin d → ℝ) := by ring
          rw [this, mul_inv_cancel₀ hyn.ne']; ring
        linarith
    · -- `S_W = ∅`, so `CW = {0}`
      refine ⟨1, one_pos, fun y hy => ?_⟩
      by_cases hy0 : y = 0
      · simp [hy0]
      · exfalso
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        refine hSW_ne ⟨‖y‖⁻¹ • y, ⟨?_, fun p hp => ?_⟩, ?_⟩
        · simp only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hyn.le) hy.1
        · simp only [map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hyn.le) (hy.2 p hp)
        · simp [norm_smul, inv_mul_cancel₀ hyn.ne']
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := hc₀_ex
  -- Coordinate slices `F_coord ⊆ Fin j → ℝ` and cone slices `Y(s) ⊆ Fin (d - j) → ℝ`
  let F_coord : Set (Fin j → ℝ) := {x | (eV x : Fin d → ℝ) ∈ F'}
  let Y (s : ℝ) : Set (Fin (d - j) → ℝ) := {y ∈ CW | -s < u (eW y : Fin d → ℝ)}
  have hY_scale : ∀ s : ℝ, Y (s / 2) = (1 / 2 : ℝ) • Y s := by
    intro s
    ext y
    simp only [Y, CW, Set.mem_ofPred_eq, Set.mem_smul_set]
    constructor
    · rintro ⟨⟨hu_le, hA0⟩, hu_gt⟩
      refine ⟨(2 : ℝ) • y, ⟨⟨?_, fun p hp => ?_⟩, ?_⟩, by rw [smul_smul]; norm_num⟩
      · simp only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]; linarith
      · simp only [map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
        linarith [hA0 p hp]
      · simp only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]; linarith
    · rintro ⟨y', ⟨⟨hu_le, hA0⟩, hu_gt⟩, rfl⟩
      refine ⟨⟨?_, fun p hp => ?_⟩, ?_⟩
      · simp only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]; linarith
      · simp only [map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
        linarith [hA0 p hp]
      · simp only [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul]; linarith
  -- `0 < volume F_coord < ⊤`
  have hF_coord_pos : 0 < volume F_coord := by
    have hcont : Continuous (fun x : Fin j → ℝ => (eV x : Fin d → ℝ)) :=
      continuous_subtypeVal.comp eV.toLinearMap.continuous_of_finiteDimensional
    have hopen : IsOpen ((fun x : Fin j → ℝ => (eV x : Fin d → ℝ)) ⁻¹' Metric.ball 0 rF) :=
      Metric.isOpen_ball.preimage hcont
    have h0 : (0 : Fin j → ℝ) ∈ (fun x : Fin j → ℝ => (eV x : Fin d → ℝ)) ⁻¹' Metric.ball 0 rF := by
      simp [Metric.mem_ball_self hrF]
    have hsub : (fun x : Fin j → ℝ => (eV x : Fin d → ℝ)) ⁻¹' Metric.ball 0 rF ⊆ F_coord := fun x hx =>
      hV_rel (eV x : Fin d → ℝ) (eV x).2 (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, h0⟩) (measure_mono hsub)
  have hF_coord_fin : volume F_coord ≠ ⊤ := by
    have hF'_comp : IsCompact F' := hFcomp.image (continuous_id.sub continuous_const)
    have hclosed_V : IsClosed (V : Set (Fin d → ℝ)) := V.isClosed_of_finiteDimensional
    have hcomp_V : IsCompact ((Subtype.val : V → Fin d → ℝ) ⁻¹' F') :=
      (Topology.IsClosedEmbedding.subtypeVal hclosed_V).isCompact_preimage hF'_comp
    have heq : F_coord = eV.symm '' ((Subtype.val : V → Fin d → ℝ) ⁻¹' F') := by
      ext x; simp only [F_coord, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hx; exact ⟨eV x, hx, eV.symm_apply_apply x⟩
      · rintro ⟨v, hv, rfl⟩; simpa using hv
    rw [heq]
    exact (hcomp_V.image eV.symm.toLinearMap.continuous_of_finiteDimensional).measure_lt_top.ne
  -- Product Haar scalar factor for `L`
  obtain ⟨cL, hcL0, hcLtop, hLvol⟩ := volume_eq_smul_map_prod L
  -- Sandwich inequality for every `ε ∈ (0, 1)`
  have heps_ineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ((1 - ε) ^ j * (2 : ℝ) ^ j) ≤ (1 + ε) ^ j * ((1 + QF.card : ℕ) : ℝ) := by
    intro ε hε0 hε1
    -- Choose `s ∈ (0, sQ)` small enough that `∀ p ∈ Apos, ∀ y ∈ Y s, |dotProduct p.1 (eW y)| ≤ ε * p.2`
    have hs_ex : ∃ s : ℝ, 0 < s ∧ s < sQ ∧
        ∀ p ∈ Apos, ∀ y ∈ Y s, |dotProduct p.1 (eW y : Fin d → ℝ)| ≤ ε * p.2 := by
      by_cases hne : Apos.Nonempty
      · let M : ℝ := 1 + Apos.sup' hne (fun p => (d : ℝ) * ‖p.1‖ / c₀)
        have hM : 0 < M := by
          obtain ⟨p₀, hp₀⟩ := hne
          have h0 : 0 ≤ (d : ℝ) * ‖p₀.1‖ / c₀ := by positivity
          have := h0.trans (Finset.le_sup' (fun p => (d : ℝ) * ‖p.1‖ / c₀) hp₀)
          linarith
        let m : ℝ := Apos.inf' hne (fun p => p.2)
        have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp => (Finset.mem_filter.mp hp).2
        let s : ℝ := min (sQ / 2) (ε * m / M)
        refine ⟨s, lt_min (half_pos hsQ_pos) (div_pos (mul_pos hε0 hm) hM),
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hsQ_pos), fun p hp y hy => ?_⟩
        have hnorm_y : ‖(eW y : Fin d → ℝ)‖ ≤ s / c₀ := by
          have h1 := hc₀_bound y hy.1
          rw [le_div_iff₀' hc₀_pos]; linarith [hy.2]
        have hMp : (d : ℝ) * ‖p.1‖ / c₀ ≤ M := by
          have := Finset.le_sup' (fun p => (d : ℝ) * ‖p.1‖ / c₀) hp
          dsimp [M]; linarith
        have hmp : m ≤ p.2 := Finset.inf'_le (fun p => p.2) hp
        calc |dotProduct p.1 (eW y : Fin d → ℝ)|
            ≤ (d : ℝ) * ‖p.1‖ * ‖(eW y : Fin d → ℝ)‖ := abs_dotProduct_le _ _
          _ ≤ (d : ℝ) * ‖p.1‖ * (s / c₀) := mul_le_mul_of_nonneg_left hnorm_y (by positivity)
          _ = ((d : ℝ) * ‖p.1‖ / c₀) * s := by ring
          _ ≤ M * s := mul_le_mul_of_nonneg_right hMp (by positivity)
          _ ≤ M * (ε * m / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
          _ = ε * m := mul_div_cancel₀ _ hM.ne'
          _ ≤ ε * p.2 := mul_le_mul_of_nonneg_left hmp hε0.le
      · refine ⟨sQ / 2, half_pos hsQ_pos, half_lt_self hsQ_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨s, hs0, hs_lt, hs_bound⟩ := hs_ex
    -- Sandwich inclusions on `L ⁻¹' {z ∈ K' | -r < u z}`
    have hlower_inc : ((1 - ε) • F_coord) ×ˢ Y (s / 2) ⊆ L ⁻¹' {z ∈ K' | -(s / 2) < u z} := by
      rintro ⟨x, y⟩ ⟨⟨f, hf, rfl⟩, hy⟩
      rw [Set.mem_preimage, Set.mem_ofPred_eq, hL_apply]
      have hfK' : (eV f : Fin d → ℝ) ∈ K' := by
        change (eV f : Fin d → ℝ) ∈ F' at hf
        rw [hF'_eq] at hf; exact hf.1
      have hfu : u (eV ((1 - ε) • f) : Fin d → ℝ) = 0 := by
        have : (eV ((1 - ε) • f) : Fin d → ℝ) ∈ V := (eV _).2
        exact hVF_ker this
      refine ⟨?_, ?_⟩
      · rw [hAeq]
        intro p hpA
        rcases hA_split p hpA with hp0 | hppos
        · have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp0).2
          rw [dotProduct_add, hA₀_zero_V p hp0 _ (eV _).2, zero_add, hp2]
          exact hy.1.2 p hp0
        · rw [dotProduct_add, map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul]
          have h1 : dotProduct p.1 (eV f : Fin d → ℝ) ≤ p.2 := (hAeq.subset hfK') p hpA
          have hyYs : y ∈ Y s := ⟨hy.1, by linarith [hy.2]⟩
          have h2 : dotProduct p.1 (eW y : Fin d → ℝ) ≤ ε * p.2 :=
            (le_abs_self _).trans (hs_bound p hppos y hyYs)
          nlinarith
      · rw [map_add, hfu, zero_add]; exact hy.2
    have hupper_inc : L ⁻¹' {z ∈ K' | -s < u z} ⊆ ((1 + ε) • F_coord) ×ˢ Y s := by
      rintro ⟨x, y⟩ hxy
      rw [Set.mem_preimage, Set.mem_ofPred_eq, hL_apply] at hxy
      rcases hxy with ⟨hK'mem, hugt⟩
      have hxu : u (eV x : Fin d → ℝ) = 0 := hVF_ker (eV x).2
      have hy_in_Y : y ∈ Y s := by
        refine ⟨⟨?_, fun p hp0 => ?_⟩, ?_⟩
        · have := hK'_u_le _ hK'mem; rw [map_add, hxu, zero_add] at this; exact this
        · have hpA := (Finset.mem_filter.mp hp0).1
          have hp2 := (Finset.mem_filter.mp hp0).2
          have := (hAeq.subset hK'mem) p hpA
          rw [dotProduct_add, hA₀_zero_V p hp0 _ (eV x).2, zero_add, hp2] at this
          exact this
        · rwa [map_add, hxu, zero_add] at hugt
      refine ⟨?_, hy_in_Y⟩
      refine ⟨(1 + ε)⁻¹ • x, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
      show (eV ((1 + ε)⁻¹ • x) : Fin d → ℝ) ∈ F'
      rw [hF'_eq]
      refine ⟨?_, by rw [map_smul, Submodule.coe_smul_of_tower, map_smul, hxu, smul_zero]⟩
      rw [hAeq]
      intro p hpA
      rcases hA_split p hpA with hp0 | hppos
      · have hp2 := (Finset.mem_filter.mp hp0).2
        rw [hA₀_zero_V p hp0 _ (eV _).2, hp2]
      · rw [map_smul, Submodule.coe_smul_of_tower, dotProduct_smul, smul_eq_mul,
          inv_mul_le_iff₀ (by linarith)]
        have h1 : dotProduct p.1 ((eV x : Fin d → ℝ) + (eW y : Fin d → ℝ)) ≤ p.2 :=
          (hAeq.subset hK'mem) p hpA
        rw [dotProduct_add] at h1
        have h2 : -(ε * p.2) ≤ dotProduct p.1 (eW y : Fin d → ℝ) :=
          (abs_le.mp (hs_bound p hppos y hy_in_Y)).1
        linarith
    -- Check `0 < volume (Y s) < ⊤`
    have hC'_pos : 0 < volume {z ∈ K' | -s < u z} := by
      obtain ⟨p₀, hp₀⟩ := hK'_cb.2.2
      let t := min (1 / 2 : ℝ) (s / (2 * (|u p₀| + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hs0 (by positivity))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_int : t • p₀ ∈ interior K' := by
        have hseg : t • p₀ ∈ openSegment ℝ p₀ 0 := ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, by simp⟩
        exact hK'_cb.1.openSegment_interior_closure_subset_interior hp₀ (subset_closure h0K') hseg
      have ht_gt : -s < u (t • p₀) := by
        rw [map_smul, smul_eq_mul]
        have h1 : t * |u p₀| < s / 2 := by
          calc t * |u p₀| ≤ (s / (2 * (|u p₀| + 1))) * |u p₀| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ < (s / (2 * (|u p₀| + 1))) * (|u p₀| + 1) := by gcongr; linarith
            _ = s / 2 := by field_simp [show |u p₀| + 1 ≠ 0 by positivity]
        linarith [neg_abs_le (u p₀), mul_le_mul_of_nonneg_left (neg_abs_le (u p₀)) ht0.le]
      have hopen : IsOpen (interior K' ∩ {z | -s < u z}) :=
        isOpen_interior.inter (isOpen_lt continuous_const u.continuous_of_finiteDimensional)
      exact lt_of_lt_of_le (hopen.measure_pos volume ⟨t • p₀, ht_int, ht_gt⟩)
        (measure_mono fun z hz => ⟨interior_subset hz.1, hz.2⟩)
    have hCs_meas : MeasurableSet {z ∈ K' | -s < u z} :=
      hK'_cb.isClosed.measurableSet.inter
        (isOpen_lt continuous_const u.continuous_of_finiteDimensional).measurableSet
    have hCs2_meas : MeasurableSet {z ∈ K' | -(s / 2) < u z} :=
      hK'_cb.isClosed.measurableSet.inter
        (isOpen_lt continuous_const u.continuous_of_finiteDimensional).measurableSet
    have hYs_fin : volume (Y s) ≠ ⊤ := by
      have hsub_ball : Y s ⊆ (fun y => (eW y : Fin d → ℝ)) ⁻¹' Metric.closedBall 0 (s / c₀) := by
        intro y hy
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hc₀_pos]
        linarith [hc₀_bound y hy.1, hy.2]
      have hclosed_W : IsClosed (W : Set (Fin d → ℝ)) := W.isClosed_of_finiteDimensional
      have hcomp_W : IsCompact ((Subtype.val : W → Fin d → ℝ) ⁻¹' Metric.closedBall 0 (s / c₀)) :=
        (Topology.IsClosedEmbedding.subtypeVal hclosed_W).isCompact_preimage (isCompact_closedBall 0 (s / c₀))
      have heq_pre : (fun y : Fin (d - j) → ℝ => (eW y : Fin d → ℝ)) ⁻¹' Metric.closedBall 0 (s / c₀) =
          eW.symm '' ((Subtype.val : W → Fin d → ℝ) ⁻¹' Metric.closedBall 0 (s / c₀)) := by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hy; exact ⟨eW y, hy, eW.symm_apply_apply y⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [heq_pre] at hsub_ball
      exact ne_of_lt ((measure_mono hsub_ball).trans_lt
        (hcomp_W.image eW.symm.toLinearMap.continuous_of_finiteDimensional).measure_lt_top)
    -- Apply `hcap_small`, `hLvol`, `Measure.prod_prod`, and `Measure.addHaar_smul`
    have hineq_enn : ((2 ^ d : ℕ) : ℝ≥0∞) * volume {z ∈ K' | -(s / 2) < u z} ≤
        ((1 + QF.card : ℕ) : ℝ≥0∞) * volume {z ∈ K' | -s < u z} := by
      rw [← hvol_C_eq (s / 2), ← hvol_C_eq s]
      exact hcap_small s hs0 hs_lt
    rw [hLvol _ hCs2_meas, hLvol _ hCs_meas] at hineq_enn
    have hprod_lo : volume ((1 - ε) • F_coord) * volume (Y (s / 2)) ≤
        (volume.prod volume) (L ⁻¹' {z ∈ K' | -(s / 2) < u z}) := by
      rw [← Measure.prod_prod]; exact measure_mono hlower_inc
    have hprod_hi : (volume.prod volume) (L ⁻¹' {z ∈ K' | -s < u z}) ≤
        volume ((1 + ε) • F_coord) * volume (Y s) := by
      rw [← Measure.prod_prod]; exact measure_mono hupper_inc
    have hYs_pos : volume (Y s) ≠ 0 := by
      intro h0
      rw [hLvol _ hCs_meas] at hC'_pos
      rw [h0, mul_zero] at hprod_hi
      have hpre0 : (volume.prod volume) (L ⁻¹' {z ∈ K' | -s < u z}) = 0 :=
        le_antisymm hprod_hi bot_le
      rw [hpre0, mul_zero] at hC'_pos
      exact lt_irrefl _ hC'_pos
    have hchain : ((2 ^ d : ℕ) : ℝ≥0∞) * (volume ((1 - ε) • F_coord) * volume (Y (s / 2))) ≤
        ((1 + QF.card : ℕ) : ℝ≥0∞) * (volume ((1 + ε) • F_coord) * volume (Y s)) := by
      have h1 : cL * (((2 ^ d : ℕ) : ℝ≥0∞) * (volume ((1 - ε) • F_coord) * volume (Y (s / 2)))) ≤
          cL * (((1 + QF.card : ℕ) : ℝ≥0∞) * (volume ((1 + ε) • F_coord) * volume (Y s))) := by
        calc cL * (((2 ^ d : ℕ) : ℝ≥0∞) * (volume ((1 - ε) • F_coord) * volume (Y (s / 2))))
            = ((2 ^ d : ℕ) : ℝ≥0∞) * (cL * (volume ((1 - ε) • F_coord) * volume (Y (s / 2)))) := by ring
          _ ≤ ((2 ^ d : ℕ) : ℝ≥0∞) * (cL * (volume.prod volume) (L ⁻¹' {z ∈ K' | -(s / 2) < u z})) :=
              mul_le_mul_right (mul_le_mul_right hprod_lo cL) _
          _ ≤ ((1 + QF.card : ℕ) : ℝ≥0∞) * (cL * (volume.prod volume) (L ⁻¹' {z ∈ K' | -s < u z})) :=
              hineq_enn
          _ ≤ ((1 + QF.card : ℕ) : ℝ≥0∞) * (cL * (volume ((1 + ε) • F_coord) * volume (Y s))) :=
              mul_le_mul_right (mul_le_mul_right hprod_hi cL) _
          _ = cL * (((1 + QF.card : ℕ) : ℝ≥0∞) * (volume ((1 + ε) • F_coord) * volume (Y s))) := by ring
      exact (ENNReal.mul_le_mul_iff_right hcL0 hcLtop).mp h1
    -- Expand `addHaar_smul` on `F_coord` and `Y (s / 2) = (1 / 2) • Y s`
    rw [hY_scale s, Measure.addHaar_smul, Measure.addHaar_smul, Measure.addHaar_smul] at hchain
    simp only [Module.finrank_pi, Fintype.card_fin,
      abs_of_pos (pow_pos (sub_pos.mpr hε1) j),
      abs_of_pos (pow_pos (by linarith : (0 : ℝ) < 1 + ε) j),
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d - j))] at hchain
    -- Factor out `volume F_coord * volume (Y s)` (nonzero and finite!)
    have hFY0 : volume F_coord * volume (Y s) ≠ 0 := mul_ne_zero hF_coord_pos.ne' hYs_pos
    have hFYtop : volume F_coord * volume (Y s) ≠ ⊤ := ENNReal.mul_ne_top hF_coord_fin hYs_fin
    have hcoef_enn : ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε) ^ j) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - j)) ≤
        ((1 + QF.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 + ε) ^ j) := by
      have hre : (((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - ε) ^ j) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - j))) * (volume F_coord * volume (Y s)) ≤
          (((1 + QF.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 + ε) ^ j)) *
          (volume F_coord * volume (Y s)) := by
        calc _ = ((2 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((1 - ε) ^ j) * volume F_coord *
              (ENNReal.ofReal ((1 / 2 : ℝ) ^ (d - j)) * volume (Y s))) := by ring
          _ ≤ ((1 + QF.card : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((1 + ε) ^ j) * volume F_coord *
              volume (Y s)) := hchain
          _ = _ := by ring
      exact (ENNReal.mul_le_mul_iff_left hFY0 hFYtop).mp hre
    have hreal := ENNReal.toReal_mono (by finiteness) hcoef_enn
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg (sub_pos.mpr hε1).le j),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) j),
      ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (d - j))] at hreal
    have hpow_simp : ((2 ^ d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d - j) = (2 : ℝ) ^ j := by
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ j * (2 : ℝ) ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_lt_d.le]
      rw [h2d]
      field_simp
    calc (1 - ε) ^ j * (2 : ℝ) ^ j
        = ((2 ^ d : ℕ) : ℝ) * (1 - ε) ^ j * (1 / 2 : ℝ) ^ (d - j) := by
          rw [← hpow_simp]; ring
      _ ≤ ((1 + QF.card : ℕ) : ℝ) * (1 + ε) ^ j := hreal
      _ = (1 + ε) ^ j * ((1 + QF.card : ℕ) : ℝ) := by ring
  -- Let `ε → 0⁺` via `ε_n = 1 / (n + 2)`
  have hlim_le : (2 : ℝ) ^ j ≤ ((1 + QF.card : ℕ) : ℝ) := by
    let fL (n : ℕ) : ℝ := (1 - 1 / ((n : ℝ) + 2)) ^ j * (2 : ℝ) ^ j
    let fR (n : ℕ) : ℝ := (1 + 1 / ((n : ℝ) + 2)) ^ j * ((1 + QF.card : ℕ) : ℝ)
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hL : Filter.Tendsto fL Filter.atTop (nhds ((2 : ℝ) ^ j)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow j
      have h2 := h1.mul (tendsto_const_nhds (x := (2 : ℝ) ^ j))
      simpa [fL] using h2
    have hR : Filter.Tendsto fR Filter.atTop (nhds ((1 + QF.card : ℕ) : ℝ)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow j
      have h2 := h1.mul (tendsto_const_nhds (x := ((1 + QF.card : ℕ) : ℝ)))
      simpa [fR] using h2
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n =>
      heps_ineq (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith))
  have hnat_le : 2 ^ j ≤ 1 + QF.card := by
    have : ((2 ^ j : ℕ) : ℝ) ≤ ((1 + QF.card : ℕ) : ℝ) := by simpa using hlim_le
    exact_mod_cast this
  omega

end HadwigerNoTriple.Antipodal1
