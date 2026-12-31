-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import HadwigerNoTriple.Comb
public import HadwigerNoTriple.MeasurePass
public import HadwigerNoTriple.FiniteCount
public import HadwigerNoTriple.Isolated

/-!
# Section 15: Uniform Gap Independent of Measure (Theorems 1.6, 1.1, and Corollary 1.2)

Proves Section 15 of version 2 of the paper in convex-position generality (as noted in Lemma `N-reduction`,
the proof uses extremality only to separate each label from the convex hull of the other labels
and for noncollinearity of three labels — all of which hold whenever every point of `S` is an
extreme point of `convexHull ℝ S`!).

This simultaneously closes:
- **Theorem 1.6** (`\label{measure}`),
- **Theorem 1.1** (`\label{main}`, via normalized Lebesgue measure + `Isolated.theorem_1_5_proof`),
- **Corollary 1.2** (`\label{cor:polytopes}`).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.UniformGap

section Helpers

/-- Convex position is inherited by subsets. -/
private theorem convPos_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Finset E} (hTS : T ⊆ S)
    (hConvPos : (S : Set E) ⊆ (convexHull ℝ (S : Set E)).extremePoints ℝ) :
    (T : Set E) ⊆ (convexHull ℝ (T : Set E)).extremePoints ℝ := by
  intro x hx
  have hxS : x ∈ (convexHull ℝ (S : Set E)).extremePoints ℝ := hConvPos (hTS hx)
  refine ⟨subset_convexHull ℝ _ hx, fun a ha b hb hab => ?_⟩
  have hsub : convexHull ℝ (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hTS)
  exact hxS.2 (hsub ha) (hsub hb) hab

/-- Extreme points of a convex body `K` contained in `S` are in convex position. -/
private theorem convPos_of_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {S : Finset E}
    (hExt : (S : Set E) ⊆ K.extremePoints ℝ) :
    (S : Set E) ⊆ (convexHull ℝ (S : Set E)).extremePoints ℝ := by
  intro x hx
  have hxK := hExt hx
  refine ⟨subset_convexHull ℝ _ hx, fun a ha b hb hab => ?_⟩
  have hsub : convexHull ℝ (S : Set E) ⊆ K :=
    convexHull_min (fun y hy => (hExt hy).1) hK.1
  exact hxK.2 (hsub ha) (hsub hb) hab

/-- Step-combining helper: if `t' = s + ∑ c u • (u - z₀)` with `|c u| ≤ k`, and
`t = t' + (x - y)` with `x, y ∈ T`, then `t = s + ∑ c' u • (u - z₀)` with `|c' u| ≤ k + 1`. -/
private theorem lattice_step_add {E : Type*} [AddCommGroup E]
    {T : Finset E} {z₀ : E} {k : ℕ} {t t' s x y : E}
    (hx : x ∈ T) (hy : y ∈ T) (ht : t = t' + (x - y))
    (hc : ∃ c : ↥(T.erase z₀) → ℤ,
      (∀ u : ↥(T.erase z₀), -(k : ℤ) ≤ c u ∧ c u ≤ (k : ℤ)) ∧
      t' = s + ∑ u : ↥(T.erase z₀), c u • (u.1 - z₀)) :
    ∃ c' : ↥(T.erase z₀) → ℤ,
      (∀ u : ↥(T.erase z₀), -((k + 1 : ℕ) : ℤ) ≤ c' u ∧ c' u ≤ ((k + 1 : ℕ) : ℤ)) ∧
      t = s + ∑ u : ↥(T.erase z₀), c' u • (u.1 - z₀) := by
  obtain ⟨c, hcb, hteq⟩ := hc
  let c' : ↥(T.erase z₀) → ℤ := fun u =>
    c u + (if u.1 = x then (1 : ℤ) else 0) - (if u.1 = y then (1 : ℤ) else 0)
  have hsum_ind : ∀ w ∈ T,
      ∑ u : ↥(T.erase z₀), (if u.1 = w then (1 : ℤ) else 0) • (u.1 - z₀) = w - z₀ := by
    intro w hw
    by_cases hwz : w = z₀
    · subst hwz
      rw [sub_self]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : u.1 ≠ w := (Finset.mem_erase.mp u.2).1
      simp [hne]
    · have hw_er : w ∈ T.erase z₀ := Finset.mem_erase.mpr ⟨hwz, hw⟩
      rw [Finset.sum_eq_single (⟨w, hw_er⟩ : ↥(T.erase z₀))]
      · simp
      · intro u _ hne
        have hne' : u.1 ≠ w := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨c', fun u => ?_, ?_⟩
  · have hcu := hcb u
    dsimp only [c']
    split_ifs <;> omega
  · have hsum_c' : ∑ u : ↥(T.erase z₀), c' u • (u.1 - z₀) =
        (∑ u : ↥(T.erase z₀), c u • (u.1 - z₀)) + (x - z₀) - (y - z₀) := by
      have hpt : ∀ u : ↥(T.erase z₀), c' u • (u.1 - z₀) =
          c u • (u.1 - z₀) + (if u.1 = x then (1 : ℤ) else 0) • (u.1 - z₀) -
            (if u.1 = y then (1 : ℤ) else 0) • (u.1 - z₀) := by
        intro u; dsimp only [c']; rw [sub_zsmul, add_zsmul]; abel
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_ind x hx, hsum_ind y hy]
    rw [hsum_c', ht, hteq]
    abel

/-- Cardinality bound from bounded integer-combination representations over `T.erase z₀`. -/
private theorem card_le_of_bounded_lattice {E : Type*} [AddCommGroup E]
    (T : Finset E) (z₀ : E) (hz₀ : z₀ ∈ T) (F S_end : Finset E) (D : ℕ)
    (hreach : ∀ t ∈ F, ∃ s ∈ S_end, ∃ c : ↥(T.erase z₀) → ℤ,
      (∀ u : ↥(T.erase z₀), -(D : ℤ) ≤ c u ∧ c u ≤ (D : ℤ)) ∧
      t = s + ∑ u : ↥(T.erase z₀), c u • (u.1 - z₀)) :
    F.card ≤ (2 * D + 1) ^ (T.card - 1) * S_end.card := by
  let box : Finset (↥(T.erase z₀) → ℤ) :=
    Fintype.piFinset (fun _ : ↥(T.erase z₀) => Finset.Icc (-(D : ℤ)) (D : ℤ))
  have hsub : F ⊆ (S_end ×ˢ box).image
      (fun sc => sc.1 + ∑ u : ↥(T.erase z₀), sc.2 u • (u.1 - z₀)) := by
    intro t ht
    obtain ⟨s, hs, c, hcb, rfl⟩ := hreach t ht
    refine Finset.mem_image.mpr ⟨(s, c), Finset.mem_product.mpr ⟨hs, ?_⟩, rfl⟩
    rw [Fintype.mem_piFinset]
    intro u
    exact Finset.mem_Icc.mpr (hcb u)
  have hbox_card : box.card = (2 * D + 1) ^ (T.card - 1) := by
    dsimp [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem hz₀, Int.card_Icc]
    congr 1
    omega
  calc F.card ≤ ((S_end ×ˢ box).image _).card := Finset.card_le_card hsub
    _ ≤ (S_end ×ˢ box).card := Finset.card_image_le
    _ = S_end.card * box.card := Finset.card_product _ _
    _ = (2 * D + 1) ^ (T.card - 1) * S_end.card := by rw [hbox_card, mul_comm]

/-- For 3 distinct points `z, b, a` in convex position, they are noncollinear, so there exists
a continuous linear functional `ℓ` with `ℓ b = ℓ z < ℓ a`. -/
private theorem exists_linear_eq_two_lt_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Finset E}
    (hConvPos : (T : Set E) ⊆ (convexHull ℝ (T : Set E)).extremePoints ℝ)
    {z b a : E} (hz : z ∈ T) (hb : b ∈ T) (ha : a ∈ T)
    (hzb : z ≠ b) (hza : z ≠ a) (hba : b ≠ a) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ b = ℓ z ∧ ℓ z < ℓ a := by
  let W : Submodule ℝ E := Submodule.span ℝ ({b - z} : Set E)
  have hnot : a - z ∉ W := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have h1c : (0 : ℝ) < 1 - c := by linarith
      have hseg : z ∈ openSegment ℝ a b := by
        refine ⟨1 / (1 - c), (-c) / (1 - c), div_pos one_pos h1c, div_pos (by linarith) h1c,
          by field_simp [h1c.ne']; ring, ?_⟩
        have hrel : a - c • b = (1 - c) • z := by
          have : a - z = c • b - c • z := by rw [← hc, smul_sub]
          calc a - c • b = (a - z) - (c • b - c • z) + (1 - c) • z := by rw [sub_smul, one_smul]; abel
            _ = (1 - c) • z := by rw [this, sub_self, zero_add]
        calc (1 / (1 - c)) • a + ((-c) / (1 - c)) • b
            = (1 - c)⁻¹ • (a - c • b) := by
              rw [one_div, div_eq_mul_inv, smul_sub, smul_smul, neg_mul, mul_comm c,
                neg_smul, sub_eq_add_neg]; abel
          _ = (1 - c)⁻¹ • ((1 - c) • z) := by rw [hrel]
          _ = z := by rw [smul_smul, inv_mul_cancel₀ h1c.ne', one_smul]
      exact hza ((hConvPos hz).2 (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) hseg).symm
    · simp only [zero_smul] at hc
      exact hza (sub_eq_zero.mp hc.symm).symm
    · rcases lt_trichotomy c 1 with hc_lt1 | rfl | hc_gt1
      · have hseg : a ∈ openSegment ℝ z b := by
          refine ⟨1 - c, c, by linarith, hc_pos, by ring, ?_⟩
          calc (1 - c) • z + c • b = z + c • (b - z) := by rw [sub_smul, one_smul, smul_sub]; abel
            _ = z + (a - z) := by rw [hc]
            _ = a := by abel
        exact hza ((hConvPos ha).2 (subset_convexHull ℝ _ hz) (subset_convexHull ℝ _ hb) hseg)
      · simp only [one_smul] at hc
        exact hba (sub_left_injective hc)
      · have hseg : b ∈ openSegment ℝ z a := by
          refine ⟨1 - c⁻¹, c⁻¹, by rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hc_gt1,
            inv_pos.mpr hc_pos, by ring, ?_⟩
          calc (1 - c⁻¹) • z + c⁻¹ • a = z + c⁻¹ • (a - z) := by rw [sub_smul, one_smul, smul_sub]; abel
            _ = z + c⁻¹ • (c • (b - z)) := by rw [← hc]
            _ = z + (b - z) := by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
            _ = b := by abel
        exact hzb ((hConvPos hb).2 (subset_convexHull ℝ _ hz) (subset_convexHull ℝ _ ha) hseg)
  have hW_closed : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
  obtain ⟨ℓ, u, hℓW, hu⟩ := geometric_hahn_banach_closed_point W.convex hW_closed hnot
  have hu_pos : 0 < u := by simpa using hℓW 0 W.zero_mem
  have hℓ_zero : ∀ w ∈ W, ℓ w = 0 := by
    intro w hw
    by_contra hne
    have hmem : (u / ℓ w) • w ∈ W := W.smul_mem (u / ℓ w) hw
    have hlt := hℓW ((u / ℓ w) • w) hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  have hbz0 : ℓ (b - z) = 0 := hℓ_zero (b - z) (Submodule.subset_span (Set.mem_singleton _))
  rw [map_sub] at hbz0 hu
  exact ⟨ℓ, sub_eq_zero.mp hbz0, by linarith⟩

/-- Min and max bounds for a continuous linear functional on a convex body `K`. -/
private theorem exists_min_max_on_convexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) (ℓ : E →L[ℝ] ℝ) :
    ∃ m M : ℝ, ∀ x ∈ K, m ≤ ℓ x ∧ ℓ x ≤ M := by
  obtain ⟨x_min, _, hmin⟩ := hK.isCompact.exists_isMinOn hK.nonempty ℓ.continuous.continuousOn
  obtain ⟨x_max, _, hmax⟩ := hK.isCompact.exists_isMaxOn hK.nonempty ℓ.continuous.continuousOn
  exact ⟨ℓ x_min, ℓ x_max, fun x hx => ⟨hmin hx, hmax hx⟩⟩

end Helpers

section OddComponentGap

/-- Number of missing labels (`D_t u = none`) at `t`. -/
private noncomputable def missingCount {E : Type*} [AddCommGroup E]
    (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) (t : E) : ℕ :=
  (Finset.univ.filter (fun u : Comb.PairedLabel p => FiniteCount.shiftMap F e t u = none)).card

/-- Number of representations `(t, x) ∈ F × T` of `u ∈ F + T`. -/
private noncomputable def repCount {E : Type*} [AddCommGroup E]
    (F T : Finset E) (u : E) : ℕ :=
  ((F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u)).card

/-- Bad inputs `A = {t ∈ F | 2^p < ∑_q Φ(q; t)}`. -/
private noncomputable def badSetA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) : Finset E :=
  F.filter (fun t =>
    2 ^ p < ∑ q : Fin p → Bool, Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q)

/-- Expanded bad inputs `A⁺ = F ∩ (A + T - T)`. -/
private noncomputable def badSetAPlus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) : Finset E :=
  F.filter (fun t => ∃ a ∈ badSetA K F e, ∃ x ∈ T, ∃ y ∈ T, t = a + x - y)

/-- Full inputs outside `A⁺`: `r(t) = 0` and `t ∈ F \ A⁺`. -/
private noncomputable def fullOutSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) : Finset E :=
  (F \ badSetAPlus K F e).filter (fun t => missingCount F e t = 0)

/-- The target label `a_t` (`D_t none = some a_t`) at a full input `t`. -/
private noncomputable def fullTarget {E : Type*} [AddCommGroup E]
    (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) (t : E) :
    Comb.PairedLabel p :=
  match FiniteCount.shiftMap F e t none with
  | some a => a
  | none => none

/-- Number of full inputs outside `A⁺` assigned to `u ∈ F + T`. -/
private noncomputable def assignedCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) (u : E) : ℕ :=
  ((fullOutSet K F e).filter (fun t => t + (e (fullTarget F e t)).1 = u)).card

/-- **One-step observation (Section 14):** If `D_t i = some j` and `D_t j = some k` on three
distinct labels `i, j, k`, then at `t' = t + e k - e j ∈ F`, `D_{t'} i = none` and
`L_{t'} i = some j`. -/
private theorem one_step_observation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    {t : E} (ht : t ∈ F) {i j k : Comb.PairedLabel p} (hik : i ≠ k)
    (hij : FiniteCount.shiftMap F e t i = some j)
    (hjk : FiniteCount.shiftMap F e t j = some k) :
    let t' := t + (e k).1 - (e j).1
    t' ∈ F ∧ FiniteCount.shiftMap F e t' i = none ∧ FiniteCount.litMap K e t' i = some j := by
  intro t'
  have ht_int : t ∈ interior K := hF ht
  obtain ⟨hji, hmem_ij⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e ht_int i j).mp hij
  obtain ⟨hkj, hmem_jk⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e ht_int j k).mp hjk
  have ht'_F : t' ∈ F := hmem_jk
  have ht'_int : t' ∈ interior K := hF ht'_F
  have hne_dir' : t' - (e i).1 ≠ 0 := fun h0 => (hT (e i).2).2 ((sub_eq_zero.mp h0) ▸ ht'_int)
  have hlit_j' : Illuminates K (t' - (e i).1) (e j).1 := by
    refine ⟨hne_dir', 1 / 2, by norm_num, ?_⟩
    have hcomb : (e j).1 + (1 / 2 : ℝ) • (t' - (e i).1) =
        (1 / 2 : ℝ) • (t + (e j).1 - (e i).1) + (1 / 2 : ℝ) • (e k).1 := by
      dsimp [t']
      module
    rw [hcomb]
    exact hK.1.openSegment_interior_closure_subset_interior (hF hmem_ij)
      (subset_closure (hK.frontier_subset (hT (e k).2)))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hL'_ij : FiniteCount.litMap K e t' i = some j :=
    (FiniteCount.litMap_eq_some_iff hT hNoT e ht'_int i j).mpr ⟨hji, hlit_j'⟩
  have hD'_none : FiniteCount.shiftMap F e t' i = none := by
    cases hD' : FiniteCount.shiftMap F e t' i with
    | none => rfl
    | some w =>
      exfalso
      obtain ⟨hwi, hmem_w⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e ht'_int i w).mp hD'
      have hL'_iw : FiniteCount.litMap K e t' i = some w := by
        refine (FiniteCount.litMap_eq_some_iff hT hNoT e ht'_int i w).mpr ⟨hwi, hne_dir', 1, one_pos, ?_⟩
        rw [one_smul]
        have : (e w).1 + (t' - (e i).1) = t' + (e w).1 - (e i).1 := by abel
        rw [this]; exact hF hmem_w
      have hwj : w = j := Option.some.inj (hL'_iw.symm.trans hL'_ij)
      subst w
      have hmem_ik : t + (e k).1 - (e i).1 ∈ interior K := by
        have heq : t + (e k).1 - (e i).1 = t' + (e j).1 - (e i).1 := by dsimp [t']; abel
        rw [heq]; exact hF hmem_w
      have hne_dir : t - (e i).1 ≠ 0 := fun h0 => (hT (e i).2).2 ((sub_eq_zero.mp h0) ▸ ht_int)
      have hill_i : Illuminates K (t - (e i).1) (e i).1 :=
        ⟨hne_dir, 1, one_pos, by rw [one_smul]; simpa using ht_int⟩
      have hill_j : Illuminates K (t - (e i).1) (e j).1 :=
        ⟨hne_dir, 1, one_pos, by
          rw [one_smul]
          have : (e j).1 + (t - (e i).1) = t + (e j).1 - (e i).1 := by abel
          rw [this]; exact hF hmem_ij⟩
      have hill_k : Illuminates K (t - (e i).1) (e k).1 :=
        ⟨hne_dir, 1, one_pos, by
          rw [one_smul]
          have : (e k).1 + (t - (e i).1) = t + (e k).1 - (e i).1 := by abel
          rw [this]; exact hmem_ik⟩
      rcases hNoT (t - (e i).1) (e i).1 (e i).2 (e j).1 (e j).2 (e k).1 (e k).2
        hill_i hill_j hill_k with h | h | h
      · exact hji (e.injective (Subtype.ext h.symm))
      · exact hik (e.injective (Subtype.ext h))
      · exact hkj (e.injective (Subtype.ext h.symm))
  exact ⟨ht'_F, hD'_none, hL'_ij⟩

/-- **Consequence outside `A⁺`:** if `t ∈ F \ A⁺` and `D_t` sends a paired label to a label in a
DIFFERENT pair, then the destination has undefined `D_t`. -/
private theorem cross_pair_dest_none_outside_APlus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, FiniteCount.IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b))
    {t : E} (htF : t ∈ F) (htNot : t ∉ badSetAPlus K F e)
    {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂) (b₁ b₂ : Bool)
    (hD : FiniteCount.shiftMap F e t (some (k₁, b₁)) = some (some (k₂, b₂))) :
    FiniteCount.shiftMap F e t (some (k₂, b₂)) = none := by
  cases hD2 : FiniteCount.shiftMap F e t (some (k₂, b₂)) with
  | none => rfl
  | some w =>
    exfalso
    have hval := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he htF
    have hne_i : some (k₁, b₁) ≠ w := by
      rintro rfl
      obtain ⟨k, b, h1, h2⟩ := hval.sep_recip _ _ hD hD2
      have hk1 : k₁ = k := congrArg Prod.fst (Option.some.inj h1)
      have hk2 : k₂ = k := congrArg Prod.fst (Option.some.inj h2)
      exact hk (hk1.trans hk2.symm)
    obtain ⟨ht'_F, hD'_none, hL'_ij⟩ := one_step_observation hK hT hNoT hF e htF hne_i hD hD2
    let t' := t + (e w).1 - (e (some (k₂, b₂))).1
    have hval' := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he ht'_F
    have hgt : 2 ^ p < ∑ q : Fin p → Bool,
        Comb.Phi (FiniteCount.litMap K e t') (FiniteCount.shiftMap F e t') q :=
      Comb.lemma_M_cross hval' hk b₁ b₂ hD'_none hL'_ij
    have ht'_A : t' ∈ badSetA K F e := Finset.mem_filter.mpr ⟨ht'_F, hgt⟩
    apply htNot
    refine Finset.mem_filter.mpr ⟨htF, t', ht'_A, (e (some (k₂, b₂))).1, (e (some (k₂, b₂))).2,
      (e w).1, (e w).2, ?_⟩
    dsimp [t']; abel

/-- Cardinality bounds `\eqref{M-bad}` on `A` and `A⁺`. -/
private theorem badSetAPlus_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, FiniteCount.IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b)) :
    badSetA K F e ⊆ badSetAPlus K F e ∧
    (badSetA K F e).card ≤ 2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card) ∧
    (badSetAPlus K F e).card ≤ T.card ^ 2 * 2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card) := by
  have hA_sub : badSetA K F e ⊆ badSetAPlus K F e := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, a, ha,
      (e none).1, (e none).2, (e none).1, (e none).2, by abel⟩
  have hA_card : (badSetA K F e).card ≤ 2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card) := by
    have hsum_q : ∑ _q : Fin p → Bool, ((2 * p + 1) * F.card) +
        ∑ q : Fin p → Bool, ∑ t ∈ F,
          Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q ≤
        ∑ _q : Fin p → Bool, (2 * (F + T).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      exact (Nat.le_add_right _ _).trans (FiniteCount.odd_count_ineq hK hT hNoT hF e he q)
    rw [Finset.sum_comm] at hsum_q
    have hphi_ge : F.card * 2 ^ p + (badSetA K F e).card ≤
        ∑ t ∈ F, ∑ q : Fin p → Bool,
          Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q := by
      have hpt : ∀ t ∈ F, (2 ^ p + if t ∈ badSetA K F e then 1 else 0) ≤
          ∑ q : Fin p → Bool,
            Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q := by
        intro t ht
        split_ifs with htA
        · have := (Finset.mem_filter.mp htA).2; omega
        · exact Comb.lemma_comb (FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he ht)
      have hs := Finset.sum_le_sum hpt
      have hA_subF : badSetA K F e ⊆ F := Finset.filter_subset _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hA_subF, Finset.sum_const, smul_eq_mul, mul_one] at hs
      exact hs
    have hcard_q : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by simp
    simp only [Finset.sum_const, smul_eq_mul, hcard_q] at hsum_q
    have h2p_eq : 2 ^ p * ((2 * p + 2) * F.card) = 2 ^ p * ((2 * p + 1) * F.card) + F.card * 2 ^ p := by ring
    have hsub_le : 2 ^ p * ((2 * p + 2) * F.card) ≤ 2 ^ p * (2 * (F + T).card) := by omega
    have hG_eq : 2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card) =
        2 ^ p * (2 * (F + T).card) - 2 ^ p * ((2 * p + 2) * F.card) := by
      rw [Nat.mul_sub]
    omega
  have hAp_le : (badSetAPlus K F e).card ≤ T.card ^ 2 * (badSetA K F e).card := by
    have hsub : badSetAPlus K F e ⊆
        (badSetA K F e ×ˢ T ×ˢ T).image (fun p' => p'.1 + p'.2.1 - p'.2.2) := by
      intro t ht
      obtain ⟨_, a, ha, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨(a, x, y),
        Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hx, hy⟩⟩, rfl⟩
    calc (badSetAPlus K F e).card
        ≤ ((badSetA K F e ×ˢ T ×ˢ T).image _).card := Finset.card_le_card hsub
      _ ≤ (badSetA K F e ×ˢ T ×ˢ T).card := Finset.card_image_le
      _ = (badSetA K F e).card * (T.card * T.card) := by rw [Finset.card_product, Finset.card_product]
      _ = T.card ^ 2 * (badSetA K F e).card := by ring
  refine ⟨hA_sub, hA_card, ?_⟩
  calc (badSetAPlus K F e).card ≤ T.card ^ 2 * (badSetA K F e).card := hAp_le
    _ ≤ T.card ^ 2 * (2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card)) :=
        Nat.mul_le_mul_left _ hA_card
    _ = T.card ^ 2 * 2 ^ p * (2 * (F + T).card - (2 * p + 2) * F.card) := by ring

/-- Sum of representation counts `∑_{u ∈ F + T} l(u) = #T * #F`. -/
private theorem sum_repCount_eq {E : Type*} [AddCommGroup E] (F T : Finset E) :
    ∑ u ∈ F + T, repCount F T u = T.card * F.card := by
  have hmap : ∀ p' ∈ F ×ˢ T, p'.1 + p'.2 ∈ F + T := fun p' hp' =>
    Finset.mem_add.mpr ⟨p'.1, (Finset.mem_product.mp hp').1, p'.2, (Finset.mem_product.mp hp').2, rfl⟩
  have h1 : ∑ u ∈ F + T, repCount F T u = (F ×ˢ T).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  rw [h1, Finset.card_product, mul_comm]

/-- Sum of ordered coincidence counts `∑_{u ∈ F + T} l(u)(l(u) - 1) = ∑_{t ∈ F} (#T - r(t))`. -/
private theorem sum_repCount_pairs_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T F : Finset E} (hT : (T : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (T : Set E)) (hF : (F : Set E) ⊆ interior K)
    {p : ℕ} (e : Comb.PairedLabel p ≃ T) :
    ∑ u ∈ F + T, repCount F T u * (repCount F T u - 1) =
      ∑ t ∈ F, (T.card - missingCount F e t) := by
  have he_inj : Function.Injective (fun u : Comb.PairedLabel p => (e u).1) :=
    fun u₁ u₂ h => e.injective (Subtype.ext h)
  let P := (F ×ˢ (Finset.univ : Finset (Comb.PairedLabel p)) ×ˢ
      (Finset.univ : Finset (Comb.PairedLabel p))).filter
      (fun x => x.2.1 ≠ x.2.2 ∧ x.1 + (e x.2.1).1 - (e x.2.2).1 ∈ F)
  have hLHS : ∑ u ∈ F + T, repCount F T u * (repCount F T u - 1) = P.card := by
    have hmap : ∀ x ∈ P, x.1 + (e x.2.1).1 ∈ F + T := fun x hx =>
      Finset.mem_add.mpr ⟨x.1, (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1,
        (e x.2.1).1, (e x.2.1).2, rfl⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    let Fu := (F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u)
    have hoff : Fu.offDiag.card = repCount F T u * (repCount F T u - 1) := by
      rw [Finset.offDiag_card]; dsimp [repCount, Fu]
      cases h : Fu.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [← hoff]
    symm
    refine Finset.card_bij (fun x _ => ((x.1, (e x.2.1).1), (x.1 + (e x.2.1).1 - (e x.2.2).1, (e x.2.2).1)))
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxP, hxu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxm, hne, hmem⟩ := Finset.mem_filter.mp hxP
      have htF : x.1 ∈ F := (Finset.mem_product.mp hxm).1
      refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, (e x.2.1).2⟩, hxu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem, (e x.2.2).2⟩, by rw [← hxu, sub_add_cancel]⟩, ?_⟩
      intro heq
      have h2 := congrArg (fun q => q.2) heq
      exact hne (he_inj h2)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := congrArg (fun q => q.1.1) heq
      have h2 := congrArg (fun q => q.1.2) heq
      have h3 := congrArg (fun q => q.2.2) heq
      exact Prod.ext h1 (Prod.ext (he_inj h2) (he_inj h3))
    · intro pp hpp
      obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hpp
      obtain ⟨h1m, h1u⟩ := Finset.mem_filter.mp hp1
      obtain ⟨h2m, h2u⟩ := Finset.mem_filter.mp hp2
      obtain ⟨ht1, hx1⟩ := Finset.mem_product.mp h1m
      obtain ⟨ht2, hx2⟩ := Finset.mem_product.mp h2m
      let a := e.symm ⟨pp.1.2, hx1⟩
      let b := e.symm ⟨pp.2.2, hx2⟩
      have ha_eq : (e a).1 = pp.1.2 := congrArg Subtype.val (e.apply_symm_apply ⟨pp.1.2, hx1⟩)
      have hb_eq : (e b).1 = pp.2.2 := congrArg Subtype.val (e.apply_symm_apply ⟨pp.2.2, hx2⟩)
      have hab : a ≠ b := by
        intro h
        have hx12 : pp.1.2 = pp.2.2 := ha_eq.symm.trans ((congrArg (fun w => (e w).1) h).trans hb_eq)
        have ht12 : pp.1.1 = pp.2.1 := add_right_cancel (by rw [← hx12] at h2u; exact h1u.trans h2u.symm)
        exact hne (Prod.ext ht12 hx12)
      have ht2_eq : pp.1.1 + (e a).1 - (e b).1 = pp.2.1 := by
        rw [ha_eq, hb_eq, h1u, ← h2u]; abel
      refine ⟨(pp.1.1, a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht1, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          hab, ht2_eq.symm ▸ ht2⟩, ha_eq.symm ▸ h1u⟩, ?_⟩
      exact Prod.ext (Prod.ext rfl ha_eq) (Prod.ext ht2_eq hb_eq)
  have hRHS : ∑ t ∈ F, (T.card - missingCount F e t) = P.card := by
    have hmap : ∀ x ∈ P, x.1 ∈ F := fun x hx =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    symm
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_def : T.card - missingCount F e t =
        (Finset.univ.filter (fun b : Comb.PairedLabel p => FiniteCount.shiftMap F e t b ≠ none)).card := by
      have htot : (Finset.univ.filter (fun b : Comb.PairedLabel p => FiniteCount.shiftMap F e t b = none)).card +
          (Finset.univ.filter (fun b : Comb.PairedLabel p => FiniteCount.shiftMap F e t b ≠ none)).card =
          (Finset.univ : Finset (Comb.PairedLabel p)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext b; simp [em]
      have huniv : (Finset.univ : Finset (Comb.PairedLabel p)).card = T.card := by
        rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_coe]
      rw [huniv] at htot
      change T.card - (Finset.univ.filter (fun b : Comb.PairedLabel p => FiniteCount.shiftMap F e t b = none)).card = _
      omega
    rw [hcard_def]
    refine Finset.card_bij (fun x _ => x.2.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxP, hxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hne, hmem⟩ := Finset.mem_filter.mp hxP
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsh := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht) x.2.2 x.2.1).mpr ⟨hne, hxt ▸ hmem⟩
      simp [hsh]
    · intro x₁ hx₁ x₂ hx₂ hb
      have ht1 : x₁.1 = t := (Finset.mem_filter.mp hx₁).2
      have ht2 : x₂.1 = t := (Finset.mem_filter.mp hx₂).2
      obtain ⟨_, hne1, hmem1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1
      obtain ⟨_, hne2, hmem2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1
      have h1 := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht) x₁.2.2 x₁.2.1).mpr ⟨hne1, ht1 ▸ hmem1⟩
      have h2 := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht) x₂.2.2 x₂.2.1).mpr ⟨hne2, ht2 ▸ hmem2⟩
      rw [hb] at h1
      exact Prod.ext (ht1.trans ht2.symm) (Prod.ext (Option.some.inj (h1.symm.trans h2)) hb)
    · intro b hb
      have hne_none := (Finset.mem_filter.mp hb).2
      cases hsh : FiniteCount.shiftMap F e t b with
      | none => exact (hne_none hsh).elim
      | some a =>
        obtain ⟨hab, hmem⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht) b a).mp hsh
        exact ⟨(t, a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
            hab, hmem⟩, rfl⟩, rfl⟩
  exact hLHS.trans hRHS.symm

/-- At a full input `t ∈ fullOutSet`, `D_t none = some a` with `a` paired (`a ≠ none`),
`D_t a = some a'`, `D_t a' = some a`, so `u = t + e a` has `l(u) ≥ 3` and a representation via `none`. -/
private theorem fullOut_structure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, FiniteCount.IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b))
    {t : E} (ht : t ∈ fullOutSet K F e) :
    let a := fullTarget F e t
    let u := t + (e a).1
    a ≠ none ∧
    FiniteCount.shiftMap F e t none = some a ∧
    u ∈ F + T ∧
    3 ≤ repCount F T u ∧
    (t + (e a).1 - (e none).1, (e none).1) ∈ (F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u) := by
  intro a u
  obtain ⟨htDiff, hr0⟩ := Finset.mem_filter.mp ht
  obtain ⟨htF, htNot⟩ := Finset.mem_sdiff.mp htDiff
  have hval := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he htF
  have hall_def : ∀ w : Comb.PairedLabel p, FiniteCount.shiftMap F e t w ≠ none := by
    intro w hw
    have : w ∈ Finset.univ.filter (fun w' : Comb.PairedLabel p => FiniteCount.shiftMap F e t w' = none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    have := Finset.card_pos.mpr ⟨w, this⟩
    dsimp [missingCount] at hr0; omega
  cases hDn : FiniteCount.shiftMap F e t none with
  | none => exact (hall_def none hDn).elim
  | some a0 =>
    have ha_eq : a = a0 := by dsimp [a, fullTarget]; rw [hDn]
    have ha0_ne : a0 ≠ none :=
      ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) none a0).mp hDn).1
    cases ha0_cases : a0 with
    | none => exact (ha0_ne ha0_cases).elim
    | some kb =>
      rcases kb with ⟨k, b⟩
      subst ha0_cases
      let a' : Comb.PairedLabel p := some (k, !b)
      have hDa : FiniteCount.shiftMap F e t (some (k, b)) = some a' := by
        cases hD1 : FiniteCount.shiftMap F e t (some (k, b)) with
        | none => exact (hall_def _ hD1).elim
        | some w =>
          have hne_a : w ≠ some (k, b) :=
            ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) (some (k, b)) w).mp hD1).1
          cases w with
          | none =>
            obtain ⟨_, _, h1, _⟩ := hval.sep_recip none (some (k, b)) hDn hD1
            cases h1
          | some kbw =>
            rcases kbw with ⟨kw, bw⟩
            by_cases hkw : kw = k
            · subst hkw
              have hbw : bw = !b := by
                cases b <;> cases bw <;> simp_all
              subst hbw; rfl
            · exfalso
              have hnone := cross_pair_dest_none_outside_APlus hK hT hNoT hF e he htF htNot
                (Ne.symm hkw) b bw hD1
              exact hall_def _ hnone
      have hDa' : FiniteCount.shiftMap F e t a' = some (some (k, b)) := by
        cases hD2 : FiniteCount.shiftMap F e t a' with
        | none => exact (hall_def _ hD2).elim
        | some w =>
          have hne_a' : w ≠ a' :=
            ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) a' w).mp hD2).1
          cases w with
          | none => exact (hval.no_tri none (some (k, b)) a' hDn hDa hD2).elim
          | some kbw =>
            rcases kbw with ⟨kw, bw⟩
            by_cases hkw : kw = k
            · subst hkw
              have hbw : bw = b := by
                dsimp [a'] at hne_a'; cases b <;> cases bw <;> simp_all
              subst hbw; rfl
            · exfalso
              have hnone := cross_pair_dest_none_outside_APlus hK hT hNoT hF e he htF htNot
                (Ne.symm hkw) (!b) bw hD2
              exact hall_def _ hnone
      obtain ⟨_, hmem_n⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) none (some (k, b))).mp hDn
      obtain ⟨_, hmem_a'⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) a' (some (k, b))).mp hDa'
      have hu_eq : u = t + (e (some (k, b))).1 := by dsimp [u]; rw [ha_eq]
      let p1 : E × E := (t, (e (some (k, b))).1)
      let p2 : E × E := (t + (e (some (k, b))).1 - (e a').1, (e a').1)
      let p3 : E × E := (t + (e (some (k, b))).1 - (e none).1, (e none).1)
      let S_rep := (F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u)
      have hp1 : p1 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, (e _).2⟩, hu_eq.symm⟩
      have hp2 : p2 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_a', (e _).2⟩, by
        dsimp [p2]; rw [hu_eq]; abel⟩
      have hp3 : p3 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_n, (e _).2⟩, by
        dsimp [p3]; rw [hu_eq]; abel⟩
      have h12 : p1 ≠ p2 := by
        intro h; have h2 := congrArg Prod.snd h
        have := e.injective (Subtype.ext h2); dsimp [a'] at this; cases b <;> simp at this
      have h13 : p1 ≠ p3 := by
        intro h; have h2 := congrArg Prod.snd h
        have := e.injective (Subtype.ext h2); cases this
      have h23 : p2 ≠ p3 := by
        intro h; have h2 := congrArg Prod.snd h
        have := e.injective (Subtype.ext h2); dsimp [a'] at this; cases this
      have h3_le : 3 ≤ repCount F T u := by
        have hsub : ({p1, p2, p3} : Finset (E × E)) ⊆ S_rep := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        calc 3 = ({p1, p2, p3} : Finset (E × E)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
              simp [h12, h13]
          _ ≤ S_rep.card := Finset.card_le_card hsub
      refine ⟨ha_eq ▸ ha0_ne, by rw [ha_eq],
        Finset.mem_add.mpr ⟨t, htF, (e a).1, (e a).2, rfl⟩, h3_le, ?_⟩
      simpa [ha_eq, p3, S_rep] using hp3

/-- Bound `assignedCount u ≤ (repCount u - 1) * (repCount u - 2)` and the master surplus bound
`\eqref{M-bound}`: `#R + B ≤ G + #A⁺`. -/
private theorem surplus_master_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, FiniteCount.IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b)) :
    let R := F.filter (fun t => 2 ≤ missingCount F e t)
    let B := ∑ u ∈ F + T, ((repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u)
    let G := 2 * (F + T).card - (2 * p + 2) * F.card
    (∀ u ∈ F + T, assignedCount K F e u ≤ (repCount F T u - 1) * (repCount F T u - 2)) ∧
    R.card + B ≤ G + (badSetAPlus K F e).card := by
  intro R B G
  have hT_card : T.card = 2 * p + 1 := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e]
    simp [Comb.PairedLabel, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]; ring
  have hodd := FiniteCount.finite_odd_bound hK hT hNoT hT_card hF
  have hG_le : (2 * p + 2) * F.card ≤ 2 * (F + T).card := by
    have : (2 * p + 2) * F.card = 2 * ((p + 1) * F.card) := by ring
    omega
  have hass_le : ∀ u ∈ F + T, assignedCount K F e u ≤ (repCount F T u - 1) * (repCount F T u - 2) := by
    intro u _
    by_cases hne : ((fullOutSet K F e).filter (fun t => t + (e (fullTarget F e t)).1 = u)).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ht₀_full, ht₀_eq⟩ := Finset.mem_filter.mp ht₀
      obtain ⟨_, _, _, hl3, hp_none⟩ := fullOut_structure hK hT hNoT hF e he ht₀_full
      rw [ht₀_eq] at hl3 hp_none
      let S_rep := (F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u)
      let p_n := (u - (e none).1, (e none).1)
      have hinj : assignedCount K F e u ≤ (S_rep.erase p_n).card := by
        refine Finset.card_le_card_of_injOn (fun t => (t, (e (fullTarget F e t)).1)) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe] at ht ⊢
          obtain ⟨ht_full, ht_eq⟩ := Finset.mem_filter.mp ht
          obtain ⟨ha_ne, _, _, _, _⟩ := fullOut_structure hK hT hNoT hF e he ht_full
          have htF : t ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht_full).1).1
          refine Finset.mem_erase.mpr ⟨fun heq => ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, (e _).2⟩, ht_eq⟩⟩
          have h2 := congrArg Prod.snd heq
          exact ha_ne (e.injective (Subtype.ext h2))
        · intro t₁ _ t₂ _ heq; exact congrArg Prod.fst heq
      rw [Finset.card_erase_of_mem hp_none] at hinj
      have hl_ge : repCount F T u - 1 ≤ (repCount F T u - 1) * (repCount F T u - 2) := by
        have h1 : 1 ≤ repCount F T u - 2 := by omega
        calc repCount F T u - 1 = (repCount F T u - 1) * 1 := (mul_one _).symm
          _ ≤ (repCount F T u - 1) * (repCount F T u - 2) := Nat.mul_le_mul_left _ h1
      exact hinj.trans hl_ge
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      dsimp [assignedCount]; rw [hne]; simp
  have hsum_ass : ∑ u ∈ F + T, assignedCount K F e u = (fullOutSet K F e).card := by
    have hmap : ∀ t ∈ fullOutSet K F e, t + (e (fullTarget F e t)).1 ∈ F + T := fun t ht =>
      (fullOut_structure hK hT hNoT hF e he ht).2.2.1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]; rfl
  -- Exact surplus identity `\eqref{M-surplus}` in `ℤ`
  have hl_ge1 : ∀ u ∈ F + T, 1 ≤ repCount F T u := fun u hu => by
    obtain ⟨t, ht, x, hx, htx⟩ := Finset.mem_add.mp hu
    exact Finset.card_pos.mpr ⟨(t, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, hx⟩, htx⟩⟩
  have hsurplus_Z : (G : ℤ) =
      (∑ t ∈ F, ((missingCount F e t : ℤ) - 1)) +
      ∑ u ∈ F + T, (((repCount F T u - 1) * (repCount F T u - 2) : ℕ) : ℤ) := by
    have hsum1 : (∑ u ∈ F + T, (repCount F T u : ℤ)) = (T.card : ℤ) * (F.card : ℤ) := by
      exact_mod_cast sum_repCount_eq F T
    have hsum2 : (∑ u ∈ F + T, (repCount F T u : ℤ) * ((repCount F T u : ℤ) - 1)) =
        ∑ t ∈ F, ((T.card : ℤ) - (missingCount F e t : ℤ)) := by
      have hN := sum_repCount_pairs_eq hT hNoT hF e
      have hL : (∑ u ∈ F + T, (repCount F T u : ℤ) * ((repCount F T u : ℤ) - 1)) =
          ((∑ u ∈ F + T, repCount F T u * (repCount F T u - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := hl_ge1 u hu
        rw [Nat.cast_mul, Nat.cast_sub this, Nat.cast_one]
      have hR : (∑ t ∈ F, ((T.card : ℤ) - (missingCount F e t : ℤ))) =
          ((∑ t ∈ F, (T.card - missingCount F e t) : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hle : missingCount F e t ≤ T.card := by
          have huniv : (Finset.univ : Finset (Comb.PairedLabel p)).card = T.card := by
            rw [Finset.card_univ, Fintype.card_congr e, Fintype.card_coe]
          exact (Finset.card_filter_le _ _).trans huniv.le
        rw [Nat.cast_sub hle]
      rw [hL, hR, hN]
    have hsum3 : ∑ u ∈ F + T, (((repCount F T u - 1) * (repCount F T u - 2) : ℕ) : ℤ) =
        (∑ u ∈ F + T, (repCount F T u : ℤ) * ((repCount F T u : ℤ) - 1)) -
          2 * (∑ u ∈ F + T, (repCount F T u : ℤ)) + 2 * ((F + T).card : ℤ) := by
      have hpt : ∀ u ∈ F + T, (((repCount F T u - 1) * (repCount F T u - 2) : ℕ) : ℤ) =
          (repCount F T u : ℤ) * ((repCount F T u : ℤ) - 1) - 2 * (repCount F T u : ℤ) + 2 := by
        intro u hu
        have h1 := hl_ge1 u hu
        rcases h : repCount F T u with _ | _ | k
        · rw [h] at h1; omega
        · simp
        · push_cast; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_t : (∑ t ∈ F, ((T.card : ℤ) - (missingCount F e t : ℤ))) +
        (∑ t ∈ F, ((missingCount F e t : ℤ) - 1)) = ((T.card : ℤ) - 1) * (F.card : ℤ) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ t ∈ F, ((T.card : ℤ) - (missingCount F e t : ℤ)) + ((missingCount F e t : ℤ) - 1) =
          (T.card : ℤ) - 1 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hG_Z : (G : ℤ) = 2 * ((F + T).card : ℤ) - (2 * (p : ℤ) + 2) * (F.card : ℤ) := by
      dsimp [G]; rw [Nat.cast_sub hG_le]; push_cast; ring
    have hT_Z : (T.card : ℤ) = 2 * (p : ℤ) + 1 := by exact_mod_cast hT_card
    rw [hT_Z] at hsum1 hsum2 hsum_t
    linarith
  have hB_Z : (B : ℤ) + (fullOutSet K F e).card =
      ∑ u ∈ F + T, (((repCount F T u - 1) * (repCount F T u - 2) : ℕ) : ℤ) := by
    have hsum_B : ∑ u ∈ F + T, (((repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u) +
        assignedCount K F e u) = ∑ u ∈ F + T, (repCount F T u - 1) * (repCount F T u - 2) :=
      Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hass_le u hu)
    rw [Finset.sum_add_distrib, hsum_ass] at hsum_B
    have := congrArg (Nat.cast (R := ℤ)) hsum_B
    simpa [B, Nat.cast_sum] using this
  have hR_Z : (R.card : ℤ) - (fullOutSet K F e).card - (badSetAPlus K F e).card ≤
      ∑ t ∈ F, ((missingCount F e t : ℤ) - 1) := by
    have hpt : ∀ t ∈ F,
        ((if t ∈ R then (1 : ℤ) else 0) - (if t ∈ fullOutSet K F e then (1 : ℤ) else 0) -
          (if t ∈ badSetAPlus K F e then (1 : ℤ) else 0)) ≤ (missingCount F e t : ℤ) - 1 := by
      intro t ht
      by_cases h2 : 2 ≤ missingCount F e t
      · have hR : t ∈ R := Finset.mem_filter.mpr ⟨ht, h2⟩
        have hnf : t ∉ fullOutSet K F e := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp only [hR, hnf, ↓reduceIte]; split_ifs <;> omega
      · have hR : t ∉ R := fun h => h2 (Finset.mem_filter.mp h).2
        by_cases h0 : missingCount F e t = 0
        · by_cases hA : t ∈ badSetAPlus K F e
          · have hnf : t ∉ fullOutSet K F e := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hA
            simp only [hR, hnf, hA, ↓reduceIte]; omega
          · have hf : t ∈ fullOutSet K F e :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht, hA⟩, h0⟩
            simp only [hR, hf, hA, ↓reduceIte]; omega
        · have hnf : t ∉ fullOutSet K F e := fun h => h0 (Finset.mem_filter.mp h).2
          simp only [hR, hnf, ↓reduceIte]; split_ifs <;> omega
    have hs := Finset.sum_le_sum hpt
    have hsubR : R ⊆ F := Finset.filter_subset _ _
    have hsubF : fullOutSet K F e ⊆ F := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hsubA : badSetAPlus K F e ⊆ F := Finset.filter_subset _ _
    have hLHS : ∑ t ∈ F, ((if t ∈ R then (1 : ℤ) else 0) - (if t ∈ fullOutSet K F e then (1 : ℤ) else 0) -
        (if t ∈ badSetAPlus K F e then (1 : ℤ) else 0)) =
        (R.card : ℤ) - (fullOutSet K F e).card - (badSetAPlus K F e).card := by
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hsubR, Finset.inter_eq_right.mpr hsubF,
        Finset.inter_eq_right.mpr hsubA, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hLHS ▸ hs
  refine ⟨hass_le, ?_⟩
  have hZ : (R.card : ℤ) + (B : ℤ) ≤ (G : ℤ) + (badSetAPlus K F e).card := by linarith
  exact_mod_cast hZ

/-- Bounded descent for odd components with `n ≥ 5` (`p ≥ 2`). -/
private theorem odd_uniform_gap_ge_five {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {T : Finset E} (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hConvPos : (T : Set E) ⊆ (convexHull ℝ (T : Set E)).extremePoints ℝ)
    {p : ℕ} (hp2 : 2 ≤ p) (hcard : T.card = 2 * p + 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset E, (F : Set E) ⊆ interior K →
      (((p + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) ≤ ((F + T).card : ℝ) := by
  obtain ⟨e, he⟩ := FiniteCount.exists_odd_pairing hK hT hNoT hcard
  -- Strictly maximize `ℓ` at `e none` and make `ℓ` injective on `T`
  obtain ⟨ℓ₀, hℓ₀_max⟩ := FiniteCount.exists_strict_max_linear_of_extreme (e none).2 (hConvPos (e none).2)
  have herase_ne : (T.erase (e none).1).Nonempty := by
    let k₀ : Fin p := ⟨0, by omega⟩
    refine ⟨(e (some (k₀, false))).1, Finset.mem_erase.mpr ⟨fun h => ?_, (e _).2⟩⟩
    have := e.injective (Subtype.ext h); cases this
  let gap₀ : ℝ := ℓ₀ (e none).1 - (T.erase (e none).1).sup' herase_ne ℓ₀
  have hgap₀_pos : 0 < gap₀ := by
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' herase_ne ℓ₀
    dsimp [gap₀]; rw [hyeq]
    linarith [hℓ₀_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
  obtain ⟨ℓ, hℓ_close, hℓ_inj⟩ :=
    FiniteCount.exists_injective_perturb_linear T ℓ₀ (show 0 < gap₀ / 3 by linarith)
  have hℓ_max : ∀ u : Comb.PairedLabel p, u ≠ none → ℓ (e u).1 < ℓ (e none).1 := by
    intro u hun
    have hne : (e u).1 ≠ (e none).1 := fun h => hun (e.injective (Subtype.ext h))
    have h1 : ℓ₀ (e u).1 ≤ ℓ₀ (e none).1 - gap₀ := by
      dsimp [gap₀]; linarith [Finset.le_sup' ℓ₀ (Finset.mem_erase.mpr ⟨hne, (e u).2⟩)]
    have hc1 := abs_lt.mp (hℓ_close (e u).1 (e u).2)
    have hc2 := abs_lt.mp (hℓ_close (e none).1 (e none).2)
    linarith
  have hoff_ne : T.offDiag.Nonempty := by
    let k₀ : Fin p := ⟨0, by omega⟩
    exact ⟨((e (some (k₀, false))).1, (e none).1), Finset.mem_offDiag.mpr
      ⟨(e _).2, (e none).2, fun h => by have := e.injective (Subtype.ext h); cases this⟩⟩
  let η : ℝ := T.offDiag.inf' hoff_ne (fun xy => |ℓ xy.1 - ℓ xy.2|)
  have hη_pos : 0 < η := by
    obtain ⟨xy, hxy, hxyeq⟩ := Finset.exists_mem_eq_inf' hoff_ne (fun xy => |ℓ xy.1 - ℓ xy.2|)
    dsimp [η]; rw [hxyeq]
    obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hxy
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq => hne (hℓ_inj hx1 hx2 heq))
  have hη_le : ∀ u v : Comb.PairedLabel p, u ≠ v → η ≤ |ℓ (e u).1 - ℓ (e v).1| := fun u v huv =>
    Finset.inf'_le (f := fun xy : E × E => |ℓ xy.1 - ℓ xy.2|) (b := ((e u).1, (e v).1))
      (Finset.mem_offDiag.mpr ⟨(e u).2, (e v).2, fun h => huv (e.injective (Subtype.ext h))⟩)
  obtain ⟨m_K, M_K, hK_bound⟩ := exists_min_max_on_convexBody hK ℓ
  let D₀ : ℕ := Nat.floor ((M_K - m_K) / η) + 1
  have hD₀_gt : ∀ x ∈ K, ℓ x - m_K < (D₀ : ℝ) * η := by
    intro x hx
    have h1 := hK_bound x hx
    have hfl : (M_K - m_K) / η < (D₀ : ℝ) := by
      dsimp [D₀]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : M_K - m_K < (D₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hfl
    linarith
  let M_mult : ℕ := (2 * D₀ + 1) ^ (T.card - 1) * (1 + 2 * T.card ^ 2 * 2 ^ p)
  have hM_pos : 0 < M_mult := by
    dsimp [M_mult]; positivity
  let δ : ℝ := (2 * (M_mult : ℝ))⁻¹
  refine ⟨δ, by positivity, fun F hF => ?_⟩
  let R := F.filter (fun t => 2 ≤ missingCount F e t)
  let A_plus := badSetAPlus K F e
  let G := 2 * (F + T).card - (2 * p + 2) * F.card
  -- Every `t ∈ F \ (R ∪ A_plus)` has a strictly `ℓ`-decreasing `D_t`-arrow
  have hdec_step : ∀ t ∈ F, t ∉ R ∪ A_plus →
      ∃ i j : Comb.PairedLabel p, FiniteCount.shiftMap F e t i = some j ∧
        ℓ (e j).1 ≤ ℓ (e i).1 - η := by
    intro t htF htNot
    have htNotR : t ∉ R := fun h => htNot (Finset.mem_union_left _ h)
    have htNotA : t ∉ A_plus := fun h => htNot (Finset.mem_union_right _ h)
    by_contra hno
    push Not at hno
    have hD_inc : ∀ i j : Comb.PairedLabel p,
        FiniteCount.shiftMap F e t i = some j → ℓ (e i).1 < ℓ (e j).1 := by
      intro i j hDij
      have hne : j ≠ i := ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) i j).mp hDij).1
      have hgap := hη_le i j hne.symm
      have hgt := hno i j hDij
      rcases le_or_gt (ℓ (e j).1) (ℓ (e i).1) with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap; linarith
      · exact hlt
    have hDn : FiniteCount.shiftMap F e t none = none := by
      cases hD : FiniteCount.shiftMap F e t none with
      | none => rfl
      | some j =>
        have hne : j ≠ none :=
          ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) none j).mp hD).1
        linarith [hD_inc none j hD, hℓ_max j hne]
    have hpaired_def : ∀ (k : Fin p) (b : Bool), FiniteCount.shiftMap F e t (some (k, b)) ≠ none := by
      intro k b hDb
      have hsub : ({none, some (k, b)} : Finset (Comb.PairedLabel p)) ⊆
          Finset.univ.filter (fun u => FiniteCount.shiftMap F e t u = none) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have h2 : 2 ≤ missingCount F e t := by
        calc 2 = ({none, some (k, b)} : Finset (Comb.PairedLabel p)).card := by
              rw [Finset.card_pair]; simp
          _ ≤ missingCount F e t := Finset.card_le_card hsub
      exact htNotR (Finset.mem_filter.mpr ⟨htF, h2⟩)
    let q₀ : Fin p → Bool := fun k =>
      if ℓ (e (some (k, false))).1 < ℓ (e (some (k, true))).1 then true else false
    have hq₀_to_none : ∀ k : Fin p,
        FiniteCount.shiftMap F e t (some (k, q₀ k)) = some none := by
      intro k
      cases hD : FiniteCount.shiftMap F e t (some (k, q₀ k)) with
      | none => exact (hpaired_def k (q₀ k) hD).elim
      | some w =>
        cases w with
        | none => rfl
        | some kbw =>
          rcases kbw with ⟨kw, bw⟩
          exfalso
          by_cases hkw : kw = k
          · subst hkw
            have hne : (some (kw, bw) : Comb.PairedLabel p) ≠ some (kw, q₀ kw) :=
              ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) _ _).mp hD).1
            have hinc := hD_inc _ _ hD
            dsimp [q₀] at hne hinc
            split_ifs at hne hinc with hlt
            · cases bw
              · linarith
              · exact hne rfl
            · cases bw
              · exact hne rfl
              · have hne' : (e (some (kw, false))).1 ≠ (e (some (kw, true))).1 := fun h => by
                  have := e.injective (Subtype.ext h); cases this
                have hneq : ℓ (e (some (kw, false))).1 ≠ ℓ (e (some (kw, true))).1 := fun h =>
                  hne' (hℓ_inj (e _).2 (e _).2 h)
                linarith
          · exact hpaired_def kw bw
              (cross_pair_dest_none_outside_APlus hK hT hNoT hF e he htF htNotA (Ne.symm hkw) (q₀ k) bw hD)
    have hval := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he htF
    -- Every `q` has second bracket `≥ 1` because `D_t` strictly increases `ℓ`
    have hsec_pos : ∀ q : Fin p → Bool,
        1 ≤ (Comb.Uset (FiniteCount.litMap K e t) q).card -
          Comb.eCount (FiniteCount.shiftMap F e t) (Comb.Uset (FiniteCount.litMap K e t) q) := by
      intro q
      have hUne : (Comb.Uset (FiniteCount.litMap K e t) q).Nonempty :=
        Finset.card_pos.mp (by have := Comb.first_bracket_nonneg hval q; omega)
      obtain ⟨u_max, hu_mem, hu_max⟩ := Finset.exists_mem_eq_sup' hUne (fun u => ℓ (e u).1)
      let E_U := (Comb.Uset (FiniteCount.litMap K e t) q).filter
        (fun u => match FiniteCount.shiftMap F e t u with
          | some w => w ∈ Comb.Uset (FiniteCount.litMap K e t) q | none => false)
      have hnot_in : u_max ∉ E_U := by
        intro hm; have hc := (Finset.mem_filter.mp hm).2
        cases hD : FiniteCount.shiftMap F e t u_max with
        | none => simp [hD] at hc
        | some w =>
          simp only [hD] at hc
          have hle : ℓ (e w).1 ≤ ℓ (e u_max).1 := by
            rw [← hu_max]; exact Finset.le_sup' (fun u => ℓ (e u).1) hc
          linarith [hD_inc u_max w hD]
      have hsub : E_U ⊆ (Comb.Uset (FiniteCount.litMap K e t) q).erase u_max := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => hnot_in (h ▸ hu), (Finset.mem_filter.mp hu).1⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu_mem] at hc
      have hUpos : 1 ≤ (Comb.Uset (FiniteCount.litMap K e t) q).card := Finset.card_pos.mpr hUne
      have hEeq : Comb.eCount (FiniteCount.shiftMap F e t) (Comb.Uset (FiniteCount.litMap K e t) q) =
          E_U.card := rfl
      omega
    -- At `q₀`, every `u ∈ Qset q₀` maps to `none`, so `eCount D_t (Qset q₀) = 0` and `#U ≥ p ≥ 2`!
    have hQ₀_L : ∀ u ∈ Comb.Qset q₀, FiniteCount.shiftMap F e t u = some none ∧
        FiniteCount.litMap K e t u = some none := by
      intro u hu
      cases u with
      | none =>
        have := (Finset.mem_filter.mp hu).2; simp [Comb.inQ] at this
      | some kb =>
        rcases kb with ⟨k, b⟩
        have hb : b = q₀ k := by
          have := (Finset.mem_filter.mp hu).2; simp [Comb.inQ] at this; exact this
        subst hb
        exact ⟨hq₀_to_none k, hval.sub _ _ (hq₀_to_none k)⟩
    have heQ₀ : Comb.eCount (FiniteCount.shiftMap F e t) (Comb.Qset q₀) = 0 := by
      unfold Comb.eCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      rw [(hQ₀_L u hu).1]
      intro hm; have := (Finset.mem_filter.mp hm).2; simp [Comb.inQ] at this
    have hU₀_ge2 : 2 ≤ (Comb.Uset (FiniteCount.litMap K e t) q₀).card := by
      have hsub : (Comb.Rset q₀).erase none ⊆ Comb.Uset (FiniteCount.litMap K e t) q₀ := by
        intro v hv
        obtain ⟨hvn, hvR⟩ := Finset.mem_erase.mp hv
        refine Finset.mem_filter.mpr ⟨hvR, fun u hu hL => ?_⟩
        rw [(hQ₀_L u hu).2] at hL
        exact hvn (Option.some.inj hL).symm
      have hnoneR : (none : Comb.PairedLabel p) ∈ Comb.Rset q₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Comb.inQ]⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hnoneR, Comb.card_Rset] at hc
      omega
    have hPhi_q₀ : 2 ≤ Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q₀ := by
      unfold Comb.Phi; have := hsec_pos q₀; omega
    have hPhi_all : ∀ q : Fin p → Bool,
        1 ≤ Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q := fun q => by
      unfold Comb.Phi; have := hsec_pos q; omega
    have hsum_gt : 2 ^ p < ∑ q : Fin p → Bool,
        Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun q => Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q)
        (Finset.mem_univ q₀)
      have hrest : (Finset.univ.erase q₀).card ≤
          ∑ q ∈ Finset.univ.erase q₀,
            Comb.Phi (FiniteCount.litMap K e t) (FiniteCount.shiftMap F e t) q := by
        calc (Finset.univ.erase q₀).card = ∑ _q ∈ Finset.univ.erase q₀, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun q _ => hPhi_all q
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ] at hrest
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hrest
      have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      omega
    exact htNotA ((badSetAPlus_bounds hK hT hNoT hF e he).1 (Finset.mem_filter.mpr ⟨htF, hsum_gt⟩))
  -- Descent induction: `ℓ t - m_K < k * η → t` reaches `R ∪ A_plus` in `≤ k` steps
  have hdesc : ∀ (k : ℕ) (t : E), t ∈ F → ℓ t - m_K < (k : ℝ) * η →
      ∃ s ∈ R ∪ A_plus, ∃ c : ↥(T.erase (e none).1) → ℤ,
        (∀ u, -(k : ℤ) ≤ c u ∧ c u ≤ (k : ℤ)) ∧
        t = s + ∑ u : ↥(T.erase (e none).1), c u • (u.1 - (e none).1) := by
    intro k
    induction k with
    | zero =>
      intro t htF hlt
      exfalso
      have := (hK_bound t (interior_subset (hF htF))).1
      simp only [Nat.cast_zero, zero_mul] at hlt
      linarith
    | succ k ih =>
      intro t htF hlt
      by_cases htEnd : t ∈ R ∪ A_plus
      · exact ⟨t, htEnd, fun _ => 0, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, by simp⟩
      · obtain ⟨i, j, hDij, hℓdec⟩ := hdec_step t htF htEnd
        obtain ⟨_, ht'F⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) i j).mp hDij
        let t' := t + (e j).1 - (e i).1
        have hlt' : ℓ t' - m_K < (k : ℝ) * η := by
          have : ℓ t' = ℓ t + ℓ (e j).1 - ℓ (e i).1 := by dsimp [t']; rw [map_sub, map_add]
          push_cast at hlt; linarith
        obtain ⟨s, hs, c, hcb, ht'eq⟩ := ih t' ht'F hlt'
        obtain ⟨c', hc'b, hteq⟩ := lattice_step_add (z₀ := (e none).1) (e i).2 (e j).2
          (show t = t' + ((e i).1 - (e j).1) by dsimp [t']; abel) ⟨c, hcb, ht'eq⟩
        exact ⟨s, hs, c', hc'b, hteq⟩
  have hF_bound : F.card ≤ (2 * D₀ + 1) ^ (T.card - 1) * (R ∪ A_plus).card :=
    card_le_of_bounded_lattice T (e none).1 (e none).2 F (R ∪ A_plus) D₀
      (fun t htF => hdesc D₀ t htF (hD₀_gt t (interior_subset (hF htF))))
  have hRA_le : (R ∪ A_plus).card ≤ (1 + 2 * T.card ^ 2 * 2 ^ p) * G := by
    have hsur : R.card + (∑ u ∈ F + T, ((repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u)) ≤
        G + A_plus.card := (surplus_master_bound hK hT hNoT hF e he).2
    have hAp : A_plus.card ≤ T.card ^ 2 * 2 ^ p * G := (badSetAPlus_bounds hK hT hNoT hF e he).2.2
    have hun := Finset.card_union_le R A_plus
    have hmul : (1 + 2 * T.card ^ 2 * 2 ^ p) * G = G + 2 * (T.card ^ 2 * 2 ^ p * G) := by ring
    omega
  have hF_le_MG : F.card ≤ M_mult * G := by
    calc F.card ≤ (2 * D₀ + 1) ^ (T.card - 1) * (R ∪ A_plus).card := hF_bound
      _ ≤ (2 * D₀ + 1) ^ (T.card - 1) * ((1 + 2 * T.card ^ 2 * 2 ^ p) * G) :=
          Nat.mul_le_mul_left _ hRA_le
      _ = M_mult * G := by dsimp [M_mult]; ring
  have hodd := FiniteCount.finite_odd_bound hK hT hNoT hcard hF
  have hG_add : (2 * p + 2) * F.card + G = 2 * (F + T).card := by
    have : (2 * p + 2) * F.card = 2 * ((p + 1) * F.card) := by ring
    dsimp [G]; omega
  have hN_final : (2 * M_mult * (p + 1) + 1) * F.card ≤ 2 * M_mult * (F + T).card := by
    have h1 : 2 * M_mult * (p + 1) * F.card + M_mult * G = 2 * M_mult * (F + T).card := by
      have : 2 * M_mult * (F + T).card = M_mult * (2 * (F + T).card) := by ring
      rw [this, ← hG_add]; ring
    have h2 : (2 * M_mult * (p + 1) + 1) * F.card = 2 * M_mult * (p + 1) * F.card + F.card := by ring
    omega
  have hR_final : (2 * (M_mult : ℝ) * ((p + 1 : ℕ) : ℝ) + 1) * (F.card : ℝ) ≤
      2 * (M_mult : ℝ) * ((F + T).card : ℝ) := by exact_mod_cast hN_final
  have h2M_pos : (0 : ℝ) < 2 * (M_mult : ℝ) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hR_final (inv_nonneg.mpr h2M_pos.le)
  have hL : (2 * (M_mult : ℝ))⁻¹ * ((2 * (M_mult : ℝ) * ((p + 1 : ℕ) : ℝ) + 1) * (F.card : ℝ)) =
      (((p + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) := by
    dsimp [δ]; field_simp [h2M_pos.ne']
  have hR : (2 * (M_mult : ℝ))⁻¹ * (2 * (M_mult : ℝ) * ((F + T).card : ℝ)) = ((F + T).card : ℝ) := by
    field_simp [h2M_pos.ne']
  rw [hL, hR] at hdiv
  exact hdiv

/-- Bounded descent for odd components with `n = 3` (`p = 1`). -/
private theorem odd_uniform_gap_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {T : Finset E} (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hConvPos : (T : Set E) ⊆ (convexHull ℝ (T : Set E)).extremePoints ℝ)
    (hcard : T.card = 2 * 1 + 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset E, (F : Set E) ⊆ interior K →
      (((1 + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) ≤ ((F + T).card : ℝ) := by
  obtain ⟨e, he⟩ := FiniteCount.exists_odd_pairing hK hT hNoT hcard
  let z : Comb.PairedLabel 1 := none
  let b : Comb.PairedLabel 1 := some (⟨0, Nat.zero_lt_one⟩, false)
  let a : Comb.PairedLabel 1 := some (⟨0, Nat.zero_lt_one⟩, true)
  have hlabel_cases : ∀ u : Comb.PairedLabel 1, u = z ∨ u = b ∨ u = a := by
    intro u
    rcases u with _ | ⟨k, bl⟩
    · exact Or.inl rfl
    · have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hk; cases bl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hzb : (e z).1 ≠ (e b).1 := fun h => by
    have := e.injective (Subtype.ext h); dsimp [z, b] at this; cases this
  have hza : (e z).1 ≠ (e a).1 := fun h => by
    have := e.injective (Subtype.ext h); dsimp [z, a] at this; cases this
  have hba : (e b).1 ≠ (e a).1 := fun h => by
    have := e.injective (Subtype.ext h); dsimp [b, a] at this; cases this
  obtain ⟨ℓ, hℓ_bz, hℓ_za⟩ := exists_linear_eq_two_lt_third hConvPos (e z).2 (e b).2 (e a).2 hzb hza hba
  let η : ℝ := ℓ (e a).1 - ℓ (e z).1
  have hη_pos : 0 < η := sub_pos.mpr hℓ_za
  obtain ⟨m_K, M_K, hK_bound⟩ := exists_min_max_on_convexBody hK ℓ
  let D₀ : ℕ := Nat.floor ((M_K - m_K) / η) + 1
  have hD₀_gt : ∀ x ∈ K, ℓ x - m_K < (D₀ : ℝ) * η := by
    intro x hx
    have h1 := hK_bound x hx
    have hfl : (M_K - m_K) / η < (D₀ : ℝ) := by
      dsimp [D₀]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : M_K - m_K < (D₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hfl
    linarith
  let M_mult : ℕ := (4 * D₀ + 1) ^ (T.card - 1) * (1 + T.card ^ 2 * 2 ^ 1)
  have hM_pos : 0 < M_mult := by dsimp [M_mult]; positivity
  let δ : ℝ := (2 * (M_mult : ℝ))⁻¹
  refine ⟨δ, by positivity, fun F hF => ?_⟩
  let R := F.filter (fun t => 2 ≤ missingCount F e t)
  let B := ∑ u ∈ F + T, ((repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u)
  let G := 2 * (F + T).card - (2 * 1 + 2) * F.card
  let C₀ := (F \ R).filter (fun t =>
    FiniteCount.shiftMap F e t a = none ∧
    FiniteCount.shiftMap F e t b = some a ∧
    FiniteCount.shiftMap F e t z = some a)
  -- Bound `#C₀ ≤ B` via injective map `t ↦ t + e a`
  have hC₀_le_B : C₀.card ≤ B := by
    have hC₀_surplus : ∀ t ∈ C₀, t + (e a).1 ∈ F + T ∧
        1 ≤ (repCount F T (t + (e a).1) - 1) * (repCount F T (t + (e a).1) - 2) -
          assignedCount K F e (t + (e a).1) := by
      intro t htC₀
      obtain ⟨htDiff, hDa, hDb, hDz⟩ := Finset.mem_filter.mp htC₀
      have htF : t ∈ F := (Finset.mem_sdiff.mp htDiff).1
      have ht_not_full : t ∉ fullOutSet K F e := by
        intro hf
        have hr0 := (Finset.mem_filter.mp hf).2
        have ha_mem : a ∈ Finset.univ.filter (fun u : Comb.PairedLabel 1 => FiniteCount.shiftMap F e t u = none) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDa⟩
        have := Finset.card_pos.mpr ⟨a, ha_mem⟩
        dsimp [missingCount] at hr0; omega
      obtain ⟨_, hmem_b⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) b a).mp hDb
      obtain ⟨_, hmem_z⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) z a).mp hDz
      let u := t + (e a).1
      let S_rep := (F ×ˢ T).filter (fun p' => p'.1 + p'.2 = u)
      let p1 : E × E := (t, (e a).1)
      let p2 : E × E := (t + (e a).1 - (e b).1, (e b).1)
      let p3 : E × E := (t + (e a).1 - (e z).1, (e z).1)
      have hp1 : p1 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, (e a).2⟩, rfl⟩
      have hp2 : p2 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_b, (e b).2⟩, by
        dsimp [p2, u]; abel⟩
      have hp3 : p3 ∈ S_rep := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_z, (e z).2⟩, by
        dsimp [p3, u]; abel⟩
      have h12 : p1 ≠ p2 := fun h => hba (congrArg Prod.snd h).symm
      have h13 : p1 ≠ p3 := fun h => hza (congrArg Prod.snd h).symm
      have h23 : p2 ≠ p3 := fun h => hzb (congrArg Prod.snd h).symm
      have hl3 : 3 ≤ repCount F T u := by
        have hsub : ({p1, p2, p3} : Finset (E × E)) ⊆ S_rep := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        calc 3 = ({p1, p2, p3} : Finset (E × E)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
          _ ≤ S_rep.card := Finset.card_le_card hsub
      have hass_le : assignedCount K F e u ≤ ((S_rep.erase p1).erase p3).card := by
        refine Finset.card_le_card_of_injOn (fun s => (s, (e (fullTarget F e s)).1)) ?_ ?_
        · intro s hs
          simp only [Finset.mem_coe] at hs ⊢
          obtain ⟨hs_full, hs_eq⟩ := Finset.mem_filter.mp hs
          obtain ⟨ha_ne, _, _, _, _⟩ := fullOut_structure hK hT hNoT hF e he hs_full
          have hsF : s ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs_full).1).1
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_erase.mpr ⟨fun heq1 => ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsF, (e _).2⟩, hs_eq⟩⟩⟩
          · exact ha_ne (e.injective (Subtype.ext (congrArg Prod.snd heq)))
          · have hst : s = t := congrArg Prod.fst heq1
            exact ht_not_full (hst ▸ hs_full)
        · intro s₁ _ s₂ _ heq; exact congrArg Prod.fst heq
      have hp3_er : p3 ∈ S_rep.erase p1 := Finset.mem_erase.mpr ⟨h13.symm, hp3⟩
      rw [Finset.card_erase_of_mem hp3_er, Finset.card_erase_of_mem hp1] at hass_le
      have hass_le' : assignedCount K F e u ≤ repCount F T u - 1 - 1 := hass_le
      refine ⟨Finset.mem_add.mpr ⟨t, htF, (e a).1, (e a).2, rfl⟩, ?_⟩
      have hmul_ge : repCount F T u - 1 ≤ (repCount F T u - 1) * (repCount F T u - 2) := by
        have h1 : 1 ≤ repCount F T u - 2 := by omega
        calc repCount F T u - 1 = (repCount F T u - 1) * 1 := (mul_one _).symm
          _ ≤ (repCount F T u - 1) * (repCount F T u - 2) := Nat.mul_le_mul_left _ h1
      change 1 ≤ (repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u
      omega
    have himg_sub : C₀.image (· + (e a).1) ⊆ F + T := fun u hu => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (hC₀_surplus t ht).1
    calc C₀.card = (C₀.image (· + (e a).1)).card :=
          (Finset.card_image_of_injective _ (add_left_injective _)).symm
      _ = ∑ _u ∈ C₀.image (· + (e a).1), 1 := by simp
      _ ≤ ∑ u ∈ C₀.image (· + (e a).1),
            ((repCount F T u - 1) * (repCount F T u - 2) - assignedCount K F e u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
          exact (hC₀_surplus t ht).2
      _ ≤ B := Finset.sum_le_sum_of_subset himg_sub
  -- 1-or-2-step descent from `F \ (R ∪ C₀)`:
  have hstep : ∀ t ∈ F, t ∉ R ∪ C₀ →
      (∃ w : Comb.PairedLabel 1, t + (e w).1 - (e a).1 ∈ F ∧ ℓ (e w).1 = ℓ (e z).1) ∨
      (∃ i j : Comb.PairedLabel 1, t + (e j).1 - (e i).1 ∈ R ∪ C₀) ∨
      (∃ i j w : Comb.PairedLabel 1,
        let t' := t + (e j).1 - (e i).1
        t' ∈ F ∧ t' + (e w).1 - (e a).1 ∈ F ∧ ℓ (e i).1 = ℓ (e j).1 ∧ ℓ (e w).1 = ℓ (e z).1) := by
    intro t htF htNot
    have htNotR : t ∉ R := fun h => htNot (Finset.mem_union_left _ h)
    have htNotC : t ∉ C₀ := fun h => htNot (Finset.mem_union_right _ h)
    cases hDa : FiniteCount.shiftMap F e t a with
    | some w =>
      obtain ⟨hwa, hmem⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) a w).mp hDa
      have hℓw : ℓ (e w).1 = ℓ (e z).1 := by
        rcases hlabel_cases w with rfl | rfl | rfl
        · rfl
        · exact hℓ_bz
        · exact (hwa rfl).elim
      exact Or.inl ⟨w, hmem, hℓw⟩
    | none =>
      have hdef_of_ne_a : ∀ u : Comb.PairedLabel 1, u ≠ a → FiniteCount.shiftMap F e t u ≠ none := by
        intro u hua hDu
        have hsub : ({a, u} : Finset (Comb.PairedLabel 1)) ⊆
            Finset.univ.filter (fun w => FiniteCount.shiftMap F e t w = none) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have h2 : 2 ≤ missingCount F e t := by
          calc 2 = ({a, u} : Finset (Comb.PairedLabel 1)).card := (Finset.card_pair hua.symm).symm
            _ ≤ missingCount F e t := Finset.card_le_card hsub
        exact htNotR (Finset.mem_filter.mpr ⟨htF, h2⟩)
      have hval := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he htF
      have hDb_ne : FiniteCount.shiftMap F e t b ≠ none := hdef_of_ne_a b (by intro h; dsimp [b, a] at h; cases h)
      have hDz_ne : FiniteCount.shiftMap F e t z ≠ none := hdef_of_ne_a z (by intro h; dsimp [z, a] at h; cases h)
      have hpath : ∃ i j : Comb.PairedLabel 1,
          ((i = b ∧ j = z) ∨ (i = z ∧ j = b)) ∧
          FiniteCount.shiftMap F e t i = some j ∧
          FiniteCount.shiftMap F e t j = some a := by
        cases hDb : FiniteCount.shiftMap F e t b with
        | none => exact (hDb_ne hDb).elim
        | some wb =>
          cases hDz : FiniteCount.shiftMap F e t z with
          | none => exact (hDz_ne hDz).elim
          | some wz =>
            have hwb_ne : wb ≠ b := ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) b wb).mp hDb).1
            have hwz_ne : wz ≠ z := ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) z wz).mp hDz).1
            rcases hlabel_cases wb with rfl | rfl | rfl
            · rcases hlabel_cases wz with rfl | rfl | rfl
              · exact (hwz_ne rfl).elim
              · exfalso
                obtain ⟨_, _, _, h2⟩ := hval.sep_recip b z hDb hDz
                dsimp [z] at h2; cases h2
              · exact ⟨b, z, Or.inl ⟨rfl, rfl⟩, hDb, hDz⟩
            · exact (hwb_ne rfl).elim
            · rcases hlabel_cases wz with rfl | rfl | rfl
              · exact (hwz_ne rfl).elim
              · exact ⟨z, b, Or.inr ⟨rfl, rfl⟩, hDz, hDb⟩
              · exfalso
                exact htNotC (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨htF, htNotR⟩, hDa, hDb, hDz⟩)
      obtain ⟨i, j, hij_cases, hDij, hDja⟩ := hpath
      obtain ⟨hji, ht'F⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) i j).mp hDij
      obtain ⟨_, hmem_ja⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF htF) j a).mp hDja
      let t' := t + (e j).1 - (e i).1
      by_cases ht'End : t' ∈ R ∪ C₀
      · exact Or.inr (Or.inl ⟨i, j, ht'End⟩)
      · right; right
        have ht'NotR : t' ∉ R := fun h => ht'End (Finset.mem_union_left _ h)
        cases hDa' : FiniteCount.shiftMap F e t' a with
        | some w =>
          obtain ⟨hwa, hmem_w⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht'F) a w).mp hDa'
          have hℓij : ℓ (e i).1 = ℓ (e j).1 := by
            rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hℓ_bz
            · exact hℓ_bz.symm
          have hℓw : ℓ (e w).1 = ℓ (e z).1 := by
            rcases hlabel_cases w with rfl | rfl | rfl
            · rfl
            · exact hℓ_bz
            · exact (hwa rfl).elim
          exact ⟨i, j, w, ht'F, hmem_w, hℓij, hℓw⟩
        | none =>
          exfalso
          have hval' := FiniteCount.validPartialMaps_lit_shift hK hT hNoT hF e he ht'F
          have hD'ji : FiniteCount.shiftMap F e t' j = some i :=
            (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht'F) j i).mpr
              ⟨hji.symm, by
                have : t' + (e i).1 - (e j).1 = t := by dsimp [t']; abel
                rw [this]; exact htF⟩
          have hi_ne_a : i ≠ a := by
            rcases hij_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · intro h; dsimp [b, a] at h; cases h
            · intro h; dsimp [z, a] at h; cases h
          have hD'i_ne : FiniteCount.shiftMap F e t' i ≠ none := by
            intro hDi'
            have hsub : ({a, i} : Finset (Comb.PairedLabel 1)) ⊆
                Finset.univ.filter (fun w => FiniteCount.shiftMap F e t' w = none) := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
            have h2 : 2 ≤ missingCount F e t' := by
              calc 2 = ({a, i} : Finset (Comb.PairedLabel 1)).card := (Finset.card_pair hi_ne_a.symm).symm
                _ ≤ missingCount F e t' := Finset.card_le_card hsub
            exact ht'NotR (Finset.mem_filter.mpr ⟨ht'F, h2⟩)
          have hD'ia : FiniteCount.shiftMap F e t' i = some a := by
            cases hDi' : FiniteCount.shiftMap F e t' i with
            | none => exact (hD'i_ne hDi').elim
            | some wi =>
              have hwi_ne : wi ≠ i :=
                ((FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht'F) i wi).mp hDi').1
              by_cases hwij : wi = j
              · subst wi
                obtain ⟨_, _, h1, h2⟩ := hval'.sep_recip i j hDi' hD'ji
                rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · dsimp [z] at h2; cases h2
                · dsimp [z] at h1; cases h1
              · rcases hlabel_cases wi with rfl | rfl | rfl
                · rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hwij rfl).elim
                  · exact (hwi_ne rfl).elim
                · rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hwi_ne rfl).elim
                  · exact (hwij rfl).elim
                · rfl
          obtain ⟨_, hmem_ia'⟩ := (FiniteCount.shiftMap_eq_some_iff hT hNoT hF e (hF ht'F) i a).mp hD'ia
          have hshort : FiniteCount.IsShortPair K (e i).1 (e j).1 := by
            refine ⟨fun h => hji (e.injective (Subtype.ext h.symm)),
              t + (e a).1 - (e j).1, hF hmem_ja, t' + (e a).1 - (e i).1, hF hmem_ia', ?_⟩
            dsimp [t']; module
          obtain ⟨_, _, h1, h2⟩ := he i j hshort
          rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp [z] at h2; cases h2
          · dsimp [z] at h1; cases h1
  -- Descent induction: `ℓ t - m_K < k * η → t` reaches `R ∪ C₀` in `≤ 2 * k` steps
  have hdesc : ∀ (k : ℕ) (t : E), t ∈ F → ℓ t - m_K < (k : ℝ) * η →
      ∃ s ∈ R ∪ C₀, ∃ c : ↥(T.erase (e z).1) → ℤ,
        (∀ u, -((2 * k : ℕ) : ℤ) ≤ c u ∧ c u ≤ ((2 * k : ℕ) : ℤ)) ∧
        t = s + ∑ u : ↥(T.erase (e z).1), c u • (u.1 - (e z).1) := by
    intro k
    induction k with
    | zero =>
      intro t htF hlt
      exfalso
      have := (hK_bound t (interior_subset (hF htF))).1
      simp only [Nat.cast_zero, zero_mul] at hlt
      linarith
    | succ k ih =>
      intro t htF hlt
      by_cases htEnd : t ∈ R ∪ C₀
      · exact ⟨t, htEnd, fun _ => 0, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, by simp⟩
      · rcases hstep t htF htEnd with ⟨w, ht'F, hℓw⟩ | ⟨i, j, ht'End⟩ | ⟨i, j, w, ht'F, ht''F, hℓij, hℓw⟩
        · let t' := t + (e w).1 - (e a).1
          have hlt' : ℓ t' - m_K < (k : ℝ) * η := by
            have : ℓ t' = ℓ t + ℓ (e w).1 - ℓ (e a).1 := by dsimp [t']; rw [map_sub, map_add]
            dsimp [η] at hlt ⊢; push_cast at hlt; linarith
          obtain ⟨s, hs, c, hcb, ht'eq⟩ := ih t' ht'F hlt'
          obtain ⟨c', hc'b, hteq⟩ := lattice_step_add (z₀ := (e z).1) (e a).2 (e w).2
            (show t = t' + ((e a).1 - (e w).1) by dsimp [t']; abel) ⟨c, hcb, ht'eq⟩
          refine ⟨s, hs, c', fun u => ?_, hteq⟩
          have := hc'b u; omega
        · let t' := t + (e j).1 - (e i).1
          have hc0 : ∃ c : ↥(T.erase (e z).1) → ℤ,
              (∀ u, -((0 : ℕ) : ℤ) ≤ c u ∧ c u ≤ ((0 : ℕ) : ℤ)) ∧
              t' = t' + ∑ u : ↥(T.erase (e z).1), c u • (u.1 - (e z).1) :=
            ⟨fun _ => 0, fun _ => ⟨le_rfl, le_rfl⟩, by simp⟩
          obtain ⟨c', hc'b, hteq⟩ := lattice_step_add (z₀ := (e z).1) (e i).2 (e j).2
            (show t = t' + ((e i).1 - (e j).1) by dsimp [t']; abel) hc0
          refine ⟨t', ht'End, c', fun u => ?_, hteq⟩
          have := hc'b u; omega
        · let t' := t + (e j).1 - (e i).1
          let t'' := t' + (e w).1 - (e a).1
          have hlt'' : ℓ t'' - m_K < (k : ℝ) * η := by
            have h1 : ℓ t' = ℓ t := by
              dsimp [t']; rw [map_sub, map_add]; linarith
            have h2 : ℓ t'' = ℓ t' + ℓ (e w).1 - ℓ (e a).1 := by dsimp [t'']; rw [map_sub, map_add]
            dsimp [η] at hlt ⊢; push_cast at hlt; linarith
          obtain ⟨s, hs, c, hcb, ht''eq⟩ := ih t'' ht''F hlt''
          obtain ⟨c₁, hc₁b, ht'eq⟩ := lattice_step_add (z₀ := (e z).1) (e a).2 (e w).2
            (show t' = t'' + ((e a).1 - (e w).1) by dsimp [t'']; abel) ⟨c, hcb, ht''eq⟩
          obtain ⟨c₂, hc₂b, hteq⟩ := lattice_step_add (z₀ := (e z).1) (e i).2 (e j).2
            (show t = t' + ((e i).1 - (e j).1) by dsimp [t']; abel) ⟨c₁, hc₁b, ht'eq⟩
          refine ⟨s, hs, c₂, fun u => ?_, hteq⟩
          have := hc₂b u; omega
  have hF_bound : F.card ≤ (2 * (2 * D₀) + 1) ^ (T.card - 1) * (R ∪ C₀).card :=
    card_le_of_bounded_lattice T (e z).1 (e z).2 F (R ∪ C₀) (2 * D₀)
      (fun t htF => hdesc D₀ t htF (hD₀_gt t (interior_subset (hF htF))))
  have hRC_le : (R ∪ C₀).card ≤ (1 + T.card ^ 2 * 2 ^ 1) * G := by
    have hsur : R.card + B ≤ G + (badSetAPlus K F e).card := (surplus_master_bound hK hT hNoT hF e he).2
    have hAp : (badSetAPlus K F e).card ≤ T.card ^ 2 * 2 ^ 1 * G := (badSetAPlus_bounds hK hT hNoT hF e he).2.2
    have hun := Finset.card_union_le R C₀
    have hmul : (1 + T.card ^ 2 * 2 ^ 1) * G = G + T.card ^ 2 * 2 ^ 1 * G := by ring
    omega
  have hF_le_MG : F.card ≤ M_mult * G := by
    have h4 : 2 * (2 * D₀) + 1 = 4 * D₀ + 1 := by ring
    rw [h4] at hF_bound
    calc F.card ≤ (4 * D₀ + 1) ^ (T.card - 1) * (R ∪ C₀).card := hF_bound
      _ ≤ (4 * D₀ + 1) ^ (T.card - 1) * ((1 + T.card ^ 2 * 2 ^ 1) * G) :=
          Nat.mul_le_mul_left _ hRC_le
      _ = M_mult * G := by dsimp [M_mult]; ring
  have hodd := FiniteCount.finite_odd_bound hK hT hNoT hcard hF
  have hG_add : (2 * 1 + 2) * F.card + G = 2 * (F + T).card := by dsimp [G]; omega
  have hN_final : (2 * M_mult * (1 + 1) + 1) * F.card ≤ 2 * M_mult * (F + T).card := by
    have h1 : 2 * M_mult * (1 + 1) * F.card + M_mult * G = 2 * M_mult * (F + T).card := by
      have : 2 * M_mult * (F + T).card = M_mult * (2 * (F + T).card) := by ring
      rw [this, ← hG_add]; ring
    have h2 : (2 * M_mult * (1 + 1) + 1) * F.card = 2 * M_mult * (1 + 1) * F.card + F.card := by ring
    omega
  have hR_final : (2 * (M_mult : ℝ) * ((1 + 1 : ℕ) : ℝ) + 1) * (F.card : ℝ) ≤
      2 * (M_mult : ℝ) * ((F + T).card : ℝ) := by exact_mod_cast hN_final
  have h2M_pos : (0 : ℝ) < 2 * (M_mult : ℝ) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hR_final (inv_nonneg.mpr h2M_pos.le)
  have hL : (2 * (M_mult : ℝ))⁻¹ * ((2 * (M_mult : ℝ) * ((1 + 1 : ℕ) : ℝ) + 1) * (F.card : ℝ)) =
      (((1 + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) := by
    dsimp [δ]; field_simp [h2M_pos.ne']
  have hR : (2 * (M_mult : ℝ))⁻¹ * (2 * (M_mult : ℝ) * ((F + T).card : ℝ)) = ((F + T).card : ℝ) := by
    field_simp [h2M_pos.ne']
  rw [hL, hR] at hdiv
  exact hdiv

/-- Uniform gap for any odd component `T` of size `2p + 1` (`p ≥ 1`) in convex position. -/
private theorem odd_component_uniform_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {T : Finset E} (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hConvPos : (T : Set E) ⊆ (convexHull ℝ (T : Set E)).extremePoints ℝ)
    {p : ℕ} (hp1 : 1 ≤ p) (hcard : T.card = 2 * p + 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset E, (F : Set E) ⊆ interior K →
      (((p + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) ≤ ((F + T).card : ℝ) := by
  by_cases hp2 : 2 ≤ p
  · exact odd_uniform_gap_ge_five hK hT hNoT hConvPos hp2 hcard
  · have hp_eq : p = 1 := by omega
    subst hp_eq
    exact odd_uniform_gap_three hK hT hNoT hConvPos hcard

end OddComponentGap

/-- Uniform finite-set gap `\eqref{M-finitegap}` in convex-position generality:
if `S ⊆ ∂K` is finite, in convex position (`S ⊆ ext(conv S)`), has no lit triple, and
contains a compatible pair, then there exists `δ > 0` (depending only on `K, S`) such that
`#(F + S) ≥ (m(S) + δ) · #F` for every finite `F ⊆ int K`. -/
theorem finite_uniform_gap_convex_position {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hConvPos : (S : Set E) ⊆ (convexHull ℝ (S : Set E)).extremePoints ℝ)
    (hNoT : NoLitTriple K (S : Set E))
    (hCompat : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset E, (F : Set E) ⊆ interior K →
      ((minLights K (S : Set E) : ℝ) + δ) * (F.card : ℝ) ≤ ((F + S).card : ℝ) := by
  let G := compatGraph K S
  obtain ⟨B, hB_odd, hB_eq⟩ := Comb.exists_tutte_berge_all_odd G
  let H := G.induce {v : S | v ∉ B}
  let compSet (C : H.ConnectedComponent) : Finset E :=
    S.filter (fun x => ∃ (hx : x ∈ S) (hB : ⟨x, hx⟩ ∉ B),
      H.connectedComponentMk ⟨⟨x, hx⟩, hB⟩ = C)
  have hcomp_sub : ∀ C : H.ConnectedComponent, compSet C ⊆ S := fun _ => Finset.filter_subset _ _
  have hcomp_card : ∀ C : H.ConnectedComponent, (compSet C).card = Nat.card C.supp := by
    intro C
    have : (compSet C).card = (Finset.univ.filter (fun v : {v : S | v ∉ B} =>
        H.connectedComponentMk v = C)).card := by
      refine Finset.card_bij (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        (Finset.mem_filter.mp hx).2.choose_spec.choose⟩) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec.choose_spec⟩
      · intro _ _ _ _ h; exact congrArg (fun v => v.1.1) h
      · intro v hv
        exact ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    rw [this, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter (fun v : {v : S | v ∉ B} => H.connectedComponentMk v = C))
      (fun v => by simp [SimpleGraph.ConnectedComponent.mem_supp_iff])]
  have hmin_eq : 2 * minLights K (S : Set E) = ∑ C : H.ConnectedComponent, ((compSet C).card + 1) := by
    rw [minLights_eq_sub_maxMatchingCard hdim hK hS hNoT]
    rw [Fintype.card_coe] at hB_eq
    rw [hB_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    congr 1
    have hdisj_c : Set.PairwiseDisjoint (Set.univ : Set H.ConnectedComponent) compSet := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.choose_spec.choose_spec.symm.trans
        (Finset.mem_filter.mp hx2).2.choose_spec.choose_spec)
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj_c (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
    have hbi_eq : Finset.univ.biUnion compSet = S \ B.image Subtype.val := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨_, hxS, _, hxB, _⟩
        exact ⟨hxS, fun ⟨y, hyB, hyx⟩ => hxB (by
          have : (⟨x, hxS⟩ : S) = y := Subtype.ext hyx.symm
          rwa [this])⟩
      · rintro ⟨hxS, hnotB⟩
        have hxB : (⟨x, hxS⟩ : S) ∉ B := fun h => hnotB ⟨⟨x, hxS⟩, h, rfl⟩
        exact ⟨H.connectedComponentMk ⟨⟨x, hxS⟩, hxB⟩, hxS, hxS, hxB, rfl⟩
    rw [hbi_eq, Finset.card_sdiff_of_subset (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2),
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hdisj_F : ∀ F : Finset E, (F : Set E) ⊆ interior K →
      Set.PairwiseDisjoint (Set.univ : Set H.ConnectedComponent) (fun C => F + compSet C) := by
    intro F hF C₁ _ C₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, ht₁, x₁, hx₁, rfl⟩ := Finset.mem_add.mp hz1
    obtain ⟨t₂, ht₂, x₂, hx₂, hteq⟩ := Finset.mem_add.mp hz2
    obtain ⟨hx₁S, _, hx₁B, hC₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂S, _, hx₂B, hC₂⟩ := Finset.mem_filter.mp hx₂
    have hcomp_ne : (⟨⟨x₁, hx₁S⟩, hx₁B⟩ : {v : S | v ∉ B}) ≠ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ := by
      intro h; apply hne; rw [← hC₁, ← hC₂, h]
    have hx_ne : x₁ ≠ x₂ := fun h => hcomp_ne (Subtype.ext (Subtype.ext h))
    have hcompat := (areCompatible_iff_inter_interior_nonempty hK
      (hK.frontier_subset (hS hx₁S)) (hK.frontier_subset (hS hx₂S)) hx_ne).mpr
      ⟨t₁ + x₁, ⟨t₁, hF ht₁, rfl⟩, ⟨t₂, hF ht₂, hteq⟩⟩
    exact hne (hC₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
      (show H.Adj ⟨⟨x₁, hx₁S⟩, hx₁B⟩ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ from hcompat).reachable).trans hC₂))
  have hcomp_bound : ∀ F : Finset E, (F : Set E) ⊆ interior K → ∀ C : H.ConnectedComponent,
      ((compSet C).card + 1) * F.card ≤ 2 * (F + compSet C).card := by
    intro F hF C
    obtain ⟨pC, hpC⟩ := hB_odd C
    have hcardC : (compSet C).card = 2 * pC + 1 := (hcomp_card C).trans hpC
    have hodd := FiniteCount.finite_odd_bound hK ((Finset.coe_subset.mpr (hcomp_sub C)).trans hS)
      (fun u a ha b hb c hc => hNoT u a (hcomp_sub C ha) b (hcomp_sub C hb) c (hcomp_sub C hc))
      hcardC hF
    rw [hcardC]
    have hmul : (2 * pC + 1 + 1) * F.card = 2 * ((pC + 1) * F.card) := by ring
    omega
  by_cases hbig : ∃ C₀ : H.ConnectedComponent, 3 ≤ (compSet C₀).card
  · -- Case 1: Some odd component `T = compSet C₀` has size `2p + 1 ≥ 3`
    obtain ⟨C₀, hC₀_ge3⟩ := hbig
    let T := compSet C₀
    obtain ⟨p, hp⟩ := hB_odd C₀
    have hT_card : T.card = 2 * p + 1 := (hcomp_card C₀).trans hp
    have hp1 : 1 ≤ p := by change 3 ≤ T.card at hC₀_ge3; omega
    obtain ⟨δ, hδpos, hT_gap⟩ := odd_component_uniform_gap hK
      ((Finset.coe_subset.mpr (hcomp_sub C₀)).trans hS)
      (fun u a ha b hb c hc => hNoT u a (hcomp_sub C₀ ha) b (hcomp_sub C₀ hb) c (hcomp_sub C₀ hc))
      (convPos_subset (hcomp_sub C₀) hConvPos) hp1 hT_card
    refine ⟨δ, hδpos, fun F hF => ?_⟩
    have hsum_card_le : ∑ C : H.ConnectedComponent, (F + compSet C).card ≤ (F + S).card := by
      rw [← Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj_F F hF (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
      exact Finset.card_le_card fun z hz => by
        obtain ⟨C, _, hzC⟩ := Finset.mem_biUnion.mp hz
        exact Finset.add_subset_add Finset.Subset.rfl (hcomp_sub C) hzC
    have hsum_R : (∑ C : H.ConnectedComponent, ((F + compSet C).card : ℝ)) ≤ ((F + S).card : ℝ) := by
      exact_mod_cast hsum_card_le
    have hrest : ∑ C ∈ Finset.univ.erase C₀, (((compSet C).card + 1 : ℕ) : ℝ) / 2 * (F.card : ℝ) ≤
        ∑ C ∈ Finset.univ.erase C₀, ((F + compSet C).card : ℝ) := by
      refine Finset.sum_le_sum fun C _ => ?_
      have hbR : (((compSet C).card + 1 : ℕ) : ℝ) * (F.card : ℝ) ≤ 2 * ((F + compSet C).card : ℝ) := by
        exact_mod_cast hcomp_bound F hF C
      linarith
    have hC0_term : (((compSet C₀).card + 1 : ℕ) : ℝ) / 2 = ((p + 1 : ℕ) : ℝ) := by
      have : (compSet C₀).card + 1 = 2 * (p + 1) := by change T.card + 1 = 2 * (p + 1); omega
      rw [this]; push_cast; ring
    have htot_m : (minLights K (S : Set E) : ℝ) =
        (((compSet C₀).card + 1 : ℕ) : ℝ) / 2 +
          ∑ C ∈ Finset.univ.erase C₀, (((compSet C).card + 1 : ℕ) : ℝ) / 2 := by
      have h1 : (2 : ℝ) * (minLights K (S : Set E) : ℝ) =
          ∑ C : H.ConnectedComponent, (((compSet C).card + 1 : ℕ) : ℝ) := by exact_mod_cast hmin_eq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)] at h1
      rw [← Finset.sum_div]
      linarith
    have hsplit_sum : ∑ C : H.ConnectedComponent, ((F + compSet C).card : ℝ) =
        ((F + T).card : ℝ) + ∑ C ∈ Finset.univ.erase C₀, ((F + compSet C).card : ℝ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ C₀)).symm
    calc ((minLights K (S : Set E) : ℝ) + δ) * (F.card : ℝ)
        = (((p + 1 : ℕ) : ℝ) + δ) * (F.card : ℝ) +
            ∑ C ∈ Finset.univ.erase C₀, (((compSet C).card + 1 : ℕ) : ℝ) / 2 * (F.card : ℝ) := by
          rw [htot_m, hC0_term, add_assoc, add_mul, add_mul, Finset.sum_mul]; ring
      _ ≤ ((F + T).card : ℝ) + ∑ C ∈ Finset.univ.erase C₀, ((F + compSet C).card : ℝ) :=
          add_le_add (hT_gap F hF) hrest
      _ = ∑ C : H.ConnectedComponent, ((F + compSet C).card : ℝ) := hsplit_sum.symm
      _ ≤ ((F + S).card : ℝ) := hsum_R
  · -- Case 2: All components are singletons, so `B` must be nonempty!
    push Not at hbig
    have hBne : B.Nonempty := by
      by_contra hBemp
      rw [Finset.not_nonempty_iff_eq_empty] at hBemp
      obtain ⟨x, hxS, y, hyS, hcompat⟩ := hCompat
      have hxB : (⟨x, hxS⟩ : S) ∉ B := by simp [hBemp]
      have hyB : (⟨y, hyS⟩ : S) ∉ B := by simp [hBemp]
      let C₀ := H.connectedComponentMk ⟨⟨x, hxS⟩, hxB⟩
      have hxC : x ∈ compSet C₀ := Finset.mem_filter.mpr ⟨hxS, hxS, hxB, rfl⟩
      have hyC : y ∈ compSet C₀ := Finset.mem_filter.mpr ⟨hyS, hyS, hyB,
        SimpleGraph.ConnectedComponent.eq.mpr
          (show H.Adj ⟨⟨y, hyS⟩, hyB⟩ ⟨⟨x, hxS⟩, hxB⟩ from
            ⟨hcompat.1.symm, let ⟨u, hu1, hu2⟩ := hcompat.2; ⟨u, hu2, hu1⟩⟩).reachable⟩
      have hge2 : 2 ≤ (compSet C₀).card :=
        Finset.one_lt_card.mpr ⟨x, hxC, y, hyC, hcompat.1⟩
      obtain ⟨pC, hpC⟩ := hB_odd C₀
      have hcardC : (compSet C₀).card = 2 * pC + 1 := (hcomp_card C₀).trans hpC
      have hlt3 := hbig C₀
      omega
    obtain ⟨v_sub, hvB⟩ := hBne
    let v : E := v_sub.1
    have hvS : v ∈ S := v_sub.2
    obtain ⟨ℓ, hℓ_max⟩ := FiniteCount.exists_strict_max_linear_of_extreme hvS (hConvPos hvS)
    have hother_ne : (S.erase v).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hCompat
      by_cases hxv : x = v
      · exact ⟨y, Finset.mem_erase.mpr ⟨hxv ▸ hxy.1.symm, hy⟩⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
    let η : ℝ := ℓ v - (S.erase v).sup' hother_ne ℓ
    have hη_pos : 0 < η := by
      obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hother_ne ℓ
      dsimp [η]; rw [hyeq]
      linarith [hℓ_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
    obtain ⟨m_K, M_K, hK_bound⟩ := exists_min_max_on_convexBody hK ℓ
    let D₀ : ℕ := Nat.floor ((M_K - m_K) / η) + 1
    have hD₀_gt : ∀ x ∈ K, M_K - ℓ x < (D₀ : ℝ) * η := by
      intro x hx
      have h1 := hK_bound x hx
      have hfl : (M_K - m_K) / η < (D₀ : ℝ) := by
        dsimp [D₀]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : M_K - m_K < (D₀ : ℝ) * η := (div_lt_iff₀ hη_pos).mp hfl
      linarith
    let M_mult : ℕ := (2 * D₀ + 1) ^ (S.card - 1)
    have hM_pos : 0 < M_mult := by dsimp [M_mult]; positivity
    let δ : ℝ := (M_mult : ℝ)⁻¹
    refine ⟨δ, by positivity, fun F hF => ?_⟩
    let Excl := F.filter (fun t => ∀ t' ∈ F, ∀ y ∈ S, t' + y = t + v → y = v)
    -- Ascent induction: `M_K - ℓ t < k * η → t` reaches `Excl` in `≤ k` steps
    have hasc : ∀ (k : ℕ) (t : E), t ∈ F → M_K - ℓ t < (k : ℝ) * η →
        ∃ s ∈ Excl, ∃ c : ↥(S.erase v) → ℤ,
          (∀ u, -(k : ℤ) ≤ c u ∧ c u ≤ (k : ℤ)) ∧
          t = s + ∑ u : ↥(S.erase v), c u • (u.1 - v) := by
      intro k
      induction k with
      | zero =>
        intro t htF hlt
        exfalso
        have := (hK_bound t (interior_subset (hF htF))).2
        simp only [Nat.cast_zero, zero_mul] at hlt
        linarith
      | succ k ih =>
        intro t htF hlt
        by_cases htE : t ∈ Excl
        · exact ⟨t, htE, fun _ => 0, fun _ => ⟨by dsimp; omega, by dsimp; omega⟩, by simp⟩
        · have hex : ∃ t' ∈ F, ∃ y ∈ S, t' + y = t + v ∧ y ≠ v := by
            by_contra hno; push Not at hno
            exact htE (Finset.mem_filter.mpr ⟨htF, hno⟩)
          obtain ⟨t', ht'F, y, hyS, hteq, hyv⟩ := hex
          have hℓy : ℓ y ≤ ℓ v - η := by
            dsimp [η]; linarith [Finset.le_sup' ℓ (Finset.mem_erase.mpr ⟨hyv, hyS⟩)]
          have hℓt' : ℓ t' + ℓ y = ℓ t + ℓ v := by rw [← map_add, ← map_add, hteq]
          have hlt' : M_K - ℓ t' < (k : ℝ) * η := by push_cast at hlt; linarith
          obtain ⟨s, hs, c, hcb, ht'eq⟩ := ih t' ht'F hlt'
          obtain ⟨c', hc'b, hteq'⟩ := lattice_step_add (z₀ := v) hyS hvS
            (show t = t' + (y - v) by rw [← add_sub_assoc, hteq]; abel) ⟨c, hcb, ht'eq⟩
          exact ⟨s, hs, c', hc'b, hteq'⟩
    have hF_le : F.card ≤ M_mult * Excl.card :=
      card_le_of_bounded_lattice S v hvS F Excl D₀
        (fun t htF => hasc D₀ t htF (hD₀_gt t (interior_subset (hF htF))))
    have hdisj_E : Disjoint (Excl.image (· + v))
        (Finset.univ.biUnion (fun C : H.ConnectedComponent => F + compSet C)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨t, htE, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨C, _, hzC⟩ := Finset.mem_biUnion.mp hz2
      obtain ⟨t', ht'F, y, hyC, hteq⟩ := Finset.mem_add.mp hzC
      obtain ⟨hyS, _, hyNotB, _⟩ := Finset.mem_filter.mp hyC
      have hyv : y = v := (Finset.mem_filter.mp htE).2 t' ht'F y hyS hteq
      have : (⟨y, hyS⟩ : S) = v_sub := Subtype.ext hyv
      exact hyNotB (this ▸ hvB)
    have hunion_sub : Excl.image (· + v) ∪
        Finset.univ.biUnion (fun C : H.ConnectedComponent => F + compSet C) ⊆ F + S := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨t, htE, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_add.mpr ⟨t, (Finset.mem_filter.mp htE).1, v, hvS, rfl⟩
      · obtain ⟨C, _, hzC⟩ := Finset.mem_biUnion.mp h2
        exact Finset.add_subset_add Finset.Subset.rfl (hcomp_sub C) hzC
    have hcard_comb : Excl.card + ∑ C : H.ConnectedComponent, (F + compSet C).card ≤ (F + S).card := by
      calc Excl.card + ∑ C : H.ConnectedComponent, (F + compSet C).card
          = (Excl.image (· + v)).card +
              (Finset.univ.biUnion (fun C : H.ConnectedComponent => F + compSet C)).card := by
            rw [Finset.card_image_of_injective _ (add_left_injective v),
              Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj_F F hF (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
        _ = (Excl.image (· + v) ∪
              Finset.univ.biUnion (fun C : H.ConnectedComponent => F + compSet C)).card :=
            (Finset.card_union_of_disjoint hdisj_E).symm
        _ ≤ (F + S).card := Finset.card_le_card hunion_sub
    have hsum_c : minLights K (S : Set E) * F.card ≤ ∑ C : H.ConnectedComponent, (F + compSet C).card := by
      have h1 : ∑ C : H.ConnectedComponent, ((compSet C).card + 1) * F.card ≤
          2 * ∑ C : H.ConnectedComponent, (F + compSet C).card := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C _ => hcomp_bound F hF C
      rw [← Finset.sum_mul, ← hmin_eq, mul_assoc] at h1
      omega
    have hN : M_mult * minLights K (S : Set E) * F.card + F.card ≤ M_mult * (F + S).card := by
      have h1 : M_mult * (minLights K (S : Set E) * F.card + Excl.card) ≤ M_mult * (F + S).card :=
        Nat.mul_le_mul_left M_mult (by omega)
      rw [Nat.mul_add, ← Nat.mul_assoc] at h1
      omega
    have hR : ((M_mult : ℝ) * (minLights K (S : Set E) : ℝ) + 1) * (F.card : ℝ) ≤
        (M_mult : ℝ) * ((F + S).card : ℝ) := by
      have hN' : (M_mult * minLights K (S : Set E) + 1) * F.card ≤ M_mult * (F + S).card := by
        have : (M_mult * minLights K (S : Set E) + 1) * F.card =
            M_mult * minLights K (S : Set E) * F.card + F.card := by ring
        omega
      exact_mod_cast hN'
    have hM_R_pos : (0 : ℝ) < (M_mult : ℝ) := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hM_R_pos.le)
    have hL : (M_mult : ℝ)⁻¹ * (((M_mult : ℝ) * (minLights K (S : Set E) : ℝ) + 1) * (F.card : ℝ)) =
        ((minLights K (S : Set E) : ℝ) + δ) * (F.card : ℝ) := by
      dsimp [δ]; field_simp [hM_R_pos.ne']
    have hR' : (M_mult : ℝ)⁻¹ * ((M_mult : ℝ) * ((F + S).card : ℝ)) = ((F + S).card : ℝ) := by
      field_simp [hM_R_pos.ne']
    linarith

/-- Uniform measure gap in convex-position generality (polymorphic over `E`). -/
theorem uniform_measure_gap_convex_position {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K)
    (hConvPos : (S : Set E) ⊆ (convexHull ℝ (S : Set E)).extremePoints ℝ)
    (hNoT : NoLitTriple K (S : Set E))
    (hCompat : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior K) = 1 →
        (minLights K (S : Set E) : ℝ) + δ ≤ translateEnvelope μ (S : Set E) := by
  obtain ⟨δ, hδpos, hfin⟩ := finite_uniform_gap_convex_position hdim hK hS hConvPos hNoT hCompat
  have hSne : S.Nonempty := let ⟨x, hx, _⟩ := hCompat; ⟨x, hx⟩
  refine ⟨δ, hδpos, fun μ hprob hμ => ?_⟩
  have hL := MeasurePass.lemma_L_pass hSne isOpen_interior.measurableSet MeasurableSet.empty
    (Set.empty_subset _) ((minLights K (S : Set E) : ℝ) + δ) 0
    (fun F hF => by
      have h1 := hfin F hF
      simp only [zero_mul, add_zero]
      convert h1) μ hprob hμ
  simpa using hL

/-- **Theorem 1.6 (`\label{measure}`):** Full proof. -/
theorem theorem_1_6_proof {d : ℕ} (hd : 1 ≤ d) {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ frontier K) (hNoTriple : NoLitTriple K X) :
    (∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K X : ℝ) ≤ translateEnvelope μ X) ∧
    (X ⊆ K.extremePoints ℝ → (∃ x ∈ X, ∃ y ∈ X, AreCompatible K x y) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
          (minLights K X : ℝ) + δ ≤ translateEnvelope μ X) ∧
    ((∀ x ∈ X, ∀ y ∈ X, ¬ AreCompatible K x y) →
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
        translateEnvelope μ X = (minLights K X : ℝ) ∧
        minLights K X = X.ncard) := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa [Module.finrank_fin_fun] using hd
  have hXfin : X.Finite := NoLitTriple.finite hd hK hX hNoTriple
  let S : Finset (Fin d → ℝ) := hXfin.toFinset
  have hS_eq : (S : Set (Fin d → ℝ)) = X := hXfin.coe_toFinset
  have hS_front : (S : Set (Fin d → ℝ)) ⊆ frontier K := hS_eq.symm ▸ hX
  have hS_noT : NoLitTriple K (S : Set (Fin d → ℝ)) := hS_eq.symm ▸ hNoTriple
  refine ⟨?_, ?_, ?_⟩
  · intro μ hprob hμ
    rw [← hS_eq]
    exact FiniteCount.envelope_ge_minLights hdim hK hS_front hS_noT μ hμ
  · intro hExt hCompat
    have hS_ext : (S : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ := hS_eq.symm ▸ hExt
    have hS_compat : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hCompat
      exact ⟨x, hXfin.mem_toFinset.mpr hx, y, hXfin.mem_toFinset.mpr hy, hxy⟩
    obtain ⟨δ, hδpos, hgap⟩ := uniform_measure_gap_convex_position hdim hK hS_front
      (convPos_of_extremePoints hK hS_ext) hS_noT hS_compat
    refine ⟨δ, hδpos, fun μ hprob hμ => ?_⟩
    rw [← hS_eq]
    exact hgap μ hprob hμ
  · intro hIncompat μ hprob hμ
    have hAnt : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → AreAntipodal K x y := fun x hx y hy hxy =>
      (not_areCompatible_iff_areAntipodal hK (hS_front hx) (hS_front hy) hxy).mp
        (hIncompat x (hXfin.mem_toFinset.mp hx) y (hXfin.mem_toFinset.mp hy))
    rw [← hS_eq]
    have hV := translateEnvelope_eq_card_of_pairwise_antipodal hK
      (hS_front.trans hK.frontier_subset) hAnt μ hμ
    have hm := minLights_eq_card_of_pairwise_antipodal hdim hK hS_front hAnt
    rw [hV, hm, Set.ncard_coe_finset]
    exact ⟨rfl, rfl⟩

/-- **Theorem 1.1 (`\label{main}`):** Derived from Theorem 1.6 (applied to normalized
Lebesgue measure on `int K`) and Theorem 1.5 (`Isolated.theorem_1_5_proof`). -/
theorem theorem_1_1_proof {d : ℕ} (hd : 1 ≤ d) {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ frontier K) (hNoTriple : NoLitTriple K X) :
    X.Finite ∧
    ((minLights K X : ℝ) ≤ volRatio K X ∧ volRatio K X ≤ (2 : ℝ) ^ d) ∧
    (X ⊆ K.extremePoints ℝ →
      ((minLights K X : ℝ) = volRatio K X ↔ ∀ x ∈ X, ∀ y ∈ X, ¬ AreCompatible K x y)) ∧
    (minLights K X = 2 ^ d ↔ IsParallelotope K ∧ K.extremePoints ℝ ⊆ X) := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa [Module.finrank_fin_fun] using hd
  have hXfin : X.Finite := NoLitTriple.finite hd hK hX hNoTriple
  let S : Finset (Fin d → ℝ) := hXfin.toFinset
  have hS_eq : (S : Set (Fin d → ℝ)) = X := hXfin.coe_toFinset
  obtain ⟨μ, hμ_prob, hμ_int, hμ_eq⟩ := exists_uniform_measure_eq_volRatio hK
  have hV_eq : translateEnvelope μ X = volRatio K X := by
    rw [← hS_eq]; exact hμ_eq S
  obtain ⟨h16_1, h16_2, h16_3⟩ := theorem_1_6_proof hd hK hX hNoTriple
  have hm_le_V : (minLights K X : ℝ) ≤ volRatio K X := by
    rw [← hV_eq]; exact h16_1 μ hμ_prob hμ_int
  have hV_le_2d : volRatio K X ≤ (2 : ℝ) ^ d :=
    volRatio_le_two_pow hK (hX.trans hK.frontier_subset)
  refine ⟨hXfin, ⟨hm_le_V, hV_le_2d⟩, ?_, ?_⟩
  · intro hExt
    constructor
    · intro heq x hx y hy hcompat
      obtain ⟨δ, hδpos, hgap⟩ := h16_2 hExt ⟨x, hx, y, hy, hcompat⟩
      have h1 := hgap μ hμ_prob hμ_int
      rw [hV_eq] at h1
      linarith
    · intro hIncompat
      have h1 := (h16_3 hIncompat μ hμ_prob hμ_int).1
      rw [hV_eq] at h1
      exact h1.symm
  · constructor
    · intro hm_eq
      have hV_eq_2d : volRatio K X = (2 : ℝ) ^ d := by
        have hmR : (minLights K X : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hm_eq
        linarith
      have hadd_eq : K + X = (2 : ℝ) • K :=
        volRatio_eq_two_pow_imp_add_eq hK hXfin (hX.trans hK.frontier_subset) hV_eq_2d
      have hExtSub : K.extremePoints ℝ ⊆ X := by
        intro v hv
        have h2v : (2 : ℝ) • v ∈ K + X := by
          rw [hadd_eq]; exact Set.smul_mem_smul_set hv.1
        obtain ⟨k, hk, x, hx, hkx⟩ := Set.mem_add.mp h2v
        have hseg : v ∈ openSegment ℝ x k := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • k) = (2 : ℝ) • v := by
            rw [smul_add, smul_smul, smul_smul]; norm_num; rw [add_comm]; exact hkx
          exact smul_right_injective (Fin d → ℝ) (by norm_num : (2 : ℝ) ≠ 0) h1
        have hxv : x = v := hv.2 (hK.frontier_subset (hX hx)) hk hseg
        exact hxv ▸ hx
      have hExtFin : (K.extremePoints ℝ).Finite := hXfin.subset hExtSub
      have hPoly : IsPolytope K := by
        refine ⟨hExtFin.toFinset, ?_⟩
        rw [hExtFin.coe_toFinset]
        have hcomp : IsCompact (convexHull ℝ (K.extremePoints ℝ)) :=
          hExtFin.isCompact_convexHull (𝕜 := ℝ)
        have hkm := closure_convexHull_extremePoints hK.isCompact hK.convex
        rw [hcomp.isClosed.closure_eq] at hkm
        exact hkm.symm
      have hExtNoT : NoLitTriple K (K.extremePoints ℝ) := fun u a ha b hb c hc =>
        hNoTriple u a (hExtSub ha) b (hExtSub hb) c (hExtSub hc)
      have hm_ext_eq : minLights K (K.extremePoints ℝ) = 2 ^ d := by
        have hle1 : minLights K (K.extremePoints ℝ) ≤ minLights K X :=
          minLights_mono hdim hK (hX.trans hK.frontier_subset) hExtSub
        have hle2 : minLights K X ≤ illuminationNumber K :=
          minLights_mono hdim hK hK.frontier_subset hX
        rw [← minLights_extremePoints_eq_illuminationNumber hd hK hPoly] at hle2
        omega
      obtain ⟨h16e_1, h16e_2, _⟩ :=
        theorem_1_6_proof hd hK (hK.extremePoints_subset_frontier hd) hExtNoT
      have hVe_eq : translateEnvelope μ (K.extremePoints ℝ) = volRatio K (K.extremePoints ℝ) := by
        rw [← hExtFin.coe_toFinset]; exact hμ_eq hExtFin.toFinset
      have hVe_ge : (minLights K (K.extremePoints ℝ) : ℝ) ≤ volRatio K (K.extremePoints ℝ) := by
        rw [← hVe_eq]; exact h16e_1 μ hμ_prob hμ_int
      have hVe_le : volRatio K (K.extremePoints ℝ) ≤ (2 : ℝ) ^ d :=
        volRatio_le_two_pow hK extremePoints_subset
      have hVe_2d : volRatio K (K.extremePoints ℝ) = (2 : ℝ) ^ d := by
        have : (minLights K (K.extremePoints ℝ) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hm_ext_eq
        linarith
      have hVG : IsVertexGenerated K :=
        volRatio_eq_two_pow_imp_add_eq hK hExtFin extremePoints_subset hVe_2d
      have hExtIncompat : ∀ x ∈ K.extremePoints ℝ, ∀ y ∈ K.extremePoints ℝ, ¬ AreCompatible K x y := by
        intro x hx y hy hcompat
        obtain ⟨δ, hδpos, hgap⟩ := h16e_2 Set.Subset.rfl ⟨x, hx, y, hy, hcompat⟩
        have h1 := hgap μ hμ_prob hμ_int
        rw [hVe_eq, hVe_2d] at h1
        have : (minLights K (K.extremePoints ℝ) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hm_ext_eq
        linarith
      have hExtNe : (K.extremePoints ℝ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, minLights_empty] at hm_ext_eq
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      obtain ⟨v, hv⟩ := hExtNe
      exact ⟨Isolated.theorem_1_5_proof hd hK hPoly hVG ⟨v, hv, fun w hw => hExtIncompat v hv w hw⟩,
        hExtSub⟩
    · rintro ⟨hPar, hExtSub⟩
      have hm_le_2d : minLights K X ≤ 2 ^ d := by
        have h1 : (minLights K X : ℝ) ≤ (2 : ℝ) ^ d := hm_le_V.trans hV_le_2d
        exact_mod_cast h1
      have hm_ge_2d : 2 ^ d ≤ minLights K X := by
        have h1 : minLights K (K.extremePoints ℝ) ≤ minLights K X :=
          minLights_mono hdim hK (hX.trans hK.frontier_subset) hExtSub
        rw [minLights_extremePoints_eq_illuminationNumber hd hK hPar.isPolytope,
          hPar.illuminationNumber hd] at h1
        exact h1
      omega

/-- **Corollary 1.2 (`\label{cor:polytopes}`):** Immediate polytope specialization of
Theorem 1.1. -/
theorem corollary_1_2_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K)
    (hNoTriple : NoLitTriple K (K.extremePoints ℝ)) :
    illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by
  have heq : minLights K (K.extremePoints ℝ) = illuminationNumber K :=
    minLights_extremePoints_eq_illuminationNumber hd hK hPoly
  obtain ⟨_, ⟨h1, h2⟩, _, h4⟩ :=
    theorem_1_1_proof hd hK (hK.extremePoints_subset_frontier hd) hNoTriple
  rw [heq] at h1 h4
  refine ⟨by exact_mod_cast (h1.trans h2), ?_⟩
  rw [h4]
  exact ⟨fun h => h.1, fun h => ⟨h, Set.Subset.rfl⟩⟩

end HadwigerNoTriple.UniformGap
