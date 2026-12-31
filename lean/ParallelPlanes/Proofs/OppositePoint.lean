-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Facing
public import ParallelPlanes.Proofs.ConeThree
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A strict convex combination of a boundary or body point with an interior point
lies in the interior of a convex body. -/
private lemma combo_mem_interior {K : Set Plane} (hK : IsConvexBody K)
    {y p : Plane} (hy : y ∈ K) (hp : p ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • y + t • p ∈ interior K := by
  let f : Plane → Plane := fun q => t⁻¹ • (q - (1 - t) • y)
  have hf_cont : Continuous f :=
    (continuous_id.sub continuous_const).const_smul t⁻¹
  have hU_open : IsOpen (f ⁻¹' interior K) :=
    hf_cont.isOpen_preimage (interior K) isOpen_interior
  have hU_sub : f ⁻¹' interior K ⊆ K := by
    intro q hq
    have hqK : f q ∈ K := interior_subset hq
    have hcomb : (1 - t) • y + t • f q ∈ K :=
      hK.convex hy hqK (by linarith) (by linarith) (by ring)
    have hfeq : (1 - t) • y + t • f q = q := by
      dsimp only [f]
      rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      abel
    rwa [hfeq] at hcomb
  have hmem : (1 - t) • y + t • p ∈ f ⁻¹' interior K := by
    show f ((1 - t) • y + t • p) ∈ interior K
    have hfp : f ((1 - t) • y + t • p) = p := by
      dsimp only [f]
      have hsub : (1 - t) • y + t • p - (1 - t) • y = t • p := by abel
      rw [hsub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [hfp]
    exact hp
  exact interior_maximal hU_sub hU_open hmem

/-- Every chord `y - x` from a frontier point `x` to a point `y` of a convex body `K`
lies in the closure of the illuminating cone at `x`. -/
private lemma chord_mem_closure_illum {K : Set Plane} (hK : IsConvexBody K)
    {x y : Plane} (hx : x ∈ frontier K) (hy : y ∈ K) :
    y - x ∈ closure {u : Plane | Illuminates K u x} := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  have hx_not_int : x ∉ interior K := by
    rw [hK.frontier_eq_sdiff] at hx
    exact hx.2
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hD : 0 < ‖y - p‖ + 1 := by linarith [norm_nonneg (y - p)]
  have h2pos : 0 < 2 * (‖y - p‖ + 1) := by linarith
  let t : ℝ := min (1 / 2) (ε / (2 * (‖y - p‖ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε h2pos)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ ε / (2 * (‖y - p‖ + 1)) := min_le_right _ _
  let w : Plane := (1 - t) • y + t • p
  have hw : w ∈ interior K := combo_mem_interior hK hy hp ht0 ht1
  refine ⟨w - x, ?_, ?_⟩
  · refine ⟨sub_ne_zero.mpr (fun hwx => hx_not_int (hwx ▸ hw)), 1, zero_lt_one, ?_⟩
    have hadd : x + (1 : ℝ) • (w - x) = w := by rw [one_smul]; abel
    rwa [hadd]
  · have hdist : dist (y - x) (w - x) < ε := by
      rw [dist_eq_norm]
      have hdiff : (y - x) - (w - x) = t • (y - p) := by
        dsimp only [w]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 : t * ‖y - p‖ ≤ (ε / (2 * (‖y - p‖ + 1))) * (‖y - p‖ + 1) :=
        calc t * ‖y - p‖
            ≤ (ε / (2 * (‖y - p‖ + 1))) * ‖y - p‖ :=
              mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
          _ ≤ (ε / (2 * (‖y - p‖ + 1))) * (‖y - p‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le h2pos.le)
      have h2' : ε / (2 * (‖y - p‖ + 1)) * (2 * (‖y - p‖ + 1)) = ε := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ h2pos.ne', mul_one]
      have h2 : (ε / (2 * (‖y - p‖ + 1))) * (‖y - p‖ + 1) = ε / 2 := by
        calc (ε / (2 * (‖y - p‖ + 1))) * (‖y - p‖ + 1)
            = (ε / (2 * (‖y - p‖ + 1))) * (2 * (‖y - p‖ + 1)) / 2 := by ring
          _ = ε / 2 := by rw [h2']
      linarith
    first | exact hdist | (rw [dist_comm]; exact hdist)

/-- The closure of an illuminating cone is closed under positive scalar multiplication. -/
private lemma closure_illum_smul_pos {K : Set Plane} {x u : Plane}
    (hu : u ∈ closure {w : Plane | Illuminates K w x}) {r : ℝ} (hr : 0 < r) :
    r • u ∈ closure {w : Plane | Illuminates K w x} := by
  rw [Metric.mem_closure_iff] at hu ⊢
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := hu (ε / r) (div_pos hε hr)
  refine ⟨r • w, illuminates_smul_pos hr hw, ?_⟩
  have hlt : dist (r • u) (r • w) < ε := by
    have hduw : dist u w < ε / r := by
      first | exact hdist | (rw [dist_comm]; exact hdist)
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
    have hcancel : r * (ε / r) = ε := by
      rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]
    calc r * dist u w < r * (ε / r) := mul_lt_mul_of_pos_left hduw hr
      _ = ε := hcancel
  first | exact hlt | (rw [dist_comm]; exact hlt)

/-- Three pairwise incompatible frontier points cannot all have the same nonzero
direction in the closures of their illuminating cones. -/
private lemma no_triple_closure {A M : Set Plane} (hA : IsConvexBody A) (hM : IsConvexBody M)
    {x y e u : Plane} (hx : x ∈ frontier A) (hy : y ∈ frontier M) (he : e ∈ frontier A)
    (hxy : Apart A x M y) (hxe : AreAntipodal A x e) (hye : Apart A e M y)
    (hu : u ≠ 0)
    (hux : u ∈ closure {w : Plane | Illuminates A w x})
    (huy : u ∈ closure {w : Plane | Illuminates M w y})
    (hue : u ∈ closure {w : Plane | Illuminates A w e}) : False := by
  let S : Fin 3 → Set Plane := fun i =>
    match i.val with
    | 0 => {w | Illuminates A w x}
    | 1 => {w | Illuminates M w y}
    | _ => {w | Illuminates A w e}
  have ho : ∀ i, IsOpen (S i) := by
    intro i
    fin_cases i
    · exact isOpen_illuminating_dirs A x
    · exact isOpen_illuminating_dirs M y
    · exact isOpen_illuminating_dirs A e
  have hv : ∀ i, Convex ℝ (S i) := by
    intro i
    fin_cases i
    · exact convex_illuminating_dirs hA.convex hx hA.isClosed
    · exact convex_illuminating_dirs hM.convex hy hM.isClosed
    · exact convex_illuminating_dirs hA.convex he hA.isClosed
  have hs : ∀ i, ∀ w ∈ S i, ∀ r : ℝ, 0 < r → r • w ∈ S i := by
    intro i
    fin_cases i <;> exact fun w hw r hr => illuminates_smul_pos hr hw
  have hdisj01 : Disjoint {w : Plane | Illuminates A w x} {w : Plane | Illuminates M w y} :=
    Set.disjoint_left.mpr fun w hwx hwy => hxy ⟨w, hwx, hwy⟩
  have hdisj02 : Disjoint {w : Plane | Illuminates A w x} {w : Plane | Illuminates A w e} :=
    Set.disjoint_left.mpr fun w hwx hwe => not_areCompatible_of_areAntipodal hxe ⟨w, hwx, hwe⟩
  have hdisj12 : Disjoint {w : Plane | Illuminates M w y} {w : Plane | Illuminates A w e} :=
    Set.disjoint_left.mpr fun w hwy hwe => hye ⟨w, hwe, hwy⟩
  have hd : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hdisj01
      | exact hdisj01.symm
      | exact hdisj02
      | exact hdisj02.symm
      | exact hdisj12
      | exact hdisj12.symm
  have hm : ∀ i, u ∈ closure (S i) := by
    intro i
    fin_cases i
    · exact hux
    · exact huy
    · exact hue
  exact cones_three ho hv hs hd hu hm

variable {A M : Set Plane} {a b c d e : Plane} {g : Plane →ₗ[ℝ] ℝ}

theorem opposite_unique (hA : IsConvexBody A) (hM : IsConvexBody M)
    (ha : a ∈ frontier A) (hb : b ∈ frontier A)
    (hc : c ∈ frontier M) (hd : d ∈ frontier M)
    (h : Facing A M a b c d g) (hl : Apart A a M c) (hr : Apart A b M d)
    (he : ExtraMark A M a b c d e) {z : Plane} (hz : z ∈ A) (hz' : g z = g e) :
    z = e := by
  by_contra hze
  have hab : a ≠ b := by
    obtain ⟨_, _, f, hfab, _⟩ := h.first.anti
    intro h_eq
    rw [h_eq] at hfab
    exact lt_irrefl _ hfab
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hze0 : z - e ≠ 0 := sub_ne_zero.mpr hze
  have hgba : g (b - a) = 0 := by
    rw [map_sub, h.first.level, sub_self]
  have hgze : g (z - e) = 0 := by
    rw [map_sub, hz', sub_self]
  obtain ⟨v, _, _, hker⟩ := axis_kernel_generator g h.first.nz
  obtain ⟨t₁, ht₁⟩ := hker (b - a) hgba
  obtain ⟨t₂, ht₂⟩ := hker (z - e) hgze
  have ht₁0 : t₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht₁
    exact hba0 ht₁.symm
  have ht₂0 : t₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht₂
    exact hze0 ht₂.symm
  obtain ⟨r, hr0, hpar⟩ := h.parallel
  have hze_cl : z - e ∈ closure {w : Plane | Illuminates A w e} :=
    chord_mem_closure_illum hA he.front hz
  let s : ℝ := t₂ / t₁
  have hs0 : s ≠ 0 := div_ne_zero ht₂0 ht₁0
  have hcomb : s • (b - a) = z - e := by
    rw [← ht₁, ← ht₂, smul_smul]
    have hmul : s * t₁ = t₂ := by
      dsimp only [s]
      rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ht₁0, mul_one]
    rw [hmul]
  rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
  · have hab_cl_b : a - b ∈ closure {w : Plane | Illuminates A w b} :=
      chord_mem_closure_illum hA hb (hA.frontier_subset ha)
    have hcd_cl_d : c - d ∈ closure {w : Plane | Illuminates M w d} :=
      chord_mem_closure_illum hM hd (hM.frontier_subset hc)
    have hab_eq_cd : r⁻¹ • (c - d) = a - b := by
      have hneg : r • (a - b) = c - d := by
        have h1 : r • (a - b) = -(r • (b - a)) := by
          rw [← smul_neg, neg_sub]
        rw [h1, hpar, neg_sub]
      rw [← hneg, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have hab_cl_d : a - b ∈ closure {w : Plane | Illuminates M w d} := by
      rw [← hab_eq_cd]
      exact closure_illum_smul_pos hcd_cl_d (inv_pos.mpr hr0)
    have hns_pos : 0 < -s := neg_pos.mpr hs_neg
    have hab_eq_ze : (-s)⁻¹ • (z - e) = a - b := by
      have h1 : (-s) • (a - b) = z - e := by
        rw [neg_smul, ← smul_neg, neg_sub, hcomb]
      rw [← h1, smul_smul, inv_mul_cancel₀ hns_pos.ne', one_smul]
    have hab_cl_e : a - b ∈ closure {w : Plane | Illuminates A w e} := by
      rw [← hab_eq_ze]
      exact closure_illum_smul_pos hze_cl (inv_pos.mpr hns_pos)
    exact no_triple_closure hA hM hb hd he.front hr he.right he.miss₂ hab0
      hab_cl_b hab_cl_d hab_cl_e
  · have hba_cl_a : b - a ∈ closure {w : Plane | Illuminates A w a} :=
      chord_mem_closure_illum hA ha (hA.frontier_subset hb)
    have hdc_cl_c : d - c ∈ closure {w : Plane | Illuminates M w c} :=
      chord_mem_closure_illum hM hc (hM.frontier_subset hd)
    have hba_eq_dc : r⁻¹ • (d - c) = b - a := by
      rw [← hpar, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    have hba_cl_c : b - a ∈ closure {w : Plane | Illuminates M w c} := by
      rw [← hba_eq_dc]
      exact closure_illum_smul_pos hdc_cl_c (inv_pos.mpr hr0)
    have hba_eq_ze : s⁻¹ • (z - e) = b - a := by
      rw [← hcomb, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    have hba_cl_e : b - a ∈ closure {w : Plane | Illuminates A w e} := by
      rw [← hba_eq_ze]
      exact closure_illum_smul_pos hze_cl (inv_pos.mpr hs_pos)
    exact no_triple_closure hA hM ha hc he.front hl he.left he.miss₁ hba0
      hba_cl_a hba_cl_c hba_cl_e

end ParallelPlanes
