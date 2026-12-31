-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Theorem 1.5 (`\label{isolated}`): Vertex-Generated Polytopes with One Isolated Vertex

Proves Section 6 of version 2 of the paper: if `P ⊆ ℝ^d` (`d ≥ 1`) is a full-dimensional
vertex-generated polytope (`P + vert(P) = 2 • P`) and one vertex `v` admits no common light
with any other vertex, then `P` is a parallelotope.

Self-contained induction on dimension `d`, including the 5-line direct proof of face
inheritance (Artstein-Avidan–Falah–Slomka 2025 Lemma 2.2) and the vertex-figure simplex
argument showing `v` is simple and every non-incident facet is parallel to an incident facet.
-/

open Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace HadwigerNoTriple.Isolated

private lemma affineSpan_eq_top_iff_span_eq_top_of_zero_mem {E : Type*}
    [AddCommGroup E] [Module ℝ E] {s : Set E} (h0 : (0 : E) ∈ s) :
    affineSpan ℝ s = ⊤ ↔ Submodule.span ℝ s = ⊤ := by
  have hne : ((affineSpan ℝ s : AffineSubspace ℝ E) : Set E).Nonempty :=
    ⟨0, subset_affineSpan ℝ s h0⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ h0]
  have himg : ((· -ᵥ (0 : E)) '' s) = s := by
    ext x
    simp [vsub_eq_sub]
  rw [himg]

private lemma polytope_extremePoints_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} (hConv : Convex ℝ Q) (hComp : IsCompact Q) (hPoly : IsPolytope Q) :
    ∃ Y : Finset E, (Y : Set E) = Q.extremePoints ℝ ∧ Q = convexHull ℝ (Y : Set E) := by
  rcases hPoly with ⟨S, hS⟩
  have hsub : Q.extremePoints ℝ ⊆ (S : Set E) := by
    rw [hS]
    exact extremePoints_convexHull_subset
  have hfin : (Q.extremePoints ℝ).Finite := S.finite_toSet.subset hsub
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  have hcl : IsClosed (convexHull ℝ (Q.extremePoints ℝ)) := hfin.isClosed_convexHull ℝ
  have hkm : closure (convexHull ℝ (Q.extremePoints ℝ)) = Q :=
    closure_convexHull_extremePoints hComp hConv
  rw [hcl.closure_eq] at hkm
  exact hkm.symm

private lemma exists_strict_sep_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {Y : Finset E} (hYext : (Y : Set E) = (convexHull ℝ (Y : Set E)).extremePoints ℝ)
    {v : E} (hv : v ∈ Y) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ y ∈ Y.erase v, f y < f v := by
  have hv_ext : v ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ := by
    rw [← hYext]
    exact Finset.mem_coe.mpr hv
  rw [(convex_convexHull ℝ (Y : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff] at hv_ext
  have hsub : (↑(Y.erase v) : Set E) ⊆ convexHull ℝ (Y : Set E) \ {v} := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy
    exact ⟨subset_convexHull ℝ (Y : Set E) (Finset.mem_coe.mpr hy.2),
      fun h => hy.1 (Set.mem_singleton_iff.mp h)⟩
  have hv_not : v ∉ convexHull ℝ (↑(Y.erase v) : Set E) := fun h =>
    hv_ext.2 (convexHull_mono hsub h)
  have hC_conv : Convex ℝ (convexHull ℝ (↑(Y.erase v) : Set E)) := convex_convexHull ℝ _
  have hC_closed : IsClosed (convexHull ℝ (↑(Y.erase v) : Set E)) :=
    (Y.erase v).finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f, u, hfu, hufv⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hv_not
  refine ⟨f.toLinearMap, fun y hy => ?_⟩
  have hyC : y ∈ convexHull ℝ (↑(Y.erase v) : Set E) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
  exact lt_trans (hfu y hyC) hufv

private lemma exists_pos_on_erase_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {Y : Finset E} (hYext : (Y : Set E) = (convexHull ℝ (Y : Set E)).extremePoints ℝ)
    (h0Y : (0 : E) ∈ Y) :
    ∃ h : E →ₗ[ℝ] ℝ, ∀ y ∈ Y.erase 0, 1 ≤ h y := by
  by_cases hne : (Y.erase 0).Nonempty
  · obtain ⟨f, hf⟩ := exists_strict_sep_vertex hYext h0Y
    have hfpos : ∀ y ∈ Y.erase 0, 0 < (-f) y := by
      intro y hy
      have hlt := hf y hy
      simp only [map_zero] at hlt
      simp only [LinearMap.neg_apply]
      linarith
    let m : ℝ := (Y.erase 0).inf' hne (-f)
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr hfpos
    refine ⟨m⁻¹ • (-f), fun y hy => ?_⟩
    have hmy : m ≤ (-f) y := Finset.inf'_le (-f) hy
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, one_le_div hm]
    exact hmy
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun y hy => by rw [hne] at hy; exact False.elim (Finset.notMem_empty y hy)⟩

private lemma submodule_exists_vanishing_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) {p : E} (hp : p ∉ W) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ w ∈ W, g w = 0) ∧ g p ≠ 0 := by
  have hW_conv : Convex ℝ (W : Set E) := fun x hx y hy a b _ _ _ =>
    W.add_mem (W.smul_mem a hx) (W.smul_mem b hy)
  have hW_closed : IsClosed (W : Set E) := W.closed_of_finiteDimensional
  have hp' : p ∉ (W : Set E) := hp
  obtain ⟨f, u, hfu, hufp⟩ := geometric_hahn_banach_closed_point hW_conv hW_closed hp'
  have hu_pos : 0 < u := by
    have h0 := hfu 0 W.zero_mem
    simpa using h0
  have hfW : ∀ w ∈ W, f w = 0 := by
    intro w hw
    by_contra hne
    have htw : (u / f w) • w ∈ W := W.smul_mem (u / f w) hw
    have hlt := hfu ((u / f w) • w) htw
    rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  refine ⟨f.toLinearMap, hfW, ?_⟩
  exact ne_of_gt (lt_trans hu_pos hufp)

private lemma sep_of_not_areCompatible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {Q : Set E} (hQ : IsConvexBody Q) {v w : E}
    (hv : v ∈ Q) (hw : w ∈ Q) (hvw : v ≠ w) (hnc : ¬ AreCompatible Q v w) :
    ∃ f : E →ₗ[ℝ] ℝ, f v < f w ∧ ∀ p₂ ∈ Q, ∀ p₁ ∈ Q, f p₂ + f v ≤ f p₁ + f w := by
  let U₁ : Set E := interior Q + {v}
  let U₂ : Set E := interior Q + {w}
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    dsimp only [U₁, U₂] at hz₁ hz₂
    rw [Set.add_singleton, Set.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨p₂, hp₂, rfl⟩
    rcases hz₂ with ⟨p₁, hp₁, heq⟩
    let u : E := p₁ - v
    by_cases hu : u = 0
    · have hp₁v : p₁ = v := sub_eq_zero.mp hu
      have hv_int : v ∈ interior Q := hp₁v ▸ hp₁
      have hp₂w : p₂ = w := by
        have h2 : v + w = p₂ + v := hp₁v ▸ heq
        have h3 : w + v = p₂ + v := by
          calc w + v = v + w := add_comm w v
          _ = p₂ + v := h2
        exact (add_right_cancel h3).symm
      have hw_int : w ∈ interior Q := hp₂w ▸ hp₂
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp isOpen_interior v hv_int
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp isOpen_interior w hw_int
      have hnorm : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
      let s : ℝ := min r₁ r₂ / (2 * ‖u₀‖)
      have hs_pos : 0 < s := div_pos (lt_min hr₁_pos hr₂_pos) (mul_pos two_pos hnorm)
      have hdist : ‖s • u₀‖ < min r₁ r₂ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        have h1 : s * ‖u₀‖ = min r₁ r₂ / 2 := by
          calc (min r₁ r₂ / (2 * ‖u₀‖)) * ‖u₀‖
            _ = (min r₁ r₂ / 2) * (‖u₀‖ / ‖u₀‖) := by ring
            _ = min r₁ r₂ / 2 := by rw [div_self (ne_of_gt hnorm), mul_one]
        rw [h1]
        linarith [lt_min hr₁_pos hr₂_pos]
      have hv_ball : v + s • u₀ ∈ interior Q := by
        apply hr₁
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_lt_of_le hdist (min_le_left r₁ r₂)
      have hw_ball : w + s • u₀ ∈ interior Q := by
        apply hr₂
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_lt_of_le hdist (min_le_right r₁ r₂)
      exact hnc ⟨hvw, u₀, ⟨hu₀, s, hs_pos, hv_ball⟩, ⟨hu₀, s, hs_pos, hw_ball⟩⟩
    · have hv_mem : v + (1 : ℝ) • u ∈ interior Q := by
        have h1 : v + (1 : ℝ) • u = p₁ := by simp [u]
        rwa [h1]
      have hw_mem : w + (1 : ℝ) • u ∈ interior Q := by
        have h1 : w + (1 : ℝ) • u = p₂ := by
          simp only [one_smul, u]
          have h2 : (w + (p₁ - v)) + v = p₂ + v := by
            calc (w + (p₁ - v)) + v = p₁ + w := by abel
            _ = p₂ + v := heq
          exact add_right_cancel h2
        rwa [h1]
      exact hnc ⟨hvw, u, ⟨hu, 1, zero_lt_one, hv_mem⟩, ⟨hu, 1, zero_lt_one, hw_mem⟩⟩
  have hU₁_conv : Convex ℝ U₁ := hQ.1.interior.add (convex_singleton v)
  have hU₂_conv : Convex ℝ U₂ := hQ.1.interior.add (convex_singleton w)
  have hU₁_open : IsOpen U₁ := by
    dsimp only [U₁]
    rw [Set.add_singleton]
    exact isOpenMap_add_right v _ isOpen_interior
  obtain ⟨f, c, hf₁, hf₂⟩ := geometric_hahn_banach_open hU₁_conv hU₁_open hU₂_conv hdisj
  obtain ⟨p₀, hp₀⟩ := hQ.2.2
  have hfv_lt_fw : f v < f w := by
    have h1 : f (p₀ + v) < c := hf₁ (p₀ + v) (Set.add_mem_add hp₀ (Set.mem_singleton v))
    have h2 : c ≤ f (p₀ + w) := hf₂ (p₀ + w) (Set.add_mem_add hp₀ (Set.mem_singleton w))
    rw [f.map_add] at h1 h2
    linarith
  have hcl : closure (interior Q) = Q := by
    rw [hQ.1.closure_interior_eq_closure_of_nonempty_interior hQ.2.2, hQ.2.1.isClosed.closure_eq]
  refine ⟨f.toLinearMap, hfv_lt_fw, fun p₂ hp₂ p₁ hp₁ => ?_⟩
  have step1 : ∀ q₁ ∈ interior Q, f p₂ + f v ≤ f q₁ + f w := by
    intro q₁ hq₁
    have hsub : interior Q ⊆ {x : E | f x + f v ≤ f q₁ + f w} := by
      intro q₂ hq₂
      have h1 : f (q₂ + v) < c := hf₁ (q₂ + v) (Set.add_mem_add hq₂ (Set.mem_singleton v))
      have h2 : c ≤ f (q₁ + w) := hf₂ (q₁ + w) (Set.add_mem_add hq₁ (Set.mem_singleton w))
      simp only [Set.mem_setOf_eq]
      rw [f.map_add] at h1 h2
      linarith
    have hclosed : IsClosed {x : E | f x + f v ≤ f q₁ + f w} :=
      isClosed_le (f.continuous.add continuous_const) continuous_const
    have hmem : p₂ ∈ {x : E | f x + f v ≤ f q₁ + f w} := by
      rw [← hcl] at hp₂
      exact closure_minimal hsub hclosed hp₂
    exact hmem
  have hsub2 : interior Q ⊆ {y : E | f p₂ + f v ≤ f y + f w} := fun q₁ hq₁ => step1 q₁ hq₁
  have hclosed2 : IsClosed {y : E | f p₂ + f v ≤ f y + f w} :=
    isClosed_le continuous_const (f.continuous.add continuous_const)
  rw [← hcl] at hp₁
  exact closure_minimal hsub2 hclosed2 hp₁

private lemma not_areCompatible_of_antipodal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {v w : E} (f : E →ₗ[ℝ] ℝ) (hf : f v < f w)
    (hQ : ∀ z ∈ Q, f v ≤ f z ∧ f z ≤ f w) :
    ¬ AreCompatible Q v w := by
  rintro ⟨_, u, ⟨_, s₁, hs₁, hv₁⟩, ⟨_, s₂, hs₂, hw₂⟩⟩
  let e : E := w - v
  have hfe : 0 < f e := by
    simp only [e, map_sub]
    linarith
  have he_ne : e ≠ 0 := fun h => by simp [h] at hfe
  have he_norm : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hint_strict : ∀ z ∈ interior Q, f v < f z ∧ f z < f w := by
    intro z hz
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let δ : ℝ := r / (2 * ‖e‖)
    have hδ_pos : 0 < δ := div_pos hr_pos (mul_pos two_pos he_norm)
    have hδ_norm : ‖δ • e‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have h1 : δ * ‖e‖ = r / 2 := by
        calc (r / (2 * ‖e‖)) * ‖e‖ = (r / 2) * (‖e‖ / ‖e‖) := by ring
        _ = r / 2 := by rw [div_self (ne_of_gt he_norm), mul_one]
      rw [h1]
      linarith
    have hz_minus : z - δ • e ∈ Q := by
      apply interior_subset
      apply hr
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (z - δ • e) - z = -(δ • e) := by abel
      rw [hsub, norm_neg]
      exact hδ_norm
    have hz_plus : z + δ • e ∈ Q := by
      apply interior_subset
      apply hr
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hδ_norm
    have h1 := (hQ (z - δ • e) hz_minus).1
    have h2 := (hQ (z + δ • e) hz_plus).2
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    have hδfe : 0 < δ * f e := mul_pos hδ_pos hfe
    exact ⟨by linarith, by linarith⟩
  have hv_lt := (hint_strict (v + s₁ • u) hv₁).1
  have hw_lt := (hint_strict (w + s₂ • u) hw₂).2
  simp only [map_add, map_smul, smul_eq_mul] at hv_lt hw_lt
  nlinarith

private lemma tilt_facet_containing_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : Finset E} (hspan : Submodule.span ℝ (Y : Set E) = ⊤)
    {e : E} (heY : e ∈ Y) :
    ∀ (n : ℕ) (a : E →ₗ[ℝ] ℝ),
      Y.card - (Y.filter (fun y => a y = 1)).card = n →
      a e = 1 → (∀ y ∈ Y, a y ≤ 1) →
      ∃ a' : E →ₗ[ℝ] ℝ, a' e = 1 ∧ (∀ y ∈ Y, a' y ≤ 1) ∧
        Submodule.span ℝ (↑(Y.filter (fun y => a' y = 1)) : Set E) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn hae haY
    let S : Finset E := Y.filter (fun y => a y = 1)
    change Y.card - S.card = n at hn
    let W : Submodule ℝ E := Submodule.span ℝ (S : Set E)
    by_cases hW : W = ⊤
    · exact ⟨a, hae, haY, hW⟩
    · have hex : ∃ y₀ ∈ Y, y₀ ∉ W := by
        by_contra h_all
        push_neg at h_all
        have hle : Submodule.span ℝ (Y : Set E) ≤ W :=
          Submodule.span_le.mpr fun y hy => h_all y (Finset.mem_coe.mp hy)
        rw [hspan] at hle
        exact hW (top_unique hle)
      rcases hex with ⟨y₀, hy₀Y, hy₀W⟩
      obtain ⟨g₀, hg₀W, hg₀y₀⟩ := submodule_exists_vanishing_ne_zero W hy₀W
      let g : E →ₗ[ℝ] ℝ := if 0 < g₀ y₀ then g₀ else -g₀
      have hgW : ∀ w ∈ W, g w = 0 := by
        intro w hw
        dsimp only [g]
        split_ifs <;> simp [hg₀W w hw]
      have hgy₀ : 0 < g y₀ := by
        dsimp only [g]
        split_ifs with hpos
        · exact hpos
        · simp only [LinearMap.neg_apply]
          rcases lt_trichotomy (g₀ y₀) 0 with hneg | hzero | hpos'
          · linarith
          · exact False.elim (hg₀y₀ hzero)
          · exact False.elim (hpos hpos')
      let Ypos : Finset E := (Y \ S).filter (fun y => 0 < g y)
      have hy₀_notS : y₀ ∉ S := fun h => hy₀W (Submodule.subset_span (Finset.mem_coe.mpr h))
      have hy₀_Ypos : y₀ ∈ Ypos :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy₀Y, hy₀_notS⟩, hgy₀⟩
      have hYpos_ne : Ypos.Nonempty := ⟨y₀, hy₀_Ypos⟩
      let ratio : E → ℝ := fun y => (1 - a y) / g y
      let t : ℝ := Ypos.inf' hYpos_ne ratio
      have ht_pos : 0 < t := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hy_sdiff := Finset.mem_sdiff.mp hy'.1
        have hay_le : a y ≤ 1 := haY y hy_sdiff.1
        have hay_ne : a y ≠ 1 := fun h => hy_sdiff.2 (Finset.mem_filter.mpr ⟨hy_sdiff.1, h⟩)
        have hay_lt : a y < 1 := lt_of_le_of_ne hay_le hay_ne
        exact div_pos (by linarith) hy'.2
      obtain ⟨y_star, hy_star_mem, ht_eq⟩ := Finset.exists_mem_eq_inf' hYpos_ne ratio
      let a₁ : E →ₗ[ℝ] ℝ := a + t • g
      have heS : e ∈ S := Finset.mem_filter.mpr ⟨heY, hae⟩
      have ha₁e : a₁ e = 1 := by
        simp only [a₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hae, hgW e (Submodule.subset_span (Finset.mem_coe.mpr heS)), mul_zero, add_zero]
      have ha₁Y : ∀ y ∈ Y, a₁ y ≤ 1 := by
        intro y hyY
        simp only [a₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hyS : y ∈ S
        · rw [(Finset.mem_filter.mp hyS).2, hgW y (Submodule.subset_span (Finset.mem_coe.mpr hyS)),
            mul_zero, add_zero]
        · by_cases hgy : 0 < g y
          · have hy_pos : y ∈ Ypos := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyY, hyS⟩, hgy⟩
            have hle : t ≤ (1 - a y) / g y := Finset.inf'_le ratio hy_pos
            have hmul : t * g y ≤ 1 - a y := (le_div_iff₀ hgy).mp hle
            linarith
          · push_neg at hgy
            have hmul : t * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgy
            have hay : a y ≤ 1 := haY y hyY
            linarith
      let S₁ : Finset E := Y.filter (fun y => a₁ y = 1)
      have hS_sub : S ⊆ S₁ := by
        intro y hyS
        have hy' := Finset.mem_filter.mp hyS
        refine Finset.mem_filter.mpr ⟨hy'.1, ?_⟩
        simp only [a₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hy'.2, hgW y (Submodule.subset_span (Finset.mem_coe.mpr hyS)), mul_zero, add_zero]
      have hy_star_S₁ : y_star ∈ S₁ := by
        have hy' := Finset.mem_filter.mp hy_star_mem
        have hy_sdiff := Finset.mem_sdiff.mp hy'.1
        refine Finset.mem_filter.mpr ⟨hy_sdiff.1, ?_⟩
        simp only [a₁, t, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [ht_eq]
        dsimp only [ratio]
        rw [div_mul_cancel₀ _ (ne_of_gt hy'.2)]
        ring
      have hy_star_notS : y_star ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy_star_mem).1).2
      have hcard_lt : S.card < S₁.card := by
        have hins : insert y_star S ⊆ S₁ := Finset.insert_subset_iff.mpr ⟨hy_star_S₁, hS_sub⟩
        have hle := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hy_star_notS] at hle
        omega
      have hS₁_le : S₁.card ≤ Y.card := Finset.card_filter_le Y _
      have hn₁ : Y.card - S₁.card < n := by omega
      exact ih (Y.card - S₁.card) hn₁ a₁ rfl ha₁e ha₁Y

private lemma exists_facet_containing_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {Y : Finset E}
    (hYext : (Y : Set E) = (convexHull ℝ (Y : Set E)).extremePoints ℝ)
    (h0Y : (0 : E) ∈ Y) (hspan : Submodule.span ℝ (Y : Set E) = ⊤)
    {e : E} (heY : e ∈ Y) (he0 : e ≠ 0) :
    ∃ a : E →ₗ[ℝ] ℝ, a e = 1 ∧ (∀ y ∈ Y, a y ≤ 1) ∧
      Submodule.span ℝ (↑(Y.filter (fun y => a y = 1)) : Set E) = ⊤ := by
  obtain ⟨f₀, hf₀⟩ := exists_strict_sep_vertex hYext heY
  have h0_erase : (0 : E) ∈ Y.erase e := Finset.mem_erase.mpr ⟨he0.symm, h0Y⟩
  have hf₀e_pos : 0 < f₀ e := by
    have hlt := hf₀ 0 h0_erase
    simpa using hlt
  let a₀ : E →ₗ[ℝ] ℝ := (f₀ e)⁻¹ • f₀
  have ha₀e : a₀ e = 1 := by
    simp only [a₀, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt hf₀e_pos)
  have ha₀Y : ∀ y ∈ Y, a₀ y ≤ 1 := by
    intro y hyY
    by_cases hye : y = e
    · rw [hye, ha₀e]
    · have hlt := hf₀ y (Finset.mem_erase.mpr ⟨hye, hyY⟩)
      simp only [a₀, LinearMap.smul_apply, smul_eq_mul]
      rw [← div_eq_inv_mul, div_le_one hf₀e_pos]
      exact hlt.le
  exact tilt_facet_containing_vertex hspan heY _ a₀ rfl ha₀e ha₀Y

private lemma tilt_facet_separating_point {d : ℕ} {Y : Finset (Fin d → ℝ)}
    (h0Y : (0 : Fin d → ℝ) ∈ Y) (b : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hbY : ∀ i : Fin d, b i ∈ Y) {p : Fin d → ℝ} (hp_nonneg : ∀ i : Fin d, 0 ≤ b.coord i p) :
    ∀ (n : ℕ) (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (M : ℝ),
      Y.card - (Y.filter (fun y => f y = M)).card = n →
      (∀ y ∈ Y, f y ≤ M) →
      (Y.filter (fun y => f y = M)).Nonempty →
      M < f p →
      ∃ a' : (Fin d → ℝ) →ₗ[ℝ] ℝ, (∀ y ∈ Y, a' y ≤ 1) ∧ 1 < a' p ∧
        Submodule.span ℝ (↑(Y.filter (fun y => a' y = 1)) : Set (Fin d → ℝ)) = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f M hn hfY hSne hMfp
    let S : Finset (Fin d → ℝ) := Y.filter (fun y => f y = M)
    change Y.card - S.card = n at hn
    let D : Finset (Fin d → ℝ) := S.image (fun y => y - p)
    let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (D : Set (Fin d → ℝ))
    by_cases hW : W = ⊤
    · have hM_nonneg : 0 ≤ M := by
        have h0 := hfY 0 h0Y
        simpa using h0
      have hM_pos : 0 < M := by
        by_contra hnot
        have hM0 : M = 0 := le_antisymm (not_lt.mp hnot) hM_nonneg
        have hfp_le : f p ≤ 0 := by
          conv_lhs => rw [← b.sum_repr p]
          rw [map_sum]
          refine Finset.sum_nonpos fun i _ => ?_
          rw [map_smul, smul_eq_mul]
          have hci : 0 ≤ b.repr p i := hp_nonneg i
          have hfbi : f (b i) ≤ 0 := hM0 ▸ hfY (b i) (hbY i)
          exact mul_nonpos_of_nonneg_of_nonpos hci hfbi
        linarith
      have hspanS : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤ := by
        by_contra hWS_ne
        let WS : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (S : Set (Fin d → ℝ))
        have hex_v : ∃ v₀ : Fin d → ℝ, v₀ ∉ WS := by
          by_contra hall
          push_neg at hall
          exact hWS_ne (eq_top_iff.mpr fun v _ => hall v)
        rcases hex_v with ⟨v₀, hv₀⟩
        obtain ⟨ψ, hψW, hψv₀⟩ := submodule_exists_vanishing_ne_zero WS hv₀
        let θ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (M - f p) • ψ + (ψ p) • f
        have hθD : ∀ z ∈ (D : Set (Fin d → ℝ)), θ z = 0 := by
          intro z hz
          rw [Finset.mem_coe, Finset.mem_image] at hz
          rcases hz with ⟨y, hyS, rfl⟩
          have hy_fy : f y = M := (Finset.mem_filter.mp hyS).2
          have hy_ψ : ψ y = 0 := hψW y (Submodule.subset_span (Finset.mem_coe.mpr hyS))
          simp only [θ, LinearMap.add_apply, LinearMap.smul_apply, map_sub, smul_eq_mul,
            hy_fy, hy_ψ]
          ring
        have hker : W ≤ LinearMap.ker θ := Submodule.span_le.mpr hθD
        rw [hW] at hker
        have hθ0 : ∀ x, θ x = 0 := fun x => hker Submodule.mem_top
        rcases hSne with ⟨y₁, hy₁S⟩
        have hy₁_eq := hθ0 y₁
        have hy₁_fy : f y₁ = M := (Finset.mem_filter.mp hy₁S).2
        have hy₁_ψ : ψ y₁ = 0 := hψW y₁ (Submodule.subset_span (Finset.mem_coe.mpr hy₁S))
        simp only [θ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hy₁_fy, hy₁_ψ, mul_zero, zero_add] at hy₁_eq
        have hψp : ψ p = 0 := by nlinarith
        have hv₀_eq := hθ0 v₀
        simp only [θ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hψp, zero_mul, add_zero] at hv₀_eq
        have hψv₀_zero : ψ v₀ = 0 := by nlinarith
        exact hψv₀ hψv₀_zero
      let a' : (Fin d → ℝ) →ₗ[ℝ] ℝ := M⁻¹ • f
      have ha'Y : ∀ y ∈ Y, a' y ≤ 1 := by
        intro y hyY
        simp only [a', LinearMap.smul_apply, smul_eq_mul]
        rw [← div_eq_inv_mul, div_le_one hM_pos]
        exact hfY y hyY
      have ha'p : 1 < a' p := by
        simp only [a', LinearMap.smul_apply, smul_eq_mul]
        rw [← div_eq_inv_mul, one_lt_div hM_pos]
        exact hMfp
      have hfilter_eq : Y.filter (fun y => a' y = 1) = S := by
        ext y
        simp only [S, Finset.mem_filter, a', LinearMap.smul_apply, smul_eq_mul]
        refine and_congr_right fun _ => ?_
        constructor
        · intro h
          have h1 : M * (M⁻¹ * f y) = M * 1 := congrArg (M * ·) h
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM_pos), one_mul, mul_one] at h1
        · intro h
          rw [h, inv_mul_cancel₀ (ne_of_gt hM_pos)]
      refine ⟨a', ha'Y, ha'p, ?_⟩
      rw [hfilter_eq]
      exact hspanS
    · have hspanYp : Submodule.span ℝ (↑(Y.image (fun y => y - p)) : Set (Fin d → ℝ)) = ⊤ := by
        refine eq_top_iff.mpr fun x _ => ?_
        rw [← b.sum_repr x]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        have hbi_mem : b i - p ∈ Submodule.span ℝ (↑(Y.image (fun y => y - p)) : Set _) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hbY i)))
        have h0_mem : (0 : Fin d → ℝ) - p ∈
            Submodule.span ℝ (↑(Y.image (fun y => y - p)) : Set _) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h0Y))
        have hdiff : (b i - p) - ((0 : Fin d → ℝ) - p) = b i := by abel
        rw [← hdiff]
        exact Submodule.sub_mem _ hbi_mem h0_mem
      have hex : ∃ y₀ ∈ Y, y₀ - p ∉ W := by
        by_contra hall
        push_neg at hall
        have hle : Submodule.span ℝ (↑(Y.image (fun y => y - p)) : Set (Fin d → ℝ)) ≤ W := by
          refine Submodule.span_le.mpr fun z hz => ?_
          rw [Finset.mem_coe, Finset.mem_image] at hz
          rcases hz with ⟨y, hyY, rfl⟩
          exact hall y hyY
        rw [hspanYp] at hle
        exact hW (top_unique hle)
      rcases hex with ⟨y₀, hy₀Y, hy₀W⟩
      obtain ⟨g₀, hg₀W, hg₀y₀⟩ := submodule_exists_vanishing_ne_zero W hy₀W
      let g : (Fin d → ℝ) →ₗ[ℝ] ℝ := if 0 < g₀ (y₀ - p) then g₀ else -g₀
      let c : ℝ := g p
      have hgS : ∀ y ∈ S, g y = c := by
        intro y hyS
        have hypW : y - p ∈ W :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyS))
        have h0 : g (y - p) = 0 := by
          dsimp only [g]
          split_ifs <;> simp [hg₀W (y - p) hypW]
        rw [map_sub] at h0
        linarith
      have hgy₀ : 0 < g y₀ - c := by
        have hsub_eq : g y₀ - c = g (y₀ - p) := by simp [c, map_sub]
        rw [hsub_eq]
        dsimp only [g]
        split_ifs with hpos
        · exact hpos
        · simp only [LinearMap.neg_apply]
          rcases lt_trichotomy (g₀ (y₀ - p)) 0 with hneg | hzero | hpos'
          · linarith
          · exact False.elim (hg₀y₀ hzero)
          · exact False.elim (hpos hpos')
      let Ypos : Finset (Fin d → ℝ) := (Y \ S).filter (fun y => 0 < g y - c)
      have hy₀_notS : y₀ ∉ S := fun h => by
        have h1 := hgS y₀ h
        linarith
      have hy₀_Ypos : y₀ ∈ Ypos :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy₀Y, hy₀_notS⟩, hgy₀⟩
      have hYpos_ne : Ypos.Nonempty := ⟨y₀, hy₀_Ypos⟩
      let ratio : (Fin d → ℝ) → ℝ := fun y => (M - f y) / (g y - c)
      let t : ℝ := Ypos.inf' hYpos_ne ratio
      have ht_pos : 0 < t := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hy_sdiff := Finset.mem_sdiff.mp hy'.1
        have hfy_le : f y ≤ M := hfY y hy_sdiff.1
        have hfy_ne : f y ≠ M := fun h => hy_sdiff.2 (Finset.mem_filter.mpr ⟨hy_sdiff.1, h⟩)
        have hfy_lt : f y < M := lt_of_le_of_ne hfy_le hfy_ne
        exact div_pos (by linarith) hy'.2
      obtain ⟨y_star, hy_star_mem, ht_eq⟩ := Finset.exists_mem_eq_inf' hYpos_ne ratio
      let f₁ : (Fin d → ℝ) →ₗ[ℝ] ℝ := f + t • g
      let M₁ : ℝ := M + t * c
      have hf₁p : M₁ < f₁ p := by
        simp only [f₁, M₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, c]
        linarith
      have hf₁Y : ∀ y ∈ Y, f₁ y ≤ M₁ := by
        intro y hyY
        simp only [f₁, M₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hyS : y ∈ S
        · rw [(Finset.mem_filter.mp hyS).2, hgS y hyS]
        · by_cases hgy : 0 < g y - c
          · have hy_pos : y ∈ Ypos := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyY, hyS⟩, hgy⟩
            have hle : t ≤ (M - f y) / (g y - c) := Finset.inf'_le ratio hy_pos
            have hmul : t * (g y - c) ≤ M - f y := (le_div_iff₀ hgy).mp hle
            linarith
          · push_neg at hgy
            have hmul : t * (g y - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgy
            have hfy : f y ≤ M := hfY y hyY
            linarith
      let S₁ : Finset (Fin d → ℝ) := Y.filter (fun y => f₁ y = M₁)
      have hS_sub : S ⊆ S₁ := by
        intro y hyS
        have hy' := Finset.mem_filter.mp hyS
        refine Finset.mem_filter.mpr ⟨hy'.1, ?_⟩
        simp only [f₁, M₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hy'.2, hgS y hyS]
      have hy_star_S₁ : y_star ∈ S₁ := by
        have hy' := Finset.mem_filter.mp hy_star_mem
        have hy_sdiff := Finset.mem_sdiff.mp hy'.1
        refine Finset.mem_filter.mpr ⟨hy_sdiff.1, ?_⟩
        simp only [f₁, M₁, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        have h1 : t * (g y_star - c) = M - f y_star := by
          dsimp only [t]
          rw [ht_eq]
          dsimp only [ratio]
          exact div_mul_cancel₀ _ (ne_of_gt hy'.2)
        linarith
      have hy_star_notS : y_star ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy_star_mem).1).2
      have hS₁_ne : S₁.Nonempty := ⟨y_star, hy_star_S₁⟩
      have hcard_lt : S.card < S₁.card := by
        have hins : insert y_star S ⊆ S₁ := Finset.insert_subset_iff.mpr ⟨hy_star_S₁, hS_sub⟩
        have hle := Finset.card_le_card hins
        rw [Finset.card_insert_of_notMem hy_star_notS] at hle
        omega
      have hS₁_le : S₁.card ≤ Y.card := Finset.card_filter_le Y _
      have hn₁ : Y.card - S₁.card < n := by omega
      exact ih (Y.card - S₁.card) hn₁ f₁ M₁ rfl hf₁Y hS₁_ne hf₁p

private lemma exists_facet_separating_pos_point {d : ℕ} {Y : Finset (Fin d → ℝ)}
    (h0Y : (0 : Fin d → ℝ) ∈ Y) (b : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hbY : ∀ i : Fin d, b i ∈ Y) {p : Fin d → ℝ}
    (hp_not : p ∉ convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hp_nonneg : ∀ i : Fin d, 0 ≤ b.coord i p) :
    ∃ a' : (Fin d → ℝ) →ₗ[ℝ] ℝ, (∀ y ∈ Y, a' y ≤ 1) ∧ 1 < a' p ∧
      Submodule.span ℝ (↑(Y.filter (fun y => a' y = 1)) : Set (Fin d → ℝ)) = ⊤ := by
  have hQ_conv : Convex ℝ (convexHull ℝ (Y : Set (Fin d → ℝ))) := convex_convexHull ℝ _
  have hQ_closed : IsClosed (convexHull ℝ (Y : Set (Fin d → ℝ))) :=
    Y.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f₀, u, hfu, hufp⟩ := geometric_hahn_banach_closed_point hQ_conv hQ_closed hp_not
  have hYne : Y.Nonempty := ⟨0, h0Y⟩
  let M₀ : ℝ := Y.sup' hYne f₀.toLinearMap
  have hf₀Y : ∀ y ∈ Y, f₀.toLinearMap y ≤ M₀ := fun y hy => Finset.le_sup' f₀.toLinearMap hy
  obtain ⟨y_max, hy_maxY, hM₀_eq⟩ := Finset.exists_mem_eq_sup' hYne f₀.toLinearMap
  have hS₀_ne : (Y.filter (fun y => f₀.toLinearMap y = M₀)).Nonempty :=
    ⟨y_max, Finset.mem_filter.mpr ⟨hy_maxY, hM₀_eq.symm⟩⟩
  have hM₀_lt_fp : M₀ < f₀.toLinearMap p := by
    have hy_maxQ : y_max ∈ convexHull ℝ (Y : Set (Fin d → ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hy_maxY)
    have hlt : f₀ y_max < u := hfu y_max hy_maxQ
    have h1 : M₀ = f₀ y_max := hM₀_eq
    change M₀ < f₀ p
    linarith
  exact tilt_facet_separating_point h0Y b hbY hp_nonneg _ f₀.toLinearMap M₀ rfl hf₀Y hS₀_ne hM₀_lt_fp

private lemma exists_basis_of_span_eq_top {d : ℕ} {S : Finset (Fin d → ℝ)}
    (hspan : Submodule.span ℝ (S : Set (Fin d → ℝ)) = ⊤) :
    ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ), ∀ i : Fin d, b i ∈ S := by
  obtain ⟨t, htS, hsp, hli⟩ := exists_linearIndependent ℝ (S : Set (Fin d → ℝ))
  rw [hspan] at hsp
  have htfin : t.Finite := S.finite_toSet.subset htS
  letI : Fintype t := htfin.fintype
  let b₀ : Module.Basis t ℝ (Fin d → ℝ) := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
  have hcard : Fintype.card t = d := by
    have h1 := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : t ≃ Fin d := Fintype.equivFinOfCardEq hcard
  refine ⟨b₀.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exact Finset.mem_coe.mp (htS (e.symm i).2)

private lemma opposite_facet_lemma {d : ℕ} (hd : 1 ≤ d) {Q : Set (Fin d → ℝ)}
    (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hYext : (Y : Set (Fin d → ℝ)) = Q.extremePoints ℝ)
    (hVG : IsVertexGenerated Q) (h0Y : (0 : Fin d → ℝ) ∈ Y)
    (hIso : ∀ w ∈ Y, ¬ AreCompatible Q 0 w)
    {a : (Fin d → ℝ) →ₗ[ℝ] ℝ} (haY : ∀ y ∈ Y, a y ≤ 1)
    (hspan_a : Submodule.span ℝ (↑(Y.filter (fun y => a y = 1)) : Set (Fin d → ℝ)) = ⊤) :
    (∀ x ∈ Q, 0 ≤ a x ∧ a x ≤ 1) ∧
    Submodule.span ℝ {x ∈ Q | a x = 0} = LinearMap.ker a ∧
    Module.finrank ℝ (LinearMap.ker a) = d - 1 := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nontrivial (Fin d → ℝ) := ⟨⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h 0)⟩⟩
  have h0Q : (0 : Fin d → ℝ) ∈ Q := by
    rw [hQY]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr h0Y)
  have haQ_le : ∀ x ∈ Q, a x ≤ 1 := by
    have hsub : (Y : Set (Fin d → ℝ)) ⊆ {x | a x ≤ 1} := fun y hy => haY y (Finset.mem_coe.mp hy)
    have hconv : Convex ℝ {x : Fin d → ℝ | a x ≤ 1} := fun x hx y hy α β hα hβ hαβ => by
      simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      nlinarith
    rw [hQY]
    exact convexHull_min hsub hconv
  let S_a : Finset (Fin d → ℝ) := Y.filter (fun y => a y = 1)
  obtain ⟨b, hbS⟩ := exists_basis_of_span_eq_top hspan_a
  have hbY : ∀ i : Fin d, b i ∈ Y := fun i => (Finset.mem_filter.mp (hbS i)).1
  have hbQ : ∀ i : Fin d, b i ∈ Q := fun i => by
    rw [hQY]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hbY i))
  have hab : ∀ i : Fin d, a (b i) = 1 := fun i => (Finset.mem_filter.mp (hbS i)).2
  let Q2 : Set (Fin d → ℝ) := (2 : ℝ) • Q
  have hQ2_conv : Convex ℝ Q2 := hQ.1.smul 2
  have hQ2_comp : IsCompact Q2 := IsCompact.smul (2 : ℝ) hQ.2.1
  have hQ2_int_ne : (interior Q2).Nonempty := by
    rw [show interior Q2 = (2 : ℝ) • interior Q from interior_smul₀ (by norm_num) Q]
    rcases hQ.2.2 with ⟨p₀, hp₀⟩
    exact ⟨(2 : ℝ) • p₀, Set.smul_mem_smul_set hp₀⟩
  have hQ2_cl : closure (interior Q2) = Q2 := by
    rw [hQ2_conv.closure_interior_eq_closure_of_nonempty_interior hQ2_int_ne,
      hQ2_comp.isClosed.closure_eq]
  have claim2a : ∀ (w : Fin d → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
      (∑ i, w i • b i) ∈ interior Q2 := by
    intro w hw_pos hw_sum
    let y : Fin d → ℝ := ∑ i, w i • b i
    have hyQ : y ∈ Q := hQ.1.sum_mem (fun i _ => (hw_pos i).le) hw_sum (fun i _ => hbQ i)
    by_contra hy_not_int
    obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hQ2_conv.interior isOpen_interior hy_not_int
    have hℓ_le : ∀ z ∈ Q2, ℓ z ≤ ℓ y := by
      have hsub : interior Q2 ⊆ {z | ℓ z ≤ ℓ y} := fun z hz => (hℓ z hz).le
      have hcl : IsClosed {z : Fin d → ℝ | ℓ z ≤ ℓ y} := isClosed_le ℓ.continuous continuous_const
      intro z hz
      rw [← hQ2_cl] at hz
      exact closure_minimal hsub hcl hz
    have h0Q2 : (0 : Fin d → ℝ) ∈ Q2 := ⟨0, h0Q, smul_zero (2 : ℝ)⟩
    have h0_le : 0 ≤ ℓ y := by simpa using hℓ_le 0 h0Q2
    have hℓ_nonpos : ∀ q ∈ Q, ℓ q ≤ 0 := by
      intro q hq
      have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • y ∈ Q :=
        hQ.1 hq hyQ (by norm_num) (by norm_num) (by norm_num)
      have hqy : q + y ∈ Q2 := ⟨(1 / 2 : ℝ) • q + (1 / 2 : ℝ) • y, hmid, by ext j; simp; ring⟩
      have h1 := hℓ_le (q + y) hqy
      rw [ℓ.map_add] at h1
      linarith
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i * (- ℓ (b i)) := fun i _ =>
      mul_nonneg (hw_pos i).le (by linarith [hℓ_nonpos (b i) (hbQ i)])
    have hsum_neg : ∑ i : Fin d, w i * (- ℓ (b i)) = - ℓ y := by
      simp only [y, map_sum, ℓ.map_smul, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    have hsum_zero : ∑ i : Fin d, w i * (- ℓ (b i)) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnonneg)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have hbi_zero : ∀ i : Fin d, ℓ.toLinearMap (b i) = 0 := fun i => by
      have hi := hall_zero i (Finset.mem_univ i)
      have hwi := hw_pos i
      change ℓ (b i) = 0
      nlinarith
    have hℓ0 : ℓ.toLinearMap = 0 := b.ext fun i => by simp [hbi_zero i]
    rcases hQ2_int_ne with ⟨z₀, hz₀⟩
    have hlt := hℓ z₀ hz₀
    have hz₀_0 : ℓ z₀ = 0 := by change ℓ.toLinearMap z₀ = 0; rw [hℓ0]; rfl
    have hy_0 : ℓ y = 0 := by change ℓ.toLinearMap y = 0; rw [hℓ0]; rfl
    linarith
  let m : ℝ := Y.inf' ⟨0, h0Y⟩ a
  have hm_le_zero : m ≤ 0 := by simpa using Finset.inf'_le a h0Y
  have hm_Q : ∀ z ∈ Q, m ≤ a z := by
    have hsub : (Y : Set (Fin d → ℝ)) ⊆ {z | m ≤ a z} := fun y hy =>
      Finset.inf'_le a (Finset.mem_coe.mp hy)
    have hconv : Convex ℝ {z : Fin d → ℝ | m ≤ a z} := fun x hx y hy α β hα hβ hαβ => by
      simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      nlinarith
    rw [hQY]
    exact convexHull_min hsub hconv
  obtain ⟨q_min, hq_minY, hq_min_eq⟩ := Finset.exists_mem_eq_inf' ⟨0, h0Y⟩ a
  have hq_minQ : q_min ∈ Q := by
    rw [hQY]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hq_minY)
  let C : Set (Fin d → ℝ) := ⋃ x ∈ Y.erase 0, (Q + {x})
  have hC_closed : IsClosed C := by
    refine isClosed_biUnion_finset fun x _ => ?_
    rw [Set.add_singleton]
    exact (hQ.2.1.image (Homeomorph.addRight x).continuous).isClosed
  have claim2b : ∀ (w : Fin d → ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 →
      m = 0 ∧ ∃ x ∈ S_a, (∑ i, w i • b i) - x ∈ {z ∈ Q | a z = 0} := by
    intro w hw_pos hw_sum
    let y : Fin d → ℝ := ∑ i, w i • b i
    have hay : a y = 1 := by
      simp only [y, map_sum, map_smul, smul_eq_mul, hab, mul_one, hw_sum]
    have hyC : y ∈ C := by
      by_contra hy_notC
      have hU_open : IsOpen (interior Q2 ∩ Cᶜ) := isOpen_interior.inter hC_closed.isOpen_compl
      have hyU : y ∈ interior Q2 ∩ Cᶜ := ⟨claim2a w hw_pos hw_sum, hy_notC⟩
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hU_open y hyU
      let u₀ : Fin d → ℝ := b 0
      have hu₀_ne : u₀ ≠ 0 := fun h => by
        have h1 := hab 0
        change a u₀ = 1 at h1
        rw [h, map_zero] at h1
        exact zero_ne_one h1
      have hu₀_norm : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
      let ε : ℝ := r / (2 * ‖u₀‖)
      have hε_pos : 0 < ε := div_pos hr_pos (mul_pos two_pos hu₀_norm)
      have hε_ball : y + ε • u₀ ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε_pos.le]
        have h1 : ε * ‖u₀‖ = r / 2 := by
          calc (r / (2 * ‖u₀‖)) * ‖u₀‖ = (r / 2) * (‖u₀‖ / ‖u₀‖) := by ring
          _ = r / 2 := by rw [div_self (ne_of_gt hu₀_norm), mul_one]
        rw [h1]
        linarith
      have hzU := hr hε_ball
      have hzQ2 : y + ε • u₀ ∈ (2 : ℝ) • Q := interior_subset hzU.1
      rw [← hVG, ← hYext] at hzQ2
      rcases hzQ2 with ⟨q, hqQ, x, hxY_coe, hqx_eq⟩
      dsimp only at hqx_eq
      have hxY : x ∈ Y := Finset.mem_coe.mp hxY_coe
      by_cases hx0 : x = 0
      · subst hx0
        rw [add_zero] at hqx_eq
        have hq_mem : y + ε • u₀ ∈ Q := hqx_eq ▸ hqQ
        have hle := haQ_le (y + ε • u₀) hq_mem
        have ha_val : a (y + ε • u₀) = 1 + ε := by
          simp only [map_add, map_smul, smul_eq_mul, hay, u₀, hab 0, mul_one]
        linarith
      · have hx_erase : x ∈ Y.erase 0 := Finset.mem_erase.mpr ⟨hx0, hxY⟩
        have hzC : y + ε • u₀ ∈ C := by
          refine Set.mem_iUnion₂.mpr ⟨x, hx_erase, ?_⟩
          rw [← hqx_eq]
          exact Set.add_mem_add hqQ (Set.mem_singleton x)
        exact hzU.2 hzC
    rcases Set.mem_iUnion₂.mp hyC with ⟨x, hx_erase, hy_Qx⟩
    rw [Finset.mem_erase] at hx_erase
    rcases hy_Qx with ⟨q₀, hq₀Q, x', hx'_sing, hq₀x⟩
    dsimp only at hq₀x
    rw [Set.mem_singleton_iff] at hx'_sing
    subst x'
    have hxQ : x ∈ Q := by
      rw [hQY]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_erase.2)
    obtain ⟨ℓ, hℓ_lt, hℓ_sep⟩ :=
      sep_of_not_areCompatible hQ h0Q hxQ hx_erase.1.symm (hIso x hx_erase.2)
    rw [map_zero] at hℓ_lt
    have hℓ_max : ∀ u ∈ Q, ℓ u ≤ ℓ y := by
      intro u huQ
      have h1 := hℓ_sep u huQ q₀ hq₀Q
      rw [map_zero, add_zero, ← map_add, hq₀x] at h1
      exact h1
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i * (ℓ y - ℓ (b i)) := fun i _ =>
      mul_nonneg (hw_pos i).le (by linarith [hℓ_max (b i) (hbQ i)])
    have hsum_zero : ∑ i : Fin d, w i * (ℓ y - ℓ (b i)) = 0 := by
      have h1 : ∑ i : Fin d, w i * (ℓ y - ℓ (b i)) = (∑ i : Fin d, w i) * ℓ y - ℓ y := by
        simp only [y, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
      rw [h1, hw_sum, one_mul, sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have hℓ_bi : ∀ i : Fin d, ℓ (b i) = ℓ y := fun i => by
      have hi := hall_zero i (Finset.mem_univ i)
      have hwi := hw_pos i
      nlinarith
    have hℓ_eq : ℓ = (ℓ y) • a := b.ext fun i => by simp [hab i, hℓ_bi i]
    have hℓy_nonneg : 0 ≤ ℓ y := by simpa using hℓ_max 0 h0Q
    have hℓy_ne : ℓ y ≠ 0 := fun h => by
      rw [h, zero_smul] at hℓ_eq
      rw [hℓ_eq] at hℓ_lt
      exact lt_irrefl (0 : ℝ) hℓ_lt
    have hℓy_pos : 0 < ℓ y := lt_of_le_of_ne hℓy_nonneg hℓy_ne.symm
    have hsep_eval := hℓ_sep (b 0) (hbQ 0) q_min hq_minQ
    rw [hℓ_eq] at hsep_eval
    simp only [LinearMap.smul_apply, smul_eq_mul, map_zero, mul_zero, add_zero,
      hab 0, mul_one, ← hq_min_eq] at hsep_eval
    have h1_le : 1 ≤ m + a x := by nlinarith
    have hax_le : a x ≤ 1 := haY x hx_erase.2
    have hm0 : m = 0 := by linarith
    have hax1 : a x = 1 := by linarith
    refine ⟨hm0, x, Finset.mem_filter.mpr ⟨hx_erase.2, hax1⟩, ?_⟩
    have hyx : y - x = q₀ := by
      rw [← hq₀x]
      abel
    rw [hyx]
    refine ⟨hq₀Q, ?_⟩
    have haq₀ : a q₀ + a x = a y := by rw [← map_add, hq₀x]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let w₀ : Fin d → ℝ := fun _ => (1 : ℝ) / (d : ℝ)
  have hw₀_pos : ∀ i : Fin d, 0 < w₀ i := fun _ => div_pos one_pos hd_pos
  have hw₀_sum : ∑ i : Fin d, w₀ i = 1 := by
    simp only [w₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hd_pos)
  have hm0 : m = 0 := (claim2b w₀ hw₀_pos hw₀_sum).1
  have haQ_bounds : ∀ x ∈ Q, 0 ≤ a x ∧ a x ≤ 1 := fun x hx =>
    ⟨hm0 ▸ hm_Q x hx, haQ_le x hx⟩
  let A_opp : Set (Fin d → ℝ) := {z ∈ Q | a z = 0}
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ A_opp
  have hW_le : W ≤ LinearMap.ker a := Submodule.span_le.mpr fun z hz => hz.2
  have hW_eq : W = LinearMap.ker a := by
    by_contra hne
    have hex_v : ∃ v₀ ∈ LinearMap.ker a, v₀ ∉ W := by
      by_contra hall
      push_neg at hall
      exact hne (le_antisymm hW_le fun v hv => hall v hv)
    rcases hex_v with ⟨v₀, hv₀_ker, hv₀_notW⟩
    obtain ⟨g, hgW, hgv₀⟩ := submodule_exists_vanishing_ne_zero W hv₀_notW
    have hex_i₂ : ∃ i₂ : Fin d, g (b i₂) ≠ g (b 0) := by
      by_contra hall
      push_neg at hall
      have hg_eq : g = (g (b 0)) • a := b.ext fun i => by simp [hab i, hall i]
      have hv₀_val : g v₀ = 0 := by
        rw [hg_eq]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        have hker : a v₀ = 0 := hv₀_ker
        rw [hker, mul_zero]
      exact hgv₀ hv₀_val
    rcases hex_i₂ with ⟨i₂, hi₂_ne_val⟩
    have hi₂_ne : i₂ ≠ (0 : Fin d) := fun h => hi₂_ne_val (congrArg (fun j => g (b j)) h)
    let N : ℕ := S_a.card
    let denom : ℝ := 2 * (d : ℝ) * ((N : ℝ) + 2)
    have hdenom_pos : 0 < denom := by positivity
    let t_fn : Fin (N + 1) → ℝ := fun k => ((k.val : ℝ) + 1) / denom
    have ht_bounds : ∀ k : Fin (N + 1), 0 < t_fn k ∧ t_fn k < (1 : ℝ) / (d : ℝ) := by
      intro k
      have hk_pos : (0 : ℝ) < (k.val : ℝ) + 1 := by positivity
      refine ⟨div_pos hk_pos hdenom_pos, ?_⟩
      rw [div_lt_div_iff₀ hdenom_pos hd_pos, one_mul]
      have hk_lt : (k.val : ℝ) + 1 < (N : ℝ) + 2 := by
        have h1 : k.val < N + 1 := k.isLt
        have h2 : k.val + 1 < N + 2 := by omega
        exact_mod_cast h2
      dsimp only [denom]
      nlinarith
    let w_fn : Fin (N + 1) → Fin d → ℝ := fun k i =>
      (1 : ℝ) / (d : ℝ) + (if i = i₂ then t_fn k else 0) -
        (if i = (0 : Fin d) then t_fn k else 0)
    have hw_fn_pos : ∀ (k : Fin (N + 1)) (i : Fin d), 0 < w_fn k i := by
      intro k i
      have htb := ht_bounds k
      dsimp only [w_fn]
      by_cases h1 : i = i₂
      · subst h1
        simp only [ ↓reduceIte, if_neg hi₂_ne]
        linarith
      · simp only [if_neg h1]
        split_ifs <;> linarith
    have hw_fn_sum : ∀ k : Fin (N + 1), ∑ i : Fin d, w_fn k i = 1 := by
      intro k
      dsimp only [w_fn]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq']
      change (∑ i : Fin d, w₀ i) + t_fn k - t_fn k = 1
      rw [hw₀_sum]
      ring
    have hex_x : ∀ k : Fin (N + 1), ∃ x ∈ S_a,
        g (∑ i : Fin d, w_fn k i • b i) = g x := by
      intro k
      rcases (claim2b (w_fn k) (hw_fn_pos k) (hw_fn_sum k)).2 with ⟨x, hxS, hyxA⟩
      have h0 : g ((∑ i : Fin d, w_fn k i • b i) - x) = 0 :=
        hgW _ (Submodule.subset_span hyxA)
      rw [map_sub] at h0
      exact ⟨x, hxS, sub_eq_zero.mp h0⟩
    let φ : Fin (N + 1) → S_a := fun k => ⟨(hex_x k).choose, (hex_x k).choose_spec.1⟩
    have hcard_lt : Fintype.card S_a < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      dsimp only [N]
      omega
    obtain ⟨k₁, k₂, hk_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    have hx_eq : (φ k₁ : Fin d → ℝ) = (φ k₂ : Fin d → ℝ) := congrArg Subtype.val hφ_eq
    have hgy_eq : g (∑ i : Fin d, w_fn k₁ i • b i) = g (∑ i : Fin d, w_fn k₂ i • b i) := by
      rw [(hex_x k₁).choose_spec.2, (hex_x k₂).choose_spec.2]
      exact congrArg g hx_eq
    have hgy_eval : ∀ k : Fin (N + 1),
        g (∑ i : Fin d, w_fn k i • b i) =
          g (∑ i : Fin d, w₀ i • b i) + t_fn k * (g (b i₂) - g (b 0)) := by
      intro k
      have hvec : (∑ i : Fin d, w_fn k i • b i) =
          (∑ i : Fin d, w₀ i • b i) + t_fn k • b i₂ - t_fn k • b 0 := by
        dsimp only [w_fn, w₀]
        simp only [sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Fintype.sum_ite_eq']
      rw [hvec, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hgy_eval k₁, hgy_eval k₂] at hgy_eq
    have hdiff_ne : g (b i₂) - g (b 0) ≠ 0 := sub_ne_zero.mpr hi₂_ne_val
    have ht_eq : t_fn k₁ = t_fn k₂ := by
      have h1 : (t_fn k₁ - t_fn k₂) * (g (b i₂) - g (b 0)) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h3
      · exact sub_eq_zero.mp h2
      · exact False.elim (hdiff_ne h3)
    have hk_val_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
      dsimp only [t_fn] at ht_eq
      have h1 : (((k₁.val : ℝ) + 1) / denom) * denom = (((k₂.val : ℝ) + 1) / denom) * denom :=
        congrArg (· * denom) ht_eq
      rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos), div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at h1
      linarith
    have hk_nat_eq : k₁.val = k₂.val := by exact_mod_cast hk_val_eq
    exact hk_ne (Fin.ext hk_nat_eq)
  have hfin_ker : Module.finrank ℝ (LinearMap.ker a) = d - 1 := by
    have hrk := a.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrk
    have hrange_top : LinearMap.range a = ⊤ :=
      eq_top_iff.mpr fun r _ => ⟨r • b 0, by simp [hab 0]⟩
    have hfin_range : Module.finrank ℝ (LinearMap.range a) = 1 := by
      rw [hrange_top]
      simp
    omega
  exact ⟨haQ_bounds, hW_eq, hfin_ker⟩

private lemma extremePoints_unitCube (k : ℕ) :
    (unitCube k).extremePoints ℝ = {u : Fin k → ℝ | ∀ i, u i = 0 ∨ u i = 1} := by
  have hpi : unitCube k = Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Pi.le_def, forall_and]
  rw [hpi, extremePoints_pi]
  ext x
  simp [Set.extremePoints_Icc (by norm_num : (0 : ℝ) ≤ 1)]

private lemma affineEquiv_image_extremePoints {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (e : E₁ ≃ᵃ[ℝ] E₂) (s : Set E₁) :
    e '' (s.extremePoints ℝ) = (e '' s).extremePoints ℝ := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  have hseg : ∀ x y : E₁, e '' openSegment ℝ x y = openSegment ℝ (e x) (e y) :=
    fun x y => image_openSegment ℝ e.toAffineMap x y
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private lemma parallelotope_at_zero_linearEquiv {k : ℕ} {F' : Set (Fin k → ℝ)}
    (hPar : IsParallelotope F') (h0 : (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ) :
    ∃ L : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ), L '' unitCube k = F' := by
  rcases hPar with ⟨e, rfl⟩
  rw [← affineEquiv_image_extremePoints] at h0
  rcases h0 with ⟨u₀, hu₀_ext, heu₀⟩
  rw [extremePoints_unitCube] at hu₀_ext
  let A : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun c i => if u₀ i = 0 then c i else - c i
      map_add' := fun c₁ c₂ => by
        ext i
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r c => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring
      invFun := fun c i => if u₀ i = 0 then c i else - c i
      left_inv := fun c => by
        ext i
        dsimp
        split_ifs <;> ring
      right_inv := fun c => by
        ext i
        dsimp
        split_ifs <;> ring }
  let ρ : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) := A.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ u₀)
  have hρ_apply : ∀ c : Fin k → ℝ, ρ c = A c + u₀ := fun c => rfl
  have hρ0 : ρ 0 = u₀ := by simp [hρ_apply]
  have hρ_inv : ∀ c : Fin k → ℝ, ρ (ρ c) = c := by
    intro c
    ext i
    simp only [hρ_apply, A, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    rcases hu₀_ext i with h0i | h1i
    · simp [h0i]
    · simp only [h1i, one_ne_zero, ↓reduceIte]
      ring
  have hρ_cube : ρ '' unitCube k = unitCube k := by
    have hsub : ∀ c ∈ unitCube k, ρ c ∈ unitCube k := by
      intro c hc i
      have hci := hc i
      rw [Set.mem_Icc] at hci ⊢
      simp only [hρ_apply, A, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rcases hu₀_ext i with h0i | h1i
      · simp only [h0i, ↓reduceIte, add_zero]
        exact hci
      · simp only [h1i, one_ne_zero, ↓reduceIte]
        exact ⟨by linarith [hci.2], by linarith [hci.1]⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact hsub c hc
    · intro c hc
      exact ⟨ρ c, hsub c hc, hρ_inv c⟩
  let e' : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) := ρ.trans e
  have he'0 : e' 0 = 0 := by
    change e (ρ 0) = 0
    rw [hρ0, heu₀]
  have he'_lin : ∀ x : Fin k → ℝ, e' x = e'.linear x := by
    intro x
    have h1 : e' (x +ᵥ (0 : Fin k → ℝ)) = e'.linear x +ᵥ e' 0 := e'.map_vadd 0 x
    simpa [he'0] using h1
  refine ⟨e'.linear, ?_⟩
  have himg : (e'.linear : (Fin k → ℝ) → (Fin k → ℝ)) '' unitCube k = e' '' unitCube k := by
    ext y
    simp only [Set.mem_image, he'_lin]
  rw [himg]
  change (e ∘ ρ) '' unitCube k = e '' unitCube k
  rw [Set.image_comp, hρ_cube]

private lemma exposed_face_parallelotope {d : ℕ}
    (ih : ∀ k, 1 ≤ k → k < d → ∀ (F' : Set (Fin k → ℝ)),
      IsConvexBody F' → IsPolytope F' → IsVertexGenerated F' →
      (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ →
      (∀ w ∈ F'.extremePoints ℝ, ¬ AreCompatible F' 0 w) →
      IsParallelotope F')
    {Q : Set (Fin d → ℝ)} (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hYext : (Y : Set (Fin d → ℝ)) = Q.extremePoints ℝ)
    (hVG : IsVertexGenerated Q) (h0Y : (0 : Fin d → ℝ) ∈ Y)
    (hIso : ∀ w ∈ Y, ¬ AreCompatible Q 0 w)
    {ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ} (hℓ_nonneg : ∀ x ∈ Q, 0 ≤ ℓ x)
    (hk1 : 1 ≤ Module.finrank ℝ (Submodule.span ℝ {x ∈ Q | ℓ x = 0}))
    (hkd : Module.finrank ℝ (Submodule.span ℝ {x ∈ Q | ℓ x = 0}) < d) :
    let F : Set (Fin d → ℝ) := {x ∈ Q | ℓ x = 0}
    let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ F
    let k : ℕ := Module.finrank ℝ W
    ∃ u : Fin k → (Fin d → ℝ),
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = W ∧
      IsExtreme ℝ Q F ∧
      F = {x : Fin d → ℝ | ∃ c : Fin k → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
        x = ∑ i, c i • u i} := by
  intro F W k
  have hd1 : 1 ≤ d := by omega
  haveI : NeZero d := ⟨by omega⟩
  haveI : Nontrivial (Fin d → ℝ) := ⟨⟨0, fun _ => 1, fun h => zero_ne_one (congrFun h 0)⟩⟩
  have h0Q : (0 : Fin d → ℝ) ∈ Q := by
    rw [hQY]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr h0Y)
  have h0F : (0 : Fin d → ℝ) ∈ F := ⟨h0Q, map_zero ℓ⟩
  let Y_F : Finset (Fin d → ℝ) := Y.filter (fun y => ℓ y = 0)
  have h0YF : (0 : Fin d → ℝ) ∈ Y_F := Finset.mem_filter.mpr ⟨h0Y, map_zero ℓ⟩
  have hF_conv_set : Convex ℝ F := by
    intro x hx y hy α β hα hβ hαβ
    refine ⟨hQ.1 hx.1 hy.1 hα hβ hαβ, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]
  have hF_eq_hull : F = convexHull ℝ (Y_F : Set (Fin d → ℝ)) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      have hxQ : x ∈ convexHull ℝ (Y : Set (Fin d → ℝ)) := hQY ▸ hx.1
      rw [Finset.mem_convexHull'] at hxQ ⊢
      rcases hxQ with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
      have hsum_zero : ∑ y ∈ Y, w y * ℓ y = 0 := by
        have h1 : ℓ x = ∑ y ∈ Y, w y * ℓ y := by
          rw [← hw_eq, map_sum]
          simp only [map_smul, smul_eq_mul]
        linarith [hx.2]
      have hterm_nonneg : ∀ y ∈ Y, 0 ≤ w y * ℓ y := fun y hy => by
        have hyQ : y ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
        exact mul_nonneg (hw_nonneg y hy) (hℓ_nonneg y hyQ)
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
      have hw_outside : ∀ y ∈ Y, y ∉ Y_F → w y = 0 := fun y hyY hy_not => by
        have hℓy_ne : ℓ y ≠ 0 := fun h => hy_not (Finset.mem_filter.mpr ⟨hyY, h⟩)
        have hprod := hall_zero y hyY
        rcases mul_eq_zero.mp hprod with hw0 | hℓ0
        · exact hw0
        · exact False.elim (hℓy_ne hℓ0)
      have hsub_YF : Y_F ⊆ Y := Finset.filter_subset _ Y
      refine ⟨w, fun y hy => hw_nonneg y (hsub_YF hy), ?_, ?_⟩
      · rw [Finset.sum_subset hsub_YF hw_outside]
        exact hw_sum
      · rw [Finset.sum_subset hsub_YF (fun y hyY hy_not => by rw [hw_outside y hyY hy_not, zero_smul])]
        exact hw_eq
    · refine convexHull_min (fun y hy => ?_) hF_conv_set
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      exact ⟨hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hy'.1), hy'.2⟩
  have hF_exposed : IsExposed ℝ Q F := by
    intro _
    let l : StrongDual ℝ (Fin d → ℝ) := LinearMap.toContinuousLinearMap (-ℓ)
    refine ⟨l, ?_⟩
    ext x
    simp only [F, Set.mem_setOf_eq, l, LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply,
      neg_le_neg_iff]
    refine and_congr_right fun hxQ => ?_
    constructor
    · intro h0 y hyQ
      rw [h0]
      exact hℓ_nonneg y hyQ
    · intro hall
      have hle0 : ℓ x ≤ 0 := by simpa using hall 0 h0Q
      exact le_antisymm hle0 (hℓ_nonneg x hxQ)
  have hF_extreme : IsExtreme ℝ Q F := hF_exposed.isExtreme
  have hF_extPts : F.extremePoints ℝ = F ∩ Q.extremePoints ℝ := hF_extreme.extremePoints_eq
  have hF_VG : F + F.extremePoints ℝ = (2 : ℝ) • F := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hxF, y, hy_ext, rfl⟩
      have hyF : y ∈ F := extremePoints_subset hy_ext
      have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F :=
        hF_conv_set hxF hyF (by norm_num) (by norm_num) (by norm_num)
      exact ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y, hmid, by ext j; simp; ring⟩
    · rintro _ ⟨x, hxF, rfl⟩
      have hz2Q : (2 : ℝ) • x ∈ (2 : ℝ) • Q := Set.smul_mem_smul_set hxF.1
      rw [← hVG] at hz2Q
      rcases hz2Q with ⟨q, hqQ, y, hy_ext, hqy⟩
      change q + y = (2 : ℝ) • x at hqy
      have hyQ : y ∈ Q := extremePoints_subset hy_ext
      have hℓ_sum : ℓ q + ℓ y = 0 := by
        calc ℓ q + ℓ y = ℓ (q + y) := (map_add ℓ q y).symm
        _ = ℓ ((2 : ℝ) • x) := by rw [hqy]
        _ = 2 * ℓ x := by rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hxF.2, mul_zero]
      have hℓq0 : ℓ q = 0 := le_antisymm (by linarith [hℓ_nonneg y hyQ]) (hℓ_nonneg q hqQ)
      have hℓy0 : ℓ y = 0 := by linarith
      have hqF : q ∈ F := ⟨hqQ, hℓq0⟩
      have hyF_ext : y ∈ F.extremePoints ℝ := by
        rw [hF_extPts]
        exact ⟨⟨hyQ, hℓy0⟩, hy_ext⟩
      change (2 : ℝ) • x ∈ F + F.extremePoints ℝ
      rw [← hqy]
      exact Set.add_mem_add hqF hyF_ext
  let bW : Module.Basis (Fin k) ℝ W := Module.finBasis ℝ W
  let φ : W ≃ₗ[ℝ] (Fin k → ℝ) := bW.equivFun
  let F_W : Set W := {x : W | (x : Fin d → ℝ) ∈ F}
  let F' : Set (Fin k → ℝ) := φ '' F_W
  have h0FW : (0 : W) ∈ F_W := h0F
  have h0F' : (0 : Fin k → ℝ) ∈ F' := ⟨0, h0FW, map_zero φ⟩
  let Y_W : Finset W := Y_F.attach.image (fun y =>
    (⟨y.1, Submodule.subset_span (by
      rw [hF_eq_hull]
      exact subset_convexHull ℝ (Y_F : Set (Fin d → ℝ)) (Finset.mem_coe.mpr y.2))⟩ : W))
  have hYW_img : W.subtype '' (Y_W : Set W) = (Y_F : Set (Fin d → ℝ)) := by
    ext x
    simp only [Y_W, Finset.coe_image, Finset.coe_attach, Set.image_image, Set.mem_image,
      Set.mem_univ, true_and, Submodule.coe_subtype]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ Finset.mem_coe.mpr y.2,
      fun hx => ⟨⟨x, Finset.mem_coe.mp hx⟩, rfl⟩⟩
  have hFW_hull : F_W = convexHull ℝ (Y_W : Set W) := by
    have himg : W.subtype '' convexHull ℝ (Y_W : Set W) = F := by
      rw [W.subtype.image_convexHull, hYW_img, ← hF_eq_hull]
    have hpre : F_W = W.subtype ⁻¹' F := rfl
    rw [hpre, ← himg]
    exact Set.preimage_image_eq _ Subtype.coe_injective
  let S' : Finset (Fin k → ℝ) := Y_W.image φ
  have hF'_hull : F' = convexHull ℝ (S' : Set (Fin k → ℝ)) := by
    dsimp only [F', S']
    rw [Finset.coe_image, hFW_hull]
    exact (φ.toLinearMap.image_convexHull (Y_W : Set W))
  have hF'_poly : IsPolytope F' := ⟨S', hF'_hull⟩
  have hspan_FW : Submodule.span ℝ F_W = (⊤ : Submodule ℝ W) := by
    refine eq_top_iff.mpr fun x _ => ?_
    let W' : Submodule ℝ (Fin d → ℝ) := Submodule.map W.subtype (Submodule.span ℝ F_W)
    have hF_sub_W' : F ⊆ (W' : Set (Fin d → ℝ)) := fun z hz => by
      have hzW : z ∈ W := Submodule.subset_span hz
      exact Submodule.mem_map.mpr ⟨⟨z, hzW⟩, Submodule.subset_span hz, rfl⟩
    have hW_le_W' : W ≤ W' := Submodule.span_le.mpr hF_sub_W'
    have hxW' : (x : Fin d → ℝ) ∈ W' := hW_le_W' x.2
    rcases Submodule.mem_map.mp hxW' with ⟨y, hy_span, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hy_span
  have hspan_F' : Submodule.span ℝ F' = (⊤ : Submodule ℝ (Fin k → ℝ)) := by
    refine eq_top_iff.mpr fun c _ => ?_
    have hsymm : φ.symm c ∈ Submodule.span ℝ F_W := by
      rw [hspan_FW]
      exact Submodule.mem_top
    have hmap : c ∈ Submodule.map φ.toLinearMap (Submodule.span ℝ F_W) :=
      Submodule.mem_map.mpr ⟨φ.symm c, hsymm, φ.apply_symm_apply c⟩
    have hle : Submodule.map φ.toLinearMap (Submodule.span ℝ F_W) ≤ Submodule.span ℝ F' := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro y hy
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    exact hle hmap
  have hF'_conv : Convex ℝ F' := hF'_hull ▸ convex_convexHull ℝ _
  have hF'_comp : IsCompact F' := hF'_hull ▸ S'.finite_toSet.isCompact_convexHull ℝ
  have hF'_int : (interior F').Nonempty := by
    rw [hF'_conv.interior_nonempty_iff_affineSpan_eq_top,
      affineSpan_eq_top_iff_span_eq_top_of_zero_mem h0F']
    exact hspan_F'
  have hF'_body : IsConvexBody F' := ⟨hF'_conv, hF'_comp, hF'_int⟩
  have hFW_ext : F_W.extremePoints ℝ = {x : W | (x : Fin d → ℝ) ∈ F.extremePoints ℝ} := by
    ext x
    simp only [mem_extremePoints, F_W, Set.mem_setOf_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h y₁ hy₁ y₂ hy₂ hseg
      have hy₁W : y₁ ∈ W := Submodule.subset_span hy₁
      have hy₂W : y₂ ∈ W := Submodule.subset_span hy₂
      rcases hseg with ⟨α, β, hα, hβ, hαβ, heq⟩
      have hsegW : x ∈ openSegment ℝ (⟨y₁, hy₁W⟩ : W) ⟨y₂, hy₂W⟩ :=
        ⟨α, β, hα, hβ, hαβ, Subtype.ext heq⟩
      have hres := h ⟨y₁, hy₁W⟩ hy₁ ⟨y₂, hy₂W⟩ hy₂ hsegW
      exact ⟨congrArg Subtype.val hres.1, congrArg Subtype.val hres.2⟩
    · intro h z₁ hz₁ z₂ hz₂ hseg
      rcases hseg with ⟨α, β, hα, hβ, hαβ, heq⟩
      have hsegE : (x : Fin d → ℝ) ∈ openSegment ℝ (z₁ : Fin d → ℝ) (z₂ : Fin d → ℝ) :=
        ⟨α, β, hα, hβ, hαβ, congrArg Subtype.val heq⟩
      have hres := h z₁.1 hz₁ z₂.1 hz₂ hsegE
      exact ⟨Subtype.ext hres.1, Subtype.ext hres.2⟩
  have hF'_ext : F'.extremePoints ℝ = φ '' (F_W.extremePoints ℝ) :=
    (image_extremePoints φ F_W).symm
  have h0F'_ext : (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ := by
    rw [hF'_ext, hFW_ext]
    refine ⟨0, ?_, map_zero φ⟩
    simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, hF_extPts, Set.mem_inter_iff]
    exact ⟨h0F, hYext ▸ Finset.mem_coe.mpr h0Y⟩
  have hF'_VG : IsVertexGenerated F' := by
    dsimp only [IsVertexGenerated]
    rw [hF'_ext, hFW_ext]
    ext c
    constructor
    · rintro ⟨c₁, ⟨w₁, hw₁, rfl⟩, c₂, ⟨w₂, hw₂, rfl⟩, rfl⟩
      have hsum : (w₁ : Fin d → ℝ) + (w₂ : Fin d → ℝ) ∈ F + F.extremePoints ℝ :=
        Set.add_mem_add hw₁ hw₂
      rw [hF_VG] at hsum
      rcases hsum with ⟨z, hzF, hzeq⟩
      have hzW : z ∈ W := Submodule.subset_span hzF
      refine ⟨φ ⟨z, hzW⟩, ⟨⟨z, hzW⟩, hzF, rfl⟩, ?_⟩
      have hw_eq : w₁ + w₂ = (2 : ℝ) • (⟨z, hzW⟩ : W) := Subtype.ext (by simpa using hzeq.symm)
      change (2 : ℝ) • φ ⟨z, hzW⟩ = φ w₁ + φ w₂
      rw [← map_add, hw_eq, map_smul]
    · rintro ⟨c₁, ⟨w₁, hw₁, rfl⟩, rfl⟩
      have h2z : (2 : ℝ) • (w₁ : Fin d → ℝ) ∈ (2 : ℝ) • F := Set.smul_mem_smul_set hw₁
      rw [← hF_VG] at h2z
      rcases h2z with ⟨z₁, hz₁F, z₂, hz₂_ext, hzeq⟩
      have hz₁W : z₁ ∈ W := Submodule.subset_span hz₁F
      have hz₂W : z₂ ∈ W := Submodule.subset_span (extremePoints_subset hz₂_ext)
      refine ⟨φ ⟨z₁, hz₁W⟩, ⟨⟨z₁, hz₁W⟩, hz₁F, rfl⟩,
        φ ⟨z₂, hz₂W⟩, ⟨⟨z₂, hz₂W⟩, hz₂_ext, rfl⟩, ?_⟩
      have hw_eq : (⟨z₁, hz₁W⟩ : W) + ⟨z₂, hz₂W⟩ = (2 : ℝ) • w₁ := Subtype.ext (by simpa using hzeq)
      change φ ⟨z₁, hz₁W⟩ + φ ⟨z₂, hz₂W⟩ = (2 : ℝ) • φ w₁
      rw [← map_add, hw_eq, map_smul]
  have hF'_iso : ∀ w' ∈ F'.extremePoints ℝ, ¬ AreCompatible F' 0 w' := by
    intro w' hw'_ext
    by_cases hw'0 : w' = 0
    · subst hw'0
      exact fun h => h.1 rfl
    · rw [hF'_ext, hFW_ext] at hw'_ext
      rcases hw'_ext with ⟨w, hw_extF, rfl⟩
      simp only [Set.mem_setOf_eq, hF_extPts, Set.mem_inter_iff] at hw_extF
      have hw_ne0 : (w : Fin d → ℝ) ≠ 0 := fun h => hw'0 (by
        have h1 : w = 0 := Subtype.ext h
        rw [h1, map_zero])
      have hwY : (w : Fin d → ℝ) ∈ Y := Finset.mem_coe.mp (hYext.symm ▸ hw_extF.2)
      have hwQ : (w : Fin d → ℝ) ∈ Q := hw_extF.1.1
      obtain ⟨f, hfw, hf_sep⟩ :=
        sep_of_not_areCompatible hQ h0Q hwQ hw_ne0.symm (hIso w.1 hwY)
      rw [map_zero] at hfw
      let f' : (Fin k → ℝ) →ₗ[ℝ] ℝ := f.comp (W.subtype.comp φ.symm.toLinearMap)
      have hf'_lt : f' 0 < f' (φ w) := by
        simp only [f', map_zero, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, φ.symm_apply_apply, Submodule.coe_subtype]
        exact hfw
      have hf'_bounds : ∀ z' ∈ F', f' 0 ≤ f' z' ∧ f' z' ≤ f' (φ w) := by
        rintro _ ⟨z, hzF, rfl⟩
        simp only [f', map_zero, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, φ.symm_apply_apply, Submodule.coe_subtype]
        have h1 := hf_sep w.1 hwQ z.1 hzF.1
        have h2 := hf_sep z.1 hzF.1 0 h0Q
        rw [map_zero] at h1 h2
        exact ⟨by linarith, by linarith⟩
      exact not_areCompatible_of_antipodal f' hf'_lt hf'_bounds
  have hF'_par : IsParallelotope F' := ih k hk1 hkd F' hF'_body hF'_poly hF'_VG h0F'_ext hF'_iso
  obtain ⟨L, hL⟩ := parallelotope_at_zero_linearEquiv hF'_par h0F'_ext
  let ψ : (Fin k → ℝ) ≃ₗ[ℝ] W := L.trans φ.symm
  let u : Fin k → (Fin d → ℝ) := fun i => (ψ (Pi.single i 1)).1
  have hψ_sum : ∀ c : Fin k → ℝ, (ψ c : Fin d → ℝ) = ∑ i : Fin k, c i • u i := by
    intro c
    have hc_eq : c = ∑ i : Fin k, c i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have hW : ψ c = ∑ i : Fin k, c i • ψ (Pi.single i 1) := by
      conv_lhs => rw [hc_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul ψ (c i) (Pi.single i 1)
    rw [← Submodule.coe_subtype, hW, map_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [map_smul]
      rfl
  have hli_u : LinearIndependent ℝ u := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hψg : (ψ g : Fin d → ℝ) = 0 := by
      rw [hψ_sum g]
      exact hg
    have hψg' : ψ g = 0 := Subtype.ext hψg
    have hg0 : g = 0 := ψ.injective (by rw [hψg', map_zero])
    exact congrFun hg0 i
  have hspan_u : Submodule.span ℝ (Set.range u) = W := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (ψ (Pi.single i 1)).2
    · intro x hxW
      let c : Fin k → ℝ := ψ.symm ⟨x, hxW⟩
      have hx_eq : x = ∑ i : Fin k, c i • u i := by
        have h1 := hψ_sum c
        simp only [c, ψ.apply_symm_apply] at h1
        exact h1
      rw [hx_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hF_param : F = {x : Fin d → ℝ | ∃ c : Fin k → ℝ,
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ i, c i • u i} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hxF
      have hxW : x ∈ W := Submodule.subset_span hxF
      have hφx : φ ⟨x, hxW⟩ ∈ F' := ⟨⟨x, hxW⟩, hxF, rfl⟩
      rw [← hL] at hφx
      rcases hφx with ⟨c, hc_cube, hLc⟩
      refine ⟨c, hc_cube, ?_⟩
      rw [← hψ_sum c]
      have hψc : ψ c = ⟨x, hxW⟩ := by
        dsimp only [ψ]
        rw [LinearEquiv.trans_apply, hLc, φ.symm_apply_apply]
      rw [hψc]
    · rintro ⟨c, hc_cube, rfl⟩
      rw [← hψ_sum c]
      have hLc : L c ∈ F' := by
        rw [← hL]
        exact ⟨c, hc_cube, rfl⟩
      rcases hLc with ⟨w, hwF, hφw⟩
      have hψc : ψ c = w := by
        dsimp only [ψ]
        rw [LinearEquiv.trans_apply, ← hφw, φ.symm_apply_apply]
      rw [hψc]
      exact hwF
  exact ⟨u, hli_u, hspan_u, hF_extreme, hF_param⟩

private def IsEdgeAtZero {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : Set E) (e : E) : Prop :=
  e ∈ Q.extremePoints ℝ ∧ e ≠ 0 ∧ IsExtreme ℝ Q (segment ℝ 0 e)

private lemma ray_inj_on_erase_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E))
    (hYext : (Y : Set E) = Q.extremePoints ℝ) (h0Y : (0 : E) ∈ Y)
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ Y.erase 0) (hy₂ : y₂ ∈ Y.erase 0)
    (heq : (h y₁)⁻¹ • y₁ = (h y₂)⁻¹ • y₂) : y₁ = y₂ := by
  have hy₁_pos : 0 < h y₁ := lt_of_lt_of_le zero_lt_one (hh y₁ hy₁)
  have hy₂_pos : 0 < h y₂ := lt_of_lt_of_le zero_lt_one (hh y₂ hy₂)
  have h0Q : (0 : E) ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr h0Y)
  have hy₁Q : y₁ ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp hy₁).2)
  have hy₂Q : y₂ ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp hy₂).2)
  have hy₁_eq : y₁ = (h y₁ / h y₂) • y₂ := by
    calc y₁ = (h y₁) • ((h y₁)⁻¹ • y₁) := by
          rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hy₁_pos), one_smul]
    _ = (h y₁) • ((h y₂)⁻¹ • y₂) := by rw [heq]
    _ = (h y₁ / h y₂) • y₂ := by rw [← mul_smul, div_eq_mul_inv]
  rcases lt_trichotomy (h y₁ / h y₂) 1 with hlt | heq1 | hgt
  · let c : ℝ := h y₁ / h y₂
    have hc_pos : 0 < c := div_pos hy₁_pos hy₂_pos
    have hseg : y₁ ∈ openSegment ℝ (0 : E) y₂ :=
      ⟨1 - c, c, by linarith, hc_pos, by ring, by rw [smul_zero, zero_add]; exact hy₁_eq.symm⟩
    have hy₁_ext : y₁ ∈ Q.extremePoints ℝ := hYext ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp hy₁).2
    have h0_eq := ((mem_extremePoints.mp hy₁_ext).2 0 h0Q y₂ hy₂Q hseg).1
    exact False.elim ((Finset.mem_erase.mp hy₁).1 h0_eq.symm)
  · rw [heq1, one_smul] at hy₁_eq
    exact hy₁_eq
  · have hy₂_lt : h y₂ < h y₁ := by
      have h1 := (lt_div_iff₀ hy₂_pos).mp hgt
      linarith
    let c' : ℝ := h y₂ / h y₁
    have hc'_pos : 0 < c' := div_pos hy₂_pos hy₁_pos
    have hc'_lt : c' < 1 := (div_lt_iff₀ hy₁_pos).mpr (by linarith)
    have hy₂_eq : y₂ = c' • y₁ := by
      calc y₂ = (h y₂) • ((h y₂)⁻¹ • y₂) := by
            rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hy₂_pos), one_smul]
      _ = (h y₂) • ((h y₁)⁻¹ • y₁) := by rw [← heq]
      _ = c' • y₁ := by rw [← mul_smul]; dsimp only [c']; rw [div_eq_mul_inv]
    have hseg : y₂ ∈ openSegment ℝ (0 : E) y₁ :=
      ⟨1 - c', c', by linarith, hc'_pos, by ring, by rw [smul_zero, zero_add]; exact hy₂_eq.symm⟩
    have hy₂_ext : y₂ ∈ Q.extremePoints ℝ := hYext ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp hy₂).2
    have h0_eq := ((mem_extremePoints.mp hy₂_ext).2 0 h0Q y₁ hy₁Q hseg).1
    exact False.elim ((Finset.mem_erase.mp hy₂).1 h0_eq.symm)

private lemma proj_polytope_subset_and_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E)) (h0Y : (0 : E) ∈ Y)
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y) :
    let B : Set E := convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E)
    B ⊆ Q ∧ ∀ b ∈ B, h b = 1 := by
  intro B
  have h0Q : (0 : E) ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr h0Y)
  have hQ_conv : Convex ℝ Q := hQY ▸ convex_convexHull ℝ _
  have hsub_gen : (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E) ⊆
      {b : E | b ∈ Q ∧ h b = 1} := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨y, hy1, rfl⟩
    have hy_ge1 : 1 ≤ h y := hh y hy1
    have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one hy_ge1
    have hinv_le1 : (h y)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact div_le_one_of_le₀ hy_ge1 hy_pos.le
    have hinv_nonneg : 0 ≤ (h y)⁻¹ := inv_nonneg.mpr hy_pos.le
    have hyQ : y ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp hy1).2)
    have hzQ : (h y)⁻¹ • y ∈ Q := by
      have hcomb := hQ_conv h0Q hyQ (by linarith : 0 ≤ 1 - (h y)⁻¹) hinv_nonneg (by ring)
      simpa using hcomb
    exact ⟨hzQ, by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hy_pos)]⟩
  have hconv_good : Convex ℝ {b : E | b ∈ Q ∧ h b = 1} := by
    intro x hx y hy α β hα hβ hαβ
    refine ⟨hQ_conv hx.1 hy.1 hα hβ hαβ, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2, mul_one, hαβ]
  have hB_sub : B ⊆ {b : E | b ∈ Q ∧ h b = 1} := convexHull_min hsub_gen hconv_good
  exact ⟨fun b hb => (hB_sub hb).1, fun b hb => (hB_sub hb).2⟩

private lemma conic_hull_edge_vertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E))
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y) :
    let B : Set E := convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E)
    let V : Finset E := (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
    (↑(V.image (fun y => (h y)⁻¹ • y)) : Set E) = B.extremePoints ℝ ∧
    B = convexHull ℝ (↑(V.image (fun y => (h y)⁻¹ • y)) : Set E) ∧
    ∀ x ∈ Q, ∃ c : E → ℝ, (∀ u ∈ V, 0 ≤ c u) ∧ x = ∑ u ∈ V, c u • u := by
  intro B V
  let b_map : E → E := fun y => (h y)⁻¹ • y
  have hSV_eq : (↑(V.image b_map) : Set E) = B.extremePoints ℝ := by
    ext z
    simp only [V, b_map, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hz_ext⟩, rfl⟩
      exact hz_ext
    · intro hz_ext
      have hsub : B.extremePoints ℝ ⊆ (↑((Y.erase 0).image b_map) : Set E) :=
        extremePoints_convexHull_subset
      have hz_img := hsub hz_ext
      rw [Finset.coe_image, Set.mem_image] at hz_img
      rcases hz_img with ⟨y, hy1, rfl⟩
      exact ⟨y, ⟨Finset.mem_coe.mp hy1, hz_ext⟩, rfl⟩
  have hB_hull : B = convexHull ℝ (↑(V.image b_map) : Set E) := by
    have hB_comp : IsCompact B := ((Y.erase 0).image b_map).finite_toSet.isCompact_convexHull ℝ
    have hB_conv : Convex ℝ B := convex_convexHull ℝ _
    have hkm := closure_convexHull_extremePoints hB_comp hB_conv
    rw [← hSV_eq] at hkm
    have hcl : IsClosed (convexHull ℝ (↑(V.image b_map) : Set E)) :=
      (V.image b_map).finite_toSet.isClosed_convexHull ℝ
    rw [hcl.closure_eq] at hkm
    exact hkm.symm
  let K : Set E := {x : E | ∃ c : E → ℝ, (∀ u ∈ V, 0 ≤ c u) ∧ x = ∑ u ∈ V, c u • u}
  have h0K : (0 : E) ∈ K := ⟨fun _ => 0, fun _ _ => le_refl 0, by simp⟩
  have hK_smul : ∀ {t : ℝ} {x : E}, 0 ≤ t → x ∈ K → t • x ∈ K := by
    rintro t _ ht ⟨c, hc_nonneg, rfl⟩
    refine ⟨fun u => t * c u, fun u hu => mul_nonneg ht (hc_nonneg u hu), ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul]
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ α β hα hβ _
    refine ⟨fun u => α * c₁ u + β * c₂ u,
      fun u hu => add_nonneg (mul_nonneg hα (hc₁ u hu)) (mul_nonneg hβ (hc₂ u hu)), ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hSV_sub_K : (↑(V.image b_map) : Set E) ⊆ K := by
    intro z hz
    rw [Finset.coe_image, Set.mem_image] at hz
    rcases hz with ⟨u₀, hu₀_coe, rfl⟩
    have hu₀ : u₀ ∈ V := Finset.mem_coe.mp hu₀_coe
    have hu₀_pos : 0 < h u₀ :=
      lt_of_lt_of_le zero_lt_one (hh u₀ (Finset.mem_filter.mp hu₀).1)
    refine ⟨fun u => if u = u₀ then (h u₀)⁻¹ else 0, fun u _ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact inv_nonneg.mpr hu₀_pos.le
      · exact le_refl 0
    · simp only [b_map, ite_smul, zero_smul, Finset.sum_ite_eq', if_pos hu₀]
  have hB_sub_K : B ⊆ K := hB_hull ▸ convexHull_min hSV_sub_K hK_conv
  have hY_sub_K : (Y : Set E) ⊆ K := by
    intro y hy_coe
    have hy : y ∈ Y := Finset.mem_coe.mp hy_coe
    by_cases hy0 : y = 0
    · exact hy0 ▸ h0K
    · have hy1 : y ∈ Y.erase 0 := Finset.mem_erase.mpr ⟨hy0, hy⟩
      have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y hy1)
      have hby_B : b_map y ∈ B :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem b_map hy1))
      have hy_eq : y = (h y) • b_map y := by
        dsimp only [b_map]
        rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hy_pos), one_smul]
      rw [hy_eq]
      exact hK_smul hy_pos.le (hB_sub_K hby_B)
  have hQ_sub_K : Q ⊆ K := hQY ▸ convexHull_min hY_sub_K hK_conv
  exact ⟨hSV_eq, hB_hull, fun x hx => hQ_sub_K hx⟩

private lemma mem_edge_finset_iff_isEdgeAtZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E))
    (hYext : (Y : Set E) = Q.extremePoints ℝ) (h0Y : (0 : E) ∈ Y)
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y) (e : E) :
    let B : Set E := convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E)
    let V : Finset E := (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
    e ∈ V ↔ IsEdgeAtZero Q e := by
  intro B V
  have hB_props := proj_polytope_subset_and_eval hQY h0Y hh
  have hconic := (conic_hull_edge_vertices hQY hh).2.2
  have h0Q : (0 : E) ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr h0Y)
  have hQ_nonneg_h : ∀ x ∈ Q, 0 ≤ h x ∧ (h x = 0 → x = 0) := by
    intro x hxQ
    rcases hconic x hxQ with ⟨c, hc_nonneg, rfl⟩
    have hterm_nonneg : ∀ u ∈ V, 0 ≤ c u * h u := fun u hu => by
      have hu_ge1 := hh u (Finset.mem_filter.mp hu).1
      exact mul_nonneg (hc_nonneg u hu) (by linarith)
    have hsum_h : h (∑ u ∈ V, c u • u) = ∑ u ∈ V, c u * h u := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [hsum_h]
    refine ⟨Finset.sum_nonneg hterm_nonneg, fun h0 => ?_⟩
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h0
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu_ge1 := hh u (Finset.mem_filter.mp hu).1
    have hprod := hall0 u hu
    have hcu0 : c u = 0 := by nlinarith
    rw [hcu0, zero_smul]
  have hQ_proj_mem_B : ∀ x ∈ Q, 0 < h x → (h x)⁻¹ • x ∈ B := by
    intro x hxQ hhx_pos
    have hx_hull : x ∈ convexHull ℝ (Y : Set E) := hQY ▸ hxQ
    rw [Finset.mem_convexHull'] at hx_hull
    rcases hx_hull with ⟨w, hw_nonneg, _, hw_eq⟩
    have hx_sum1 : x = ∑ y ∈ Y.erase 0, (w y * h y) • ((h y)⁻¹ • y) := by
      rw [← hw_eq]
      by_cases h0 : (0 : E) ∈ Y
      · conv_lhs => rw [← Finset.insert_erase h0]
        rw [Finset.sum_insert (Finset.notMem_erase 0 Y), smul_zero, zero_add]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y hy)
        rw [← mul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hy_pos), mul_one]
      · exact False.elim (h0 h0Y)
    have hhx_sum : h x = ∑ y ∈ Y.erase 0, w y * h y := by
      conv_lhs => rw [hx_sum1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y hy)
      simp only [map_smul, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hy_pos), mul_one]
    have hproj_eq : (h x)⁻¹ • x =
        ∑ y ∈ Y.erase 0, ((w y * h y) / h x) • ((h y)⁻¹ • y) := by
      nth_rw 2 [hx_sum1]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_smul, div_eq_inv_mul]
    rw [hproj_eq]
    refine (convex_convexHull ℝ _).sum_mem (fun y hy => ?_) ?_ (fun y hy => ?_)
    · have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y hy)
      exact div_nonneg (mul_nonneg (hw_nonneg y (Finset.mem_erase.mp hy).2) hy_pos.le) hhx_pos.le
    · rw [← Finset.sum_div, ← hhx_sum, div_self (ne_of_gt hhx_pos)]
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  constructor
  · intro heV
    have he1 : e ∈ Y.erase 0 := (Finset.mem_filter.mp heV).1
    have he_b_ext : (h e)⁻¹ • e ∈ B.extremePoints ℝ := (Finset.mem_filter.mp heV).2
    have he_ne0 : e ≠ 0 := (Finset.mem_erase.mp he1).1
    have he_ext : e ∈ Q.extremePoints ℝ := hYext ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp he1).2
    have heQ : e ∈ Q := extremePoints_subset he_ext
    have hhe_pos : 0 < h e := lt_of_lt_of_le zero_lt_one (hh e he1)
    have hray_le1 : ∀ {t : ℝ}, 0 ≤ t → t • e ∈ Q → t ≤ 1 := by
      intro t ht hteQ
      by_contra hgt
      push_neg at hgt
      have ht_pos : 0 < t := lt_trans zero_lt_one hgt
      have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
      have htinv_lt1 : t⁻¹ < 1 := by
        rw [← one_div]
        exact (div_lt_iff₀ ht_pos).mpr (by linarith)
      have hseg : e ∈ openSegment ℝ (0 : E) (t • e) :=
        ⟨1 - t⁻¹, t⁻¹, by linarith, htinv_pos, by ring,
          by simp [← mul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos)]⟩
      have h0_eq := ((mem_extremePoints.mp he_ext).2 0 h0Q (t • e) hteQ hseg).1
      exact he_ne0 h0_eq.symm
    refine ⟨he_ext, he_ne0, ⟨?_, ?_⟩⟩
    · rw [segment_subset_iff]
      intro α β hα hβ hαβ
      exact (hQY ▸ convex_convexHull ℝ _) h0Q heQ hα hβ hαβ
    · intro x₁ hx₁Q x₂ hx₂Q z hz_seg hz_open
      rcases hz_seg with ⟨a₁, s, _, hs_nonneg, _, hze⟩
      simp only [smul_zero, zero_add] at hze
      rcases hz_open with ⟨α, β, hα, hβ, hαβ, hz_comb⟩
      by_cases hhx₁ : h x₁ = 0
      · have hx₁0 : x₁ = 0 := (hQ_nonneg_h x₁ hx₁Q).2 hhx₁
        rw [hx₁0]
        exact left_mem_segment ℝ 0 e
      · have hhx₁_pos : 0 < h x₁ :=
          lt_of_le_of_ne (hQ_nonneg_h x₁ hx₁Q).1 (Ne.symm hhx₁)
        by_cases hhx₂ : h x₂ = 0
        · have hx₂0 : x₂ = 0 := (hQ_nonneg_h x₂ hx₂Q).2 hhx₂
          rw [hx₂0, smul_zero, add_zero] at hz_comb
          have hx₁_eq : x₁ = (s / α) • e := by
            calc x₁ = α⁻¹ • (α • x₁) := by rw [← mul_smul, inv_mul_cancel₀ (ne_of_gt hα), one_smul]
            _ = α⁻¹ • (s • e) := by rw [hz_comb, ← hze]
            _ = (s / α) • e := by rw [← mul_smul, div_eq_inv_mul]
          have hsa_nonneg : 0 ≤ s / α := div_nonneg hs_nonneg hα.le
          have hsa_le1 : s / α ≤ 1 := hray_le1 hsa_nonneg (hx₁_eq ▸ hx₁Q)
          exact ⟨1 - s / α, s / α, by linarith, hsa_nonneg, by ring, by simp [hx₁_eq]⟩
        · have hhx₂_pos : 0 < h x₂ :=
            lt_of_le_of_ne (hQ_nonneg_h x₂ hx₂Q).1 (Ne.symm hhx₂)
          have hhz_eq : h z = α * h x₁ + β * h x₂ := by
            rw [← hz_comb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hhz_pos : 0 < h z := by
            rw [hhz_eq]
            exact add_pos (mul_pos hα hhx₁_pos) (mul_pos hβ hhx₂_pos)
          have hs_eq : h z = s * h e := by
            rw [← hze, map_smul, smul_eq_mul]
          have hs_pos : 0 < s := by nlinarith
          have hproj_z : (h z)⁻¹ • z = (h e)⁻¹ • e := by
            rw [hs_eq, ← hze, mul_inv_rev, ← mul_smul, mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hs_pos), mul_one]
          let w₁ : ℝ := (α * h x₁) / h z
          let w₂ : ℝ := (β * h x₂) / h z
          have hw₁_pos : 0 < w₁ := div_pos (mul_pos hα hhx₁_pos) hhz_pos
          have hw₂_pos : 0 < w₂ := div_pos (mul_pos hβ hhx₂_pos) hhz_pos
          have hw_sum : w₁ + w₂ = 1 := by
            dsimp only [w₁, w₂]
            rw [← add_div, ← hhz_eq, div_self (ne_of_gt hhz_pos)]
          have hcomb_B : w₁ • ((h x₁)⁻¹ • x₁) + w₂ • ((h x₂)⁻¹ • x₂) = (h e)⁻¹ • e := by
            rw [← hproj_z]
            nth_rw 2 [← hz_comb]
            rw [smul_add]
            congr 1
            · dsimp only [w₁]
              rw [← mul_smul, ← mul_smul]
              congr 1
              field_simp [ne_of_gt hhx₁_pos, ne_of_gt hhz_pos]
            · dsimp only [w₂]
              rw [← mul_smul, ← mul_smul]
              congr 1
              field_simp [ne_of_gt hhx₂_pos, ne_of_gt hhz_pos]
          have hseg_B : (h e)⁻¹ • e ∈ openSegment ℝ ((h x₁)⁻¹ • x₁) ((h x₂)⁻¹ • x₂) :=
            ⟨w₁, w₂, hw₁_pos, hw₂_pos, hw_sum, hcomb_B⟩
          have hbx₁_B := hQ_proj_mem_B x₁ hx₁Q hhx₁_pos
          have hbx₂_B := hQ_proj_mem_B x₂ hx₂Q hhx₂_pos
          have hbx₁_eq := ((mem_extremePoints.mp he_b_ext).2 _ hbx₁_B _ hbx₂_B hseg_B).1
          have hx₁_eq : x₁ = (h x₁ / h e) • e := by
            calc x₁ = (h x₁) • ((h x₁)⁻¹ • x₁) := by
                  rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hhx₁_pos), one_smul]
            _ = (h x₁) • ((h e)⁻¹ • e) := by rw [hbx₁_eq]
            _ = (h x₁ / h e) • e := by rw [← mul_smul, div_eq_mul_inv]
          have ht_nonneg : 0 ≤ h x₁ / h e := div_nonneg hhx₁_pos.le hhe_pos.le
          have ht_le1 : h x₁ / h e ≤ 1 := hray_le1 ht_nonneg (hx₁_eq ▸ hx₁Q)
          exact ⟨1 - h x₁ / h e, h x₁ / h e, by linarith, ht_nonneg, by ring,
            by rw [smul_zero, zero_add]; exact hx₁_eq.symm⟩
  · rintro ⟨he_ext, he_ne0, he_seg_ext⟩
    have heY : e ∈ Y := Finset.mem_coe.mp (hYext.symm ▸ he_ext)
    have he1 : e ∈ Y.erase 0 := Finset.mem_erase.mpr ⟨he_ne0, heY⟩
    refine Finset.mem_filter.mpr ⟨he1, ?_⟩
    have hbe_B : (h e)⁻¹ • e ∈ B :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he1))
    have hhe_ge1 : 1 ≤ h e := hh e he1
    have hhe_pos : 0 < h e := lt_of_lt_of_le zero_lt_one hhe_ge1
    have hinv_le1 : (h e)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact div_le_one_of_le₀ hhe_ge1 hhe_pos.le
    have hinv_nonneg : 0 ≤ (h e)⁻¹ := inv_nonneg.mpr hhe_pos.le
    have hbe_seg : (h e)⁻¹ • e ∈ segment ℝ 0 e :=
      ⟨1 - (h e)⁻¹, (h e)⁻¹, by linarith, hinv_nonneg, by ring, by simp⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨hbe_B, fun b₁ hb₁B b₂ hb₂B hopen => ?_⟩
    have hb₁Q : b₁ ∈ Q := hB_props.1 hb₁B
    have hb₂Q : b₂ ∈ Q := hB_props.1 hb₂B
    have hb₁_seg : b₁ ∈ segment ℝ 0 e :=
      he_seg_ext.left_mem_of_mem_openSegment hb₁Q hb₂Q hbe_seg hopen
    rcases hb₁_seg with ⟨_, s, _, _, _, hs_eq⟩
    simp only [smul_zero, zero_add] at hs_eq
    have hhb₁ : h b₁ = 1 := hB_props.2 b₁ hb₁B
    have hse : s * h e = 1 := by
      rw [← hhb₁, ← hs_eq, map_smul, smul_eq_mul]
    have hs_inv : s = (h e)⁻¹ := by
      calc s = s * (h e * (h e)⁻¹) := by rw [mul_inv_cancel₀ (ne_of_gt hhe_pos), mul_one]
      _ = (s * h e) * (h e)⁻¹ := by ring
      _ = (h e)⁻¹ := by rw [hse, one_mul]
    rw [← hs_eq, hs_inv]

private lemma edge_vertices_of_parallelotope_face {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E))
    (hYext : (Y : Set E) = Q.extremePoints ℝ) (h0Y : (0 : E) ∈ Y)
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y)
    {k : ℕ} {F : Set E} (hF_ext : IsExtreme ℝ Q F)
    {u : Fin k → E} (hli : LinearIndependent ℝ u)
    (hF_param : F = {x : E | ∃ c : Fin k → ℝ, (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
      x = ∑ i, c i • u i}) :
    let B : Set E := convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E)
    let V : Finset E := (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
    (∀ i : Fin k, u i ∈ V) ∧ (∀ e ∈ V, e ∈ F → e ∈ Set.range u) := by
  intro B V
  have hc_uniq : ∀ (c₁ c₂ : Fin k → ℝ),
      ∑ i, c₁ i • u i = ∑ i, c₂ i • u i → c₁ = c₂ := by
    intro c₁ c₂ heq
    have h0 : ∑ i : Fin k, (c₁ i - c₂ i) • u i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j => c₁ j - c₂ j) h0 i)
  have huF : ∀ i₀ : Fin k, u i₀ ∈ F := by
    intro i₀
    rw [hF_param]
    refine ⟨Pi.single i₀ 1, fun j => ?_, ?_⟩
    · by_cases hj : j = i₀
      · subst hj
        simp
      · simp [Pi.single_apply, hj]
    · simp [Pi.single_apply]
  have h0F : (0 : E) ∈ F := by
    rw [hF_param]
    exact ⟨fun _ => 0, fun _ => ⟨le_refl 0, zero_le_one⟩, by simp⟩
  have hF_conv : Convex ℝ F := by
    intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
    rw [hF_param] at hx₁ hx₂ ⊢
    rcases hx₁ with ⟨c₁, hc₁, rfl⟩
    rcases hx₂ with ⟨c₂, hc₂, rfl⟩
    refine ⟨fun i => α * c₁ i + β * c₂ i, fun i => ⟨by nlinarith [(hc₁ i).1, (hc₂ i).1],
      by nlinarith [(hc₁ i).2, (hc₂ i).2]⟩, ?_⟩
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  constructor
  · intro i₀
    have hiff := mem_edge_finset_iff_isEdgeAtZero hQY hYext h0Y hh (u i₀)
    dsimp only at hiff
    rw [hiff]
    have hui_ne0 : u i₀ ≠ 0 := hli.ne_zero i₀
    have hui_extF : u i₀ ∈ F.extremePoints ℝ := by
      rw [mem_extremePoints_iff_left]
      refine ⟨huF i₀, fun x₁ hx₁ x₂ hx₂ hopen => ?_⟩
      have hx₁' := hx₁
      have hx₂' := hx₂
      rw [hF_param] at hx₁' hx₂'
      rcases hx₁' with ⟨c₁, hc₁, rfl⟩
      rcases hx₂' with ⟨c₂, hc₂, rfl⟩
      rcases hopen with ⟨α, β, hα, hβ, hαβ, hcomb⟩
      have hsum_eq : ∑ j : Fin k, (α * c₁ j + β * c₂ j) • u j =
          ∑ j : Fin k, (if j = i₀ then (1 : ℝ) else 0) • u j := by
        calc ∑ j : Fin k, (α * c₁ j + β * c₂ j) • u j
          _ = α • (∑ j : Fin k, c₁ j • u j) + β • (∑ j : Fin k, c₂ j • u j) := by
                simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          _ = u i₀ := hcomb
          _ = ∑ j : Fin k, (if j = i₀ then (1 : ℝ) else 0) • u j := by simp
      have hc_eq := hc_uniq _ _ hsum_eq
      have hc₁_eq : c₁ = fun j => if j = i₀ then 1 else 0 := by
        ext j
        have hj_eq := congrFun hc_eq j
        by_cases hj : j = i₀
        · subst hj
          simp only [↓reduceIte] at hj_eq ⊢
          nlinarith [(hc₁ j).2, (hc₂ j).2]
        · simp only [hj, ↓reduceIte] at hj_eq ⊢
          nlinarith [(hc₁ j).1, (hc₂ j).1]
      rw [hc₁_eq]
      simp
    have hui_extQ : u i₀ ∈ Q.extremePoints ℝ :=
      hF_ext.extremePoints_subset_extremePoints hui_extF
    have hseg_extF : IsExtreme ℝ F (segment ℝ 0 (u i₀)) := by
      refine ⟨?_, ?_⟩
      · rw [segment_subset_iff]
        intro α β hα hβ hαβ
        exact hF_conv h0F (huF i₀) hα hβ hαβ
      · intro x₁ hx₁ x₂ hx₂ z hz_seg hz_open
        rw [hF_param] at hx₁ hx₂
        rcases hx₁ with ⟨c₁, hc₁, rfl⟩
        rcases hx₂ with ⟨c₂, hc₂, rfl⟩
        rcases hz_seg with ⟨_, s, _, _, _, hzs⟩
        simp only [smul_zero, zero_add] at hzs
        rcases hz_open with ⟨α, β, hα, hβ, _, hcomb⟩
        have hsum_eq : ∑ j : Fin k, (α * c₁ j + β * c₂ j) • u j =
            ∑ j : Fin k, (if j = i₀ then s else 0) • u j := by
          calc ∑ j : Fin k, (α * c₁ j + β * c₂ j) • u j
            _ = α • (∑ j : Fin k, c₁ j • u j) + β • (∑ j : Fin k, c₂ j • u j) := by
                  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
            _ = z := hcomb
            _ = s • u i₀ := hzs.symm
            _ = ∑ j : Fin k, (if j = i₀ then s else 0) • u j := by simp
        have hc_eq := hc_uniq _ _ hsum_eq
        have hc₁_other : ∀ j : Fin k, j ≠ i₀ → c₁ j = 0 := by
          intro j hj
          have hj_eq := congrFun hc_eq j
          simp only [hj, ↓reduceIte] at hj_eq
          nlinarith [(hc₁ j).1, (hc₂ j).1]
        have hx₁_eq : ∑ j : Fin k, c₁ j • u j = (c₁ i₀) • u i₀ :=
          Finset.sum_eq_single i₀ (fun j _ hj => by rw [hc₁_other j hj, zero_smul])
            (fun h => False.elim (h (Finset.mem_univ i₀)))
        rw [hx₁_eq]
        exact ⟨1 - c₁ i₀, c₁ i₀, by linarith [(hc₁ i₀).2], (hc₁ i₀).1, by ring, by simp⟩
    exact ⟨hui_extQ, hui_ne0, hF_ext.trans hseg_extF⟩
  · intro e heV heF
    have he_edge : IsEdgeAtZero Q e :=
      (mem_edge_finset_iff_isEdgeAtZero hQY hYext h0Y hh e).mp heV
    have he_extF : e ∈ F.extremePoints ℝ := by
      rw [hF_ext.extremePoints_eq]
      exact ⟨heF, he_edge.1⟩
    have heF' := heF
    rw [hF_param] at heF'
    rcases heF' with ⟨c, hc, he_sum⟩
    have hc_01 : ∀ i : Fin k, c i = 0 ∨ c i = 1 := by
      intro i₀
      by_contra hnot
      push_neg at hnot
      have hpos : 0 < c i₀ := lt_of_le_of_ne (hc i₀).1 hnot.1.symm
      have hlt1 : c i₀ < 1 := lt_of_le_of_ne (hc i₀).2 hnot.2
      let δ : ℝ := min (c i₀) (1 - c i₀) / 2
      have hδ_pos : 0 < δ := div_pos (lt_min hpos (by linarith)) two_pos
      have hδ_le1 : δ ≤ c i₀ := by
        have h1 : min (c i₀) (1 - c i₀) ≤ c i₀ := min_le_left _ _
        dsimp only [δ]
        linarith
      have hδ_le2 : δ ≤ 1 - c i₀ := by
        have h1 : min (c i₀) (1 - c i₀) ≤ 1 - c i₀ := min_le_right _ _
        dsimp only [δ]
        linarith
      let c₁ : Fin k → ℝ := fun j => if j = i₀ then c i₀ - δ else c j
      let c₂ : Fin k → ℝ := fun j => if j = i₀ then c i₀ + δ else c j
      have hx₁F : (∑ j : Fin k, c₁ j • u j) ∈ F := by
        rw [hF_param]
        refine ⟨c₁, fun j => ?_, rfl⟩
        dsimp only [c₁]
        split_ifs with hj
        · exact ⟨by linarith, by linarith [(hc i₀).2]⟩
        · exact hc j
      have hx₂F : (∑ j : Fin k, c₂ j • u j) ∈ F := by
        rw [hF_param]
        refine ⟨c₂, fun j => ?_, rfl⟩
        dsimp only [c₂]
        split_ifs with hj
        · exact ⟨by linarith [(hc i₀).1], by linarith⟩
        · exact hc j
      have hopen : e ∈ openSegment ℝ (∑ j : Fin k, c₁ j • u j) (∑ j : Fin k, c₂ j • u j) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [he_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_assoc, ← smul_assoc, ← add_smul]
        congr 1
        dsimp only [c₁, c₂]
        split_ifs with hj
        · subst hj; ring
        · ring
      have heq1 := ((mem_extremePoints.mp he_extF).2 _ hx₁F _ hx₂F hopen).1
      rw [he_sum] at heq1
      have hc1_eq := congrFun (hc_uniq c₁ c heq1) i₀
      dsimp only [c₁] at hc1_eq
      simp only [↓reduceIte] at hc1_eq
      linarith
    have hex_i₁ : ∃ i₁ : Fin k, c i₁ = 1 := by
      by_contra hall0
      push_neg at hall0
      have hc0 : ∀ i : Fin k, c i = 0 := fun i =>
        (hc_01 i).resolve_right (hall0 i)
      have he0 : e = 0 := by
        rw [he_sum]
        simp [hc0]
      exact he_edge.2.1 he0
    rcases hex_i₁ with ⟨i₁, hci₁⟩
    have hc_other : ∀ i₂ : Fin k, i₂ ≠ i₁ → c i₂ = 0 := by
      intro i₂ hi₂
      rcases hc_01 i₂ with h0 | h1
      · exact h0
      · let c_rem : Fin k → ℝ := fun j => if j = i₁ then 0 else c j
        have hx₁Q : u i₁ ∈ Q := hF_ext.subset (huF i₁)
        have hx₂F : (∑ j : Fin k, c_rem j • u j) ∈ F := by
          rw [hF_param]
          refine ⟨c_rem, fun j => ?_, rfl⟩
          dsimp only [c_rem]
          split_ifs
          · exact ⟨le_refl 0, zero_le_one⟩
          · exact hc j
        have hx₂Q : (∑ j : Fin k, c_rem j • u j) ∈ Q := hF_ext.subset hx₂F
        have he_decomp : u i₁ + (∑ j : Fin k, c_rem j • u j) = e := by
          have hui₁_sum : u i₁ = ∑ j : Fin k, (if j = i₁ then (1 : ℝ) else 0) • u j := by
            simp
          rw [he_sum, hui₁_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← add_smul]
          congr 1
          dsimp only [c_rem]
          split_ifs with hj
          · subst hj; rw [hci₁]; ring
          · ring
        have hmid_seg : (1 / 2 : ℝ) • e ∈ segment ℝ 0 e :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
        have hmid_open : (1 / 2 : ℝ) • e ∈
            openSegment ℝ (u i₁) (∑ j : Fin k, c_rem j • u j) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          rw [← smul_add, he_decomp]
        have hui₁_seg : u i₁ ∈ segment ℝ 0 e :=
          he_edge.2.2.left_mem_of_mem_openSegment hx₁Q hx₂Q hmid_seg hmid_open
        rcases hui₁_seg with ⟨_, t, _, _, _, ht_eq⟩
        simp only [smul_zero, zero_add] at ht_eq
        have hsum_t : ∑ j : Fin k, (if j = i₁ then (1 : ℝ) else 0) • u j =
            ∑ j : Fin k, (t * c j) • u j := by
          calc ∑ j : Fin k, (if j = i₁ then (1 : ℝ) else 0) • u j
            _ = u i₁ := by simp
            _ = t • e := ht_eq.symm
            _ = ∑ j : Fin k, (t * c j) • u j := by
                  rw [he_sum, Finset.smul_sum]
                  simp_rw [mul_smul]
        have hc_t := hc_uniq _ _ hsum_t
        have h1_t := congrFun hc_t i₁
        have h2_t := congrFun hc_t i₂
        simp only [↓reduceIte, hci₁, mul_one] at h1_t
        simp [hi₂, h1] at h2_t
        linarith
    refine ⟨i₁, ?_⟩
    rw [he_sum]
    have hsum_i₁ : ∑ j : Fin k, c j • u j = ∑ j : Fin k, (if j = i₁ then (1 : ℝ) else 0) • u j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i₁
      · subst hj; simp [hci₁]
      · simp [hj, hc_other j hj]
    rw [hsum_i₁]
    simp

private lemma exists_ray_exposing_functional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E]
    {Y : Finset E} {Q : Set E} (hQY : Q = convexHull ℝ (Y : Set E))
    (hYext : (Y : Set E) = Q.extremePoints ℝ) (h0Y : (0 : E) ∈ Y)
    {h : E →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y) :
    let B : Set E := convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set E)
    let V : Finset E := (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
    ∀ u ∈ V, ∃ ℓ₀ : E →ₗ[ℝ] ℝ,
      ℓ₀ u = 0 ∧ (∀ y ∈ V.erase u, 0 < ℓ₀ y) ∧ (∀ x ∈ Q, 0 ≤ ℓ₀ x) := by
  intro B V u huV
  have hconic := conic_hull_edge_vertices hQY hh
  let b_map : E → E := fun y => (h y)⁻¹ • y
  let S_V : Finset E := V.image b_map
  have hSV_ext : (S_V : Set E) = (convexHull ℝ (S_V : Set E)).extremePoints ℝ := by
    rw [← hconic.2.1]
    exact hconic.1
  have hbu_SV : b_map u ∈ S_V := Finset.mem_image_of_mem b_map huV
  obtain ⟨φ, hφ⟩ := exists_strict_sep_vertex hSV_ext hbu_SV
  let ℓ₀ : E →ₗ[ℝ] ℝ := (φ (b_map u)) • h - φ
  have hu_pos : 0 < h u := lt_of_lt_of_le zero_lt_one (hh u (Finset.mem_filter.mp huV).1)
  have hℓ₀_u : ℓ₀ u = 0 := by
    simp only [ℓ₀, b_map, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hu_pos), one_mul, sub_self]
  have hℓ₀_pos : ∀ y ∈ V.erase u, 0 < ℓ₀ y := by
    intro y hy_erase
    have hyV : y ∈ V := (Finset.mem_erase.mp hy_erase).2
    have hy_ne : y ≠ u := (Finset.mem_erase.mp hy_erase).1
    have hby_ne : b_map y ≠ b_map u := fun heq =>
      hy_ne (ray_inj_on_erase_zero hQY hYext h0Y hh
        (Finset.mem_filter.mp hyV).1 (Finset.mem_filter.mp huV).1 heq)
    have hby_erase : b_map y ∈ S_V.erase (b_map u) :=
      Finset.mem_erase.mpr ⟨hby_ne, Finset.mem_image_of_mem b_map hyV⟩
    have hlt := hφ (b_map y) hby_erase
    have hy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y (Finset.mem_filter.mp hyV).1)
    have hinv_ℓ : (h y)⁻¹ * ℓ₀ y = φ (b_map u) - φ (b_map y) := by
      simp only [ℓ₀, b_map, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
      calc (h y)⁻¹ * (((h u)⁻¹ * φ u) * h y - φ y)
        _ = ((h u)⁻¹ * φ u) * ((h y)⁻¹ * h y) - (h y)⁻¹ * φ y := by ring
        _ = (h u)⁻¹ * φ u - (h y)⁻¹ * φ y := by
              rw [inv_mul_cancel₀ (ne_of_gt hy_pos), mul_one]
    have hdiff_pos : 0 < (h y)⁻¹ * ℓ₀ y := by linarith
    have hinv_pos : 0 < (h y)⁻¹ := inv_pos.mpr hy_pos
    nlinarith
  have hℓ₀_Q : ∀ x ∈ Q, 0 ≤ ℓ₀ x := by
    intro x hxQ
    rcases hconic.2.2 x hxQ with ⟨c, hc_nonneg, rfl⟩
    rw [map_sum]
    refine Finset.sum_nonneg fun y hyV => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hyu : y = u
    · subst hyu
      rw [hℓ₀_u, mul_zero]
    · exact mul_nonneg (hc_nonneg y hyV) (hℓ₀_pos y (Finset.mem_erase.mpr ⟨hyu, hyV⟩)).le
  exact ⟨ℓ₀, hℓ₀_u, hℓ₀_pos, hℓ₀_Q⟩

private lemma exists_parallel_sum_mem {d : ℕ} (hd3 : 3 ≤ d)
    (ih : ∀ k, 1 ≤ k → k < d → ∀ (F' : Set (Fin k → ℝ)),
      IsConvexBody F' → IsPolytope F' → IsVertexGenerated F' →
      (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ →
      (∀ w ∈ F'.extremePoints ℝ, ¬ AreCompatible F' 0 w) →
      IsParallelotope F')
    {Q : Set (Fin d → ℝ)} (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hYext : (Y : Set (Fin d → ℝ)) = Q.extremePoints ℝ)
    (hVG : IsVertexGenerated Q) (h0Y : (0 : Fin d → ℝ) ∈ Y)
    (hIso : ∀ w ∈ Y, ¬ AreCompatible Q 0 w)
    {h : (Fin d → ℝ) →ₗ[ℝ] ℝ} (hh : ∀ y ∈ Y.erase 0, 1 ≤ h y) :
    let B : Set (Fin d → ℝ) :=
      convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set (Fin d → ℝ))
    let V : Finset (Fin d → ℝ) :=
      (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
    ∀ u ∈ V, ∀ g : (Fin d → ℝ) →ₗ[ℝ] ℝ, g u = 0 → (∃ w ∈ V, 0 < g w) →
      ∃ f ∈ V.erase u, 0 < g f ∧ u + f ∈ Q := by
  intro B V u huV g hgu hex_gw
  have hconic := conic_hull_edge_vertices hQY hh
  have hspanY : Submodule.span ℝ (Y : Set (Fin d → ℝ)) = ⊤ := by
    rw [← affineSpan_eq_top_iff_span_eq_top_of_zero_mem (Finset.mem_coe.mpr h0Y),
      ← affineSpan_convexHull, ← hQY, ← hQ.1.interior_nonempty_iff_affineSpan_eq_top]
    exact hQ.2.2
  have hspanV : Submodule.span ℝ (V : Set (Fin d → ℝ)) = ⊤ := by
    refine top_unique ?_
    rw [← hspanY]
    refine Submodule.span_le.mpr fun y hy => ?_
    have hyQ : y ∈ Q := hQY ▸ subset_convexHull ℝ _ hy
    rcases hconic.2.2 y hyQ with ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hv))
  obtain ⟨ℓ₀, hℓ₀_u, hℓ₀_pos, _⟩ :=
    exists_ray_exposing_functional hQY hYext h0Y hh u huV
  have sum_in_face : ∀ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (f : Fin d → ℝ),
      (∀ x ∈ Q, 0 ≤ ℓ x) → ℓ ≠ 0 → ℓ u = 0 → f ∈ V.erase u → ℓ f = 0 →
      (∃ ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ψ u = 0 ∧ ψ f ≠ 0) →
      u + f ∈ Q := by
    intro ℓ f hℓ_nonneg hℓ_ne hℓu hf_erase hℓf ⟨ψ, hψu, hψf⟩
    let F : Set (Fin d → ℝ) := {x ∈ Q | ℓ x = 0}
    let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ F
    have huQ : u ∈ Q :=
      hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp huV).1).2)
    have hfV : f ∈ V := (Finset.mem_erase.mp hf_erase).2
    have hfQ : f ∈ Q :=
      hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hfV).1).2)
    have huF : u ∈ F := ⟨huQ, hℓu⟩
    have hfF : f ∈ F := ⟨hfQ, hℓf⟩
    have huW : u ∈ W := Submodule.subset_span huF
    have hu_ne0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp huV).1).1
    have hk_ge1 : 1 ≤ Module.finrank ℝ W := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set (Fin d → ℝ))) = 1 :=
        finrank_span_singleton hu_ne0
      have hle : Submodule.span ℝ ({u} : Set (Fin d → ℝ)) ≤ W :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)
      have hfin_le := Submodule.finrank_mono hle
      omega
    have hk_lt_d : Module.finrank ℝ W < d := by
      have hW_ker : W ≤ LinearMap.ker ℓ := Submodule.span_le.mpr fun x hx => hx.2
      have hker_ne_top : LinearMap.ker ℓ ≠ ⊤ := by
        intro htop
        apply hℓ_ne
        refine LinearMap.ext fun x => ?_
        have hx : x ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
        exact hx
      have hlt := Submodule.finrank_lt hker_ne_top
      rw [Module.finrank_fin_fun] at hlt
      exact lt_of_le_of_lt (Submodule.finrank_mono hW_ker) hlt
    obtain ⟨bF, hli_bF, _, hF_ext, hF_param⟩ :=
      exposed_face_parallelotope ih hQ hQY hYext hVG h0Y hIso hℓ_nonneg hk_ge1 hk_lt_d
    have hV_face :=
      edge_vertices_of_parallelotope_face hQY hYext h0Y hh hF_ext hli_bF hF_param
    rcases hV_face.2 u huV huF with ⟨i₁, hi₁⟩
    rcases hV_face.2 f hfV hfF with ⟨i₂, hi₂⟩
    have hi_ne : i₁ ≠ i₂ := fun h => by
      have huf : u = f := by rw [← hi₁, ← hi₂, h]
      rw [← huf] at hψf
      exact hψf hψu
    have hsum_F : u + f ∈ F := by
      dsimp only [F]
      rw [hF_param]
      let c : Fin (Module.finrank ℝ W) → ℝ :=
        fun j => if j = i₁ then 1 else if j = i₂ then 1 else 0
      refine ⟨c, fun j => ?_, ?_⟩
      · dsimp only [c]
        split_ifs <;> exact ⟨by norm_num, by norm_num⟩
      · have hc_decomp : ∀ j, c j = (if j = i₁ then (1 : ℝ) else 0) +
            (if j = i₂ then (1 : ℝ) else 0) := by
          intro j
          dsimp only [c]
          by_cases h1 : j = i₁
          · subst h1
            simp [hi_ne]
          · simp [h1]
        simp_rw [hc_decomp, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Fintype.sum_ite_eq', hi₁, hi₂]
    exact hsum_F.1
  rcases hex_gw with ⟨w₀, hw₀V, hgw₀_pos⟩
  have hw₀_ne_u : w₀ ≠ u := fun h => by rw [h, hgu] at hgw₀_pos; exact lt_irrefl 0 hgw₀_pos
  let Vpos : Finset (Fin d → ℝ) := (V.erase u).filter (fun y => 0 < g y)
  have hw₀_Vpos : w₀ ∈ Vpos :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀_ne_u, hw₀V⟩, hgw₀_pos⟩
  have hVpos_ne : Vpos.Nonempty := ⟨w₀, hw₀_Vpos⟩
  let ratio₁ : (Fin d → ℝ) → ℝ := fun y => ℓ₀ y / g y
  let t₁ : ℝ := Vpos.inf' hVpos_ne ratio₁
  have ht₁_pos : 0 < t₁ := by
    rw [Finset.lt_inf'_iff]
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact div_pos (hℓ₀_pos y hy'.1) hy'.2
  obtain ⟨f₁, hf₁_Vpos, ht₁_eq⟩ := Finset.exists_mem_eq_inf' hVpos_ne ratio₁
  have hf₁_erase : f₁ ∈ V.erase u := (Finset.mem_filter.mp hf₁_Vpos).1
  have hgf₁_pos : 0 < g f₁ := (Finset.mem_filter.mp hf₁_Vpos).2
  let ℓ₁ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ℓ₀ - t₁ • g
  have hℓ₁_u : ℓ₁ u = 0 := by simp [ℓ₁, hℓ₀_u, hgu]
  have hℓ₁_f₁ : ℓ₁ f₁ = 0 := by
    simp only [ℓ₁, t₁, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht₁_eq]
    dsimp only [ratio₁]
    rw [div_mul_cancel₀ _ (ne_of_gt hgf₁_pos), sub_self]
  have hℓ₁_V : ∀ y ∈ V, 0 ≤ ℓ₁ y := by
    intro y hyV
    by_cases hyu : y = u
    · subst hyu; rw [hℓ₁_u]
    · have hy_erase : y ∈ V.erase u := Finset.mem_erase.mpr ⟨hyu, hyV⟩
      simp only [ℓ₁, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hgy : 0 < g y
      · have hy_pos : y ∈ Vpos := Finset.mem_filter.mpr ⟨hy_erase, hgy⟩
        have hle : t₁ ≤ ℓ₀ y / g y := Finset.inf'_le ratio₁ hy_pos
        have hmul : t₁ * g y ≤ ℓ₀ y := (le_div_iff₀ hgy).mp hle
        linarith
      · push_neg at hgy
        have hmul : t₁ * g y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le hgy
        have h0 : 0 < ℓ₀ y := hℓ₀_pos y hy_erase
        linarith
  have hℓ₁_Q : ∀ x ∈ Q, 0 ≤ ℓ₁ x := by
    intro x hxQ
    rcases hconic.2.2 x hxQ with ⟨c, hc_nonneg, rfl⟩
    rw [map_sum]
    refine Finset.sum_nonneg fun y hyV => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hc_nonneg y hyV) (hℓ₁_V y hyV)
  by_cases hℓ₁_ne : ℓ₁ ≠ 0
  · refine ⟨f₁, hf₁_erase, hgf₁_pos, ?_⟩
    exact sum_in_face ℓ₁ f₁ hℓ₁_Q hℓ₁_ne hℓ₁_u hf₁_erase hℓ₁_f₁ ⟨g, hgu, ne_of_gt hgf₁_pos⟩
  · push_neg at hℓ₁_ne
    have hg_all_pos : ∀ y ∈ V.erase u, 0 < g y := by
      intro y hy_erase
      have h0 : ℓ₀ y - t₁ * g y = 0 := by
        have h1 : ℓ₁ y = 0 := by rw [hℓ₁_ne]; rfl
        simpa [ℓ₁] using h1
      have hℓy : 0 < ℓ₀ y := hℓ₀_pos y hy_erase
      nlinarith
    let W₁ : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ ({u} : Set (Fin d → ℝ))
    have hW₁_ne_top : W₁ ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℝ W₁ ≤ 1 := by
        have hcard := finrank_span_le_card (R := ℝ) ({u} : Set (Fin d → ℝ))
        simpa using hcard
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    have hex_v₂ : ∃ v₂ ∈ V, v₂ ∉ W₁ := by
      by_contra hall
      push_neg at hall
      have hle : Submodule.span ℝ (V : Set (Fin d → ℝ)) ≤ W₁ :=
        Submodule.span_le.mpr fun y hy => hall y (Finset.mem_coe.mp hy)
      rw [hspanV] at hle
      exact hW₁_ne_top (top_unique hle)
    rcases hex_v₂ with ⟨v₂, hv₂V, hv₂_notW₁⟩
    have hv₂_ne_u : v₂ ≠ u := fun h => hv₂_notW₁ (h ▸ Submodule.subset_span (Set.mem_singleton u))
    let W₂ : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ ({u, v₂} : Set (Fin d → ℝ))
    have hW₂_ne_top : W₂ ≠ ⊤ := by
      intro htop
      have hcard := finrank_span_le_card (R := ℝ) ({u, v₂} : Set (Fin d → ℝ))
      have htoFin : ({u, v₂} : Set (Fin d → ℝ)).toFinset.card ≤ 2 := by
        have heq : ({u, v₂} : Set (Fin d → ℝ)).toFinset = ({u, v₂} : Finset (Fin d → ℝ)) := by
          ext x
          simp
        rw [heq]
        exact Finset.card_le_two
      have h2 : Module.finrank ℝ W₂ ≤ 2 := le_trans hcard htoFin
      rw [htop, finrank_top, Module.finrank_fin_fun] at h2
      omega
    have hex_v₁ : ∃ v₁ ∈ V, v₁ ∉ W₂ := by
      by_contra hall
      push_neg at hall
      have hle : Submodule.span ℝ (V : Set (Fin d → ℝ)) ≤ W₂ :=
        Submodule.span_le.mpr fun y hy => hall y (Finset.mem_coe.mp hy)
      rw [hspanV] at hle
      exact hW₂_ne_top (top_unique hle)
    rcases hex_v₁ with ⟨v₁, hv₁V, hv₁_notW₂⟩
    obtain ⟨ψ₀, hψ₀W₂, hψ₀v₁⟩ := submodule_exists_vanishing_ne_zero W₂ hv₁_notW₂
    let ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ := if 0 < ψ₀ v₁ then ψ₀ else -ψ₀
    have hψu : ψ u = 0 := by
      have huW₂ : u ∈ W₂ := Submodule.subset_span (by simp)
      dsimp only [ψ]
      split_ifs <;> simp [hψ₀W₂ u huW₂]
    have hψv₂ : ψ v₂ = 0 := by
      have hv₂W₂ : v₂ ∈ W₂ := Submodule.subset_span (by simp)
      dsimp only [ψ]
      split_ifs <;> simp [hψ₀W₂ v₂ hv₂W₂]
    have hψv₁_pos : 0 < ψ v₁ := by
      dsimp only [ψ]
      split_ifs with hpos
      · exact hpos
      · simp only [LinearMap.neg_apply]
        rcases lt_trichotomy (ψ₀ v₁) 0 with hneg | hzero | hpos'
        · linarith
        · exact False.elim (hψ₀v₁ hzero)
        · exact False.elim (hpos hpos')
    have hv₁_ne_u : v₁ ≠ u := fun h => by
      rw [h, hψu] at hψv₁_pos
      exact lt_irrefl 0 hψv₁_pos
    let Vψ : Finset (Fin d → ℝ) := (V.erase u).filter (fun y => 0 < ψ y)
    have hv₁_Vψ : v₁ ∈ Vψ :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv₁_ne_u, hv₁V⟩, hψv₁_pos⟩
    have hVψ_ne : Vψ.Nonempty := ⟨v₁, hv₁_Vψ⟩
    let ratio₂ : (Fin d → ℝ) → ℝ := fun y => ℓ₀ y / ψ y
    let t₂ : ℝ := Vψ.inf' hVψ_ne ratio₂
    have ht₂_pos : 0 < t₂ := by
      rw [Finset.lt_inf'_iff]
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact div_pos (hℓ₀_pos y hy'.1) hy'.2
    obtain ⟨f₂, hf₂_Vψ, ht₂_eq⟩ := Finset.exists_mem_eq_inf' hVψ_ne ratio₂
    have hf₂_erase : f₂ ∈ V.erase u := (Finset.mem_filter.mp hf₂_Vψ).1
    have hψf₂_pos : 0 < ψ f₂ := (Finset.mem_filter.mp hf₂_Vψ).2
    let ℓ₂ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ℓ₀ - t₂ • ψ
    have hℓ₂_u : ℓ₂ u = 0 := by simp [ℓ₂, hℓ₀_u, hψu]
    have hℓ₂_f₂ : ℓ₂ f₂ = 0 := by
      simp only [ℓ₂, t₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ht₂_eq]
      dsimp only [ratio₂]
      rw [div_mul_cancel₀ _ (ne_of_gt hψf₂_pos), sub_self]
    have hℓ₂_ne : ℓ₂ ≠ 0 := by
      intro h0
      have hv₂_eval : ℓ₂ v₂ = 0 := by rw [h0]; rfl
      simp only [ℓ₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hψv₂, mul_zero, sub_zero] at hv₂_eval
      have hv₂_pos : 0 < ℓ₀ v₂ := hℓ₀_pos v₂ (Finset.mem_erase.mpr ⟨hv₂_ne_u, hv₂V⟩)
      linarith
    have hℓ₂_V : ∀ y ∈ V, 0 ≤ ℓ₂ y := by
      intro y hyV
      by_cases hyu : y = u
      · subst hyu; rw [hℓ₂_u]
      · have hy_erase : y ∈ V.erase u := Finset.mem_erase.mpr ⟨hyu, hyV⟩
        simp only [ℓ₂, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases hψy : 0 < ψ y
        · have hy_pos : y ∈ Vψ := Finset.mem_filter.mpr ⟨hy_erase, hψy⟩
          have hle : t₂ ≤ ℓ₀ y / ψ y := Finset.inf'_le ratio₂ hy_pos
          have hmul : t₂ * ψ y ≤ ℓ₀ y := (le_div_iff₀ hψy).mp hle
          linarith
        · push_neg at hψy
          have hmul : t₂ * ψ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht₂_pos.le hψy
          have h0 : 0 < ℓ₀ y := hℓ₀_pos y hy_erase
          linarith
    have hℓ₂_Q : ∀ x ∈ Q, 0 ≤ ℓ₂ x := by
      intro x hxQ
      rcases hconic.2.2 x hxQ with ⟨c, hc_nonneg, rfl⟩
      rw [map_sum]
      refine Finset.sum_nonneg fun y hyV => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (hc_nonneg y hyV) (hℓ₂_V y hyV)
    refine ⟨f₂, hf₂_erase, hg_all_pos f₂ hf₂_erase, ?_⟩
    exact sum_in_face ℓ₂ f₂ hℓ₂_Q hℓ₂_ne hℓ₂_u hf₂_erase hℓ₂_f₂ ⟨ψ, hψu, ne_of_gt hψf₂_pos⟩

private lemma exists_edge_basis {d : ℕ} (hd2 : 2 ≤ d)
    (ih : ∀ k, 1 ≤ k → k < d → ∀ (F' : Set (Fin k → ℝ)),
      IsConvexBody F' → IsPolytope F' → IsVertexGenerated F' →
      (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ →
      (∀ w ∈ F'.extremePoints ℝ, ¬ AreCompatible F' 0 w) →
      IsParallelotope F')
    {Q : Set (Fin d → ℝ)} (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hYext : (Y : Set (Fin d → ℝ)) = Q.extremePoints ℝ)
    (hVG : IsVertexGenerated Q) (h0Y : (0 : Fin d → ℝ) ∈ Y)
    (hIso : ∀ w ∈ Y, ¬ AreCompatible Q 0 w) :
    ∃ b : Module.Basis (Fin d) ℝ (Fin d → ℝ),
      (∀ i : Fin d, b i ∈ Y) ∧ (∀ x ∈ Q, ∀ i : Fin d, 0 ≤ b.coord i x) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨h, hh⟩ := exists_pos_on_erase_zero (hQY ▸ hYext) h0Y
  let B : Set (Fin d → ℝ) :=
    convexHull ℝ (↑((Y.erase 0).image (fun y => (h y)⁻¹ • y)) : Set (Fin d → ℝ))
  let V : Finset (Fin d → ℝ) :=
    (Y.erase 0).filter (fun y => (h y)⁻¹ • y ∈ B.extremePoints ℝ)
  have hconic := conic_hull_edge_vertices hQY hh
  have hspanY : Submodule.span ℝ (Y : Set (Fin d → ℝ)) = ⊤ := by
    rw [← affineSpan_eq_top_iff_span_eq_top_of_zero_mem (Finset.mem_coe.mpr h0Y),
      ← affineSpan_convexHull, ← hQY, ← hQ.1.interior_nonempty_iff_affineSpan_eq_top]
    exact hQ.2.2
  have hspanV : Submodule.span ℝ (V : Set (Fin d → ℝ)) = ⊤ := by
    refine top_unique ?_
    rw [← hspanY]
    refine Submodule.span_le.mpr fun y hy => ?_
    have hyQ : y ∈ Q := hQY ▸ subset_convexHull ℝ _ hy
    rcases hconic.2.2 y hyQ with ⟨c, _, rfl⟩
    exact Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hv))
  obtain ⟨b, hbV⟩ := exists_basis_of_span_eq_top hspanV
  haveI : NeZero d := ⟨by omega⟩
  let e : Fin d → ℝ := b 0
  have heV : e ∈ V := hbV 0
  have he1 : e ∈ Y.erase 0 := (Finset.mem_filter.mp heV).1
  have heY : e ∈ Y := (Finset.mem_erase.mp he1).2
  have he0 : e ≠ 0 := (Finset.mem_erase.mp he1).1
  obtain ⟨a, hae, haY, hspan_a⟩ := exists_facet_containing_vertex (hQY ▸ hYext) h0Y hspanY heY he0
  obtain ⟨haQ_bounds, hWopp_eq, hfin_ker_a⟩ :=
    opposite_facet_lemma hd1 hQ hQY hYext hVG h0Y hIso haY hspan_a
  have haQ_nonneg : ∀ x ∈ Q, 0 ≤ a x := fun x hx => (haQ_bounds x hx).1
  let A_opp : Set (Fin d → ℝ) := {x ∈ Q | a x = 0}
  let W_opp : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ A_opp
  have hfin_Wopp : Module.finrank ℝ W_opp = d - 1 :=
    (LinearEquiv.finrank_eq (LinearEquiv.ofEq W_opp (LinearMap.ker a) hWopp_eq)).trans hfin_ker_a
  have hk1 : 1 ≤ Module.finrank ℝ W_opp := by omega
  have hkd : Module.finrank ℝ W_opp < d := by omega
  obtain ⟨u, hli_u, _, hAopp_ext, hAopp_param⟩ :=
    exposed_face_parallelotope ih hQ hQY hYext hVG h0Y hIso haQ_nonneg hk1 hkd
  have hu_edges :=
    edge_vertices_of_parallelotope_face hQY hYext h0Y hh hAopp_ext hli_u hAopp_param
  have hall_other_zero : ∀ w ∈ V.erase e, a w = 0 := by
    by_cases hd3 : 3 ≤ d
    · obtain ⟨ℓ₀_e, hℓ₀_ee, hℓ₀_e_pos, _⟩ :=
        exists_ray_exposing_functional hQY hYext h0Y hh e heV
      by_contra hnot
      push_neg at hnot
      rcases hnot with ⟨w₁, hw₁_erase, haw₁_ne⟩
      have hw₁V : w₁ ∈ V := (Finset.mem_erase.mp hw₁_erase).2
      have hw₁Q : w₁ ∈ Q :=
        hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hw₁V).1).2)
      have haw₁_pos : 0 < a w₁ := lt_of_le_of_ne (haQ_nonneg w₁ hw₁Q) haw₁_ne.symm
      have hVerase_ne : (V.erase e).Nonempty := ⟨w₁, hw₁_erase⟩
      let m_ℓ : ℝ := (V.erase e).inf' hVerase_ne ℓ₀_e
      have hm_ℓ_pos : 0 < m_ℓ := (Finset.lt_inf'_iff hVerase_ne).mpr hℓ₀_e_pos
      have hhe_pos : 0 < h e := lt_of_lt_of_le zero_lt_one (hh e he1)
      let C_scale : ℝ := (h e) / m_ℓ + 1
      have hC_pos : 0 < C_scale := by positivity
      let h' : (Fin d → ℝ) →ₗ[ℝ] ℝ := h + C_scale • ℓ₀_e
      have hh'e : h' e = h e := by simp [h', hℓ₀_ee]
      have hh'_gt : ∀ y ∈ V.erase e, h e < h' y := by
        intro y hy_erase
        have hy_V : y ∈ V := (Finset.mem_erase.mp hy_erase).2
        have hhy_pos : 0 < h y := lt_of_lt_of_le zero_lt_one (hh y (Finset.mem_filter.mp hy_V).1)
        have hℓy_ge : m_ℓ ≤ ℓ₀_e y := Finset.inf'_le ℓ₀_e hy_erase
        have hC_mul : h e < C_scale * ℓ₀_e y := by
          have h1 : C_scale * m_ℓ = h e + m_ℓ := by
            dsimp only [C_scale]
            rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hm_ℓ_pos), one_mul]
          have h2 : C_scale * m_ℓ ≤ C_scale * ℓ₀_e y :=
            mul_le_mul_of_nonneg_left hℓy_ge hC_pos.le
          linarith
        simp only [h', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      have hh'_pos : ∀ y ∈ V, 0 < h' y := by
        intro y hyV
        by_cases hye : y = e
        · subst hye; rw [hh'e]; exact hhe_pos
        · exact lt_trans hhe_pos (hh'_gt y (Finset.mem_erase.mpr ⟨hye, hyV⟩))
      have hratio_lt_e : ∀ y ∈ V.erase e, a y / h' y < a e / h' e := by
        intro y hy_erase
        have hyV : y ∈ V := (Finset.mem_erase.mp hy_erase).2
        have hyY : y ∈ Y := (Finset.mem_erase.mp (Finset.mem_filter.mp hyV).1).2
        have hay_le1 : a y ≤ 1 := haY y hyY
        have hhy'_gt : h e < h' y := hh'_gt y hy_erase
        have hhy'_pos : 0 < h' y := hh'_pos y hyV
        rw [hh'e, hae, div_lt_div_iff₀ hhy'_pos hhe_pos]
        nlinarith
      let Spos : Finset (Fin d → ℝ) := (V.erase e).filter (fun y => 0 < a y)
      have hw₁_Spos : w₁ ∈ Spos := Finset.mem_filter.mpr ⟨hw₁_erase, haw₁_pos⟩
      have hSpos_ne : Spos.Nonempty := ⟨w₁, hw₁_Spos⟩
      let r_fn : (Fin d → ℝ) → ℝ := fun y => a y / h' y
      obtain ⟨w_star, hw_star_Spos, hw_star_max⟩ := Finset.exists_mem_eq_sup' hSpos_ne r_fn
      have hw_star_erase : w_star ∈ V.erase e := (Finset.mem_filter.mp hw_star_Spos).1
      have hw_star_V : w_star ∈ V := (Finset.mem_erase.mp hw_star_erase).2
      have haw_star_pos : 0 < a w_star := (Finset.mem_filter.mp hw_star_Spos).2
      have hr_le_wstar : ∀ y ∈ V.erase e, r_fn y ≤ r_fn w_star := by
        intro y hy_erase
        by_cases hay_pos : 0 < a y
        · have hy_Spos : y ∈ Spos := Finset.mem_filter.mpr ⟨hy_erase, hay_pos⟩
          rw [← hw_star_max]
          exact Finset.le_sup' r_fn hy_Spos
        · push_neg at hay_pos
          have hyV : y ∈ V := (Finset.mem_erase.mp hy_erase).2
          have hyQ : y ∈ Q :=
            hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hyV).1).2)
          have hay0 : a y = 0 := le_antisymm hay_pos (haQ_nonneg y hyQ)
          have hr0 : r_fn y = 0 := by simp [r_fn, hay0]
          have hr_pos : 0 < r_fn w_star := div_pos haw_star_pos (hh'_pos w_star hw_star_V)
          linarith
      let g : (Fin d → ℝ) →ₗ[ℝ] ℝ := (h' w_star) • a - (a w_star) • h'
      have hgw_star : g w_star = 0 := by
        simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      have hge_pos : 0 < g e := by
        have hlt : a w_star / h' w_star < a e / h' e := hratio_lt_e w_star hw_star_erase
        rw [div_lt_div_iff₀ (hh'_pos w_star hw_star_V) (hh'_pos e heV)] at hlt
        simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      obtain ⟨f, hf_erase_w, hgf_pos, hsumQ⟩ :=
        exists_parallel_sum_mem hd3 ih hQ hQY hYext hVG h0Y hIso hh
          w_star hw_star_V g hgw_star ⟨e, heV, hge_pos⟩
      have hfV : f ∈ V := (Finset.mem_erase.mp hf_erase_w).2
      have hrf_gt : r_fn w_star < r_fn f := by
        dsimp only [r_fn]
        rw [div_lt_div_iff₀ (hh'_pos w_star hw_star_V) (hh'_pos f hfV)]
        simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hgf_pos
        linarith
      have hfe : f = e := by
        by_contra hf_ne_e
        have hle := hr_le_wstar f (Finset.mem_erase.mpr ⟨hf_ne_e, hfV⟩)
        linarith
      rw [hfe] at hsumQ
      have ha_sum_le : a (w_star + e) ≤ 1 := (haQ_bounds (w_star + e) hsumQ).2
      rw [map_add, hae] at ha_sum_le
      linarith
    · have hd_eq2 : d = 2 := by omega
      intro w hw_erase
      by_contra haw_ne0
      have hwV : w ∈ V := (Finset.mem_erase.mp hw_erase).2
      have hw_ne_e : w ≠ e := (Finset.mem_erase.mp hw_erase).1
      have hk_eq1 : Module.finrank ℝ W_opp = 1 := by omega
      haveI : NeZero (Module.finrank ℝ W_opp) := ⟨by omega⟩
      let u₀ : Fin d → ℝ := u 0
      have hu₀V : u₀ ∈ V := hu_edges.1 0
      have hu₀_Aopp : u₀ ∈ A_opp := by
        change u₀ ∈ {x | x ∈ Q ∧ a x = 0}
        rw [hAopp_param]
        refine ⟨Pi.single 0 1, fun j => ?_, ?_⟩
        · by_cases hj : j = 0
          · subst hj; simp
          · simp [hj]
        · simp [u₀, Pi.single_apply]
      have hau₀ : a u₀ = 0 := hu₀_Aopp.2
      have hw_ne_u₀ : w ≠ u₀ := fun h => haw_ne0 (h ▸ hau₀)
      have he_ne_u₀ : e ≠ u₀ := fun h => by
        have h1 := hae
        rw [h, hau₀] at h1
        exact zero_ne_one h1
      let b_map : (Fin d → ℝ) → (Fin d → ℝ) := fun y => (h y)⁻¹ • y
      have hbe_ext : b_map e ∈ B.extremePoints ℝ := (Finset.mem_filter.mp heV).2
      have hbu_ext : b_map u₀ ∈ B.extremePoints ℝ := (Finset.mem_filter.mp hu₀V).2
      have hbw_ext : b_map w ∈ B.extremePoints ℝ := (Finset.mem_filter.mp hwV).2
      have hbe_B : b_map e ∈ B := extremePoints_subset hbe_ext
      have hbu_B : b_map u₀ ∈ B := extremePoints_subset hbu_ext
      have hbw_B : b_map w ∈ B := extremePoints_subset hbw_ext
      have hbe_ne_bu : b_map e ≠ b_map u₀ := fun h1 =>
        he_ne_u₀ (ray_inj_on_erase_zero hQY hYext h0Y hh he1 (Finset.mem_filter.mp hu₀V).1 h1)
      have hbw_ne_bu : b_map w ≠ b_map u₀ := fun h1 =>
        hw_ne_u₀ (ray_inj_on_erase_zero hQY hYext h0Y hh
          (Finset.mem_filter.mp hwV).1 (Finset.mem_filter.mp hu₀V).1 h1)
      have hbw_ne_be : b_map w ≠ b_map e := fun h1 =>
        hw_ne_e (ray_inj_on_erase_zero hQY hYext h0Y hh
          (Finset.mem_filter.mp hwV).1 he1 h1)
      have hB_eval := (proj_polytope_subset_and_eval hQY h0Y hh).2
      have hd₁_ker : b_map e - b_map u₀ ∈ LinearMap.ker h := by
        change h (b_map e - b_map u₀) = 0
        rw [map_sub, hB_eval _ hbe_B, hB_eval _ hbu_B, sub_self]
      have hd₂_ker : b_map w - b_map u₀ ∈ LinearMap.ker h := by
        change h (b_map w - b_map u₀) = 0
        rw [map_sub, hB_eval _ hbw_B, hB_eval _ hbu_B, sub_self]
      have hfin_ker_h : Module.finrank ℝ (LinearMap.ker h) = 1 := by
        have hrk := h.finrank_range_add_finrank_ker
        rw [Module.finrank_fin_fun] at hrk
        have hhe_pos : 0 < h e := lt_of_lt_of_le zero_lt_one (hh e he1)
        have hrange_top : LinearMap.range h = ⊤ :=
          eq_top_iff.mpr fun r _ => ⟨(r / h e) • e, by
            simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hhe_pos)]⟩
        have hfin_range : Module.finrank ℝ (LinearMap.range h) = 1 := by
          rw [hrange_top]
          simp
        omega
      let v₁ : LinearMap.ker h := ⟨b_map e - b_map u₀, hd₁_ker⟩
      have hv₁_ne0 : v₁ ≠ 0 := fun h0 =>
        hbe_ne_bu (sub_eq_zero.mp (congrArg Subtype.val h0))
      have hspan_v₁ : Submodule.span ℝ ({v₁} : Set (LinearMap.ker h)) = ⊤ := by
        rw [Submodule.eq_top_iff_finrank_eq, finrank_span_singleton hv₁_ne0, hfin_ker_h]
      have hv₂_mem : (⟨b_map w - b_map u₀, hd₂_ker⟩ : LinearMap.ker h) ∈
          Submodule.span ℝ ({v₁} : Set (LinearMap.ker h)) := by
        rw [hspan_v₁]
        exact Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hv₂_mem with ⟨t, ht_eq⟩
      have ht_vec : b_map w - b_map u₀ = t • (b_map e - b_map u₀) :=
        (congrArg Subtype.val ht_eq).symm
      have hbw_comb : b_map w = (1 - t) • b_map u₀ + t • b_map e := by
        calc b_map w = (b_map w - b_map u₀) + b_map u₀ := by abel
        _ = t • (b_map e - b_map u₀) + b_map u₀ := by rw [ht_vec]
        _ = (1 - t) • b_map u₀ + t • b_map e := by
              rw [smul_sub, sub_smul, one_smul]
              abel
      have ht_ne0 : t ≠ 0 := fun ht0 => by
        rw [ht0, zero_smul] at ht_vec
        exact hbw_ne_bu (sub_eq_zero.mp ht_vec)
      have ht_ne1 : t ≠ 1 := fun ht1 => by
        rw [ht1, sub_self, zero_smul, zero_add, one_smul] at hbw_comb
        exact hbw_ne_be hbw_comb
      rcases lt_trichotomy t 0 with ht_neg | ht0 | ht_pos
      · let α : ℝ := 1 / (1 - t)
        let β : ℝ := (-t) / (1 - t)
        have h1t_pos : 0 < 1 - t := by linarith
        have hα_pos : 0 < α := div_pos one_pos h1t_pos
        have hβ_pos : 0 < β := div_pos (by linarith) h1t_pos
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          rw [← add_div]
          have hnum : 1 + -t = 1 - t := by ring
          rw [hnum, div_self (ne_of_gt h1t_pos)]
        have hbu_comb : α • b_map w + β • b_map e = b_map u₀ := by
          have h1 : α * (1 - t) = 1 := one_div_mul_cancel (ne_of_gt h1t_pos)
          have h2 : α * t + β = 0 := by
            dsimp only [α, β]
            ring
          rw [hbw_comb]
          calc α • ((1 - t) • b_map u₀ + t • b_map e) + β • b_map e
            _ = (α * (1 - t)) • b_map u₀ + (α * t + β) • b_map e := by module
            _ = b_map u₀ := by rw [h1, h2, one_smul, zero_smul, add_zero]
        have hopen : b_map u₀ ∈ openSegment ℝ (b_map w) (b_map e) :=
          ⟨α, β, hα_pos, hβ_pos, hαβ, hbu_comb⟩
        exact hbw_ne_bu (((mem_extremePoints.mp hbu_ext).2 _ hbw_B _ hbe_B hopen).1)
      · exact False.elim (ht_ne0 ht0)
      · rcases lt_trichotomy t 1 with ht_lt1 | ht1 | ht_gt1
        · have hopen : b_map w ∈ openSegment ℝ (b_map u₀) (b_map e) :=
            ⟨1 - t, t, by linarith, ht_pos, by ring, hbw_comb.symm⟩
          exact hbw_ne_bu.symm (((mem_extremePoints.mp hbw_ext).2 _ hbu_B _ hbe_B hopen).1)
        · exact False.elim (ht_ne1 ht1)
        · let α : ℝ := (t - 1) / t
          let β : ℝ := 1 / t
          have hα_pos : 0 < α := div_pos (by linarith) ht_pos
          have hβ_pos : 0 < β := div_pos one_pos ht_pos
          have hαβ : α + β = 1 := by
            dsimp only [α, β]
            rw [← add_div]
            have hnum : t - 1 + 1 = t := by ring
            rw [hnum, div_self (ne_of_gt ht_pos)]
          have hbe_comb : α • b_map u₀ + β • b_map w = b_map e := by
            have h1 : α + β * (1 - t) = 0 := by
              dsimp only [α, β]
              have hprod : (1 / t) * (1 - t) = (1 - t) / t := by ring
              rw [hprod, ← add_div]
              have hnum : (t - 1) + (1 - t) = 0 := by ring
              rw [hnum, zero_div]
            have h2 : β * t = 1 := one_div_mul_cancel (ne_of_gt ht_pos)
            rw [hbw_comb]
            calc α • b_map u₀ + β • ((1 - t) • b_map u₀ + t • b_map e)
              _ = (α + β * (1 - t)) • b_map u₀ + (β * t) • b_map e := by module
              _ = b_map e := by rw [h1, h2, zero_smul, zero_add, one_smul]
          have hopen : b_map e ∈ openSegment ℝ (b_map u₀) (b_map w) :=
            ⟨α, β, hα_pos, hβ_pos, hαβ, hbe_comb⟩
          exact hbe_ne_bu.symm (((mem_extremePoints.mp hbe_ext).2 _ hbu_B _ hbw_B hopen).1)
  have hV_sub : V ⊆ insert e (Finset.univ.image u) := by
    intro y hyV
    by_cases hye : y = e
    · subst hye
      exact Finset.mem_insert_self e _
    · have hay0 : a y = 0 := hall_other_zero y (Finset.mem_erase.mpr ⟨hye, hyV⟩)
      have hyQ : y ∈ Q :=
        hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hyV).1).2)
      have hy_range : y ∈ Set.range u := hu_edges.2 y hyV ⟨hyQ, hay0⟩
      rcases hy_range with ⟨i, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hV_card_le : V.card ≤ d := by
    have h1 : V.card ≤ (insert e (Finset.univ.image u)).card := Finset.card_le_card hV_sub
    have h2 : (insert e (Finset.univ.image u)).card ≤ (Finset.univ.image u).card + 1 :=
      Finset.card_insert_le e _
    have h3 : (Finset.univ.image u).card ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ W_opp))).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  have hb_inj : Function.Injective b := b.linearIndependent.injective
  have hb_sub_V : Finset.univ.image b ⊆ V := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hbV i
  have hb_card : (Finset.univ.image b).card = d := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  have hb_eq_V : Finset.univ.image b = V :=
    Finset.eq_of_subset_of_card_le hb_sub_V (by omega)
  refine ⟨b, fun i => (Finset.mem_erase.mp (Finset.mem_filter.mp (hbV i)).1).2, ?_⟩
  intro x hxQ i
  rcases hconic.2.2 x hxQ with ⟨c, hc_nonneg, rfl⟩
  change 0 ≤ b.coord i (∑ u ∈ V, c u • u)
  rw [← hb_eq_V, Finset.sum_image (fun i₁ _ i₂ _ h => hb_inj h), map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  have hcoord : b.coord i (b j) = if j = i then 1 else 0 := by
    simp [Finsupp.single_apply, eq_comm]
  rw [hcoord]
  split_ifs
  · rw [mul_one]
    exact hc_nonneg (b j) (hbV j)
  · rw [mul_zero]

private lemma parallelotope_of_edge_basis {d : ℕ} (hd2 : 2 ≤ d)
    {Q : Set (Fin d → ℝ)} (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ)))
    (hYext : (Y : Set (Fin d → ℝ)) = Q.extremePoints ℝ)
    (hVG : IsVertexGenerated Q) (h0Y : (0 : Fin d → ℝ) ∈ Y)
    (hIso : ∀ w ∈ Y, ¬ AreCompatible Q 0 w)
    (b : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hbY : ∀ i : Fin d, b i ∈ Y)
    (hQ_coord_nonneg : ∀ x ∈ Q, ∀ i : Fin d, 0 ≤ b.coord i x) :
    IsParallelotope Q := by
  have hd1 : 1 ≤ d := by omega
  have hYne : Y.Nonempty := ⟨0, h0Y⟩
  let M : Fin d → ℝ := fun i => Y.sup' hYne (b.coord i)
  have hM_pos : ∀ i : Fin d, 0 < M i := by
    intro i
    have h1 : (1 : ℝ) = b.coord i (b i) := by simp
    have h2 : b.coord i (b i) ≤ M i := Finset.le_sup' (b.coord i) (hbY i)
    linarith
  have hQ_le_M : ∀ x ∈ Q, ∀ i : Fin d, b.coord i x ≤ M i := by
    intro x hxQ i
    have hsub : (Y : Set (Fin d → ℝ)) ⊆ {z | b.coord i z ≤ M i} := fun y hy =>
      Finset.le_sup' (b.coord i) (Finset.mem_coe.mp hy)
    have hconv : Convex ℝ {z : Fin d → ℝ | b.coord i z ≤ M i} := fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ => by
      simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx₁ hx₂ ⊢
      have h1 : α * b.coord i x₁ ≤ α * M i := mul_le_mul_of_nonneg_left hx₁ hα
      have h2 : β * b.coord i x₂ ≤ β * M i := mul_le_mul_of_nonneg_left hx₂ hβ
      calc α * b.coord i x₁ + β * b.coord i x₂ ≤ α * M i + β * M i := add_le_add h1 h2
      _ = (α + β) * M i := by ring
      _ = M i := by rw [hαβ, one_mul]
    exact convexHull_min hsub hconv (hQY ▸ hxQ)
  have hBox_eq_Q : Q = {x : Fin d → ℝ | ∀ i : Fin d, 0 ≤ b.coord i x ∧ b.coord i x ≤ M i} := by
    refine Set.Subset.antisymm (fun x hx i => ⟨hQ_coord_nonneg x hx i, hQ_le_M x hx i⟩) ?_
    intro p hp
    by_contra hp_notQ
    have hp_not_hull : p ∉ convexHull ℝ (Y : Set (Fin d → ℝ)) := hQY ▸ hp_notQ
    obtain ⟨a', ha'Y, ha'p, hspan_a'⟩ :=
      exists_facet_separating_pos_point h0Y b hbY hp_not_hull (fun i => (hp i).1)
    obtain ⟨ha'Q_bounds, hWopp_eq, hfin_ker_a'⟩ :=
      opposite_facet_lemma hd1 hQ hQY hYext hVG h0Y hIso ha'Y hspan_a'
    have hex_i₀ : ∃ i₀ : Fin d, a' (b i₀) ≠ 0 := by
      by_contra hall0
      push_neg at hall0
      have ha'0 : a' = 0 := b.ext fun i => by simp [hall0 i]
      rw [ha'0] at ha'p
      simp only [LinearMap.zero_apply] at ha'p
      linarith
    rcases hex_i₀ with ⟨i₀, hai₀_ne⟩
    have hbi₀Q : b i₀ ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hbY i₀))
    have hai₀_pos : 0 < a' (b i₀) :=
      lt_of_le_of_ne (ha'Q_bounds (b i₀) hbi₀Q).1 hai₀_ne.symm
    let A_opp : Set (Fin d → ℝ) := {x ∈ Q | a' x = 0}
    have hAopp_sub_ker : A_opp ⊆ (LinearMap.ker (b.coord i₀) : Set (Fin d → ℝ)) := by
      intro x hx
      change b.coord i₀ x = 0
      have hsum : a' x = ∑ j : Fin d, (b.coord j x) * (a' (b j)) := by
        conv_lhs => rw [← b.sum_repr x]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, b.coord_apply]
      have hsum0 : ∑ j : Fin d, (b.coord j x) * (a' (b j)) = 0 := by linarith [hx.2]
      have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ (b.coord j x) * (a' (b j)) := fun j _ => by
        have hbjQ : b j ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (hbY j))
        exact mul_nonneg (hQ_coord_nonneg x hx.1 j) (ha'Q_bounds (b j) hbjQ).1
      have hi₀_0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0 i₀ (Finset.mem_univ i₀)
      nlinarith
    have hker_le : LinearMap.ker a' ≤ LinearMap.ker (b.coord i₀) := by
      rw [← hWopp_eq]
      exact Submodule.span_le.mpr hAopp_sub_ker
    have hfin_ker_coord : Module.finrank ℝ (LinearMap.ker (b.coord i₀)) = d - 1 := by
      have hrk := (b.coord i₀).finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun] at hrk
      have hrange_top : LinearMap.range (b.coord i₀) = ⊤ :=
        eq_top_iff.mpr fun r _ => ⟨r • b i₀, by simp⟩
      have hfin_range : Module.finrank ℝ (LinearMap.range (b.coord i₀)) = 1 := by
        rw [hrange_top]
        simp
      omega
    have hker_eq : LinearMap.ker a' = LinearMap.ker (b.coord i₀) :=
      Submodule.eq_of_le_of_finrank_eq hker_le (by rw [hfin_ker_a', hfin_ker_coord])
    have ha'_eq : a' = (a' (b i₀)) • b.coord i₀ := by
      refine b.ext fun j => ?_
      by_cases hj : j = i₀
      · subst hj
        simp
      · have hbj_ker : b j ∈ LinearMap.ker (b.coord i₀) := by
          change b.coord i₀ (b j) = 0
          simp [hj]
        have hbj_a' : a' (b j) = 0 := by
          rw [← hker_eq] at hbj_ker
          exact hbj_ker
        simp [hj, hbj_a']
    obtain ⟨y_max, hy_maxY, hy_max_eq⟩ := Finset.exists_mem_eq_sup' hYne (b.coord i₀)
    have ha'_ymax : a' y_max ≤ 1 := ha'Y y_max hy_maxY
    rw [ha'_eq] at ha'_ymax ha'p
    simp only [LinearMap.smul_apply, smul_eq_mul] at ha'_ymax ha'p
    have hMi₀_eq : b.coord i₀ y_max = M i₀ := hy_max_eq.symm
    rw [hMi₀_eq] at ha'_ymax
    have hp_le : b.coord i₀ p ≤ M i₀ := (hp i₀).2
    nlinarith
  let D : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c i => M i * c i
      map_add' := fun c₁ c₂ => by ext i; simp; ring
      map_smul' := fun r c => by ext i; simp; ring
      invFun := fun c i => (M i)⁻¹ * c i
      left_inv := fun c => by
        ext i
        dsimp
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hM_pos i)), one_mul]
      right_inv := fun c => by
        ext i
        dsimp
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hM_pos i)), one_mul] }
  let Φ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := D.trans b.equivFun.symm
  refine ⟨Φ.toAffineEquiv, ?_⟩
  rw [hBox_eq_Q]
  ext x
  simp only [LinearEquiv.coe_toAffineEquiv, Set.mem_image, Set.mem_setOf_eq, unitCube]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    have hcoord_Φ : b.coord i (Φ c) = M i * c i := by
      dsimp only [Φ]
      rw [LinearEquiv.trans_apply, b.coord_apply, ← b.equivFun_apply, b.equivFun.apply_symm_apply]
      rfl
    rw [hcoord_Φ]
    have hci := hc i
    rw [Set.mem_Icc] at hci
    exact ⟨mul_nonneg (hM_pos i).le hci.1, by nlinarith [hM_pos i, hci.2]⟩
  · intro hx
    let c : Fin d → ℝ := fun i => b.coord i x / M i
    refine ⟨c, fun i => ?_, ?_⟩
    · rw [Set.mem_Icc]
      exact ⟨div_nonneg (hx i).1 (hM_pos i).le, (div_le_one (hM_pos i)).mpr (hx i).2⟩
    · apply b.equivFun.injective
      ext i
      dsimp only [Φ, c]
      rw [LinearEquiv.trans_apply, b.equivFun.apply_symm_apply]
      change M i * (b.coord i x / M i) = b.equivFun x i
      rw [mul_div_cancel₀ _ (ne_of_gt (hM_pos i)), b.equivFun_apply, b.coord_apply]

private lemma isolated_parallelotope_dim_one {d : ℕ} (hd1 : d = 1)
    {Q : Set (Fin d → ℝ)} (hQ : IsConvexBody Q) {Y : Finset (Fin d → ℝ)}
    (hQY : Q = convexHull ℝ (Y : Set (Fin d → ℝ))) (h0Y : (0 : Fin d → ℝ) ∈ Y) :
    IsParallelotope Q := by
  haveI : NeZero d := ⟨by omega⟩
  have hYne : Y.Nonempty := ⟨0, h0Y⟩
  let a : ℝ := Y.inf' hYne (fun y => y 0)
  let b : ℝ := Y.sup' hYne (fun y => y 0)
  obtain ⟨y_a, hyaY, hya_eq⟩ := Finset.exists_mem_eq_inf' hYne (fun y => y 0)
  obtain ⟨y_b, hybY, hyb_eq⟩ := Finset.exists_mem_eq_sup' hYne (fun y => y 0)
  have hyaQ : y_a ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hyaY)
  have hybQ : y_b ∈ Q := hQY ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hybY)
  have hQ_bounds : ∀ x ∈ Q, a ≤ x 0 ∧ x 0 ≤ b := by
    have hsub : (Y : Set (Fin d → ℝ)) ⊆ {x | a ≤ x 0 ∧ x 0 ≤ b} := fun y hy =>
      ⟨Finset.inf'_le (fun z => z 0) (Finset.mem_coe.mp hy),
        Finset.le_sup' (fun z => z 0) (Finset.mem_coe.mp hy)⟩
    have hconv : Convex ℝ {x : Fin d → ℝ | a ≤ x 0 ∧ x 0 ≤ b} :=
      fun x₁ hx₁ x₂ hx₂ α β hα hβ hαβ => by
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
        refine ⟨?_, ?_⟩
        · calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ = α * a + β * a := by ring
          _ ≤ α * x₁ 0 + β * x₂ 0 :=
                add_le_add (mul_le_mul_of_nonneg_left hx₁.1 hα) (mul_le_mul_of_nonneg_left hx₂.1 hβ)
        · calc α * x₁ 0 + β * x₂ 0
          _ ≤ α * b + β * b :=
                add_le_add (mul_le_mul_of_nonneg_left hx₁.2 hα) (mul_le_mul_of_nonneg_left hx₂.2 hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
    exact fun x hx => convexHull_min hsub hconv (hQY ▸ hx)
  have hab_le : a ≤ b := by
    have h := (hQ_bounds y_a hyaQ).2
    dsimp only [a]
    rwa [hya_eq]
  have hab : a < b := by
    refine lt_of_le_of_ne hab_le fun heq => ?_
    rcases hQ.2.2 with ⟨p₀, hp₀⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
    let u₀ : Fin d → ℝ := fun _ => 1
    have hu₀_ne : u₀ ≠ 0 := fun h => zero_ne_one (congrFun h 0).symm
    have hu₀_norm : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let ε : ℝ := r / (2 * ‖u₀‖)
    have hε_pos : 0 < ε := div_pos hr_pos (mul_pos two_pos hu₀_norm)
    have hball : p₀ + ε • u₀ ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      have h1 : ε * ‖u₀‖ = r / 2 := by
        calc (r / (2 * ‖u₀‖)) * ‖u₀‖ = (r / 2) * (‖u₀‖ / ‖u₀‖) := by ring
        _ = r / 2 := by rw [div_self (ne_of_gt hu₀_norm), mul_one]
      rw [h1]
      linarith
    have hp₀_Q : p₀ ∈ Q := interior_subset hp₀
    have hp₁_Q : p₀ + ε • u₀ ∈ Q := interior_subset (hr hball)
    have hb₀ := hQ_bounds p₀ hp₀_Q
    have hb₁ := hQ_bounds (p₀ + ε • u₀) hp₁_Q
    simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hb₁
    linarith
  have hQ_eq : Q = {x : Fin d → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
    refine Set.Subset.antisymm hQ_bounds ?_
    intro x hx
    let t : ℝ := (x 0 - a) / (b - a)
    have hba_pos : 0 < b - a := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hba_pos.le
    have ht1 : t ≤ 1 := (div_le_one hba_pos).mpr (by linarith [hx.2])
    have hcomb_mem : (1 - t) • y_a + t • y_b ∈ Q :=
      hQ.1 hyaQ hybQ (by linarith) ht0 (by ring)
    have hcomb_eq : (1 - t) • y_a + t • y_b = x := by
      ext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hya_eq, ← hyb_eq]
      calc (1 - t) * a + t * b = a + t * (b - a) := by ring
      _ = a + (x 0 - a) := by
            dsimp only [t]
            rw [div_mul_cancel₀ _ (ne_of_gt hba_pos)]
      _ = x 0 := by ring
    rwa [← hcomb_eq]
  have hba_pos : 0 < b - a := by linarith
  let L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun c => (b - a) • c
      map_add' := fun c₁ c₂ => smul_add (b - a) c₁ c₂
      map_smul' := fun r c => by
        ext i
        simp
        ring
      invFun := fun c => (b - a)⁻¹ • c
      left_inv := fun c => by dsimp only; rw [← mul_smul, inv_mul_cancel₀ (ne_of_gt hba_pos), one_smul]
      right_inv := fun c => by dsimp only; rw [← mul_smul, mul_inv_cancel₀ (ne_of_gt hba_pos), one_smul] }
  let e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) :=
    L.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (fun _ : Fin d => a))
  refine ⟨e, ?_⟩
  rw [hQ_eq]
  ext x
  simp only [e, L, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, AffineEquiv.vaddConst_apply,
    vadd_eq_add, Set.mem_image, Set.mem_setOf_eq, unitCube]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc0 := hc 0
    rw [Set.mem_Icc] at hc0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hc0.1], by nlinarith [hc0.2]⟩
  · intro hx
    let c : Fin d → ℝ := fun _ => (x 0 - a) / (b - a)
    refine ⟨c, fun i => ?_, ?_⟩
    · rw [Set.mem_Icc]
      exact ⟨div_nonneg (by linarith [hx.1]) hba_pos.le,
        (div_le_one hba_pos).mpr (by linarith [hx.2])⟩
    · ext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_div_cancel₀ _ (ne_of_gt hba_pos)]
      ring

private theorem isolated_parallelotope_at_zero :
    ∀ (d : ℕ), 1 ≤ d → ∀ (Q : Set (Fin d → ℝ)),
      IsConvexBody Q → IsPolytope Q → IsVertexGenerated Q →
      (0 : Fin d → ℝ) ∈ Q.extremePoints ℝ →
      (∀ w ∈ Q.extremePoints ℝ, ¬ AreCompatible Q 0 w) →
      IsParallelotope Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd Q hQ hPoly hVG h0_ext hIso_ext
    obtain ⟨Y, hYext, hQY⟩ := polytope_extremePoints_finset hQ.1 hQ.2.1 hPoly
    have h0Y : (0 : Fin d → ℝ) ∈ Y := Finset.mem_coe.mp (hYext.symm ▸ h0_ext)
    have hIsoY : ∀ w ∈ Y, ¬ AreCompatible Q 0 w := fun w hw =>
      hIso_ext w (hYext ▸ Finset.mem_coe.mpr hw)
    by_cases hd2 : 2 ≤ d
    · have ih' : ∀ k, 1 ≤ k → k < d → ∀ (F' : Set (Fin k → ℝ)),
          IsConvexBody F' → IsPolytope F' → IsVertexGenerated F' →
          (0 : Fin k → ℝ) ∈ F'.extremePoints ℝ →
          (∀ w ∈ F'.extremePoints ℝ, ¬ AreCompatible F' 0 w) →
          IsParallelotope F' :=
        fun k hk1 hkd => ih k hkd hk1
      obtain ⟨b, hbY, hQ_coord⟩ :=
        exists_edge_basis hd2 ih' hQ hQY hYext hVG h0Y hIsoY
      exact parallelotope_of_edge_basis hd2 hQ hQY hYext hVG h0Y hIsoY b hbY hQ_coord
    · have hd1 : d = 1 := by omega
      exact isolated_parallelotope_dim_one hd1 hQ hQY h0Y

/-- **Theorem 1.5 (`\label{isolated}`):** Let `P ⊆ ℝ^d` (`d ≥ 1`) be a full-dimensional
vertex-generated polytope (`P + vert(P) = 2P`). If one vertex admits no common light with any
other vertex, then `P` is a parallelotope. -/
theorem theorem_1_5_proof {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P) (hVG : IsVertexGenerated P)
    (hIso : ∃ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, ¬ AreCompatible P v w) :
    IsParallelotope P := by
  rcases hIso with ⟨v, hv_ext, hv_iso⟩
  let τ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := (AffineEquiv.vaddConst ℝ v).symm
  have hτ_apply : ∀ x : Fin d → ℝ, τ x = x - v := fun x => by
    simp [τ, AffineEquiv.vaddConst_symm_apply, vsub_eq_sub]
  have hτ_symm_apply : ∀ y : Fin d → ℝ, τ.symm y = y + v := fun y => by
    rw [AffineEquiv.symm_apply_eq, hτ_apply, add_sub_cancel_right]
  let Q : Set (Fin d → ℝ) := τ '' P
  have hQ_add : Q = P + {-v} := by
    ext y
    simp [Q, hτ_apply, sub_eq_add_neg]
  have hQ_homeo : Q = (Homeomorph.addRight (-v)) '' P := by
    ext y
    simp [Q, hτ_apply, sub_eq_add_neg]
  have hQ_int : interior Q = (Homeomorph.addRight (-v)) '' interior P := by
    rw [hQ_homeo, ← (Homeomorph.addRight (-v)).image_interior]
  have hQ_body : IsConvexBody Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ_add]
      exact hP.1.add (convex_singleton (-v))
    · rw [hQ_homeo]
      exact hP.2.1.image (Homeomorph.addRight (-v)).continuous
    · rw [hQ_int]
      exact hP.2.2.image _
  have hQ_poly : IsPolytope Q := by
    rcases hPoly with ⟨S, hS⟩
    refine ⟨S.image τ, ?_⟩
    rw [Finset.coe_image]
    change ⇑τ.toAffineMap '' P = convexHull ℝ (⇑τ.toAffineMap '' (S : Set (Fin d → ℝ)))
    rw [hS, τ.toAffineMap.image_convexHull]
  have hQ_ext : Q.extremePoints ℝ = τ '' P.extremePoints ℝ :=
    (affineEquiv_image_extremePoints τ P).symm
  have h0Q_ext : (0 : Fin d → ℝ) ∈ Q.extremePoints ℝ := by
    rw [hQ_ext]
    exact ⟨v, hv_ext, by simp [hτ_apply]⟩
  have hQ_VG : IsVertexGenerated Q := by
    dsimp only [IsVertexGenerated]
    rw [hQ_ext]
    ext z
    constructor
    · rintro ⟨_, ⟨p, hpP, rfl⟩, _, ⟨y, hy_ext, rfl⟩, rfl⟩
      have hpy : p + y ∈ (2 : ℝ) • P := by
        rw [← hVG]
        exact Set.add_mem_add hpP hy_ext
      rcases hpy with ⟨p', hp'P, hp'eq⟩
      refine ⟨τ p', ⟨p', hp'P, rfl⟩, ?_⟩
      simp only [hτ_apply]
      ext i
      have hi := congrFun hp'eq i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      linarith
    · rintro ⟨_, ⟨p', hp'P, rfl⟩, rfl⟩
      have h2p' : (2 : ℝ) • p' ∈ P + P.extremePoints ℝ := by
        rw [hVG]
        exact Set.smul_mem_smul_set hp'P
      rcases h2p' with ⟨p, hpP, y, hy_ext, hpyeq⟩
      refine ⟨τ p, ⟨p, hpP, rfl⟩, τ y, ⟨y, hy_ext, rfl⟩, ?_⟩
      simp only [hτ_apply]
      ext i
      have hi := congrFun hpyeq i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
      linarith
  have hIll_iff : ∀ (u x : Fin d → ℝ), Illuminates Q u (τ x) → Illuminates P u x := by
    rintro u x ⟨hu, s, hs, hmem⟩
    refine ⟨hu, s, hs, ?_⟩
    rw [hQ_int] at hmem
    rcases hmem with ⟨q, hq_int, hq_eq⟩
    have h1 : q + (-v) = (x + s • u) + (-v) := by
      calc q + (-v) = τ x + s • u := hq_eq
      _ = (x - v) + s • u := by rw [hτ_apply]
      _ = (x + s • u) + (-v) := by abel
    have hq_x : q = x + s • u := add_right_cancel h1
    rwa [← hq_x]
  have hQ_iso : ∀ w ∈ Q.extremePoints ℝ, ¬ AreCompatible Q 0 w := by
    intro w hw_ext hcomp
    rw [hQ_ext] at hw_ext
    rcases hw_ext with ⟨y, hy_ext, rfl⟩
    rcases hcomp with ⟨h0_ne, u, hIll0, hIlly⟩
    have hvy_ne : v ≠ y := fun h => h0_ne (by simp [h, hτ_apply])
    have hτv : τ v = 0 := by simp [hτ_apply]
    rw [← hτv] at hIll0
    exact hv_iso y hy_ext ⟨hvy_ne, u, hIll_iff u v hIll0, hIlly |> hIll_iff u y⟩
  obtain ⟨e, he⟩ := isolated_parallelotope_at_zero d hd Q hQ_body hQ_poly hQ_VG h0Q_ext hQ_iso
  refine ⟨e.trans τ.symm, ?_⟩
  change (⇑τ.symm ∘ ⇑e) '' unitCube d = P
  rw [Set.image_comp, he]
  ext x
  simp [Q, hτ_apply, hτ_symm_apply, sub_eq_add_neg]

end HadwigerNoTriple.Isolated
