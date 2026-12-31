-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Danzer–Grünbaum, Orthant-Transversal Characterization, Missing-Corner Saving, and Product Rigidity

Proves Lemma 2.1(b), Lemma 2.2(a)–(b), Lemma 10.1(b), and Lemma 10.2(a)–(c):
- `danzer_grunbaum`: `2^d` pairwise antipodal boundary points of a convex body `K ⊆ ℝ^d` force
  `K = convexHull X` to be a `d`-dimensional parallelotope with vertex set `X`.
- `isParallelotope_of_polytope_card_antipodal`: polytope with `v ≤ 2^d` vertices and
  `I(B) = 2^d` is a parallelotope.
- `orthantTransversal_iff_exists_illuminating_orthant`: Lemma 10.2(a).
- `orthant_missing_corner_saving`: Lemma 10.2(b) and planar specialization Lemma 2.2(b).
- `parallelotope_fiber_adjacent_compatible` and `product_rigidity`: Lemma 2.2(a) / 10.2(c).
- `illuminationNumber_le_of_isAffineProductWithBox`: `I(B × [0,1]^r) ≤ 2^r I(B) ≤ 2^r v` and
  parallelotope equality characterization for `v ≤ 2^n`.
-/

open Set Finset MeasureTheory Filter Topology
open scoped Pointwise BigOperators RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic

section Helpers

/-- Linear equivalence induced by `r` linearly independent linear forms on `ℝ^r`:
`v ↦ (f 0 v, ..., f (r-1) v)`. -/
private noncomputable def formsLinearEquiv {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) :
    Euc r ≃ₗ[ℝ] (Fin r → ℝ) := by
  let L : Euc r →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun v i => f i v
      map_add' := fun u v => funext fun i => map_add (f i) u v
      map_smul' := fun c v => funext fun i => map_smul (f i) c v }
  have hfin : Module.finrank ℝ (Euc r) = Module.finrank ℝ (Fin r → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · ext i; exact Fin.elim0 i
    · haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hcard : Fintype.card (Fin r) = Module.finrank ℝ (Euc r →ₗ[ℝ] ℝ) := by
        change Fintype.card (Fin r) = Module.finrank ℝ (Module.Dual ℝ (Euc r))
        rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
      let b := basisOfLinearIndependentOfCardEqFinrank hf hcard
      have hfv : ∀ i, f i v = 0 := fun i => congrFun hv i
      have hall : ∀ g : Euc r →ₗ[ℝ] ℝ, g v = 0 := by
        intro g
        have hg : g = ∑ i : Fin r, b.repr g i • f i := by
          have := (b.sum_repr g).symm
          simpa [b] using this
        rw [hg]
        simp [hfv]
      have hnorm : inner ℝ v v = 0 := by
        let g : Euc r →ₗ[ℝ] ℝ :=
          { toFun := fun w => inner ℝ v w
            map_add' := fun x y => inner_add_right v x y
            map_smul' := fun c x => by simp [inner_smul_right] }
        exact hall g
      exact inner_self_eq_zero.mp hnorm
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

/-- Dual basis vector `e_i` for linearly independent forms `f`, satisfying `f j e_i = δ_{ij}`. -/
private noncomputable def formsDualBasis {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) (i : Fin r) : Euc r :=
  (formsLinearEquiv hf).symm (Pi.single i 1)

private lemma formsDualBasis_apply {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f) (i j : Fin r) :
    f j (formsDualBasis hf i) = if j = i then 1 else 0 := by
  have h := LinearEquiv.apply_symm_apply (formsLinearEquiv hf) (Pi.single i (1 : ℝ))
  have hj := congrFun h j
  change f j (formsDualBasis hf i) = Pi.single (M := fun _ : Fin r => ℝ) i (1 : ℝ) j at hj
  rw [hj, Pi.single_apply]

private lemma linearMap_eq_sum_forms {r : ℕ}
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f)
    (N : Euc r →ₗ[ℝ] ℝ) (v : Euc r) :
    N v = ∑ i : Fin r, N (formsDualBasis hf i) * f i v := by
  have hv : v = ∑ i : Fin r, f i v • formsDualBasis hf i := by
    apply (formsLinearEquiv hf).injective
    ext j
    change f j v = f j (∑ i : Fin r, f i v • formsDualBasis hf i)
    rw [map_sum]
    simp [map_smul, formsDualBasis_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A finite-dimensional real linear equivalence is a homeomorphism. -/
private noncomputable def linearEquivHomeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗ[ℝ] F) : E ≃ₜ F where
  toEquiv := e.toEquiv
  continuous_toFun := e.continuous_of_finiteDimensional
  continuous_invFun := e.symm.continuous_of_finiteDimensional

/-- Standard linear equivalence `Euc k ≃ₗ[ℝ] (Fin k → ℝ)`. -/
private def eucToFun (k : ℕ) : Euc k ≃ₗ[ℝ] (Fin k → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))

/-- Homothety `y ↦ (1/2)•x + (1/2)•y` as an affine equivalence. -/
private noncomputable def halfShiftAff {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : E ≃ᵃ[ℝ] E where
  toFun := fun y => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  invFun := fun y => (2 : ℝ) • y - x
  left_inv := fun y => by module
  right_inv := fun y => by module
  linear :=
    { toFun := fun v => (1 / 2 : ℝ) • v
      invFun := fun v => (2 : ℝ) • v
      map_add' := fun a b => smul_add _ a b
      map_smul' := fun c a => (smul_comm c (1 / 2 : ℝ) a).symm
      left_inv := fun v => by module
      right_inv := fun v => by module }
  map_vadd' := fun y v => by
    change (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (v + y) = (1 / 2 : ℝ) • v + ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
    module

/-- An injective affine map preserves extreme points. -/
private lemma extremePoints_image_of_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) (S : Set E) :
    (φ '' S).extremePoints ℝ = φ '' (S.extremePoints ℝ) := by
  ext y
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hext⟩
    refine ⟨x, ⟨hxS, fun a ha b hb hseg => ?_⟩, rfl⟩
    obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
    have hseg' : φ x ∈ openSegment ℝ (φ a) (φ b) := by
      refine ⟨t, s, ht, hs, hts, ?_⟩
      have ht1 : t = 1 - s := by linarith
      have haff := φ.apply_lineMap a b s
      have h1 : t • a + s • b = AffineMap.lineMap a b s := by
        rw [ht1, AffineMap.lineMap_apply_module]
      have h2 : t • φ a + s • φ b = AffineMap.lineMap (φ a) (φ b) s := by
        rw [ht1, AffineMap.lineMap_apply_module]
      rw [h2, ← haff, ← h1, hcomb]
    exact hφ (hext ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hseg')
  · rintro ⟨x, ⟨hxS, hext⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
    obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
    have ht1 : t = 1 - s := by linarith
    have h1 : t • a + s • b = AffineMap.lineMap a b s := by
      rw [ht1, AffineMap.lineMap_apply_module]
    have h2 : t • φ a + s • φ b = AffineMap.lineMap (φ a) (φ b) s := by
      rw [ht1, AffineMap.lineMap_apply_module]
    have hfx : φ (t • a + s • b) = φ x := by
      rw [h1, φ.apply_lineMap, ← h2, hcomb]
    have hx_eq := hφ hfx
    exact congrArg φ (hext ha hb ⟨t, s, ht, hs, hts, hx_eq⟩)

/-- A nonzero linear functional cannot attain a local maximum at an interior point. -/
private lemma linearMap_lt_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E →ₗ[ℝ] ℝ} (hf : f ≠ 0) {c : ℝ}
    (hle : ∀ z ∈ S, f z ≤ c) {x : E} (hx : x ∈ interior S) :
    f x < c := by
  obtain ⟨v, hv⟩ : ∃ v : E, f v ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext fun w => by simp [h w])
  let v' : E := if 0 < f v then v else -v
  have hv' : 0 < f v' := by
    dsimp [v']; split_ifs with h
    · exact h
    · rw [map_neg]; push Not at h; exact neg_pos.mpr (lt_of_le_of_ne h hv)
  have hv'ne : v' ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; linarith
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let ε : ℝ := r / (2 * ‖v'‖)
  have hε : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv'ne))
  have hmem : x + ε • v' ∈ S := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖v'‖ = r / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hv'ne]
    rw [this]; exact half_lt_self hr
  have hle' := hle _ hmem
  rw [map_add, map_smul, smul_eq_mul] at hle'
  nlinarith

/-- The frontier of a convex body in `Fin k → ℝ` has Lebesgue measure zero. -/
private lemma volume_frontier_eq_zero_of_isConvexBody {k : ℕ}
    {Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q) :
    volume (frontier Q) = 0 := by
  obtain ⟨p₀, hp₀⟩ := hQ.interior_nonempty
  let T : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) := Homeomorph.subRight p₀
  let Q' : Set (Fin k → ℝ) := T '' Q
  have hQ'_conv : Convex ℝ Q' := by
    have haff : Convex ℝ ((AffineEquiv.constVAdd ℝ (Fin k → ℝ) (-p₀)).toAffineMap '' Q) :=
      hQ.convex.affine_image _
    convert haff using 1
    ext y; simp [Q', T, sub_eq_add_neg, add_comm]
  have hQ'_comp : IsCompact Q' := hQ.isCompact.image T.continuous
  have h0int : (0 : Fin k → ℝ) ∈ interior Q' := by
    have h := T.image_interior Q
    have : T p₀ ∈ T '' interior Q := ⟨p₀, hp₀, rfl⟩
    rw [h] at this
    simpa [T, Q'] using this
  have hfr_eq : frontier Q' = T '' frontier Q := (T.image_frontier Q).symm
  have hvol_fr : volume (frontier Q') = volume (frontier Q) := by
    rw [hfr_eq]
    have : T '' frontier Q = (fun x => x + (-p₀)) '' frontier Q := by
      ext y; simp [T, sub_eq_add_neg]
    rw [this]
    simpa using Measure.addHaar_image_add_right volume (frontier Q) (-p₀)
  rw [← hvol_fr]
  have hfin : volume Q' ≠ ⊤ := hQ'_comp.measure_lt_top.ne
  have hbound : ∀ t : ℝ, 0 < t → t < 1 →
      volume (frontier Q') ≤ (1 - ENNReal.ofReal (t ^ k)) * volume Q' := by
    intro t ht0 ht1
    have htsub : t • Q' ⊆ interior Q' := by
      rintro _ ⟨x, hx, rfl⟩
      have hseg : t • x ∈ openSegment ℝ (0 : Fin k → ℝ) x :=
        ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, by simp⟩
      exact hQ'_conv.openSegment_interior_closure_subset_interior h0int (subset_closure hx) hseg
    have hfr_sub : frontier Q' ⊆ Q' \ (t • Q') := by
      rw [frontier, hQ'_comp.isClosed.closure_eq]
      exact fun x hx => ⟨hx.1, fun h => hx.2 (htsub h)⟩
    have hmeas_t : MeasurableSet (t • Q') :=
      (hQ'_comp.image (continuous_const_smul t)).isClosed.measurableSet
    have ht_le_Q' : t • Q' ⊆ Q' := htsub.trans interior_subset
    have hvol_t : volume (t • Q') = ENNReal.ofReal (t ^ k) * volume Q' := by
      rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos ht0 k)]
    calc volume (frontier Q')
        ≤ volume (Q' \ (t • Q')) := measure_mono hfr_sub
      _ = volume Q' - volume (t • Q') :=
          measure_diff ht_le_Q' hmeas_t.nullMeasurableSet
            ((measure_mono ht_le_Q').trans_lt hQ'_comp.measure_lt_top).ne
      _ = volume Q' - ENNReal.ofReal (t ^ k) * volume Q' := by rw [hvol_t]
      _ = (1 - ENNReal.ofReal (t ^ k)) * volume Q' := by
          rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul]
  -- Let t_m = 1 - 1 / (m + 2) → 1
  have htend : Tendsto (fun m : ℕ => (1 - ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ k)) * volume Q')
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun m => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    have h1 : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) ^ k) atTop (𝓝 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa using hsub.pow k
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ k))
        atTop (𝓝 (1 : ENNReal)) := by
      have hc := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp h1
      simpa [Function.comp_def] using hc
    have h3 : Tendsto (fun m : ℕ => (1 : ENNReal) - ENNReal.ofReal ((1 - 1 / ((m : ℝ) + 2)) ^ k))
        atTop (𝓝 ((1 : ENNReal) - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h2 (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h3
    simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hfin)
  have hle0 : volume (frontier Q') ≤ 0 :=
    ge_of_tendsto' htend fun m => by
      have hm0 : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
        have : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hm1 : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact hbound _ hm0 hm1
  exact le_antisymm hle0 bot_le

/-- A convex set in `Fin k → ℝ` containing `0` whose linear span is `⊤` has nonempty interior. -/
private lemma interior_nonempty_of_convex_span_eq_top {k : ℕ}
    {S : Set (Fin k → ℝ)} (hconv : Convex ℝ S) (h0 : (0 : Fin k → ℝ) ∈ S)
    (hspan : Submodule.span ℝ S = ⊤) :
    (interior S).Nonempty := by
  -- Extract a finite subset S₀ ⊆ S spanning ⊤, then a linear basis T ⊆ S₀
  have hfin_span : ∀ i : Fin k, ∃ F : Finset (Fin k → ℝ), (F : Set (Fin k → ℝ)) ⊆ S ∧
      Pi.single (M := fun _ : Fin k => ℝ) i (1 : ℝ) ∈ Submodule.span ℝ (F : Set (Fin k → ℝ)) := by
    intro i
    have hmem : Pi.single (M := fun _ : Fin k => ℝ) i (1 : ℝ) ∈ Submodule.span ℝ S :=
      hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_iff_exists_finset_subset] at hmem
    obtain ⟨f, F, hFS, hsum⟩ := hmem
    refine ⟨F, hFS, ?_⟩
    rw [← hsum.2]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hx))
  choose Fi hFi_sub hFi_mem using hfin_span
  let S₀ : Finset (Fin k → ℝ) := Finset.univ.biUnion Fi
  have hS₀_sub : (S₀ : Set (Fin k → ℝ)) ⊆ S := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact hFi_sub i (Finset.mem_coe.mpr hxi)
  have hS₀_span : Submodule.span ℝ (S₀ : Set (Fin k → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sum : x = ∑ i : Fin k, x i • Pi.single (M := fun _ : Fin k => ℝ) i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.span_mono (by
      intro y hy; exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hy⟩)) (hFi_mem i)
  obtain ⟨T, hTS₀, hTspan, hTind⟩ := exists_linearIndependent ℝ (S₀ : Set (Fin k → ℝ))
  have hTS : T ⊆ S := hTS₀.trans hS₀_sub
  rw [hS₀_span] at hTspan
  have hTfin : T.Finite := S₀.finite_toSet.subset hTS₀
  letI : Fintype T := hTfin.fintype
  let b : Module.Basis T ℝ (Fin k → ℝ) := Module.Basis.mk hTind (by rw [Subtype.range_coe_subtype]; exact hTspan.ge)
  let U : Set (T → ℝ) := {c | ∀ t : T, 0 < c t} ∩ {c | ∑ t : T, c t < 1}
  have hUopen : IsOpen U := by
    dsimp only [U]
    refine IsOpen.inter ?_ ?_
    · have : {c : T → ℝ | ∀ t : T, 0 < c t} = ⋂ t : T, {c : T → ℝ | 0 < c t} := by
        ext c; simp
      rw [this]
      exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (continuous_apply t)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hUne : U.Nonempty := by
    refine ⟨fun _ => 1 / ((Fintype.card T : ℝ) + 1), ?_, ?_⟩
    · intro _; positivity
    · show ∑ _ : T, (1 : ℝ) / ((Fintype.card T : ℝ) + 1) < 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hUsub : b.equivFun.symm '' U ⊆ S := by
    rintro _ ⟨c, ⟨hcpos, hcsum⟩, rfl⟩
    change ∑ t : T, c t < 1 at hcsum
    have heq : b.equivFun.symm c =
        (1 - ∑ t : T, c t) • (0 : Fin k → ℝ) + ∑ t : T, c t • (t : Fin k → ℝ) := by
      rw [smul_zero, zero_add]
      have hrepr := b.equivFun_symm_apply c
      simpa [b] using hrepr
    rw [heq]
    let w : Option T → ℝ := fun o => match o with
      | none => 1 - ∑ t : T, c t
      | some t => c t
    let z : Option T → (Fin k → ℝ) := fun o => match o with
      | none => 0
      | some t => (t : Fin k → ℝ)
    have hsum_w : ∑ o : Option T, w o = 1 := by
      rw [Fintype.sum_option]; dsimp [w]; ring
    have hw_nn : ∀ o : Option T, 0 ≤ w o := by
      rintro (_ | t)
      · dsimp [w]; linarith
      · exact (hcpos t).le
    have hz_mem : ∀ o : Option T, z o ∈ S := by
      rintro (_ | t)
      · exact h0
      · exact hTS t.2
    have hcomb : ∑ o : Option T, w o • z o =
        (1 - ∑ t : T, c t) • (0 : Fin k → ℝ) + ∑ t : T, c t • (t : Fin k → ℝ) := by
      rw [Fintype.sum_option]
    rw [← hcomb]
    exact hconv.sum_mem (fun o _ => hw_nn o) hsum_w (fun o _ => hz_mem o)
  have hopen_img : IsOpen (b.equivFun.symm '' U) :=
    (linearEquivHomeo b.equivFun.symm).isOpenMap U hUopen
  exact (hUne.image _).mono (interior_maximal hUsub hopen_img)

/-- If a closed subset `A ⊆ Q` of a convex body `Q ⊆ Fin k → ℝ` has the same Lebesgue measure as `Q`,
then `A = Q`. -/
private lemma eq_of_isClosed_subset_of_volume_eq {k : ℕ}
    {A Q : Set (Fin k → ℝ)} (hQ : IsConvexBody Q) (hAclosed : IsClosed A) (hAQ : A ⊆ Q)
    (hvol : volume A = volume Q) : A = Q := by
  apply Set.Subset.antisymm hAQ
  have hint_sub : interior Q ⊆ A := by
    intro z hz
    by_contra hzA
    have hopen : IsOpen (interior Q \ A) := isOpen_interior.sdiff hAclosed
    have hpos : 0 < volume (interior Q \ A) := hopen.measure_pos volume ⟨z, hz, hzA⟩
    have hle : volume (interior Q \ A) ≤ volume (Q \ A) :=
      measure_mono (Set.sdiff_subset_sdiff_left interior_subset)
    have hdiff : volume (Q \ A) = 0 := by
      rw [measure_diff hAQ hAclosed.measurableSet.nullMeasurableSet
        ((measure_mono hAQ).trans_lt hQ.isCompact.measure_lt_top).ne, hvol, tsub_self]
    exact hpos.ne' (le_antisymm (hle.trans hdiff.le) bot_le)
  rw [← hQ.closure_interior_eq]
  exact hAclosed.closure_subset_iff.mpr hint_sub

/-- A closed convex body in `Euc d` has an outward normal at every boundary point. -/
private lemma exists_isOutwardNormal_of_mem_frontier {d : ℕ} {P : Set (Euc d)}
    (hP : IsConvexBody P) {q : Euc d} (hq : q ∈ frontier P) :
    ∃ N : Euc d →ₗ[ℝ] ℝ, IsOutwardNormal P q N := by
  have hdisj : Disjoint (interior P) {q} := Set.disjoint_singleton_right.mpr hq.2
  obtain ⟨f, u, hf_int, hf_q⟩ :=
    geometric_hahn_banach_open hP.convex.interior isOpen_interior (convex_singleton q) hdisj
  have hfq : u ≤ f q := hf_q q rfl
  have hf_ne : f.toLinearMap ≠ 0 := by
    intro h0
    obtain ⟨p₀, hp₀⟩ := hP.interior_nonempty
    have h1 := hf_int p₀ hp₀
    have hfp : f p₀ = 0 := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g p₀) h0
    have hfq0 : f q = 0 := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g q) h0
    linarith
  have hf_le : ∀ z ∈ P, f z ≤ f q := by
    intro z hz
    have hmem : z ∈ closure (interior P) := by rw [hP.closure_interior_eq]; exact hz
    have hsub : interior P ⊆ {w | f w ≤ u} := fun w hw => (hf_int w hw).le
    have hzu : f z ≤ u :=
      (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hsub hmem
    linarith
  exact ⟨f.toLinearMap, hP.frontier_subset hq, hf_ne, hf_le⟩

/-- In `Euc d`, a finite union of proper submodules has measure 0, so every nonempty open set
contains a point outside the union. -/
private lemma exists_mem_open_notMem_biUnion_proper_submodules {d : ℕ} {ι : Type*}
    (s : Finset ι) (W : ι → Submodule ℝ (Euc d)) (hW : ∀ i ∈ s, W i ≠ ⊤)
    {U : Set (Euc d)} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ v ∈ U, ∀ i ∈ s, v ∉ W i := by
  let e := eucToFun d
  let U' : Set (Fin d → ℝ) := e '' U
  have hU'open : IsOpen U' := (linearEquivHomeo e).isOpenMap U hUopen
  have hU'pos : 0 < volume U' := hU'open.measure_pos volume (hUne.image e)
  let B' : Set (Fin d → ℝ) := ⋃ i ∈ s, ((W i).map e.toLinearMap : Set (Fin d → ℝ))
  have hB'0 : volume B' = 0 := by
    refine measure_biUnion_null_iff s.countable_toSet |>.mpr fun i hi => ?_
    have hne : (W i).map e.toLinearMap ≠ ⊤ := by
      intro htop
      apply hW i hi
      rw [eq_top_iff]
      intro x _
      have hx : e x ∈ (W i).map e.toLinearMap := htop ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := hx
      exact (e.injective hyx) ▸ hy
    exact Measure.addHaar_submodule volume _ hne
  have hdiff_ne : (U' \ B').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U' ⊆ B' := Set.diff_eq_empty.mp hemp
    have : volume U' ≤ 0 := hB'0 ▸ measure_mono hsub
    exact hU'pos.ne' (le_antisymm this bot_le)
  obtain ⟨y, hyU', hyB'⟩ := hdiff_ne
  obtain ⟨v, hvU, rfl⟩ := hyU'
  refine ⟨v, hvU, fun i hi hvW => hyB' ?_⟩
  exact Set.mem_biUnion hi ⟨v, hvW, rfl⟩

/-- Every point in `convexHull ℝ X` for a finite set `X` is a convex combination of `X`. -/
private lemma mem_convexHull_finset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset E) {z : E} :
    z ∈ convexHull ℝ (X : Set E) ↔
      ∃ w : E → ℝ, (∀ x ∈ X, 0 ≤ w x) ∧ ∑ x ∈ X, w x = 1 ∧ ∑ x ∈ X, w x • x = z := by
  constructor
  · intro hz
    rw [Finset.convexHull_eq] at hz
    obtain ⟨w, hw0, hw1, hcm⟩ := hz
    refine ⟨w, hw0, hw1, ?_⟩
    simpa [Finset.centerMass_eq_of_sum_1 _ _ hw1] using hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    rw [Finset.convexHull_eq]
    exact ⟨w, hw0, hw1, by simpa [Finset.centerMass_eq_of_sum_1 _ _ hw1] using hsum⟩

/-- Any exposed face of a finite polytope `P = convexHull ℝ X` is the convex hull of the points
of `X` lying in the face. -/
private lemma exposedFace_convexHull_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Finset E) (f : E →ₗ[ℝ] ℝ) (M : ℝ) (hM : ∀ x ∈ X, f x ≤ M) :
    {z ∈ convexHull ℝ (X : Set E) | f z = M} =
      convexHull ℝ ((X.filter fun x => f x = M : Finset E) : Set E) := by
  apply Set.Subset.antisymm
  · rintro z ⟨hz, hfz⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (mem_convexHull_finset_iff X).mp hz
    have hzero : ∀ x ∈ X, f x ≠ M → w x = 0 := by
      intro x hx hne
      by_contra hwne
      have hwpos : 0 < w x := lt_of_le_of_ne (hw0 x hx) (Ne.symm hwne)
      have hlt : f x < M := lt_of_le_of_ne (hM x hx) hne
      have hle_sum : ∑ y ∈ X, w y * f y < ∑ y ∈ X, w y * M := by
        refine Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (hM y hy) (hw0 y hy))
          ⟨x, hx, mul_lt_mul_of_pos_left hlt hwpos⟩
      have h1 : f z = ∑ y ∈ X, w y * f y := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
      have h2 : ∑ y ∈ X, w y * M = M := by rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    rw [mem_convexHull_finset_iff]
    refine ⟨w, fun x hx => hw0 x (Finset.mem_filter.mp hx).1, ?_, ?_⟩
    · rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      exact hzero x hx (fun heq => hnot (Finset.mem_filter.mpr ⟨hx, heq⟩))
    · rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [hzero x hx (fun heq => hnot (Finset.mem_filter.mpr ⟨hx, heq⟩)), zero_smul]
  · refine convexHull_min ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨subset_convexHull ℝ (X : Set E) (Finset.mem_coe.mpr hx.1), hx.2⟩
    · intro u hu v hv a b ha hb hab
      refine ⟨(convex_convexHull ℝ _) hu.1 hv.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu.2, hv.2, ← add_mul, hab, one_mul]

/-- For a full-dimensional polytope `P = convexHull ℝ X` in `Euc d` (`d ≥ 1`), there exist `d`
facets of `P` with linearly independent outward supporting functionals `f : Fin d → (Euc d →ₗ[ℝ] ℝ)`
such that each maximizer face `F_j = {w ∈ P | f_j w = max_P f_j}` satisfies
`vectorSpan ℝ F_j = LinearMap.ker (f_j)`. -/
private lemma exists_independent_facets {d : ℕ} {X : Finset (Euc d)}
    (hP : IsConvexBody (convexHull ℝ (X : Set (Euc d)))) :
    ∃ (f : Fin d → (Euc d →ₗ[ℝ] ℝ)), LinearIndependent ℝ f ∧
      ∀ j : Fin d, ∃ M : ℝ, (∀ z ∈ convexHull ℝ (X : Set (Euc d)), f j z ≤ M) ∧
        ({z ∈ convexHull ℝ (X : Set (Euc d)) | f j z = M}).Nonempty ∧
        vectorSpan ℝ {z ∈ convexHull ℝ (X : Set (Euc d)) | f j z = M} = LinearMap.ker (f j) := by
  let P := convexHull ℝ (X : Set (Euc d))
  obtain ⟨p₀, hp₀⟩ := hP.interior_nonempty
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  obtain ⟨R, hRpos, hRbound⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ P, ‖z - p₀‖ ≤ R := by
    obtain ⟨C, hC⟩ := hP.isCompact.isBounded.subset_closedBall p₀
    refine ⟨max C 1, by positivity, fun z hz => ?_⟩
    have h1 : dist z p₀ ≤ C := Metric.mem_closedBall.mp (hC hz)
    rw [dist_eq_norm] at h1
    exact h1.trans (le_max_left _ _)
  -- Bad subsets Y ⊆ X whose vectorSpan has finrank ≤ d - 2
  let badY : Finset (Finset (Euc d)) :=
    X.powerset.filter fun Y => Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) + 2 ≤ d
  let W : Finset (Euc d) → Submodule ℝ (Euc d) :=
    fun Y => vectorSpan ℝ (insert p₀ (Y : Set (Euc d)))
  have hWproper : ∀ Y ∈ badY, W Y ≠ ⊤ := by
    intro Y hY htop
    have hdimY : Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) + 2 ≤ d :=
      (Finset.mem_filter.mp hY).2
    -- vectorSpan (insert p₀ Y) has finrank ≤ finrank (vectorSpan Y) + 1 < d
    have hle : Module.finrank ℝ (W Y) ≤ Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) + 1 := by
      by_cases hYemp : Y = ∅
      · subst hYemp
        have : W ∅ = ⊥ := by simp [W, vectorSpan_singleton]
        rw [this, finrank_bot]; omega
      · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hYemp
        have hsub : W Y ≤ vectorSpan ℝ (Y : Set (Euc d)) ⊔ Submodule.span ℝ {p₀ - y₀} := by
          dsimp only [W]
          rw [vectorSpan_def, Submodule.span_le]
          rintro v ⟨a, ha, b, hb, rfl⟩
          change a - b ∈ vectorSpan ℝ (Y : Set (Euc d)) ⊔ Submodule.span ℝ {p₀ - y₀}
          rcases Set.mem_insert_iff.mp ha with haeq | haY <;>
          rcases Set.mem_insert_iff.mp hb with hbeq | hbY
          · rw [haeq, hbeq, sub_self]; exact Submodule.zero_mem _
          · rw [haeq]
            have : p₀ - b = (y₀ - b) + (p₀ - y₀) := by abel
            rw [this]
            exact Submodule.add_mem_sup
              (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hy₀) hbY)
              (Submodule.subset_span rfl)
          · rw [hbeq]
            have : a - p₀ = (a - y₀) + (-(p₀ - y₀)) := by abel
            rw [this]
            exact Submodule.add_mem_sup
              (vsub_mem_vectorSpan ℝ haY (Finset.mem_coe.mpr hy₀))
              (Submodule.neg_mem _ (Submodule.subset_span rfl))
          · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haY hbY)
        have hsup : Module.finrank ℝ ((vectorSpan ℝ (Y : Set (Euc d)) ⊔
            Submodule.span ℝ {p₀ - y₀} : Submodule ℝ (Euc d))) ≤
            Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) +
            Module.finrank ℝ (Submodule.span ℝ ({p₀ - y₀} : Set (Euc d))) := by
          have := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (Y : Set (Euc d)))
            (Submodule.span ℝ {p₀ - y₀})
          omega
        have hsing : Module.finrank ℝ (Submodule.span ℝ ({p₀ - y₀} : Set (Euc d))) ≤ 1 := by
          have h1 := finrank_span_le_card (R := ℝ) (M := Euc d) ({p₀ - y₀} : Set (Euc d))
          simpa using h1
        calc Module.finrank ℝ (W Y)
            ≤ Module.finrank ℝ ((vectorSpan ℝ (Y : Set (Euc d)) ⊔
                Submodule.span ℝ {p₀ - y₀} : Submodule ℝ (Euc d))) :=
              Submodule.finrank_mono hsub
          _ ≤ Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) + 1 := by omega
    have htop_dim : Module.finrank ℝ (W Y) = d := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  -- Key step: given any nonzero v₀, find a facet normal f with f v₀ > 0
  have hstep : ∀ v₀ : Euc d, v₀ ≠ 0 →
      ∃ (f : Euc d →ₗ[ℝ] ℝ) (M : ℝ), 0 < f v₀ ∧ (∀ z ∈ P, f z ≤ M) ∧
        ({z ∈ P | f z = M}).Nonempty ∧
        vectorSpan ℝ {z ∈ P | f z = M} = LinearMap.ker f := by
    intro v₀ hv₀
    let ε : ℝ := min (‖v₀‖ / 2) (r₀ * ‖v₀‖ / (5 * R))
    have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    have hεpos : 0 < ε := lt_min (half_pos hv₀pos) (by positivity)
    obtain ⟨v, hvball, hvnotbad⟩ := exists_mem_open_notMem_biUnion_proper_submodules
      badY W hWproper (Metric.isOpen_ball (x := v₀) (ε := ε))
      (Metric.nonempty_ball.mpr hεpos)
    have hvdist : ‖v - v₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hvball
    have hvnorm_ge : ‖v₀‖ / 2 ≤ ‖v‖ := by
      have h1 : ‖v₀‖ - ‖v‖ ≤ ‖v₀ - v‖ := norm_sub_norm_le v₀ v
      rw [norm_sub_rev] at h1
      linarith [min_le_left (‖v₀‖ / 2) (r₀ * ‖v₀‖ / (5 * R))]
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (half_pos hv₀pos) hvnorm_ge
    have hvne : v ≠ 0 := norm_ne_zero_iff.mp hvpos.ne'
    -- Ray exit parameter t* = sSup {t ≥ 0 | p₀ + t • v ∈ P}
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p₀ + t • v ∈ P}
    have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp₀⟩
    have hSbdd : BddAbove S := by
      refine ⟨R / ‖v‖, fun t ⟨ht0, htP⟩ => ?_⟩
      have hle := hRbound (p₀ + t • v) htP
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hle
      exact (le_div_iff₀ hvpos).mpr hle
    let tstar : ℝ := sSup S
    have hSclosed : IsClosed S :=
      isClosed_Ici.inter (hP.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    have htstar_mem : tstar ∈ S := hSclosed.csSup_mem hSne hSbdd
    have htstar_pos : 0 < tstar := by
      let t₁ : ℝ := r₀ / (2 * ‖v‖)
      have ht₁pos : 0 < t₁ := div_pos hr₀ (mul_pos two_pos hvpos)
      have ht₁mem : t₁ ∈ S := ⟨ht₁pos.le, interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht₁pos.le]
        have : t₁ * ‖v‖ = r₀ / 2 := by dsimp [t₁]; field_simp [hvpos.ne']
        rw [this]; exact half_lt_self hr₀⟩
      exact lt_of_lt_of_le ht₁pos (le_csSup hSbdd ht₁mem)
    let q : Euc d := p₀ + tstar • v
    have hqfr : q ∈ frontier P := by
      rw [hP.frontier_eq_sdiff]
      refine ⟨htstar_mem.2, fun hqint => ?_⟩
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior q hqint
      let dt : ℝ := r₁ / (2 * ‖v‖)
      have hdt : 0 < dt := div_pos hr₁ (mul_pos two_pos hvpos)
      have hmem : tstar + dt ∈ S := by
        refine ⟨by linarith, interior_subset <| hball₁ <| ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : p₀ + (tstar + dt) • v - q = dt • v := by dsimp [q]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg hdt.le]
        have : dt * ‖v‖ = r₁ / 2 := by dsimp [dt]; field_simp [hvpos.ne']
        rw [this]; exact half_lt_self hr₁
      have hle := le_csSup hSbdd hmem
      linarith
    -- Pick a unit outward normal n at q (via Riesz representation)
    obtain ⟨N, _, hNne, hNmax⟩ := exists_isOutwardNormal_of_mem_frontier hP hqfr
    let n₀ : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm N.toContinuousLinearMap
    have hn₀_apply : ∀ w : Euc d, inner ℝ n₀ w = N w := fun w => by
      have := InnerProductSpace.toDual_symm_apply (x := w) (y := N.toContinuousLinearMap)
      exact this
    have hn₀_ne : n₀ ≠ 0 := by
      intro h0; apply hNne; ext w; rw [← hn₀_apply w, h0, inner_zero_left]; rfl
    let n : Euc d := ‖n₀‖⁻¹ • n₀
    have hnnorm : ‖n‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀_ne)]
    let f : Euc d →ₗ[ℝ] ℝ :=
      { toFun := fun w => inner ℝ n w
        map_add' := fun a b => inner_add_right n a b
        map_smul' := fun c a => by simp [inner_smul_right] }
    have hf_eq : ∀ w, f w = ‖n₀‖⁻¹ * N w := fun w => by
      change inner ℝ (‖n₀‖⁻¹ • n₀) w = ‖n₀‖⁻¹ * N w
      rw [inner_smul_left, RCLike.conj_to_real, hn₀_apply]
    have hf_max : ∀ z ∈ P, f z ≤ f q := fun z hz => by
      rw [hf_eq, hf_eq]
      exact mul_le_mul_of_nonneg_left (hNmax z hz) (inv_nonneg.mpr (norm_nonneg _))
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 : f n = 0 := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g n) h0
      change inner ℝ n n = 0 at h1
      rw [real_inner_self_eq_norm_sq, hnnorm] at h1
      norm_num at h1
    -- Show f v₀ > 0
    have hf_ball : f q - f p₀ ≥ r₀ / 2 := by
      have hmem : p₀ + (r₀ / 2) • n ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr₀).le, hnnorm, mul_one]
        exact half_lt_self hr₀
      have hle := hf_max _ hmem
      have : f (p₀ + (r₀ / 2) • n) = f p₀ + r₀ / 2 := by
        rw [map_add, map_smul, smul_eq_mul]
        have : f n = 1 := by change inner ℝ n n = 1; rw [real_inner_self_eq_norm_sq, hnnorm]; norm_num
        rw [this, mul_one]
      linarith
    have htstar_le : tstar ≤ 2 * R / ‖v₀‖ := by
      have h1 : tstar * ‖v‖ ≤ R := by
        have := hRbound q htstar_mem.2
        simpa [q, norm_smul, Real.norm_of_nonneg htstar_pos.le] using this
      have h2 : tstar * (‖v₀‖ / 2) ≤ tstar * ‖v‖ :=
        mul_le_mul_of_nonneg_left hvnorm_ge htstar_pos.le
      have h3 : tstar * ‖v₀‖ ≤ 2 * R := by linarith
      exact (le_div_iff₀ hv₀pos).mpr h3
    have hfv_ge : r₀ * ‖v₀‖ / (4 * R) ≤ f v := by
      have hfq_sub : f q - f p₀ = tstar * f v := by
        dsimp [q]; rw [map_add, map_smul, smul_eq_mul]; ring
      have hmul : r₀ / 2 ≤ tstar * f v := by linarith
      have hfv_pos : 0 < f v := by nlinarith
      have : r₀ / 2 ≤ (2 * R / ‖v₀‖) * f v :=
        hmul.trans (mul_le_mul_of_nonneg_right htstar_le hfv_pos.le)
      rw [div_le_iff₀ (by positivity)]
      have hkey : r₀ * ‖v₀‖ ≤ 4 * R * f v := by
        have hmul' := mul_le_mul_of_nonneg_right this hv₀pos.le
        have hsimp : (2 * R / ‖v₀‖) * f v * ‖v₀‖ = 2 * R * f v := by
          field_simp [hv₀pos.ne']
        linarith
      linarith
    have hf_v0 : 0 < f v₀ := by
      have hdiff : |f (v - v₀)| ≤ ‖v - v₀‖ := by
        change |inner ℝ n (v - v₀)| ≤ ‖v - v₀‖
        calc |inner ℝ n (v - v₀)| ≤ ‖n‖ * ‖v - v₀‖ := abs_real_inner_le_norm n (v - v₀)
          _ = ‖v - v₀‖ := by rw [hnnorm, one_mul]
      have hlt : ‖v - v₀‖ < r₀ * ‖v₀‖ / (4 * R) := by
        calc ‖v - v₀‖ < ε := hvdist
          _ ≤ r₀ * ‖v₀‖ / (5 * R) := min_le_right _ _
          _ < r₀ * ‖v₀‖ / (4 * R) := by
            have : (0 : ℝ) < r₀ * ‖v₀‖ := by positivity
            exact div_lt_div_of_pos_left this (by positivity) (by linarith)
      have hsub_eq : f v₀ = f v - f (v - v₀) := by rw [map_sub]; ring
      have h1 : f (v - v₀) ≤ |f (v - v₀)| := le_abs_self _
      linarith
    -- Show F = {z ∈ P | f z = f q} has vectorSpan = ker f
    let Y : Finset (Euc d) := X.filter fun x => f x = f q
    have hF_eq : {z ∈ P | f z = f q} = convexHull ℝ (Y : Set (Euc d)) :=
      exposedFace_convexHull_finset X f (f q) fun x hx =>
        hf_max x (subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hx))
    have hYnotbad : Y ∉ badY := by
      intro hYbad
      apply hvnotbad Y hYbad
      have hqY : q ∈ convexHull ℝ (Y : Set (Euc d)) := by
        rw [← hF_eq]; exact ⟨htstar_mem.2, rfl⟩
      have hqWY : q - p₀ ∈ W Y := by
        have hsub : convexHull ℝ (Y : Set (Euc d)) ⊆ affineSpan ℝ (insert p₀ (Y : Set (Euc d))) :=
          (convexHull_subset_affineSpan (Y : Set (Euc d))).trans
            (affineSpan_mono ℝ (Set.subset_insert p₀ _))
        exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
          (hsub hqY) (subset_affineSpan ℝ _ (Set.mem_insert p₀ _))
      have htv : tstar • v ∈ W Y := by simpa [q] using hqWY
      have : tstar⁻¹ • (tstar • v) ∈ W Y := (W Y).smul_mem tstar⁻¹ htv
      rwa [inv_smul_smul₀ htstar_pos.ne'] at this
    have hdimY_ge : d - 1 ≤ Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) := by
      have hnot : ¬ (Module.finrank ℝ (vectorSpan ℝ (Y : Set (Euc d))) + 2 ≤ d) := by
        intro hle
        exact hYnotbad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hle⟩)
      omega
    have hvs_eq : vectorSpan ℝ {z ∈ P | f z = f q} = vectorSpan ℝ (Y : Set (Euc d)) := by
      rw [hF_eq]
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨a, ha, b, hb, rfl⟩
        exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
          (convexHull_subset_affineSpan (Y : Set (Euc d)) ha)
          (convexHull_subset_affineSpan (Y : Set (Euc d)) hb)
      · exact vectorSpan_mono ℝ (subset_convexHull ℝ _)
    have hvs_le : vectorSpan ℝ (Y : Set (Euc d)) ≤ LinearMap.ker f := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      change f (a - b) = 0
      rw [map_sub, ha.2, hb.2, sub_self]
    have hker_dim : Module.finrank ℝ (LinearMap.ker f) = d - 1 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker f
      have hrange : LinearMap.range f = ⊤ := by
        obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
          by_contra h; push Not at h; exact hf_ne (LinearMap.ext fun w => by simp [h w])
        rw [eq_top_iff]
        intro c _
        exact ⟨(c / f w) • w, by simp [map_smul, div_mul_cancel₀ c hw]⟩
      rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
      omega
    have hvs_ker : vectorSpan ℝ {z ∈ P | f z = f q} = LinearMap.ker f := by
      rw [hvs_eq]
      exact Submodule.eq_of_le_of_finrank_le hvs_le (by omega)
    exact ⟨f, f q, hf_v0, hf_max, ⟨q, htstar_mem.2, rfl⟩, hvs_ker⟩
  -- Build d linearly independent facet normals by induction on k ≤ d
  have hind : ∀ k : ℕ, k ≤ d →
      ∃ (g : Fin k → (Euc d →ₗ[ℝ] ℝ)), LinearIndependent ℝ g ∧
        ∀ j : Fin k, ∃ M : ℝ, (∀ z ∈ P, g j z ≤ M) ∧
          ({z ∈ P | g j z = M}).Nonempty ∧
          vectorSpan ℝ {z ∈ P | g j z = M} = LinearMap.ker (g j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hmd
      obtain ⟨g, hg_ind, hg_fac⟩ := ih (by omega)
      -- Find nonzero v₀ ∈ ⋂ j, ker (g j)
      let L : Euc d →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun v j => g j v
          map_add' := fun a b => funext fun j => map_add (g j) a b
          map_smul' := fun c a => funext fun j => map_smul (g j) c a }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker L
        have h2 : Module.finrank ℝ (LinearMap.range L) ≤ m := by
          calc Module.finrank ℝ (LinearMap.range L)
              ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
            _ = m := Module.finrank_fin_fun ℝ
        rw [finrank_euclideanSpace_fin] at h1
        omega
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨v₀, hv₀ker, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hv₀g : ∀ j : Fin m, g j v₀ = 0 := fun j => congrFun hv₀ker j
      obtain ⟨fnew, Mnew, hfnew_pos, hfnew_max, hfnew_ne, hfnew_ker⟩ := hstep v₀ hv₀ne
      have hfnew_notMem : fnew ∉ Submodule.span ℝ (Set.range g) := by
        intro hmem
        have hzero : fnew v₀ = 0 := by
          refine Submodule.span_induction (p := fun h _ => h v₀ = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨j, rfl⟩; exact hv₀g j
          · simp
          · intro a b _ _ ha hb; simp [ha, hb]
          · intro c a _ ha; simp [ha]
        linarith
      refine ⟨Fin.snoc g fnew, ?_, ?_⟩
      · -- LinearIndependent (Fin.snoc g fnew)
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        have hlast_eq : (∑ i : Fin m, c i.castSucc • g i) + c (Fin.last m) • fnew = 0 := by
          simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc
        have hlast0 : c (Fin.last m) = 0 := by
          by_contra hcne
          have hmem : fnew ∈ Submodule.span ℝ (Set.range g) := by
            have h1 : fnew = ∑ i : Fin m, (-(c (Fin.last m))⁻¹ * c i.castSucc) • g i := by
              have h2 : c (Fin.last m) • fnew = -(∑ i : Fin m, c i.castSucc • g i) :=
                eq_neg_of_add_eq_zero_right hlast_eq
              calc fnew = (c (Fin.last m))⁻¹ • (c (Fin.last m) • fnew) := by
                    rw [inv_smul_smul₀ hcne]
                _ = (c (Fin.last m))⁻¹ • -(∑ i : Fin m, c i.castSucc • g i) := by rw [h2]
                _ = ∑ i : Fin m, (-(c (Fin.last m))⁻¹ * c i.castSucc) • g i := by
                    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; module
            rw [h1]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact hfnew_notMem hmem
        have hprev : ∑ i : Fin m, c i.castSucc • g i = 0 := by
          simpa [hlast0] using hlast_eq
        have hprev0 := (Fintype.linearIndependent_iff.mp hg_ind) (fun i => c i.castSucc) hprev
        intro j
        refine Fin.lastCases hlast0 hprev0 j
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.snoc_last] using ⟨Mnew, hfnew_max, hfnew_ne, hfnew_ker⟩
        · intro i; simpa [Fin.snoc_castSucc] using hg_fac i
  exact hind d le_rfl

/-- For a full-dimensional parallelotope fiber `K_p`, any vertex of `K_p` lies in `frontier K`. -/
private lemma mem_frontier_of_mem_vertSet_boxFiber {n r : ℕ} (hr : 1 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} {p : Euc n} {z₀ : Euc (n + r)}
    (hz₀ : z₀ ∈ fiber π K p) {e : Euc r ≃ᵃ[ℝ] Euc r}
    (he : e '' unitCube r = ι ⁻¹' fiberInKer π K z₀) (b : Fin r → Bool) :
    z₀ + (ι (e (cubeCorner b)) : Euc (n + r)) ∈ frontier K := by
  let x := z₀ + (ι (e (cubeCorner b)) : Euc (n + r))
  have hxK : x ∈ K := by
    have h1 : e (cubeCorner b) ∈ ι ⁻¹' fiberInKer π K z₀ :=
      he ▸ ⟨cubeCorner b, cubeCorner_mem_unitCube b, rfl⟩
    exact h1
  have hxnot : x ∉ interior K := by
    intro hxint
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    let v : Euc r := e.linear (WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)))
    have hvne : v ≠ 0 := by
      intro h0
      have h1 := e.linear.injective (h0.trans (map_zero _).symm)
      have h2 := congrArg (fun u : Euc r => u ⟨0, hr⟩) h1
      simp at h2
    have hιv : (ι v : Euc (n + r)) ≠ 0 := by
      intro h0
      have h0' : ι v = 0 := Subtype.ext (by simpa using h0)
      exact hvne (ι.injective (h0'.trans (map_zero ι).symm))
    let ε : ℝ := ρ / (2 * ‖(ι v : Euc (n + r))‖)
    have hε : 0 < ε := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hιv))
    have hplus : x + ε • (ι v : Euc (n + r)) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖(ι v : Euc (n + r))‖ = ρ / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hιv]
      rw [this]; exact half_lt_self hρ
    have hminus : x - ε • (ι v : Euc (n + r)) ∈ K := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hε.le]
      have : ε * ‖(ι v : Euc (n + r))‖ = ρ / 2 := by dsimp [ε]; field_simp [norm_ne_zero_iff.mpr hιv]
      rw [this]; exact half_lt_self hρ
    have hmem_plus : cubeCorner b + ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)) ∈ unitCube r := by
      have h1 : e (cubeCorner b + ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ))) =
          e (cubeCorner b) + ε • v := by
        have := e.toAffineMap.map_vadd (cubeCorner b) (ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)))
        simpa [v, vadd_eq_add, map_smul, add_comm] using this
      have h2 : e (cubeCorner b) + ε • v ∈ ι ⁻¹' fiberInKer π K z₀ := by
        show z₀ + (ι (e (cubeCorner b) + ε • v) : Euc (n + r)) ∈ K
        have : z₀ + (ι (e (cubeCorner b) + ε • v) : Euc (n + r)) = x + ε • (ι v : Euc (n + r)) := by
          simp only [x, map_add, map_smul, Submodule.coe_add, SetLike.val_smul]; abel
        rwa [this]
      rw [← h1, ← he] at h2
      exact (e.injective.mem_set_image).mp h2
    have hmem_minus : cubeCorner b - ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)) ∈ unitCube r := by
      have h1 : e (cubeCorner b - ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ))) =
          e (cubeCorner b) - ε • v := by
        have := e.toAffineMap.map_vadd (cubeCorner b) (-(ε • WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ))))
        simpa [v, vadd_eq_add, map_neg, map_smul, sub_eq_add_neg, add_comm] using this
      have h2 : e (cubeCorner b) - ε • v ∈ ι ⁻¹' fiberInKer π K z₀ := by
        show z₀ + (ι (e (cubeCorner b) - ε • v) : Euc (n + r)) ∈ K
        have : z₀ + (ι (e (cubeCorner b) - ε • v) : Euc (n + r)) = x - ε • (ι v : Euc (n + r)) := by
          simp only [x, map_sub, map_smul, Submodule.coe_sub, SetLike.val_smul]; abel
        rwa [this]
      rw [← h1, ← he] at h2
      exact (e.injective.mem_set_image).mp h2
    have h0p := hmem_plus ⟨0, hr⟩
    have h0m := hmem_minus ⟨0, hr⟩
    change (if b ⟨0, hr⟩ then (1 : ℝ) else 0) + ε * 1 ∈ Set.Icc (0 : ℝ) 1 at h0p
    change (if b ⟨0, hr⟩ then (1 : ℝ) else 0) - ε * 1 ∈ Set.Icc (0 : ℝ) 1 at h0m
    cases hb : b ⟨0, hr⟩ <;> simp [hb] at h0p h0m <;> linarith
  exact ⟨subset_closure hxK, hxnot⟩

/-- Given a parallelotope fiber `K_p` whose corners adjacent to the origin corner are all
incompatible with it in `K`, construct an affine map `Φ : Euc (n + r) →ᵃ[ℝ] Euc r` taking
`K` into `unitCube r` and mapping `fiber π K p` bijectively onto `unitCube r`. -/
private lemma exists_box_coords_of_adjacent_antipodal {n r : ℕ} (hr : 1 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    {p : Euc n} {z₀ : Euc (n + r)} (hz₀ : z₀ ∈ fiber π K p)
    {e : Euc r ≃ᵃ[ℝ] Euc r} (he : e '' unitCube r = ι ⁻¹' fiberInKer π K z₀)
    (hadj : ∀ j : Fin r, ¬ AreCompatible K
      (z₀ + (ι (e (cubeCorner (fun _ => false))) : Euc (n + r)))
      (z₀ + (ι (e (cubeCorner (Function.update (fun _ => false) j true))) : Euc (n + r)))) :
    ∃ Φ : Euc (n + r) →ᵃ[ℝ] Euc r,
      (∀ z ∈ K, Φ z ∈ unitCube r) ∧
      (∀ u : Euc r, Φ (z₀ + (ι (e u) : Euc (n + r))) = u) := by
  let b₀ : Fin r → Bool := fun _ => false
  let bj : Fin r → (Fin r → Bool) := fun j => Function.update b₀ j true
  let pt : Euc r → Euc (n + r) := fun u => z₀ + (ι (e u) : Euc (n + r))
  have hpt_aff : ∀ u v : Euc r, pt (u + v) - pt 0 = (pt u - pt 0) + (pt v - pt 0) := by
    intro u v
    have h1 : ∀ w, pt w - pt 0 = (ι (e.linear w) : Euc (n + r)) := by
      intro w
      dsimp [pt]
      have : e w = e 0 + e.linear w := by
        have := e.toAffineMap.map_vadd 0 w
        simpa [vadd_eq_add, add_comm] using this
      rw [this, map_add ι, Submodule.coe_add]; abel
    rw [h1, h1, h1, map_add e.linear, map_add ι, Submodule.coe_add]
  have hpt_mem : ∀ b : Fin r → Bool, pt (cubeCorner b) ∈ K := fun b => by
    have : e (cubeCorner b) ∈ ι ⁻¹' fiberInKer π K z₀ :=
      he ▸ ⟨cubeCorner b, cubeCorner_mem_unitCube b, rfl⟩
    exact this
  have hφ : ∀ j : Fin r, ∃ φ : Euc (n + r) →ᵃ[ℝ] ℝ,
      (∀ z ∈ K, φ z ∈ Set.Icc (0 : ℝ) 1) ∧
      φ (pt (cubeCorner b₀)) = 0 ∧
      φ (pt (cubeCorner (bj j))) = 1 := by
    intro j
    have hne : pt (cubeCorner b₀) ≠ pt (cubeCorner (bj j)) := by
      intro heq
      have h1 : e (cubeCorner b₀) = e (cubeCorner (bj j)) :=
        ι.injective (Subtype.ext (add_left_cancel heq))
      have h2 := cubeCorner_injective r (e.injective h1)
      have h3 := congrFun h2 j
      simp [b₀, bj] at h3
    have hantip : AreAntipodal K (pt (cubeCorner b₀)) (pt (cubeCorner (bj j))) :=
      (not_areCompatible_iff_areAntipodal hK
        (mem_frontier_of_mem_vertSet_boxFiber hr π ι hz₀ he b₀)
        (mem_frontier_of_mem_vertSet_boxFiber hr π ι hz₀ he (bj j)) hne).mp (hadj j)
    rcases hantip with ⟨_, _, ℓ, hlt, hbound⟩
    have hdiff : 0 < ℓ (pt (cubeCorner (bj j))) - ℓ (pt (cubeCorner b₀)) := sub_pos.mpr hlt
    let scale : ℝ := (ℓ (pt (cubeCorner (bj j))) - ℓ (pt (cubeCorner b₀)))⁻¹
    let φ : Euc (n + r) →ᵃ[ℝ] ℝ :=
      { toFun := fun z => scale * (ℓ z - ℓ (pt (cubeCorner b₀)))
        linear := scale • ℓ
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, LinearMap.smul_apply, smul_eq_mul, map_add]
          ring }
    refine ⟨φ, fun z hz => ?_, ?_, ?_⟩
    · have hb := hbound z hz
      change scale * (ℓ z - ℓ (pt (cubeCorner b₀))) ∈ Set.Icc (0 : ℝ) 1
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hdiff.le) (sub_nonneg.mpr hb.1)
      · calc scale * (ℓ z - ℓ (pt (cubeCorner b₀)))
            ≤ scale * (ℓ (pt (cubeCorner (bj j))) - ℓ (pt (cubeCorner b₀))) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2 _) (inv_nonneg.mpr hdiff.le)
          _ = 1 := inv_mul_cancel₀ hdiff.ne'
    · change scale * (ℓ (pt (cubeCorner b₀)) - ℓ (pt (cubeCorner b₀))) = 0; simp
    · change scale * (ℓ (pt (cubeCorner (bj j))) - ℓ (pt (cubeCorner b₀))) = 1
      exact inv_mul_cancel₀ hdiff.ne'
  choose φ hφ_K hφ_0 hφ_1 using hφ
  have hφ_i0 : ∀ j i : Fin r, i ≠ j → φ j (pt (cubeCorner (bj i))) = 0 := by
    intro j i hij
    let bij : Fin r → Bool := Function.update (bj j) i true
    have hcorner_eq : cubeCorner bij = cubeCorner (bj i) + cubeCorner (bj j) := by
      ext k
      change (if bij k then (1 : ℝ) else 0) =
        (if bj i k then (1 : ℝ) else 0) + (if bj j k then (1 : ℝ) else 0)
      by_cases hki : k = i
      · subst hki; simp [bij, bj, b₀, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [bij, bj, b₀, hij, Ne.symm hij]
        · simp [bij, bj, b₀, hki, hkj]
    have hcb0 : cubeCorner b₀ = (0 : Euc r) := by ext k; simp [cubeCorner, b₀]
    have hpt_eq : pt (cubeCorner bij) - pt (cubeCorner b₀) =
        (pt (cubeCorner (bj i)) - pt (cubeCorner b₀)) +
        (pt (cubeCorner (bj j)) - pt (cubeCorner b₀)) := by
      rw [hcb0, hcorner_eq]; exact hpt_aff _ _
    have hval : φ j (pt (cubeCorner bij)) =
        φ j (pt (cubeCorner (bj i))) + φ j (pt (cubeCorner (bj j))) := by
      have hsub : ∀ a, φ j a = φ j (pt (cubeCorner b₀)) + (φ j).linear (a - pt (cubeCorner b₀)) := by
        intro a
        have := (φ j).map_vadd (pt (cubeCorner b₀)) (a - pt (cubeCorner b₀))
        simpa [vadd_eq_add, add_comm] using this
      rw [hsub (pt (cubeCorner bij)), hpt_eq, map_add (φ j).linear, hφ_0 j, zero_add]
      have h1 := hsub (pt (cubeCorner (bj i)))
      have h2 := hsub (pt (cubeCorner (bj j)))
      rw [hφ_0 j, zero_add] at h1 h2
      rw [h1, h2]
    have hmem_ij := hφ_K j (pt (cubeCorner bij)) (hpt_mem bij)
    have hmem_i := hφ_K j (pt (cubeCorner (bj i))) (hpt_mem (bj i))
    rw [hφ_1 j] at hval
    linarith [hmem_ij.2, hmem_i.1]
  -- Assemble Φ : Euc (n + r) →ᵃ[ℝ] Euc r
  let Φ : Euc (n + r) →ᵃ[ℝ] Euc r :=
    { toFun := fun z => WithLp.toLp 2 (fun j => φ j z)
      linear :=
        { toFun := fun v => WithLp.toLp 2 (fun j => (φ j).linear v)
          map_add' := fun a b => by ext j; exact map_add (φ j).linear a b
          map_smul' := fun c a => by ext j; exact map_smul (φ j).linear c a }
      map_vadd' := fun z v => by
        ext j
        have := (φ j).map_vadd z v
        simpa [vadd_eq_add] using this }
  refine ⟨Φ, fun z hz j => hφ_K j z hz, fun u => ?_⟩
  ext j
  change φ j (pt u) = u j
  have hcb0 : cubeCorner b₀ = (0 : Euc r) := by ext k; simp [cubeCorner, b₀]
  have hu_sum : u = ∑ i : Fin r, u i • cubeCorner (bj i) := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [cubeCorner, bj, b₀]
    · intro i _ hik; simp [cubeCorner, bj, b₀, hik.symm]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hlin : ∀ w : Euc r, φ j (pt w) = (φ j).linear (ι (e.linear w) : Euc (n + r)) := by
    intro w
    have h1 : pt w = pt (cubeCorner b₀) + (ι (e.linear w) : Euc (n + r)) := by
      dsimp [pt]
      rw [hcb0]
      have : e w = e 0 + e.linear w := by
        have := e.toAffineMap.map_vadd 0 w
        simpa [vadd_eq_add, add_comm] using this
      rw [this, map_add ι, Submodule.coe_add]; abel
    have h2 := (φ j).map_vadd (pt (cubeCorner b₀)) (ι (e.linear w) : Euc (n + r))
    have h2' : φ j (pt (cubeCorner b₀) + (ι (e.linear w) : Euc (n + r))) =
        (φ j).linear (ι (e.linear w) : Euc (n + r)) + φ j (pt (cubeCorner b₀)) := by
      simpa [vadd_eq_add, add_comm] using h2
    rw [← h1, hφ_0 j, add_zero] at h2'
    exact h2'
  rw [hlin u]
  conv_lhs => rw [hu_sum]
  rw [map_sum, map_sum, Submodule.coe_sum, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [map_smul, map_smul, SetLike.val_smul, map_smul, smul_eq_mul]
    rw [← hlin (cubeCorner (bj j)), hφ_1 j, mul_one]
  · intro i _ hij
    rw [map_smul, map_smul, SetLike.val_smul, map_smul, smul_eq_mul]
    rw [← hlin (cubeCorner (bj i)), hφ_i0 j i hij, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

end Helpers

set_option maxHeartbeats 800000 in
/-- **Lemma 2.1(b) / 10.1(b) (Danzer–Grünbaum):** If `X ⊆ ∂K` consists of `2^d` pairwise
antipodal points in a convex body `K ⊆ ℝ^d` (`d ≥ 1`), then `K = convexHull ℝ X` is a
`d`-dimensional parallelotope with extreme point set `X`. -/
theorem danzer_grunbaum {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)} (hK : IsConvexBody K)
    {X : Finset (Euc d)} (hXsub : (X : Set (Euc d)) ⊆ frontier K)
    (hXcard : X.card = 2 ^ d)
    (hAntip : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal K x y) :
    K = convexHull ℝ (X : Set (Euc d)) ∧
    IsParallelotope K ∧
    K.extremePoints ℝ = (X : Set (Euc d)) := by
  let P : Set (Euc d) := convexHull ℝ (X : Set (Euc d))
  have hPsubK : P ⊆ K := convexHull_min (hXsub.trans hK.frontier_subset) hK.convex
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have hPcomp : IsCompact P := X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hXne : X.Nonempty := Finset.card_pos.mp (by rw [hXcard]; positivity)
  obtain ⟨x₀, hx₀⟩ := hXne
  -- Step 1: Work in V = vectorSpan ℝ P to prove finrank V = d and P = ⋃ x ∈ X, P_x
  let V : Submodule ℝ (Euc d) := vectorSpan ℝ P
  let k : ℕ := Module.finrank ℝ V
  let eV : V ≃ₗ[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ V).equivFun
  have hP_in_V : ∀ z ∈ P, z - x₀ ∈ V := fun z hz =>
    vsub_mem_vectorSpan ℝ hz (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀))
  let toCoord : P → (Fin k → ℝ) := fun z => eV ⟨z.1 - x₀, hP_in_V z.1 z.2⟩
  let Q : Set (Fin k → ℝ) := {y | x₀ + ((eV.symm y : V) : Euc d) ∈ P}
  have hQ_conv : Convex ℝ Q := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    show x₀ + ((eV.symm (a • y₁ + b • y₂) : V) : Euc d) ∈ P
    have heq : x₀ + ((eV.symm (a • y₁ + b • y₂) : V) : Euc d) =
        a • (x₀ + ((eV.symm y₁ : V) : Euc d)) + b • (x₀ + ((eV.symm y₂ : V) : Euc d)) := by
      rw [map_add, map_smul, map_smul, Submodule.coe_add,
        SetLike.val_smul, SetLike.val_smul, smul_add, smul_add]
      calc x₀ + (a • ((eV.symm y₁ : V) : Euc d) + b • ((eV.symm y₂ : V) : Euc d))
          = (a + b) • x₀ + (a • ((eV.symm y₁ : V) : Euc d) + b • ((eV.symm y₂ : V) : Euc d)) := by
              rw [hab, one_smul]
        _ = (a • x₀ + a • ((eV.symm y₁ : V) : Euc d)) +
              (b • x₀ + b • ((eV.symm y₂ : V) : Euc d)) := by rw [add_smul]; abel
    rw [heq]
    exact hPconv hy₁ hy₂ ha hb hab
  have hQ_comp : IsCompact Q := by
    let φ : (Fin k → ℝ) → Euc d := fun y => x₀ + ((eV.symm y : V) : Euc d)
    have hφ_img : Q = (fun z : P => eV ⟨z.1 - x₀, hP_in_V z.1 z.2⟩) '' (Set.univ : Set P) := by
      ext y; constructor
      · intro hy
        refine ⟨⟨φ y, hy⟩, trivial, ?_⟩
        apply eV.symm.injective
        apply Subtype.ext
        simp [φ]
      · rintro ⟨⟨z, hz⟩, _, rfl⟩
        show x₀ + ((eV.symm (eV ⟨z - x₀, hP_in_V z hz⟩) : V) : Euc d) ∈ P
        simpa using hz
    have hψ_cont : Continuous (fun z : P => eV ⟨z.1 - x₀, hP_in_V z.1 z.2⟩) :=
      eV.continuous_of_finiteDimensional.comp
        ((continuous_subtypeVal.sub continuous_const).subtype_mk _)
    haveI : CompactSpace P := isCompact_iff_compactSpace.mp hPcomp
    rw [hφ_img]
    exact isCompact_univ.image hψ_cont
  have hQ_0 : (0 : Fin k → ℝ) ∈ Q := by
    show x₀ + ((eV.symm 0 : V) : Euc d) ∈ P
    rw [map_zero, Submodule.coe_zero, add_zero]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀)
  have hQ_span : Submodule.span ℝ Q = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hyV : ((eV.symm y : V) : Euc d) ∈ V := (eV.symm y).2
    have hsub : V ≤ Submodule.span ℝ {v : Euc d | ∃ z ∈ P, v = z - x₀} := by
      dsimp only [V]
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      change a - b ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ P, v = z - x₀}
      have : a - b = (a - x₀) - (b - x₀) := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
        (Submodule.subset_span ⟨b, hb, rfl⟩)
    have hmem : ((eV.symm y : V) : Euc d) ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ P, v = z - x₀} :=
      hsub hyV
    have hmap : ∀ w ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ P, v = z - x₀},
        ∃ hw : w ∈ V, eV ⟨w, hw⟩ ∈ Submodule.span ℝ Q := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨hP_in_V z hz, Submodule.subset_span ?_⟩
        show x₀ + ((eV.symm (eV ⟨z - x₀, hP_in_V z hz⟩) : V) : Euc d) ∈ P
        simpa using hz
      · refine ⟨V.zero_mem, ?_⟩
        have : eV ⟨0, V.zero_mem⟩ = 0 := map_zero eV
        rw [this]; exact Submodule.zero_mem _
      · rintro a b _ _ ⟨haV, ha⟩ ⟨hbV, hb⟩
        exact ⟨V.add_mem haV hbV, by
          have : (⟨a + b, V.add_mem haV hbV⟩ : V) = ⟨a, haV⟩ + ⟨b, hbV⟩ := rfl
          rw [this, map_add]; exact Submodule.add_mem _ ha hb⟩
      · rintro c a _ ⟨haV, ha⟩
        exact ⟨V.smul_mem c haV, by
          have : (⟨c • a, V.smul_mem c haV⟩ : V) = c • ⟨a, haV⟩ := rfl
          rw [this, map_smul]; exact Submodule.smul_mem _ c ha⟩
    obtain ⟨hwV, hwin⟩ := hmap _ hmem
    have : eV ⟨((eV.symm y : V) : Euc d), hwV⟩ = y := by
      have : (⟨((eV.symm y : V) : Euc d), hwV⟩ : V) = eV.symm y := Subtype.ext rfl
      rw [this, LinearEquiv.apply_symm_apply]
    rwa [this] at hwin
  have hQ_body : IsConvexBody Q :=
    ⟨hQ_conv, hQ_comp, interior_nonempty_of_convex_span_eq_top hQ_conv hQ_0 hQ_span⟩
  let xQ : Euc d → (Fin k → ℝ) := fun x =>
    if hx : x ∈ P then eV ⟨x - x₀, hP_in_V x hx⟩ else 0
  have hxQ_eq : ∀ x ∈ P, x₀ + ((eV.symm (xQ x) : V) : Euc d) = x := fun x hx => by
    simp [xQ, hx]
  let Qx : Euc d → Set (Fin k → ℝ) := fun x =>
    (fun y => (1 / 2 : ℝ) • xQ x + (1 / 2 : ℝ) • y) '' Q
  have hQx_sub : ∀ x ∈ X, Qx x ⊆ Q := by
    rintro x hx _ ⟨y, hy, rfl⟩
    have hxQ : xQ x ∈ Q := by
      show x₀ + ((eV.symm (xQ x) : V) : Euc d) ∈ P
      rw [hxQ_eq x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
    exact hQ_conv hxQ hy (by norm_num) (by norm_num) (by norm_num)
  have hQx_vol : ∀ x ∈ X, volume (Qx x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q := by
    intro x _
    have h1 : Qx x = (fun z => (1 / 2 : ℝ) • xQ x + z) '' ((1 / 2 : ℝ) • Q) := by
      ext z; simp only [Qx, Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(1 / 2 : ℝ) • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [h1]
    have h2 : volume ((fun z => (1 / 2 : ℝ) • xQ x + z) '' ((1 / 2 : ℝ) • Q)) =
        volume ((1 / 2 : ℝ) • Q) := by
      simpa using Measure.addHaar_image_add_left volume ((1 / 2 : ℝ) • Q) ((1 / 2 : ℝ) • xQ x)
    rw [h2, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)]
  have hQx_int_vol : ∀ x ∈ X, volume (interior (Qx x)) = volume (Qx x) := by
    intro x hx
    have hQx_body : IsConvexBody (Qx x) := by
      have : Qx x = halfShiftAff (xQ x) '' Q := rfl
      rw [this]
      exact hQ_body.affine_image (halfShiftAff (xQ x))
    have hfr0 := volume_frontier_eq_zero_of_isConvexBody hQx_body
    have hdiff : Qx x = interior (Qx x) ∪ frontier (Qx x) := by
      rw [hQx_body.frontier_eq_sdiff, Set.union_diff_cancel interior_subset]
    have hdisj : Disjoint (interior (Qx x)) (frontier (Qx x)) := by
      rw [hQx_body.frontier_eq_sdiff]; exact disjoint_sdiff_self_right
    calc volume (interior (Qx x))
        = volume (interior (Qx x)) + volume (frontier (Qx x)) := by rw [hfr0, add_zero]
      _ = volume (interior (Qx x) ∪ frontier (Qx x)) :=
          (measure_union hdisj isClosed_frontier.measurableSet).symm
      _ = volume (Qx x) := by rw [← hdiff]
  have hQx_disj : Set.PairwiseDisjoint (X : Set (Euc d)) (fun x => interior (Qx x)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hx y hy hxy
    let ℓQ : (Fin k → ℝ) →ₗ[ℝ] ℝ := ℓ.comp (V.subtype.comp eV.symm.toLinearMap)
    have hℓQ_eval : ∀ w ∈ Q, ℓQ w = ℓ (x₀ + ((eV.symm w : V) : Euc d)) - ℓ x₀ := fun w _ => by
      change ℓ ((eV.symm w : V) : Euc d) = _
      rw [map_add]; ring
    have hℓQ_ne : ℓQ ≠ 0 := by
      intro h0
      have hxP := subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hx)
      have hyP := subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hy)
      have h1 : ℓQ (xQ x) = 0 := congrArg (fun g : (Fin k → ℝ) →ₗ[ℝ] ℝ => g (xQ x)) h0
      have h2 : ℓQ (xQ y) = 0 := congrArg (fun g : (Fin k → ℝ) →ₗ[ℝ] ℝ => g (xQ y)) h0
      have hxQ : xQ x ∈ Q := by show x₀ + _ ∈ P; rwa [hxQ_eq x hxP]
      have hyQ : xQ y ∈ Q := by show x₀ + _ ∈ P; rwa [hxQ_eq y hyP]
      rw [hℓQ_eval _ hxQ, hxQ_eq x hxP] at h1
      rw [hℓQ_eval _ hyQ, hxQ_eq y hyP] at h2
      linarith
    have hxP := subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hx)
    have hyP := subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hy)
    have hle_x : ∀ w ∈ Qx x, ℓQ w ≤ (ℓ x + ℓ y) / 2 - ℓ x₀ := by
      rintro _ ⟨u, hu, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hxQ : xQ x ∈ Q := by show x₀ + _ ∈ P; rwa [hxQ_eq x hxP]
      rw [hℓQ_eval _ hxQ, hxQ_eq x hxP, hℓQ_eval u hu]
      have hbu := (hbound _ (hPsubK hu)).2
      linarith
    have hge_y : ∀ w ∈ Qx y, (-ℓQ) w ≤ -((ℓ x + ℓ y) / 2 - ℓ x₀) := by
      rintro _ ⟨u, hu, rfl⟩
      change -ℓQ ((1 / 2 : ℝ) • xQ y + (1 / 2 : ℝ) • u) ≤ _
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hyQ : xQ y ∈ Q := by show x₀ + _ ∈ P; rwa [hxQ_eq y hyP]
      rw [hℓQ_eval _ hyQ, hxQ_eq y hyP, hℓQ_eval u hu]
      have hbu := (hbound _ (hPsubK hu)).1
      linarith
    have hlt_x := linearMap_lt_of_mem_interior hℓQ_ne hle_x hzx
    have hlt_y := linearMap_lt_of_mem_interior (neg_ne_zero.mpr hℓQ_ne) hge_y hzy
    change -ℓQ z < _ at hlt_y
    linarith
  -- Volume comparison gives k = d and Q = ⋃ x ∈ X, Qx x
  have hvolQ_pos : 0 < volume Q :=
    (isOpen_interior.measure_pos volume hQ_body.interior_nonempty).trans_le
      (measure_mono interior_subset)
  have hvolQ_fin : volume Q ≠ ⊤ := hQ_comp.measure_lt_top.ne
  have hsum_le : ∑ x ∈ X, volume (interior (Qx x)) ≤ volume Q := by
    rw [← measure_biUnion_finset hQx_disj (fun _ _ => isOpen_interior.measurableSet)]
    exact measure_mono (Set.iUnion₂_subset fun x hx => interior_subset.trans (hQx_sub x hx))
  have hsum_eq : ∑ x ∈ X, volume (interior (Qx x)) =
      (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q := by
    calc ∑ x ∈ X, volume (interior (Qx x))
        = ∑ x ∈ X, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q :=
          Finset.sum_congr rfl fun x hx => by rw [hQx_int_vol x hx, hQx_vol x hx]
      _ = (X.card : ENNReal) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q := by ring
  rw [hsum_eq] at hsum_le
  have hcoeff_le : (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≤ 1 := by
    have h1 : (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q ≤ 1 * volume Q := by
      simpa using hsum_le
    exact (ENNReal.mul_le_mul_iff_left hvolQ_pos.ne' hvolQ_fin).mp h1
  have hk_ge_d : d ≤ k := by
    rw [hXcard] at hcoeff_le
    have hreal : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k ≤ 1 := by
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k) ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
        simpa [ENNReal.ofReal_ofNat] using hcoeff_le
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
    have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ d * ((2 : ℝ) ^ k)⁻¹ ≤ 1 := by simpa [one_div, inv_pow] using hreal
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (2 : ℝ) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by
            field_simp [hpos.ne']
        _ ≤ 1 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right this hpos.le
        _ = (2 : ℝ) ^ k := one_mul _
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ k < (2 : ℝ) ^ d := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt
    linarith
  have hk_le_d : k ≤ d := by
    calc k = Module.finrank ℝ V := rfl
      _ ≤ Module.finrank ℝ (Euc d) := Submodule.finrank_le V
      _ = d := finrank_euclideanSpace_fin
  have hk_eq_d : k = d := le_antisymm hk_le_d hk_ge_d
  have hV_top : V = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hk_eq_d.trans finrank_euclideanSpace_fin.symm)
  -- Since k = d, ⋃ x ∈ X, Qx x has the same volume as Q, hence equals Q!
  have hQ_cover : ⋃ x ∈ X, Qx x = Q := by
    have hclosed : IsClosed (⋃ x ∈ X, Qx x) :=
      isClosed_biUnion_finset fun x _ =>
        (hQ_comp.image (continuous_const.add (continuous_const_smul _))).isClosed
    have hsub : (⋃ x ∈ X, Qx x) ⊆ Q := Set.iUnion₂_subset hQx_sub
    have hvol_ge : volume Q ≤ volume (⋃ x ∈ X, Qx x) := by
      have hcoeff1 : (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = 1 := by
        rw [hXcard, hk_eq_d]
        have : ((2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ d = 1 := by
          rw [← mul_pow]; norm_num
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) = 1 := by rw [this]; simp
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h1
        simpa [ENNReal.ofReal_ofNat] using h1
      calc volume Q = 1 * volume Q := (one_mul _).symm
        _ = (X.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * volume Q := by rw [hcoeff1]
        _ = ∑ x ∈ X, volume (interior (Qx x)) := hsum_eq.symm
        _ = volume (⋃ x ∈ X, interior (Qx x)) :=
            (measure_biUnion_finset hQx_disj (fun _ _ => isOpen_interior.measurableSet)).symm
        _ ≤ volume (⋃ x ∈ X, Qx x) :=
            measure_mono (Set.iUnion₂_mono fun _ _ => interior_subset)
    exact eq_of_isClosed_subset_of_volume_eq hQ_body hclosed hsub
      (le_antisymm (measure_mono hsub) hvol_ge)
  -- Transfer back to P in Euc d: P is a convex body and P = ⋃ x ∈ X, P_x
  let eAll : Euc d ≃ᵃ[ℝ] (Fin k → ℝ) :=
    (AffineEquiv.constVAdd ℝ (Euc d) (-x₀)).trans
      (((LinearEquiv.ofTop V hV_top).symm.trans eV).toAffineEquiv)
  have heAll_img : eAll '' P = Q := by
    have hmemV : ∀ w : Euc d, w ∈ V := fun w => by rw [hV_top]; exact Submodule.mem_top
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      show x₀ + ((eV.symm (eAll z) : V) : Euc d) ∈ P
      have h1 : eAll z = eV ⟨-x₀ + z, hmemV (-x₀ + z)⟩ := rfl
      rw [h1, LinearEquiv.symm_apply_apply]
      simpa using hz
    · intro hy
      refine ⟨x₀ + ((eV.symm y : V) : Euc d), hy, ?_⟩
      change eV ⟨-x₀ + (x₀ + ((eV.symm y : V) : Euc d)), hmemV _⟩ = y
      have : (⟨-x₀ + (x₀ + ((eV.symm y : V) : Euc d)), hmemV _⟩ : V) =
          eV.symm y := by apply Subtype.ext; simp
      rw [this, LinearEquiv.apply_symm_apply]
  have hP_body : IsConvexBody P := by
    have : P = eAll.symm '' Q := by rw [← heAll_img]; ext z; simp
    rw [this]
    exact hQ_body.affine_image eAll.symm
  let Px : Euc d → Set (Euc d) := fun x => (fun y => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) '' P
  have hP_cover : P = ⋃ x ∈ X, Px x := by
    have hmemV : ∀ w : Euc d, w ∈ V := fun w => by rw [hV_top]; exact Submodule.mem_top
    apply Set.Subset.antisymm
    · intro z hz
      have hy : eAll z ∈ ⋃ x ∈ X, Qx x := by rw [hQ_cover, ← heAll_img]; exact ⟨z, hz, rfl⟩
      obtain ⟨x, hx, u, hu, hzu⟩ := Set.mem_iUnion₂.mp hy
      have hxP := subset_convexHull ℝ (X : Set (Euc d)) (Finset.mem_coe.mpr hx)
      refine Set.mem_iUnion₂.mpr ⟨x, hx, x₀ + ((eV.symm u : V) : Euc d), hu, ?_⟩
      apply eAll.injective
      rw [← hzu]
      have haff : ∀ w, eAll w = eV ⟨w - x₀, hmemV (w - x₀)⟩ := fun w => by
        change eV ⟨-x₀ + w, hmemV _⟩ = _; congr 1; apply Subtype.ext; abel
      rw [haff]
      have hsub : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x₀ + ((eV.symm u : V) : Euc d)) - x₀ =
          (1 / 2 : ℝ) • (x - x₀) + (1 / 2 : ℝ) • ((eV.symm u : V) : Euc d) := by module
      have hVeq : (⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x₀ + ((eV.symm u : V) : Euc d)) - x₀,
            hmemV _⟩ : V) =
          (1 / 2 : ℝ) • ⟨x - x₀, hP_in_V x hxP⟩ + (1 / 2 : ℝ) • eV.symm u := by
        apply Subtype.ext; simp only [Submodule.coe_add, SetLike.val_smul]; exact hsub
      rw [hVeq, map_add, map_smul, map_smul, LinearEquiv.apply_symm_apply]
      dsimp only [xQ]
      rw [dif_pos hxP]
    · exact Set.iUnion₂_subset fun x hx => by
        rintro _ ⟨y, hy, rfl⟩
        exact hPconv (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)) hy
          (by norm_num) (by norm_num) (by norm_num)
  have hPx_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (interior (Px x)) (interior (Px y)) := by
    intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro z hzx hzy
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hx y hy hxy
    have hℓne : ℓ ≠ 0 := fun h0 => by
      have h1 : ℓ x = 0 := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g x) h0
      have h2 : ℓ y = 0 := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g y) h0
      linarith
    have hle_x : ∀ w ∈ Px x, ℓ w ≤ (ℓ x + ℓ y) / 2 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [(hbound u (hPsubK hu)).2]
    have hge_y : ∀ w ∈ Px y, (-ℓ) w ≤ -((ℓ x + ℓ y) / 2) := by
      rintro _ ⟨u, hu, rfl⟩
      change -ℓ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • u) ≤ _
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [(hbound u (hPsubK hu)).1]
    have h1 := linearMap_lt_of_mem_interior hℓne hle_x hzx
    have h2 := linearMap_lt_of_mem_interior (neg_ne_zero.mpr hℓne) hge_y hzy
    change -ℓ z < _ at h2
    linarith
  -- Step 2: Every x ∈ X is an extreme point of P (so P.extremePoints ℝ = X)
  have hP_ext : P.extremePoints ℝ = (X : Set (Euc d)) := by
    apply Set.Subset.antisymm extremePoints_convexHull_subset
    intro x hx
    rw [Finset.mem_coe] at hx
    refine ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hx), fun a ha b hb hseg => ?_⟩
    obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
    by_contra hax
    obtain ⟨w, hw0, hw1, hsum⟩ := (mem_convexHull_finset_iff X).mp ha
    have hex_y : ∃ y ∈ X, y ≠ x ∧ 0 < w y := by
      by_contra hall; push Not at hall
      have hw_other : ∀ y ∈ X, y ≠ x → w y = 0 := fun y hy hne =>
        le_antisymm (hall y hy hne) (hw0 y hy)
      have hwx : w x = 1 := by
        rw [← hw1]; symm
        exact Finset.sum_eq_single x (fun y hy hne => hw_other y hy hne) (fun h => absurd hx h)
      have ha_eq : a = x := by
        rw [← hsum]
        calc ∑ y ∈ X, w y • y = w x • x :=
              Finset.sum_eq_single x (fun y hy hne => by rw [hw_other y hy hne, zero_smul])
                (fun h => absurd hx h)
          _ = x := by rw [hwx, one_smul]
      exact hax ha_eq
    obtain ⟨y, hy, hyx, hwy⟩ := hex_y
    obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hx y hy hyx.symm
    have hℓa : ℓ x < ℓ a := by
      rw [← hsum, map_sum]
      have h1 : ∑ z ∈ X, w z * ℓ x < ∑ z ∈ X, w z * ℓ z :=
        Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left
          (hbound z (hPsubK (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz)))).1 (hw0 z hz))
          ⟨y, hy, mul_lt_mul_of_pos_left hlt hwy⟩
      have h2 : ∑ z ∈ X, w z * ℓ x = ℓ x := by rw [← Finset.sum_mul, hw1, one_mul]
      have h3 : ∑ z ∈ X, ℓ (w z • z) = ∑ z ∈ X, w z * ℓ z :=
        Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      calc ℓ x = ∑ z ∈ X, w z * ℓ x := h2.symm
        _ < ∑ z ∈ X, w z * ℓ z := h1
        _ = ∑ z ∈ X, ℓ (w z • z) := h3.symm
    have hℓb : ℓ x ≤ ℓ b := (hbound b (hPsubK hb)).1
    have hℓcomb : ℓ x = t * ℓ a + s * ℓ b := by
      rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : t * ℓ x < t * ℓ a := mul_lt_mul_of_pos_left hℓa ht
    have h2 : s * ℓ x ≤ s * ℓ b := mul_le_mul_of_nonneg_left hℓb hs.le
    have h3 : t * ℓ x + s * ℓ x = ℓ x := by rw [← add_mul, hts, one_mul]
    linarith
  -- Step 3: For any facet F = {w ∈ P | f w = M} of P (f ≠ 0, F nonempty, vectorSpan F = ker f),
  -- prove |X ∩ F| = 2^(d-1) AND every x ∈ X satisfies f x = M or f x = min_X f!
  have hker_dim : ∀ f : Euc d →ₗ[ℝ] ℝ, f ≠ 0 → Module.finrank ℝ (LinearMap.ker f) = d - 1 := by
    intro f hf
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = ⊤ := by
      obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
        by_contra h; push Not at h; exact hf (LinearMap.ext fun w => by simp [h w])
      rw [eq_top_iff]; intro c _; exact ⟨(c / f w) • w, by simp [map_smul, div_mul_cancel₀ c hw]⟩
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
    omega
  have hfacet_card : ∀ (f : Euc d →ₗ[ℝ] ℝ) (M : ℝ), f ≠ 0 →
      (∀ z ∈ P, f z ≤ M) → ({z ∈ P | f z = M}).Nonempty →
      vectorSpan ℝ {z ∈ P | f z = M} = LinearMap.ker f →
      (X.filter fun x => f x = M).card = 2 ^ (d - 1) := by
    intro f M hfne hfM hFne hFspan
    let F : Set (Euc d) := {z ∈ P | f z = M}
    let XF : Finset (Euc d) := X.filter fun x => f x = M
    have hF_eq : F = convexHull ℝ (XF : Set (Euc d)) :=
      exposedFace_convexHull_finset X f M fun x hx =>
        hfM x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    have hXFne : XF.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, convexHull_empty] at hF_eq
      exact hFne.ne_empty hF_eq
    obtain ⟨y₀, hy₀XF⟩ := hXFne
    have hy₀F : y₀ ∈ F := by
      rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hy₀XF)
    let Kker := LinearMap.ker f
    let kF : ℕ := Module.finrank ℝ Kker
    have hkF : kF = d - 1 := hker_dim f hfne
    let eF : Kker ≃ₗ[ℝ] (Fin kF → ℝ) := (Module.finBasis ℝ Kker).equivFun
    have hF_in_ker : ∀ z ∈ F, z - y₀ ∈ Kker := fun z hz => by
      change f (z - y₀) = 0; rw [map_sub, hz.2, hy₀F.2, sub_self]
    let QF : Set (Fin kF → ℝ) := {u | y₀ + ((eF.symm u : Kker) : Euc d) ∈ F}
    have hF_conv : Convex ℝ F := by
      rw [hF_eq]; exact convex_convexHull ℝ _
    have hF_comp : IsCompact F := by
      rw [hF_eq]; exact XF.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hQF_conv : Convex ℝ QF := by
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      show y₀ + ((eF.symm (a • u₁ + b • u₂) : Kker) : Euc d) ∈ F
      have heq : y₀ + ((eF.symm (a • u₁ + b • u₂) : Kker) : Euc d) =
          a • (y₀ + ((eF.symm u₁ : Kker) : Euc d)) + b • (y₀ + ((eF.symm u₂ : Kker) : Euc d)) := by
        rw [map_add, map_smul, map_smul, Submodule.coe_add,
          SetLike.val_smul, SetLike.val_smul, smul_add, smul_add]
        calc y₀ + (a • ((eF.symm u₁ : Kker) : Euc d) + b • ((eF.symm u₂ : Kker) : Euc d))
            = (a + b) • y₀ + (a • ((eF.symm u₁ : Kker) : Euc d) + b • ((eF.symm u₂ : Kker) : Euc d)) := by
                rw [hab, one_smul]
          _ = (a • y₀ + a • ((eF.symm u₁ : Kker) : Euc d)) +
                (b • y₀ + b • ((eF.symm u₂ : Kker) : Euc d)) := by rw [add_smul]; abel
      rw [heq]; exact hF_conv hu₁ hu₂ ha hb hab
    have hQF_comp : IsCompact QF := by
      haveI : CompactSpace F := isCompact_iff_compactSpace.mp hF_comp
      have hψ : Continuous (fun z : F => eF ⟨z.1 - y₀, hF_in_ker z.1 z.2⟩) :=
        eF.continuous_of_finiteDimensional.comp
          ((continuous_subtypeVal.sub continuous_const).subtype_mk _)
      have himg : QF = (fun z : F => eF ⟨z.1 - y₀, hF_in_ker z.1 z.2⟩) '' Set.univ := by
        ext u; constructor
        · intro hu
          refine ⟨⟨y₀ + ((eF.symm u : Kker) : Euc d), hu⟩, trivial, ?_⟩
          apply eF.symm.injective; apply Subtype.ext; simp
        · rintro ⟨⟨z, hz⟩, _, rfl⟩
          show y₀ + ((eF.symm (eF ⟨z - y₀, hF_in_ker z hz⟩) : Kker) : Euc d) ∈ F
          simpa using hz
      rw [himg]; exact isCompact_univ.image hψ
    have hQF_0 : (0 : Fin kF → ℝ) ∈ QF := by
      show y₀ + ((eF.symm 0 : Kker) : Euc d) ∈ F
      rw [map_zero, Submodule.coe_zero, add_zero]; exact hy₀F
    have hQF_span : Submodule.span ℝ QF = ⊤ := by
      rw [eq_top_iff]; intro u _
      have huK : ((eF.symm u : Kker) : Euc d) ∈ vectorSpan ℝ F := by
        rw [hFspan]; exact (eF.symm u).2
      have hsub : vectorSpan ℝ F ≤ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀} := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀}
        have : a - b = (a - y₀) - (b - y₀) := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
          (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hmap : ∀ w ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀},
          ∃ hw : w ∈ Kker, eF ⟨w, hw⟩ ∈ Submodule.span ℝ QF := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨z, hz, rfl⟩
          refine ⟨hF_in_ker z hz, Submodule.subset_span ?_⟩
          show y₀ + ((eF.symm (eF ⟨z - y₀, hF_in_ker z hz⟩) : Kker) : Euc d) ∈ F
          simpa using hz
        · refine ⟨Kker.zero_mem, ?_⟩
          have : eF ⟨0, Kker.zero_mem⟩ = 0 := map_zero eF
          rw [this]; exact Submodule.zero_mem _
        · rintro a b _ _ ⟨haK, ha⟩ ⟨hbK, hb⟩
          exact ⟨Kker.add_mem haK hbK, by
            have : (⟨a + b, Kker.add_mem haK hbK⟩ : Kker) = ⟨a, haK⟩ + ⟨b, hbK⟩ := rfl
            rw [this, map_add]; exact Submodule.add_mem _ ha hb⟩
        · rintro c a _ ⟨haK, ha⟩
          exact ⟨Kker.smul_mem c haK, by
            have : (⟨c • a, Kker.smul_mem c haK⟩ : Kker) = c • ⟨a, haK⟩ := rfl
            rw [this, map_smul]; exact Submodule.smul_mem _ c ha⟩
      obtain ⟨hwK, hwin⟩ := hmap _ (hsub huK)
      have : eF ⟨((eF.symm u : Kker) : Euc d), hwK⟩ = u := by
        have : (⟨((eF.symm u : Kker) : Euc d), hwK⟩ : Kker) = eF.symm u := Subtype.ext rfl
        rw [this, LinearEquiv.apply_symm_apply]
      rwa [this] at hwin
    have hQF_body : IsConvexBody QF :=
      ⟨hQF_conv, hQF_comp, interior_nonempty_of_convex_span_eq_top hQF_conv hQF_0 hQF_span⟩
    let xQF : Euc d → (Fin kF → ℝ) := fun x =>
      if hx : x ∈ F then eF ⟨x - y₀, hF_in_ker x hx⟩ else 0
    have hxQF_eq : ∀ x ∈ F, y₀ + ((eF.symm (xQF x) : Kker) : Euc d) = x := fun x hx => by
      simp [xQF, hx]
    let QFx : Euc d → Set (Fin kF → ℝ) := fun x =>
      (fun u => (1 / 2 : ℝ) • xQF x + (1 / 2 : ℝ) • u) '' QF
    have hQFx_sub : ∀ x ∈ XF, QFx x ⊆ QF := by
      rintro x hx _ ⟨u, hu, rfl⟩
      have hxF : x ∈ F := by rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
      have hxmem : xQF x ∈ QF := by show y₀ + _ ∈ F; rwa [hxQF_eq x hxF]
      exact hQF_conv hxmem hu (by norm_num) (by norm_num) (by norm_num)
    have hQFx_vol : ∀ x ∈ XF, volume (QFx x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF := by
      intro x _
      have h1 : QFx x = (fun z => (1 / 2 : ℝ) • xQF x + z) '' ((1 / 2 : ℝ) • QF) := by
        ext z; simp only [QFx, Set.mem_image, Set.mem_smul_set]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨(1 / 2 : ℝ) • y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      rw [h1]
      have h2 : volume ((fun z => (1 / 2 : ℝ) • xQF x + z) '' ((1 / 2 : ℝ) • QF)) =
          volume ((1 / 2 : ℝ) • QF) := by
        simpa using Measure.addHaar_image_add_left volume ((1 / 2 : ℝ) • QF) ((1 / 2 : ℝ) • xQF x)
      rw [h2, Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) kF)]
    have hQFx_int_vol : ∀ x ∈ XF, volume (interior (QFx x)) = volume (QFx x) := by
      intro x _
      have hbody : IsConvexBody (QFx x) := by
        have : QFx x = halfShiftAff (xQF x) '' QF := rfl
        rw [this]; exact hQF_body.affine_image (halfShiftAff (xQF x))
      have hfr0 := volume_frontier_eq_zero_of_isConvexBody hbody
      have hdiff : QFx x = interior (QFx x) ∪ frontier (QFx x) := by
        rw [hbody.frontier_eq_sdiff, Set.union_diff_cancel interior_subset]
      have hdisj : Disjoint (interior (QFx x)) (frontier (QFx x)) := by
        rw [hbody.frontier_eq_sdiff]; exact disjoint_sdiff_self_right
      calc volume (interior (QFx x))
          = volume (interior (QFx x)) + volume (frontier (QFx x)) := by rw [hfr0, add_zero]
        _ = volume (interior (QFx x) ∪ frontier (QFx x)) :=
            (measure_union hdisj isClosed_frontier.measurableSet).symm
        _ = volume (QFx x) := by rw [← hdiff]
    have hQFx_disj : Set.PairwiseDisjoint (XF : Set (Euc d)) (fun x => interior (QFx x)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
      have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
      have hxF : x ∈ F := by rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
      have hyF : y ∈ F := by rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
      obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip x hxX y hyX hxy
      let ℓF : (Fin kF → ℝ) →ₗ[ℝ] ℝ := ℓ.comp (Kker.subtype.comp eF.symm.toLinearMap)
      have hℓF_eval : ∀ w, ℓF w = ℓ (y₀ + ((eF.symm w : Kker) : Euc d)) - ℓ y₀ := fun w => by
        change ℓ ((eF.symm w : Kker) : Euc d) = _; rw [map_add]; ring
      have hℓF_ne : ℓF ≠ 0 := by
        intro h0
        have h1 : ℓF (xQF x) = 0 := congrArg (fun g : (Fin kF → ℝ) →ₗ[ℝ] ℝ => g (xQF x)) h0
        have h2 : ℓF (xQF y) = 0 := congrArg (fun g : (Fin kF → ℝ) →ₗ[ℝ] ℝ => g (xQF y)) h0
        rw [hℓF_eval, hxQF_eq x hxF] at h1
        rw [hℓF_eval, hxQF_eq y hyF] at h2
        linarith
      have hle_x : ∀ w ∈ QFx x, ℓF w ≤ (ℓ x + ℓ y) / 2 - ℓ y₀ := by
        rintro _ ⟨u, hu, rfl⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓF_eval, hxQF_eq x hxF, hℓF_eval]
        linarith [(hbound _ (hPsubK hu.1)).2]
      have hge_y : ∀ w ∈ QFx y, (-ℓF) w ≤ -((ℓ x + ℓ y) / 2 - ℓ y₀) := by
        rintro _ ⟨u, hu, rfl⟩
        change -ℓF _ ≤ _
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓF_eval, hxQF_eq y hyF, hℓF_eval]
        linarith [(hbound _ (hPsubK hu.1)).1]
      have h1 := linearMap_lt_of_mem_interior hℓF_ne hle_x hzx
      have h2 := linearMap_lt_of_mem_interior (neg_ne_zero.mpr hℓF_ne) hge_y hzy
      change -ℓF z < _ at h2
      linarith
    have hQF_cover : QF ⊆ ⋃ x ∈ XF, QFx x := by
      intro u hu
      have hzP : y₀ + ((eF.symm u : Kker) : Euc d) ∈ P := hu.1
      rw [hP_cover] at hzP
      obtain ⟨x, hxX, w, hwP, hzw⟩ := Set.mem_iUnion₂.mp hzP
      have hfz : f (y₀ + ((eF.symm u : Kker) : Euc d)) = M := hu.2
      rw [← hzw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfz
      have hfxM : f x ≤ M := hfM x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxX))
      have hfwM : f w ≤ M := hfM w hwP
      have hfx_eq : f x = M := by linarith
      have hfw_eq : f w = M := by linarith
      have hxXF : x ∈ XF := Finset.mem_filter.mpr ⟨hxX, hfx_eq⟩
      have hxF : x ∈ F := ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hxX), hfx_eq⟩
      have hwF : w ∈ F := ⟨hwP, hfw_eq⟩
      refine Set.mem_iUnion₂.mpr ⟨x, hxXF, xQF w, by show y₀ + _ ∈ F; rwa [hxQF_eq w hwF], ?_⟩
      apply eF.symm.injective; apply Subtype.ext
      have h1 : y₀ + ((eF.symm ((1 / 2 : ℝ) • xQF x + (1 / 2 : ℝ) • xQF w) : Kker) : Euc d) =
          (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w := by
        rw [map_add, map_smul, map_smul, Submodule.coe_add,
          SetLike.val_smul, SetLike.val_smul]
        have hx1 := hxQF_eq x hxF
        have hw1 := hxQF_eq w hwF
        have : ((eF.symm (xQF x) : Kker) : Euc d) = x - y₀ := by
          calc ((eF.symm (xQF x) : Kker) : Euc d) = (y₀ + ((eF.symm (xQF x) : Kker) : Euc d)) - y₀ := by abel
            _ = x - y₀ := by rw [hx1]
        have : ((eF.symm (xQF w) : Kker) : Euc d) = w - y₀ := by
          calc ((eF.symm (xQF w) : Kker) : Euc d) = (y₀ + ((eF.symm (xQF w) : Kker) : Euc d)) - y₀ := by abel
            _ = w - y₀ := by rw [hw1]
        rw [‹((eF.symm (xQF x) : Kker) : Euc d) = x - y₀›,
            ‹((eF.symm (xQF w) : Kker) : Euc d) = w - y₀›]
        module
      have h2 := h1.trans hzw
      exact add_left_cancel h2
    have hvolQF_pos : 0 < volume QF :=
      (isOpen_interior.measure_pos volume hQF_body.interior_nonempty).trans_le
        (measure_mono interior_subset)
    have hvolQF_fin : volume QF ≠ ⊤ := hQF_comp.measure_lt_top.ne
    have hle1 : (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) ≤ 1 := by
      have hsum : ∑ x ∈ XF, volume (interior (QFx x)) ≤ volume QF := by
        rw [← measure_biUnion_finset hQFx_disj (fun _ _ => isOpen_interior.measurableSet)]
        exact measure_mono (Set.iUnion₂_subset fun x hx => interior_subset.trans (hQFx_sub x hx))
      have hsum_eq : ∑ x ∈ XF, volume (interior (QFx x)) =
          (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF := by
        calc ∑ x ∈ XF, volume (interior (QFx x))
            = ∑ x ∈ XF, ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF :=
              Finset.sum_congr rfl fun x hx => by rw [hQFx_int_vol x hx, hQFx_vol x hx]
          _ = (XF.card : ENNReal) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF := by ring
      rw [hsum_eq] at hsum
      exact (ENNReal.mul_le_mul_iff_left hvolQF_pos.ne' hvolQF_fin).mp (by simpa using hsum)
    have hge1 : 1 ≤ (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) := by
      have hcov : volume QF ≤ ∑ x ∈ XF, volume (QFx x) :=
        (measure_mono hQF_cover).trans (measure_biUnion_finset_le XF QFx)
      have hsum_eq : ∑ x ∈ XF, volume (QFx x) =
          (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF := by
        calc ∑ x ∈ XF, volume (QFx x)
            = ∑ x ∈ XF, ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF :=
              Finset.sum_congr rfl fun x hx => hQFx_vol x hx
          _ = (XF.card : ENNReal) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) * volume QF := by ring
      rw [hsum_eq] at hcov
      exact (ENNReal.mul_le_mul_iff_left hvolQF_pos.ne' hvolQF_fin).mp (by simpa using hcov)
    have heq1 : (XF.card : ENNReal) * ENNReal.ofReal ((1 / 2 : ℝ) ^ kF) = 1 :=
      le_antisymm hle1 hge1
    have hreal : (XF.card : ℝ) * (1 / 2 : ℝ) ^ kF = 1 := by
      have h1 : ENNReal.ofReal ((XF.card : ℝ) * (1 / 2 : ℝ) ^ kF) = ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, heq1, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one).mp h1
    have hnat : (XF.card : ℝ) = (2 : ℝ) ^ kF := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ kF := by positivity
      have : (XF.card : ℝ) * ((2 : ℝ) ^ kF)⁻¹ = 1 := by simpa [one_div, inv_pow] using hreal
      calc (XF.card : ℝ) = (XF.card : ℝ) * ((2 : ℝ) ^ kF)⁻¹ * (2 : ℝ) ^ kF := by
            field_simp [hpos.ne']
        _ = (2 : ℝ) ^ kF := by rw [this, one_mul]
    rw [← hkF]
    exact_mod_cast hnat
  -- Step 4: Parallel opposite facet: for any facet (f, M), every x ∈ X has f x = M or f x = min_X f
  have hfacet_dichotomy : ∀ (f : Euc d →ₗ[ℝ] ℝ) (M : ℝ), f ≠ 0 →
      (∀ z ∈ P, f z ≤ M) → ({z ∈ P | f z = M}).Nonempty →
      vectorSpan ℝ {z ∈ P | f z = M} = LinearMap.ker f →
      ∃ m : ℝ, m < M ∧ (∀ z ∈ P, m ≤ f z) ∧ ∀ x ∈ X, f x = M ∨ f x = m := by
    intro f M hfne hfM hFne hFspan
    let F : Set (Euc d) := {z ∈ P | f z = M}
    let XF : Finset (Euc d) := X.filter fun x => f x = M
    have hF_eq : F = convexHull ℝ (XF : Set (Euc d)) :=
      exposedFace_convexHull_finset X f M fun x hx =>
        hfM x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
    have hXFcard : XF.card = 2 ^ (d - 1) := hfacet_card f M hfne hfM hFne hFspan
    -- Pick z_min ∈ X minimizing f on X (hence on P)
    obtain ⟨z_min, hz_min_X, hz_min_le⟩ := X.exists_min_image f ⟨x₀, hx₀⟩
    let m : ℝ := f z_min
    have hfm : ∀ z ∈ P, m ≤ f z := by
      intro z hz
      obtain ⟨w, hw0, hw1, hsum⟩ := (mem_convexHull_finset_iff X).mp hz
      rw [← hsum, map_sum]
      calc m = ∑ x ∈ X, w x * m := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ x ∈ X, w x * f x := Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hz_min_le x hx) (hw0 x hx)
        _ = ∑ x ∈ X, f (w x • x) := Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
    have hm_lt_M : m < M := by
      obtain ⟨p₀, hp₀⟩ := hP_body.interior_nonempty
      have h1 : f p₀ < M := linearMap_lt_of_mem_interior hfne hfM hp₀
      have h2 : m ≤ f p₀ := hfm p₀ (interior_subset hp₀)
      linarith
    -- Show F' = {z ∈ P | f z = m} satisfies vectorSpan ℝ F' = LinearMap.ker f
    let F' : Set (Euc d) := {z ∈ P | f z = m}
    have hF'ne : F'.Nonempty := ⟨z_min, subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_min_X), rfl⟩
    have hF'_vs_le : vectorSpan ℝ F' ≤ LinearMap.ker f := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro w ⟨a, ha, b, hb, rfl⟩
      change f (a - b) = 0; rw [map_sub, ha.2, hb.2, sub_self]
    have hF'_span : vectorSpan ℝ F' = LinearMap.ker f := by
      -- Set up coordinates on ker f to use interior of F
      have hXFne : XF.Nonempty := Finset.card_pos.mp (by rw [hXFcard]; positivity)
      obtain ⟨y₀, hy₀XF⟩ := hXFne
      have hy₀F : y₀ ∈ F := by rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hy₀XF)
      let Kker := LinearMap.ker f
      let kF : ℕ := Module.finrank ℝ Kker
      let eF : Kker ≃ₗ[ℝ] (Fin kF → ℝ) := (Module.finBasis ℝ Kker).equivFun
      have hF_in_ker : ∀ z ∈ F, z - y₀ ∈ Kker := fun z hz => by
        change f (z - y₀) = 0; rw [map_sub, hz.2, hy₀F.2, sub_self]
      let QF : Set (Fin kF → ℝ) := {u | y₀ + ((eF.symm u : Kker) : Euc d) ∈ F}
      have hF_conv : Convex ℝ F := by rw [hF_eq]; exact convex_convexHull ℝ _
      have hQF_conv : Convex ℝ QF := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        show y₀ + ((eF.symm (a • u₁ + b • u₂) : Kker) : Euc d) ∈ F
        have heq : y₀ + ((eF.symm (a • u₁ + b • u₂) : Kker) : Euc d) =
            a • (y₀ + ((eF.symm u₁ : Kker) : Euc d)) + b • (y₀ + ((eF.symm u₂ : Kker) : Euc d)) := by
          rw [map_add, map_smul, map_smul, Submodule.coe_add,
            SetLike.val_smul, SetLike.val_smul, smul_add, smul_add]
          calc y₀ + (a • ((eF.symm u₁ : Kker) : Euc d) + b • ((eF.symm u₂ : Kker) : Euc d))
              = (a + b) • y₀ + (a • ((eF.symm u₁ : Kker) : Euc d) + b • ((eF.symm u₂ : Kker) : Euc d)) := by
                  rw [hab, one_smul]
            _ = (a • y₀ + a • ((eF.symm u₁ : Kker) : Euc d)) +
                  (b • y₀ + b • ((eF.symm u₂ : Kker) : Euc d)) := by rw [add_smul]; abel
        rw [heq]; exact hF_conv hu₁ hu₂ ha hb hab
      have hQF_0 : (0 : Fin kF → ℝ) ∈ QF := by
        show y₀ + ((eF.symm 0 : Kker) : Euc d) ∈ F
        rw [map_zero, Submodule.coe_zero, add_zero]; exact hy₀F
      have hQF_span : Submodule.span ℝ QF = ⊤ := by
        rw [eq_top_iff]; intro u _
        have huK : ((eF.symm u : Kker) : Euc d) ∈ vectorSpan ℝ F := by
          rw [hFspan]; exact (eF.symm u).2
        have hsub : vectorSpan ℝ F ≤ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀} := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨a, ha, b, hb, rfl⟩
          change a - b ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀}
          have : a - b = (a - y₀) - (b - y₀) := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
            (Submodule.subset_span ⟨b, hb, rfl⟩)
        have hmap : ∀ w ∈ Submodule.span ℝ {v : Euc d | ∃ z ∈ F, v = z - y₀},
            ∃ hw : w ∈ Kker, eF ⟨w, hw⟩ ∈ Submodule.span ℝ QF := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨z, hz, rfl⟩
            refine ⟨hF_in_ker z hz, Submodule.subset_span ?_⟩
            show y₀ + ((eF.symm (eF ⟨z - y₀, hF_in_ker z hz⟩) : Kker) : Euc d) ∈ F
            simpa using hz
          · refine ⟨Kker.zero_mem, ?_⟩
            have : eF ⟨0, Kker.zero_mem⟩ = 0 := map_zero eF
            rw [this]; exact Submodule.zero_mem _
          · rintro a b _ _ ⟨haK, ha⟩ ⟨hbK, hb⟩
            exact ⟨Kker.add_mem haK hbK, by
              have : (⟨a + b, Kker.add_mem haK hbK⟩ : Kker) = ⟨a, haK⟩ + ⟨b, hbK⟩ := rfl
              rw [this, map_add]; exact Submodule.add_mem _ ha hb⟩
          · rintro c a _ ⟨haK, ha⟩
            exact ⟨Kker.smul_mem c haK, by
              have : (⟨c • a, Kker.smul_mem c haK⟩ : Kker) = c • ⟨a, haK⟩ := rfl
              rw [this, map_smul]; exact Submodule.smul_mem _ c ha⟩
        obtain ⟨hwK, hwin⟩ := hmap _ (hsub huK)
        have : eF ⟨((eF.symm u : Kker) : Euc d), hwK⟩ = u := by
          have : (⟨((eF.symm u : Kker) : Euc d), hwK⟩ : Kker) = eF.symm u := Subtype.ext rfl
          rw [this, LinearEquiv.apply_symm_apply]
        rwa [this] at hwin
      have hQF_int_ne : (interior QF).Nonempty :=
        interior_nonempty_of_convex_span_eq_top hQF_conv hQF_0 hQF_span
      -- Every w = (1/2) z_min + (1/2) y with y ∈ relint F lies in ⋃ x ∈ XF, (1/2) x + (1/2) F'
      have hcover_mid : ∀ u ∈ interior QF,
          ∃ x ∈ XF, ∃ y' ∈ F',
            (1 / 2 : ℝ) • z_min + (1 / 2 : ℝ) • (y₀ + ((eF.symm u : Kker) : Euc d)) =
              (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y' := by
        intro u hu
        let y : Euc d := y₀ + ((eF.symm u : Kker) : Euc d)
        have hyF : y ∈ F := interior_subset (s := QF) hu
        let w : Euc d := (1 / 2 : ℝ) • z_min + (1 / 2 : ℝ) • y
        have hwP : w ∈ P := hPconv (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_min_X)) hyF.1
          (by norm_num) (by norm_num) (by norm_num)
        -- Helper: for any h ∈ Kker, y + t • h ∈ F for all small t
        have hy_relint : ∀ h : Kker, ∃ δ : ℝ, 0 < δ ∧
            ∀ t : ℝ, |t| < δ → y + t • (h : Euc d) ∈ F := by
          intro h
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
          let δ : ℝ := r / (‖eF h‖ + 1)
          refine ⟨δ, by positivity, fun t ht => ?_⟩
          have hmem : u + t • eF h ∈ QF := interior_subset <| hball <| by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            calc |t| * ‖eF h‖ ≤ |t| * (‖eF h‖ + 1) := by gcongr; linarith
              _ < δ * (‖eF h‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
              _ = r := by dsimp [δ]; field_simp [show ‖eF h‖ + 1 ≠ 0 by positivity]
          show y + t • (h : Euc d) ∈ F
          have : y + t • (h : Euc d) = y₀ + ((eF.symm (u + t • eF h) : Kker) : Euc d) := by
            rw [map_add, map_smul, LinearEquiv.symm_apply_apply, Submodule.coe_add,
              SetLike.val_smul]; dsimp [y]; abel
          rw [this]; exact hmem
        -- Claim 1: w ∈ interior P
        have hw_int : w ∈ interior P := by
          by_contra hw_not
          have hw_fr : w ∈ frontier P := by rw [hP_body.frontier_eq_sdiff]; exact ⟨hwP, hw_not⟩
          obtain ⟨g, _, hgne, hgmax⟩ := exists_isOutwardNormal_of_mem_frontier hP_body hw_fr
          have hgz_le : g z_min ≤ g w := hgmax z_min (subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_min_X))
          have hgy_le : g y ≤ g w := hgmax y hyF.1
          have hgw_eq : g w = (1 / 2 : ℝ) * g z_min + (1 / 2 : ℝ) * g y := by
            dsimp [w]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hgz_eq : g z_min = g w := by linarith
          have hgy_eq : g y = g w := by linarith
          have hg_ker : ∀ h : Kker, g (h : Euc d) = 0 := by
            intro h
            obtain ⟨δ, hδ, hseg⟩ := hy_relint h
            have h1 := hgmax (y + (δ / 2) • (h : Euc d)) (hseg (δ / 2) (by
              rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)).1
            have h2 := hgmax (y + (-(δ / 2)) • (h : Euc d)) (hseg (-(δ / 2)) (by
              rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)).1
            rw [map_add, map_smul, smul_eq_mul, hgy_eq] at h1 h2
            nlinarith
          apply hgne
          ext v
          let c : ℝ := f v / (M - m)
          have hv_ker : v - c • (y - z_min) ∈ Kker := by
            change f (v - c • (y - z_min)) = 0
            rw [map_sub, map_smul, map_sub, smul_eq_mul, hyF.2]
            change f v - (f v / (M - m)) * (M - m) = 0
            rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hm_lt_M.ne'), sub_self]
          have hgv := hg_ker ⟨v - c • (y - z_min), hv_ker⟩
          change g (v - c • (y - z_min)) = 0 at hgv
          rw [map_sub, map_smul, map_sub, smul_eq_mul, hgy_eq, hgz_eq, sub_self, mul_zero,
            sub_zero] at hgv
          exact hgv
        -- Claim 2: Approach w from {f > (M + m) / 2} along u₀ = y - z_min
        let u₀ : Euc d := y - z_min
        have hfu₀ : f u₀ = M - m := by dsimp [u₀, m]; rw [map_sub, hyF.2]
        obtain ⟨ρ, hρ, hball_w⟩ := Metric.isOpen_iff.mp isOpen_interior w hw_int
        have hu₀_ne : u₀ ≠ 0 := fun h0 => by
          rw [h0, map_zero] at hfu₀; linarith
        let eps : ℕ → ℝ := fun j => ρ / (2 * ‖u₀‖ * ((j : ℝ) + 1))
        have heps_pos : ∀ j, 0 < eps j := fun j => by
          dsimp [eps]; positivity
        have hpt_in_P : ∀ j : ℕ, w + eps j • u₀ ∈ P := fun j => interior_subset <| hball_w <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (heps_pos j).le]
          dsimp [eps]
          have h1 : ρ / (2 * ‖u₀‖ * ((j : ℝ) + 1)) * ‖u₀‖ = ρ / (2 * ((j : ℝ) + 1)) := by
            field_simp [norm_ne_zero_iff.mpr hu₀_ne]
          rw [h1]
          have h2 : ρ / (2 * ((j : ℝ) + 1)) ≤ ρ / 2 := by
            apply div_le_div_of_nonneg_left hρ.le two_pos
            linarith [Nat.cast_nonneg (α := ℝ) j]
          linarith [half_lt_self hρ]
        -- By pigeonhole over finite X, some x ∈ X has w + eps j • u₀ ∈ Px x for infinitely many j
        have hchoose : ∀ j : ℕ, ∃ x ∈ X, w + eps j • u₀ ∈ Px x := fun j => by
          have hmem := hpt_in_P j
          rw [hP_cover] at hmem
          obtain ⟨x, hx, hmem'⟩ := Set.mem_iUnion₂.mp hmem
          exact ⟨x, hx, hmem'⟩
        choose seq_x hseq_x_X hseq_x_mem using hchoose
        have hinf : ∃ x ∈ X, {j : ℕ | seq_x j = x}.Infinite := by
          have hcov : (Set.univ : Set ℕ) ⊆ ⋃ x ∈ X, {j : ℕ | seq_x j = x} := fun j _ =>
            Set.mem_biUnion (hseq_x_X j) rfl
          by_contra hall; push Not at hall
          have hfin : (⋃ x ∈ X, {j : ℕ | seq_x j = x}).Finite :=
            X.finite_toSet.biUnion fun x hx => hall x (Finset.mem_coe.mp hx)
          exact Set.infinite_univ (hfin.subset hcov)
        obtain ⟨x, hxX, hxinf⟩ := hinf
        have hPx_closed : IsClosed (Px x) :=
          (hPcomp.image (continuous_const.add (continuous_const_smul _))).isClosed
        -- w ∈ Px x since w + eps j • u₀ → w
        have hw_Px : w ∈ Px x := by
          rw [← hPx_closed.closure_eq, Metric.mem_closure_iff]
          intro δ hδ
          -- Find j ∈ {j | seq_x j = x} with eps j * ‖u₀‖ < δ
          obtain ⟨j, hj_eq, hj_large⟩ := hxinf.exists_gt (Nat.ceil (ρ / (2 * δ)))
          refine ⟨w + eps j • u₀, hj_eq ▸ hseq_x_mem j, ?_⟩
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (heps_pos j).le]
          dsimp [eps]
          have h1 : ρ / (2 * ‖u₀‖ * ((j : ℝ) + 1)) * ‖u₀‖ = ρ / (2 * ((j : ℝ) + 1)) := by
            field_simp [norm_ne_zero_iff.mpr hu₀_ne]
          rw [h1]
          have hj_gt : ρ / (2 * δ) < (j : ℝ) + 1 := by
            have hle : ρ / (2 * δ) ≤ (Nat.ceil (ρ / (2 * δ)) : ℝ) := Nat.le_ceil _
            have hlt : (Nat.ceil (ρ / (2 * δ)) : ℝ) < (j : ℝ) := by exact_mod_cast hj_large
            linarith
          rw [div_lt_iff₀ (by positivity)]
          have h2 : ρ < δ * (2 * ((j : ℝ) + 1)) := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hj_gt
            linarith
          linarith
        -- Px x has a point with f > (M + m) / 2, so x ≠ z_min
        obtain ⟨j₀, hj₀⟩ := hxinf.nonempty
        have hgt_mid : (M + m) / 2 < f (w + eps j₀ • u₀) := by
          have hfw : f w = (M + m) / 2 := by
            dsimp [w, m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyF.2]; ring
          rw [map_add, map_smul, smul_eq_mul, hfw, hfu₀]
          have : 0 < eps j₀ * (M - m) := mul_pos (heps_pos j₀) (sub_pos.mpr hm_lt_M)
          linarith
        have hxz : x ≠ z_min := by
          intro hEq
          subst hEq
          have hmem : w + eps j₀ • u₀ ∈ Px x := hj₀ ▸ hseq_x_mem j₀
          rcases hmem with ⟨q, hqP, hqeq⟩
          have hfq : f (w + eps j₀ • u₀) ≤ (M + m) / 2 := by
            rw [← hqeq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have h1 := hfM q hqP
            change (1 / 2 : ℝ) * m + (1 / 2 : ℝ) * f q ≤ (M + m) / 2
            linarith
          linarith
        -- Claim 3: f v ≥ (M + m) / 2 for ALL v ∈ Px x
        have hPx_ge : ∀ v ∈ Px x, (M + m) / 2 ≤ f v := by
          intro v hvPx
          by_contra hlt_v
          push Not at hlt_v
          -- Perturb v into interior (Px x) while keeping f < (M + m) / 2
          have hPx_body : IsConvexBody (Px x) := by
            have : Px x = halfShiftAff x '' P := rfl
            rw [this]; exact hP_body.affine_image (halfShiftAff x)
          obtain ⟨a, ha_int⟩ := hPx_body.interior_nonempty
          -- Pick s ∈ (0, 1) small enough that v' = (1-s)•v + s•a ∈ interior (Px x) has f v' < (M + m) / 2
          have hf_v_lt : 0 < (M + m) / 2 - f v := sub_pos.mpr hlt_v
          let s : ℝ := min (1 / 2 : ℝ) (((M + m) / 2 - f v) / (2 * (|f a - f v| + 1)))
          have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
          have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          let v' : Euc d := (1 - s) • v + s • a
          have hv'_int : v' ∈ interior (Px x) :=
            hPx_body.convex.openSegment_interior_closure_subset_interior ha_int
              (subset_closure hvPx) ⟨s, 1 - s, hs0, sub_pos.mpr hs1, by ring, by dsimp [v']; abel⟩
          have hfv' : f v' < (M + m) / 2 := by
            dsimp [v']; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            have hstep : s * (f a - f v) ≤ s * |f a - f v| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
            have hstep2 : s * |f a - f v| < ((M + m) / 2 - f v) / 2 := by
              calc s * |f a - f v|
                  ≤ (((M + m) / 2 - f v) / (2 * (|f a - f v| + 1))) * |f a - f v| :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
                _ < (((M + m) / 2 - f v) / (2 * (|f a - f v| + 1))) * (|f a - f v| + 1) := by
                    gcongr; linarith
                _ = ((M + m) / 2 - f v) / 2 := by
                    field_simp [show |f a - f v| + 1 ≠ 0 by positivity]
            linarith
          -- Move slightly from w toward v': w + t • (v' - w) ∈ interior (Px x) ∩ interior (Px z_min)!
          let d_vec : Euc d := v' - w
          have hfd : f d_vec < 0 := by
            have hfw : f w = (M + m) / 2 := by
              dsimp [w, m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyF.2]; ring
            dsimp [d_vec]; rw [map_sub, hfw]; linarith
          obtain ⟨p₀, hp₀⟩ := hP_body.interior_nonempty
          have hfp₀_lt : f p₀ < M := linearMap_lt_of_mem_interior hfne hfM hp₀
          let c : ℝ := f d_vec / (f p₀ - M)
          have hc_pos : 0 < c := div_pos_of_neg_of_neg hfd (sub_neg.mpr hfp₀_lt)
          have hh_ker : d_vec - c • (p₀ - y) ∈ Kker := by
            change f (d_vec - c • (p₀ - y)) = 0
            have h1 : f (d_vec - c • (p₀ - y)) = f d_vec - c * (f p₀ - f y) := by
              rw [map_sub f d_vec, map_smul, smul_eq_mul, map_sub f p₀ y]
            rw [h1, hyF.2]
            dsimp [c]
            rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hfp₀_lt.ne), sub_self]
          let h : Kker := ⟨d_vec - c • (p₀ - y), hh_ker⟩
          obtain ⟨δh, hδh, hy_h⟩ := hy_relint h
          let t : ℝ := min (1 / 2 : ℝ) (min (1 / (4 * c)) (δh / 8))
          have ht0 : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
          have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have h2tc : 2 * t * c ≤ 1 / 2 := by
            have htle : t ≤ 1 / (4 * c) := (min_le_right _ _).trans (min_le_left _ _)
            have h1 : 2 * t * c ≤ 2 * (1 / (4 * c)) * c := by nlinarith
            have hcalc : 2 * (1 / (4 * c)) * c = 1 / 2 := by field_simp [hc_pos.ne']; ring
            linarith
          have h2tc_lt1 : 2 * t * c < 1 := by linarith
          have h2tc_pos : 0 < 2 * t * c := by positivity
          let coeff : ℝ := 2 * t / (1 - 2 * t * c)
          have hcoeff_abs : |coeff| < δh := by
            have hden : 1 / 2 ≤ 1 - 2 * t * c := by linarith
            have hpos : 0 ≤ coeff := div_nonneg (by positivity) (by linarith)
            rw [abs_of_nonneg hpos]
            have htle : t ≤ δh / 8 := (min_le_right _ _).trans (min_le_right _ _)
            dsimp [coeff]
            rw [div_lt_iff₀ (by linarith)]
            nlinarith
          have hy1_mem : y + coeff • (h : Euc d) ∈ P := (hy_h coeff hcoeff_abs).1
          -- Show y + (2*t) • d_vec ∈ interior P
          have hy_step_int : y + (2 * t) • d_vec ∈ interior P := by
            have hcomb : y + (2 * t) • d_vec =
                (2 * t * c) • p₀ + (1 - 2 * t * c) • (y + coeff • (h : Euc d)) := by
              have hd_eq : d_vec = c • (p₀ - y) + (h : Euc d) := by dsimp [h]; abel
              have hmul : (1 - 2 * t * c) * coeff = 2 * t := by
                dsimp [coeff]; field_simp [show 1 - 2 * t * c ≠ 0 by linarith]
              calc y + (2 * t) • d_vec
                  = y + (2 * t) • (c • (p₀ - y) + (h : Euc d)) := by rw [hd_eq]
                _ = (2 * t * c) • p₀ + (1 - 2 * t * c) • y + (2 * t) • (h : Euc d) := by module
                _ = (2 * t * c) • p₀ + (1 - 2 * t * c) • y + ((1 - 2 * t * c) * coeff) • (h : Euc d) := by
                    rw [hmul]
                _ = (2 * t * c) • p₀ + (1 - 2 * t * c) • (y + coeff • (h : Euc d)) := by
                    module
            rw [hcomb]
            exact hP_body.convex.openSegment_interior_closure_subset_interior hp₀
              (subset_closure hy1_mem)
              ⟨2 * t * c, 1 - 2 * t * c, h2tc_pos, sub_pos.mpr h2tc_lt1, by ring, rfl⟩
          -- Hence w + t • d_vec ∈ interior (Px z_min)
          have hmem_z : w + t • d_vec ∈ interior (Px z_min) := by
            have hPxz : Px z_min = (affineEquivHomeo (halfShiftAff z_min)) '' P := rfl
            rw [hPxz, ← (affineEquivHomeo (halfShiftAff z_min)).image_interior P]
            refine ⟨y + (2 * t) • d_vec, hy_step_int, ?_⟩
            change (1 / 2 : ℝ) • z_min + (1 / 2 : ℝ) • (y + (2 * t) • d_vec) = w + t • d_vec
            dsimp [w]; module
          -- Also w + t • d_vec ∈ interior (Px x)
          have hmem_x : w + t • d_vec ∈ interior (Px x) := by
            have hseg : w + t • d_vec ∈ openSegment ℝ v' w :=
              ⟨t, 1 - t, ht0, sub_pos.mpr ht1, by ring, by dsimp [d_vec]; module⟩
            exact hPx_body.convex.openSegment_interior_closure_subset_interior hv'_int
              (subset_closure hw_Px) hseg
          exact Set.disjoint_left.mp (hPx_disj x hxX z_min hz_min_X hxz) hmem_x hmem_z
        -- From hPx_ge: f x = M (so x ∈ XF) and w = (1/2) x + (1/2) y' with y' ∈ F'!
        have hfx_eq : f x = M := by
          have hmem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z_min ∈ Px x :=
            ⟨z_min, subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_min_X), rfl⟩
          have hge := hPx_ge _ hmem
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hge
          have hle := hfM x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxX))
          change (M + m) / 2 ≤ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * m at hge
          linarith
        rcases hw_Px with ⟨y', hy'P, hy'eq⟩
        have hfy' : f y' = m := by
          have hfw : f w = (M + m) / 2 := by
            dsimp [w, m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyF.2]; ring
          rw [← hy'eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx_eq] at hfw
          have hge := hfm y' hy'P
          linarith
        exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hfx_eq⟩, y', ⟨hy'P, hfy'⟩, hy'eq.symm⟩
      -- If vectorSpan ℝ F' ≠ Kker, then in Fin kF → ℝ, interior QF is covered by finitely many
      -- translates of a proper submodule, which has Lebesgue measure 0, contradiction!
      by_contra hne_ker
      let W' : Submodule ℝ (Fin kF → ℝ) :=
        ((vectorSpan ℝ F').comap Kker.subtype).map eF.toLinearMap
      have hW'_ne : W' ≠ ⊤ := by
        intro htop
        apply hne_ker
        apply le_antisymm hF'_vs_le
        intro v hvK
        have hvW' : eF ⟨v, hvK⟩ ∈ W' := htop ▸ Submodule.mem_top
        obtain ⟨⟨w, hwK⟩, hwF', hweq⟩ := hvW'
        have : (⟨w, hwK⟩ : Kker) = ⟨v, hvK⟩ := eF.injective hweq
        have hwv : w = v := congrArg Subtype.val this
        exact hwv ▸ hwF'
      let shiftX : Euc d → (Fin kF → ℝ) := fun x =>
        if hx : x ∈ F then eF ⟨x - y₀, hF_in_ker x hx⟩ else 0
      have hsub_union : interior QF ⊆
          ⋃ x ∈ XF, (fun t => shiftX x + t) '' (W' : Set (Fin kF → ℝ)) := by
        intro u hu
        obtain ⟨x, hxXF, y', hy'F', hmid⟩ := hcover_mid u hu
        have hxF : x ∈ F := by rw [hF_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hxXF)
        have hvec_eq : ((eF.symm u : Kker) : Euc d) = (x - y₀) + (y' - z_min) := by
          have h2 : (1 / 2 : ℝ) • (y₀ + ((eF.symm u : Kker) : Euc d) - (x + y' - z_min)) = 0 := by
            have hsub := sub_eq_zero.mpr hmid
            calc (1 / 2 : ℝ) • (y₀ + ((eF.symm u : Kker) : Euc d) - (x + y' - z_min))
                = (1 / 2 : ℝ) • z_min + (1 / 2 : ℝ) • (y₀ + ((eF.symm u : Kker) : Euc d)) -
                    ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y') := by module
              _ = 0 := hsub
          have h3 : y₀ + ((eF.symm u : Kker) : Euc d) - (x + y' - z_min) = 0 :=
            (smul_eq_zero.mp h2).resolve_left (by norm_num)
          have h4 := sub_eq_zero.mp h3
          calc ((eF.symm u : Kker) : Euc d) = (y₀ + ((eF.symm u : Kker) : Euc d)) - y₀ := by abel
            _ = (x + y' - z_min) - y₀ := by rw [h4]
            _ = (x - y₀) + (y' - z_min) := by abel
        have hy'z_vs : y' - z_min ∈ vectorSpan ℝ F' :=
          vsub_mem_vectorSpan ℝ hy'F' ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hz_min_X), rfl⟩
        have hy'z_K : y' - z_min ∈ Kker := hF'_vs_le hy'z_vs
        refine Set.mem_iUnion₂.mpr ⟨x, hxXF, eF ⟨y' - z_min, hy'z_K⟩, ⟨⟨y' - z_min, hy'z_K⟩, hy'z_vs, rfl⟩, ?_⟩
        dsimp [shiftX]
        rw [dif_pos hxF, ← map_add]
        have hKeq : (⟨x - y₀, hF_in_ker x hxF⟩ : Kker) + ⟨y' - z_min, hy'z_K⟩ = eF.symm u := by
          apply Subtype.ext; exact hvec_eq.symm
        rw [hKeq, LinearEquiv.apply_symm_apply]
      have hpos : 0 < volume (interior QF) := isOpen_interior.measure_pos volume hQF_int_ne
      have hzero : volume (⋃ x ∈ XF, (fun t => shiftX x + t) '' (W' : Set (Fin kF → ℝ))) = 0 := by
        refine (measure_biUnion_null_iff XF.countable_toSet).mpr fun x _ => ?_
        have htr : volume ((fun t => shiftX x + t) '' (W' : Set (Fin kF → ℝ))) = volume (W' : Set (Fin kF → ℝ)) := by
          simpa using Measure.addHaar_image_add_left volume (W' : Set (Fin kF → ℝ)) (shiftX x)
        rw [htr]
        exact Measure.addHaar_submodule volume W' hW'_ne
      exact hpos.ne' (le_antisymm ((measure_mono hsub_union).trans hzero.le) bot_le)
    -- Now both F and F' are facets of size 2^(d-1), disjoint since m < M, so X = XF ∪ XF'!
    have hXF'card : (X.filter fun x => f x = m).card = 2 ^ (d - 1) := by
      have h1 := hfacet_card (-f) (-m) (neg_ne_zero.mpr hfne)
        (fun z hz => neg_le_neg (hfm z hz))
        (by obtain ⟨z, hzP, hfz⟩ := hF'ne; exact ⟨z, hzP, by simp [hfz]⟩)
        (by
          have hset : {z ∈ P | (-f) z = -m} = F' := by ext z; simp [F']
          have hker : LinearMap.ker (-f) = LinearMap.ker f := by ext z; simp
          rw [hset, hker]; exact hF'_span)
      have hfilt : (X.filter fun x => (-f) x = -m) = (X.filter fun x => f x = m) := by
        ext x; simp
      rwa [hfilt] at h1
    let XF' : Finset (Euc d) := X.filter fun x => f x = m
    have hdisj : Disjoint XF XF' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      linarith
    have hcard_union : (XF ∪ XF').card = X.card := by
      rw [Finset.card_union_of_disjoint hdisj, hXFcard, hXF'card, hXcard]
      have hd1 : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd1, pow_succ]
      ring
    have hunion_eq : XF ∪ XF' = X :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) hcard_union.ge
    refine ⟨m, hm_lt_M, hfm, fun x hx => ?_⟩
    rw [← hunion_eq, Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · exact Or.inl (Finset.mem_filter.mp hx1).2
    · exact Or.inr (Finset.mem_filter.mp hx2).2
  -- Step 5: Pick d facets with linearly independent normals and build the parallelotope equivalence!
  obtain ⟨f, hf_ind, hf_fac⟩ := exists_independent_facets hP_body
  have hf_ne : ∀ j : Fin d, f j ≠ 0 := fun j => hf_ind.ne_zero j
  have hf_data : ∀ j : Fin d, ∃ m M : ℝ, m < M ∧
      (∀ z ∈ P, m ≤ f j z ∧ f j z ≤ M) ∧ ∀ x ∈ X, f j x = M ∨ f j x = m := by
    intro j
    obtain ⟨M, hM, hFne, hspan⟩ := hf_fac j
    obtain ⟨m, hmM, hfm, hdich⟩ := hfacet_dichotomy (f j) M (hf_ne j) hM hFne hspan
    exact ⟨m, M, hmM, fun z hz => ⟨hfm z hz, hM z hz⟩, hdich⟩
  choose m M hmM hbounds hdich using hf_data
  -- Affine equivalence Φ : Euc d ≃ᵃ[ℝ] Euc d sending u ↦ ((f j u - m j) / (M j - m j))_j
  let g : Fin d → (Euc d →ₗ[ℝ] ℝ) := fun j => (M j - m j)⁻¹ • f j
  have hg_ind : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : Fin d, (c j * (M j - m j)⁻¹) • f j = 0 := by
      simpa [g, smul_smul] using hc
    have h0 := (Fintype.linearIndependent_iff.mp hf_ind) _ hc'
    intro j
    have hj := h0 j
    rcases mul_eq_zero.mp hj with hcj | hinv
    · exact hcj
    · exfalso; exact inv_ne_zero (sub_ne_zero.mpr (hmM j).ne') hinv
  let Llin : Euc d ≃ₗ[ℝ] Euc d := (formsLinearEquiv hg_ind).trans (eucToFun d).symm
  let shift : Euc d := WithLp.toLp 2 (fun j => -(m j / (M j - m j)))
  let Φ : Euc d ≃ᵃ[ℝ] Euc d := Llin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc d) shift)
  have hΦ_coord : ∀ (u : Euc d) (j : Fin d), (Φ u) j = (f j u - m j) / (M j - m j) := by
    intro u j
    change -(m j / (M j - m j)) + (M j - m j)⁻¹ * f j u = (f j u - m j) / (M j - m j)
    ring
  have hΦ_P_sub : Φ '' P ⊆ unitCube d := by
    rintro _ ⟨z, hz, rfl⟩ j
    rw [hΦ_coord z j]
    have hpos : 0 < M j - m j := sub_pos.mpr (hmM j)
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hbounds j z hz).1) hpos.le
    · rw [div_le_one hpos]; linarith [(hbounds j z hz).2]
  have hΦ_X_sub : (X.image Φ : Set (Euc d)) ⊆ (Finset.univ.image (@cubeCorner d) : Set (Euc d)) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨x, hxX, rfl⟩ := hy
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun j => decide (f j x = M j), Finset.mem_univ _, ?_⟩
    ext j
    rw [hΦ_coord x j]
    change (if decide (f j x = M j) then (1 : ℝ) else 0) = (f j x - m j) / (M j - m j)
    rcases hdich j x hxX with h1 | h2
    · simp [h1, div_self (sub_ne_zero.mpr (hmM j).ne')]
    · have hne : m j ≠ M j := (hmM j).ne
      simp [h2, hne, sub_self, zero_div]
  have hΦ_X_eq : X.image Φ = Finset.univ.image (@cubeCorner d) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; exact Finset.mem_coe.mp (hΦ_X_sub (Finset.mem_coe.mpr hy))
    · rw [Finset.card_image_of_injective _ Φ.injective,
          Finset.card_image_of_injective _ (cubeCorner_injective d),
          hXcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hΦ_P_eq : Φ '' P = unitCube d := by
    apply Set.Subset.antisymm hΦ_P_sub
    have hcube_hull : unitCube d = convexHull ℝ (Set.range (@cubeCorner d)) := by
      have h1 := (unitCube_isPolytope d).convexHull_extremePoints
      rw [unitCube_extremePoints_eq d] at h1
      exact h1.symm
    rw [hcube_hull]
    refine convexHull_min ?_ (hPconv.affine_image Φ.toAffineMap)
    rintro _ ⟨b, rfl⟩
    have hmem : cubeCorner b ∈ X.image Φ := by
      rw [hΦ_X_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    obtain ⟨x, hxX, hxb⟩ := Finset.mem_image.mp hmem
    exact ⟨x, subset_convexHull ℝ _ (Finset.mem_coe.mpr hxX), hxb⟩
  have hP_par : IsParallelotope P := ⟨Φ.symm, by
    rw [← hΦ_P_eq]; ext z; simp⟩
  -- Step 6: Prove K = P using the d adjacent corners to c₀ = Φ⁻¹(0)
  have hK_eq_P : K = P := by
    apply Set.Subset.antisymm _ hPsubK
    let b₀ : Fin d → Bool := fun _ => false
    let bj : Fin d → (Fin d → Bool) := fun j => Function.update b₀ j true
    let c : (Fin d → Bool) → Euc d := fun b => Φ.symm (cubeCorner b)
    have hc_in_X : ∀ b : Fin d → Bool, c b ∈ X := fun b => by
      have hmem : cubeCorner b ∈ X.image Φ := by
        rw [hΦ_X_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      obtain ⟨x, hxX, hxb⟩ := Finset.mem_image.mp hmem
      have : c b = x := by dsimp [c]; rw [← hxb, AffineEquiv.symm_apply_apply]
      rwa [this]
    have hφ_ex : ∀ j : Fin d, ∃ φ : Euc d →ᵃ[ℝ] ℝ,
        (∀ z ∈ K, φ z ∈ Set.Icc (0 : ℝ) 1) ∧ φ (c b₀) = 0 ∧ φ (c (bj j)) = 1 := by
      intro j
      have hne : c b₀ ≠ c (bj j) := fun h => by
        have h1 := cubeCorner_injective d (Φ.symm.injective h)
        have h2 := congrFun h1 j; simp [b₀, bj] at h2
      obtain ⟨_, _, ℓ, hlt, hbound⟩ := hAntip (c b₀) (hc_in_X b₀) (c (bj j)) (hc_in_X (bj j)) hne
      have hdiff : 0 < ℓ (c (bj j)) - ℓ (c b₀) := sub_pos.mpr hlt
      let sc : ℝ := (ℓ (c (bj j)) - ℓ (c b₀))⁻¹
      let φ : Euc d →ᵃ[ℝ] ℝ :=
        { toFun := fun z => sc * (ℓ z - ℓ (c b₀))
          linear := sc • ℓ
          map_vadd' := fun p v => by simp [vadd_eq_add, map_add]; ring }
      refine ⟨φ, fun z hz => ?_, ?_, ?_⟩
      · have hb := hbound z hz
        change sc * (ℓ z - ℓ (c b₀)) ∈ Set.Icc (0 : ℝ) 1
        constructor
        · exact mul_nonneg (inv_nonneg.mpr hdiff.le) (sub_nonneg.mpr hb.1)
        · calc sc * (ℓ z - ℓ (c b₀)) ≤ sc * (ℓ (c (bj j)) - ℓ (c b₀)) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2 _) (inv_nonneg.mpr hdiff.le)
            _ = 1 := inv_mul_cancel₀ hdiff.ne'
      · change sc * (ℓ (c b₀) - ℓ (c b₀)) = 0; simp
      · change sc * (ℓ (c (bj j)) - ℓ (c b₀)) = 1; exact inv_mul_cancel₀ hdiff.ne'
    choose φ hφ_K hφ_0 hφ_1 using hφ_ex
    have hφ_i0 : ∀ j i : Fin d, i ≠ j → φ j (c (bj i)) = 0 := by
      intro j i hij
      let bij : Fin d → Bool := Function.update (bj j) i true
      have hcb0 : cubeCorner b₀ = (0 : Euc d) := by ext l; simp [cubeCorner, b₀]
      have hcorner_eq : cubeCorner bij = cubeCorner (bj i) + cubeCorner (bj j) := by
        ext l
        change (if bij l then (1 : ℝ) else 0) =
          (if bj i l then (1 : ℝ) else 0) + (if bj j l then (1 : ℝ) else 0)
        by_cases hli : l = i
        · subst hli; simp [bij, bj, b₀, hij]
        · by_cases hlj : l = j
          · subst hlj; simp [bij, bj, b₀, hij, Ne.symm hij]
          · simp [bij, bj, b₀, hli, hlj]
      have haff_c : ∀ u : Euc d, Φ.symm u = c b₀ + Φ.symm.linear u := fun u => by
        dsimp [c]; rw [hcb0]
        have := Φ.symm.toAffineMap.map_vadd 0 u
        simpa [vadd_eq_add, add_comm] using this
      have hval : φ j (c bij) = φ j (c (bj i)) + φ j (c (bj j)) := by
        have hstep : ∀ u : Euc d, φ j (Φ.symm u) = (φ j).linear (Φ.symm.linear u) := fun u => by
          rw [haff_c u]
          have := (φ j).map_vadd (c b₀) (Φ.symm.linear u)
          simp only [vadd_eq_add] at this
          rw [add_comm, hφ_0 j, add_zero] at this
          exact this
        dsimp [c]
        rw [hstep, hstep, hstep, hcorner_eq, map_add, map_add]
      have hmem_ij := hφ_K j (c bij) (hK.frontier_subset (hXsub (Finset.mem_coe.mpr (hc_in_X bij))))
      have hmem_i := hφ_K j (c (bj i)) (hK.frontier_subset (hXsub (Finset.mem_coe.mpr (hc_in_X (bj i)))))
      rw [hφ_1 j] at hval
      linarith [hmem_ij.2, hmem_i.1]
    have hφ_eq_coord : ∀ (j : Fin d) (z : Euc d), φ j z = (Φ z) j := by
      intro j z
      let u : Euc d := Φ z
      have hz_eq : z = Φ.symm u := (AffineEquiv.symm_apply_apply Φ z).symm
      rw [hz_eq]
      change φ j (Φ.symm u) = (Φ (Φ.symm u)) j
      rw [AffineEquiv.apply_symm_apply]
      have hcb0 : cubeCorner b₀ = (0 : Euc d) := by ext l; simp [cubeCorner, b₀]
      have haff_c : ∀ w : Euc d, Φ.symm w = c b₀ + Φ.symm.linear w := fun w => by
        dsimp [c]; rw [hcb0]
        have := Φ.symm.toAffineMap.map_vadd 0 w
        simpa [vadd_eq_add, add_comm] using this
      have hstep : ∀ w : Euc d, φ j (Φ.symm w) = (φ j).linear (Φ.symm.linear w) := fun w => by
        rw [haff_c w]
        have := (φ j).map_vadd (c b₀) (Φ.symm.linear w)
        simp only [vadd_eq_add] at this
        rw [add_comm, hφ_0 j, add_zero] at this
        exact this
      have hu_sum : u = ∑ i : Fin d, u i • cubeCorner (bj i) := by
        ext l
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · simp [cubeCorner, bj, b₀]
        · intro i _ hil; simp [cubeCorner, bj, b₀, hil.symm]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [hstep u]
      conv_lhs => rw [hu_sum]
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single j]
      · rw [map_smul, map_smul, smul_eq_mul, ← hstep (cubeCorner (bj j)), hφ_1 j, mul_one]
      · intro i _ hij
        rw [map_smul, map_smul, smul_eq_mul, ← hstep (cubeCorner (bj i)), hφ_i0 j i hij, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    intro z hzK
    have hΦz : Φ z ∈ unitCube d := fun j => by
      rw [← hφ_eq_coord j z]; exact hφ_K j z hzK
    rw [← hΦ_P_eq] at hΦz
    exact (Φ.injective.mem_set_image).mp hΦz
  refine ⟨hK_eq_P, hK_eq_P.symm ▸ hP_par, hK_eq_P.symm ▸ hP_ext⟩

/-- Polytope rigidity corollary of Danzer–Grünbaum: if `B ⊆ ℝ^d` (`d ≥ 1`) is a convex polytope
with at most `2^d` vertices and `illuminationNumber B = 2^d`, then `B` is a parallelotope. -/
theorem isParallelotope_of_polytope_card_antipodal {d : ℕ} (hd : 1 ≤ d) {B : Set (Euc d)}
    (hB : IsConvexBody B) (hBpoly : IsPolytope B)
    (hv : (vertSet B).ncard ≤ 2 ^ d) (hI : illuminationNumber B = 2 ^ d) :
    IsParallelotope B := by
  have : Nontrivial (Euc d) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc d => v ⟨0, hd⟩) h
    simp at h0
  let hfin := hBpoly.extremePoints_finite
  let X : Finset (Euc d) := hfin.toFinset
  have hXeq : (X : Set (Euc d)) = B.extremePoints ℝ := hfin.coe_toFinset
  have hXsub : (X : Set (Euc d)) ⊆ frontier B := hXeq ▸ hB.extremePoints_subset_frontier
  have hXcard_le : X.card ≤ 2 ^ d := by
    have hnc : (vertSet B).ncard = X.card := by
      rw [vertSet, ← hXeq, Set.ncard_coe_finset]
    omega
  obtain ⟨p₀, hp₀⟩ := hB.interior_nonempty
  have hill_p0 : ∀ x ∈ X, Illuminates B (p₀ - x) x := fun x hx => by
    have hxfr := hXsub (Finset.mem_coe.mpr hx)
    exact ⟨sub_ne_zero.mpr (fun h => hxfr.2 (h ▸ hp₀)), 1, one_pos, by simpa using hp₀⟩
  have hI_le_X : illuminationNumber B ≤ X.card := by
    let U : Finset (Euc d) := X.image (fun x => p₀ - x)
    have hU : IlluminatesSet B U (B.extremePoints ℝ) := fun x hx => by
      have hxX : x ∈ X := hfin.mem_toFinset.mpr hx
      exact ⟨p₀ - x, Finset.mem_image_of_mem _ hxX, hill_p0 x hxX⟩
    exact (illuminationNumber_le_of_illuminates_extremePoints hB hU).trans Finset.card_image_le
  have hXcard : X.card = 2 ^ d := le_antisymm hXcard_le (hI ▸ hI_le_X)
  have hAntip : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal B x y := by
    intro x hx y hy hxy
    rw [← not_areCompatible_iff_areAntipodal hB (hXsub (Finset.mem_coe.mpr hx))
      (hXsub (Finset.mem_coe.mpr hy)) hxy]
    rintro ⟨u, hux, huy⟩
    let X' : Finset (Euc d) := (X.erase x).erase y
    let U : Finset (Euc d) := insert u (X'.image (fun z => p₀ - z))
    have hU : IlluminatesSet B U (B.extremePoints ℝ) := by
      intro z hz
      have hzX : z ∈ X := hfin.mem_toFinset.mpr hz
      by_cases hzx : z = x
      · subst hzx; exact ⟨u, Finset.mem_insert_self _ _, hux⟩
      · by_cases hzy : z = y
        · subst hzy; exact ⟨u, Finset.mem_insert_self _ _, huy⟩
        · have hzX' : z ∈ X' := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzX⟩⟩
          exact ⟨p₀ - z, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzX'), hill_p0 z hzX⟩
    have hcard_le : U.card ≤ X.card - 1 := by
      have hcardX' : X'.card = X.card - 2 := by
        have hyX' : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        rw [Finset.card_erase_of_mem hyX', Finset.card_erase_of_mem hx]
        omega
      have hX2 : 2 ≤ X.card := by
        rw [hXcard]; exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
      calc U.card ≤ (X'.image (fun z => p₀ - z)).card + 1 := Finset.card_insert_le u (X'.image (fun z => p₀ - z))
        _ ≤ X'.card + 1 := Nat.add_le_add_right (Finset.card_image_le (f := fun z => p₀ - z)) 1
        _ = X.card - 1 := by omega
    have hle := (illuminationNumber_le_of_illuminates_extremePoints hB hU).trans hcard_le
    have hpos : 0 < 2 ^ d := by positivity
    omega
  exact (danzer_grunbaum hd hB hXsub hXcard hAntip).2.1

/-- **Lemma 10.2(a) (Orthant-transversal characterization):** A full convex body `F ⊆ ℝ^r` is
orthant-transversal for a linearly independent basis `f` of `r` linear forms iff at every
`x ∈ ∂F`, there exists a sign pattern `σ` such that every vector in the open orthant `openOrthant f σ`
illuminates `x` (equivalently, all nonzero outward normals at `x` lie in the opposite closed dual
orthant). -/
theorem orthantTransversal_iff_exists_illuminating_orthant {r : ℕ} (hr : 1 ≤ r)
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} (hf : LinearIndependent ℝ f)
    {F : Set (Euc r)} (hF : IsConvexBody F) :
    IsOrthantTransversalBody f F ↔
    ∀ x ∈ frontier F, ∃ σ : Fin r → Bool, ∀ v ∈ openOrthant f σ, Illuminates F v x := by
  constructor
  · intro hOT x hx
    by_contra hnot
    push Not at hnot
    choose v hv_orth hv_not using hnot
    have hv_ne : ∀ σ, v σ ≠ 0 := by
      intro σ h0
      have hpos := hv_orth σ ⟨0, hr⟩
      rw [h0, map_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    let L : (Fin r → Bool) → Euc r := fun σ => ‖v σ‖⁻¹ • v σ
    have hL : IsOrthantTransversal f L := by
      intro σ
      have hpos : 0 < ‖v σ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hv_ne σ))
      refine ⟨?_, fun i => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne σ))]
      · rw [map_smul, smul_eq_mul]
        have : signVal (σ i) * (‖v σ‖⁻¹ * f i (v σ)) = ‖v σ‖⁻¹ * (signVal (σ i) * f i (v σ)) := by ring
        rw [this]
        exact mul_pos hpos (hv_orth σ i)
    obtain ⟨u, huL, huill⟩ := hOT.2.2 L hL x hx
    rw [transversalSet, Finset.mem_image] at huL
    obtain ⟨σ, _, rfl⟩ := huL
    have hvill : Illuminates F (v σ) x := by
      have := illuminates_smul_pos (norm_pos_iff.mpr (hv_ne σ)) huill
      rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne σ)), one_smul] at this
    exact hv_not σ hvill
  · intro hall
    refine ⟨hf, hF, fun L hL x hx => ?_⟩
    obtain ⟨σ, hσ⟩ := hall x hx
    exact ⟨L σ, Finset.mem_image_of_mem L (Finset.mem_univ σ), hσ (L σ) (hL σ).2⟩

theorem orthant_missing_corner_saving {r : ℕ} (hr : 2 ≤ r)
    {f : Fin r → (Euc r →ₗ[ℝ] ℝ)} {F : Set (Euc r)}
    (hF : IsOrthantTransversalBody f F)
    (hnotbox : ¬ ∃ a b : Fin r → ℝ, (∀ i, a i < b i) ∧
      F = {v : Euc r | ∀ i, f i v ∈ Set.Icc (a i) (b i)}) :
    ∃ σ₀ : Fin r → Bool,
      ∀ (L_far : (Fin r → Bool) → Euc r),
        (∀ σ, 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card →
          ‖L_far σ‖ = 1 ∧ L_far σ ∈ openOrthant f σ) →
      ∀ (b_adj : Fin r → Euc r),
        (∀ i, ‖b_adj i‖ = 1 ∧ f i (b_adj i) = 0 ∧
          ∀ j, j ≠ i → 0 < signVal (σ₀ j) * f j (b_adj i)) →
      ∀ δ : ℝ, 0 < δ →
        ∃ L : (Fin r → Bool) → Euc r,
          (∀ σ, σ ≠ σ₀ → ‖L σ‖ = 1 ∧ L σ ∈ openOrthant f σ) ∧
          (∀ σ, 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card → L σ = L_far σ) ∧
          (∀ i, ‖L (Function.update σ₀ i !(σ₀ i)) - b_adj i‖ < δ) ∧
          IlluminatesSet F ((Finset.univ.erase σ₀).image L) (frontier F) := by
  have hf : LinearIndependent ℝ f := hF.1
  have hFbody : IsConvexBody F := hF.2.1
  have hFne : F.Nonempty := hFbody.nonempty
  -- Min and max of each linear form f i on F
  have hminmax : ∀ i : Fin r, ∃ a b : ℝ, a < b ∧
      (∀ v ∈ F, f i v ∈ Set.Icc a b) ∧ (∃ z ∈ F, f i z = a) ∧ (∃ z ∈ F, f i z = b) := by
    intro i
    obtain ⟨zmin, hzminF, hzmin⟩ := hFbody.isCompact.exists_isMinOn hFne (f i).continuous_of_finiteDimensional.continuousOn
    obtain ⟨zmax, hzmaxF, hzmax⟩ := hFbody.isCompact.exists_isMaxOn hFne (f i).continuous_of_finiteDimensional.continuousOn
    have hlt : f i zmin < f i zmax := by
      obtain ⟨p₀, hp₀⟩ := hFbody.interior_nonempty
      have h1 : f i p₀ < f i zmax := linearMap_lt_of_mem_interior (hf.ne_zero i) (fun z hz => hzmax hz) hp₀
      have h2 : f i zmin ≤ f i p₀ := hzmin (interior_subset hp₀)
      linarith
    exact ⟨f i zmin, f i zmax, hlt, fun v hv => ⟨hzmin hv, hzmax hv⟩, ⟨zmin, hzminF, rfl⟩, ⟨zmax, hzmaxF, rfl⟩⟩
  choose a b hab hF_Icc hex_a hex_b using hminmax
  -- Build affine equivalence Φ sending v ↦ ((f i v - a i) / (b i - a i))_i
  let g : Fin r → (Euc r →ₗ[ℝ] ℝ) := fun i => (b i - a i)⁻¹ • f i
  have hg_ind : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin r, (c i * (b i - a i)⁻¹) • f i = 0 := by simpa [g, smul_smul] using hc
    have h0 := (Fintype.linearIndependent_iff.mp hf) _ hc'
    intro i
    rcases mul_eq_zero.mp (h0 i) with hci | hinv
    · exact hci
    · exfalso; exact inv_ne_zero (sub_ne_zero.mpr (hab i).ne') hinv
  let Llin : Euc r ≃ₗ[ℝ] Euc r := (formsLinearEquiv hg_ind).trans (eucToFun r).symm
  let shift : Euc r := WithLp.toLp 2 (fun i => -(a i / (b i - a i)))
  let Φ : Euc r ≃ᵃ[ℝ] Euc r := Llin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc r) shift)
  have hΦ_coord : ∀ (v : Euc r) (i : Fin r), (Φ v) i = (f i v - a i) / (b i - a i) := fun v i => by
    change -(a i / (b i - a i)) + (b i - a i)⁻¹ * f i v = (f i v - a i) / (b i - a i); ring
  have hΦ_sub : Φ '' F ⊆ unitCube r := by
    rintro _ ⟨v, hv, rfl⟩ i
    rw [hΦ_coord v i]
    have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
    exact ⟨div_nonneg (sub_nonneg.mpr (hF_Icc i v hv).1) hpos.le,
           (div_le_one hpos).mpr (by linarith [(hF_Icc i v hv).2])⟩
  -- Since F ≠ box, some corner cubeCorner τ₀ is missing from Φ '' F
  have hex_missing : ∃ τ₀ : Fin r → Bool, cubeCorner τ₀ ∉ Φ '' F := by
    by_contra hall; push Not at hall
    apply hnotbox
    refine ⟨a, b, hab, Set.Subset.antisymm (fun v hv i => hF_Icc i v hv) fun v hv => ?_⟩
    have hΦv : Φ v ∈ unitCube r := fun i => by
      rw [hΦ_coord v i]
      have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
      exact ⟨div_nonneg (sub_nonneg.mpr (hv i).1) hpos.le,
             (div_le_one hpos).mpr (by linarith [(hv i).2])⟩
    have hcube_sub : unitCube r ⊆ Φ '' F := by
      have h1 := (unitCube_isPolytope r).convexHull_extremePoints
      rw [unitCube_extremePoints_eq r] at h1
      rw [← h1]
      exact convexHull_min (by rintro _ ⟨τ, rfl⟩; exact hall τ) (hFbody.convex.affine_image Φ.toAffineMap)
    exact (Φ.injective.mem_set_image).mp (hcube_sub hΦv)
  obtain ⟨τ₀, hτ₀_miss⟩ := hex_missing
  let σ₀ : Fin r → Bool := fun i => !(τ₀ i)
  have hsign_neg : ∀ i : Fin r, signVal (σ₀ i) = -signVal (τ₀ i) := fun i => by
    cases h : τ₀ i <;> simp [σ₀, signVal, h]
  -- Positive margin γ = min_{v ∈ F} max_i (if τ₀ i then 1 - (Φ v) i else (Φ v) i) > 0
  let gapCoord : Euc r → Fin r → ℝ := fun v i =>
    if τ₀ i then 1 - (Φ v) i else (Φ v) i
  have hne_fin : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let maxGap : Euc r → ℝ := fun v => Finset.univ.sup' hne_fin (gapCoord v)
  have hmaxGap_cont : Continuous maxGap := by
    refine Continuous.finset_sup'_apply hne_fin fun i _ => ?_
    dsimp [gapCoord]
    have hcoord_cont : Continuous fun v : Euc r => (Φ v) i :=
      (continuous_apply i).comp ((eucToFun r).continuous_of_finiteDimensional.comp Φ.continuous_of_finiteDimensional)
    split_ifs
    · exact continuous_const.sub hcoord_cont
    · exact hcoord_cont
  obtain ⟨vmin, hvminF, hvmin_le⟩ := hFbody.isCompact.exists_isMinOn hFne hmaxGap_cont.continuousOn
  let γ : ℝ := maxGap vmin
  have hγ_pos : 0 < γ := by
    by_contra hle
    push Not at hle
    have hΦeq : Φ vmin = cubeCorner τ₀ := by
      ext i
      have hgi : gapCoord vmin i ≤ 0 := (Finset.le_sup' (gapCoord vmin) (Finset.mem_univ i)).trans hle
      have hmem := hΦ_sub ⟨vmin, hvminF, rfl⟩ i
      dsimp [gapCoord] at hgi
      change (Φ vmin) i = if τ₀ i then (1 : ℝ) else 0
      cases hτ : τ₀ i <;> simp [hτ] at hgi ⊢ <;> linarith [hmem.1, hmem.2]
    exact hτ₀_miss ⟨vmin, hvminF, hΦeq⟩
  refine ⟨σ₀, fun L_far hL_far b_adj hb_adj δ hδ => ?_⟩
  -- For each i : Fin r, define the adjacent perturbation of b_adj i into openOrthant f (update σ₀ i !(σ₀ i))
  let eDual : Fin r → Euc r := formsDualBasis hf
  have hadj_exists : ∀ i : Fin r, ∃ u : Euc r,
      ‖u‖ = 1 ∧
      u ∈ openOrthant f (Function.update σ₀ i !(σ₀ i)) ∧
      ‖u - b_adj i‖ < δ ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ j : Fin r, j ≠ i → ε < γ * (b i - a i) * ((signVal (σ₀ j) * f j (b_adj i)) / (b j - a j))) ∧
        u = ‖b_adj i + (ε * signVal (τ₀ i)) • eDual i‖⁻¹ • (b_adj i + (ε * signVal (τ₀ i)) • eDual i) := by
    intro i
    let others : Finset (Fin r) := Finset.univ.erase i
    have hoth_ne : others.Nonempty := by
      have hcard : 1 < (Finset.univ : Finset (Fin r)).card := by simp; omega
      have hpos : 0 < others.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; omega
      exact Finset.card_pos.mp hpos
    let ratio : Fin r → ℝ := fun j => (signVal (σ₀ j) * f j (b_adj i)) / (b j - a j)
    let m_i : ℝ := others.inf' hoth_ne ratio
    have hm_i_pos : 0 < m_i := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact div_pos ((hb_adj i).2.2 j hji) (sub_pos.mpr (hab j))
    let ε_bound : ℝ := min (γ * (b i - a i) * m_i / 2)
      (min (1 / (2 * (‖eDual i‖ + 1))) (δ / (4 * (‖eDual i‖ + 1))))
    have hε_pos : 0 < ε_bound := by
      refine lt_min (by have := sub_pos.mpr (hab i); positivity)
        (lt_min (by positivity) (by positivity))
    let w : Euc r := b_adj i + (ε_bound * signVal (τ₀ i)) • eDual i
    have hsign_abs : |signVal (τ₀ i)| = 1 := by cases τ₀ i <;> simp [signVal]
    have hdiff_w : ‖w - b_adj i‖ < min (1 / 2) (δ / 4) := by
      rw [show w - b_adj i = (ε_bound * signVal (τ₀ i)) • eDual i by dsimp [w]; abel]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos, hsign_abs, mul_one]
      refine lt_min ?_ ?_
      · have hle : ε_bound ≤ 1 / (2 * (‖eDual i‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        calc ε_bound * ‖eDual i‖ ≤ (1 / (2 * (‖eDual i‖ + 1))) * ‖eDual i‖ :=
              mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (1 / (2 * (‖eDual i‖ + 1))) * (‖eDual i‖ + 1) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [show ‖eDual i‖ + 1 ≠ 0 by positivity]
      · have hle : ε_bound ≤ δ / (4 * (‖eDual i‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        calc ε_bound * ‖eDual i‖ ≤ (δ / (4 * (‖eDual i‖ + 1))) * ‖eDual i‖ :=
              mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (δ / (4 * (‖eDual i‖ + 1))) * (‖eDual i‖ + 1) := by gcongr; linarith
          _ = δ / 4 := by field_simp [show ‖eDual i‖ + 1 ≠ 0 by positivity]
    have hwnorm_pos : 0 < ‖w‖ := by
      have h1 : ‖b_adj i‖ - ‖w‖ ≤ ‖w - b_adj i‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [(hb_adj i).1] at h1
      linarith [lt_of_lt_of_le hdiff_w (min_le_left _ _)]
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hwnorm_pos.ne'
    let u : Euc r := ‖w‖⁻¹ • w
    have hunorm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm_pos.ne']
    have hu_dist : ‖u - b_adj i‖ < δ := by
      have htri : ‖u - b_adj i‖ ≤ ‖u - w‖ + ‖w - b_adj i‖ := norm_sub_le_norm_sub_add_norm_sub u w (b_adj i)
      have huw : ‖u - w‖ = |1 - ‖w‖| := by
        have : u - w = (‖w‖⁻¹ - 1) • w := by dsimp [u]; rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs]
        have h1 : (‖w‖⁻¹ - 1) * ‖w‖ = 1 - ‖w‖ := by field_simp [hwnorm_pos.ne']
        have h2 : |‖w‖| = ‖w‖ := abs_of_pos hwnorm_pos
        calc |‖w‖⁻¹ - 1| * ‖w‖ = |‖w‖⁻¹ - 1| * |‖w‖| := by rw [h2]
          _ = |(‖w‖⁻¹ - 1) * ‖w‖| := (abs_mul _ _).symm
          _ = |1 - ‖w‖| := by rw [h1]
      have h1w : |1 - ‖w‖| ≤ ‖w - b_adj i‖ := by
        rw [← (hb_adj i).1, abs_sub_comm]
        exact abs_norm_sub_norm_le w (b_adj i)
      have hlt : ‖w - b_adj i‖ < δ / 4 := lt_of_lt_of_le hdiff_w (min_le_right _ _)
      linarith
    have hu_orth : u ∈ openOrthant f (Function.update σ₀ i (!(σ₀ i))) := by
      intro j
      dsimp [u]
      rw [map_smul, smul_eq_mul]
      have hpull : signVal (Function.update σ₀ i (!(σ₀ i)) j) * (‖w‖⁻¹ * f j w) =
          ‖w‖⁻¹ * (signVal (Function.update σ₀ i (!(σ₀ i)) j) * f j w) := by ring
      rw [hpull]
      refine mul_pos (inv_pos.mpr hwnorm_pos) ?_
      dsimp [w]
      rw [map_add, map_smul, smul_eq_mul, formsDualBasis_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, ↓reduceIte, mul_one, (hb_adj j).2.1, zero_add]
        have hflip : (!(σ₀ j)) = τ₀ j := by simp [σ₀]
        rw [hflip]
        have hsq : signVal (τ₀ j) * signVal (τ₀ j) = 1 := by cases τ₀ j <;> simp [signVal]
        calc signVal (τ₀ j) * (ε_bound * signVal (τ₀ j))
            = ε_bound * (signVal (τ₀ j) * signVal (τ₀ j)) := by ring
          _ = ε_bound := by rw [hsq, mul_one]
          _ > 0 := hε_pos
      · simp only [Function.update_of_ne hji, hji, ↓reduceIte, mul_zero, add_zero]
        exact (hb_adj i).2.2 j hji
    refine ⟨u, hunorm, hu_orth, hu_dist, ε_bound, hε_pos, fun j hji => ?_, rfl⟩
    have hmle : m_i ≤ ratio j := Finset.inf'_le ratio (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hεle : ε_bound ≤ γ * (b i - a i) * m_i / 2 := min_le_left _ _
    have hpos_prod : 0 < γ * (b i - a i) * m_i := by have := sub_pos.mpr (hab i); positivity
    calc ε_bound ≤ γ * (b i - a i) * m_i / 2 := hεle
      _ < γ * (b i - a i) * m_i := half_lt_self hpos_prod
      _ ≤ γ * (b i - a i) * ratio j := mul_le_mul_of_nonneg_left hmle (by have := sub_pos.mpr (hab i); positivity)
  choose u_adj hu_norm hu_orth hu_dist ε_adj hε_pos hε_lt hu_eq using hadj_exists
  -- Define L on all σ : Fin r → Bool
  let L : (Fin r → Bool) → Euc r := fun σ =>
    if h1 : ∃ i : Fin r, σ = Function.update σ₀ i (!(σ₀ i)) then
      u_adj (Classical.choose h1)
    else L_far σ
  have hdiff_card_1 : ∀ i : Fin r,
      (Finset.univ.filter fun j => Function.update σ₀ i (!(σ₀ i)) j ≠ σ₀ j).card = 1 := by
    intro i
    have hfilt : (Finset.univ.filter fun j => Function.update σ₀ i (!(σ₀ i)) j ≠ σ₀ j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hfilt, Finset.card_singleton]
  have hL_adj : ∀ i : Fin r, L (Function.update σ₀ i (!(σ₀ i))) = u_adj i := by
    intro i
    have hex : ∃ k : Fin r, Function.update σ₀ i (!(σ₀ i)) = Function.update σ₀ k (!(σ₀ k)) := ⟨i, rfl⟩
    dsimp [L]
    rw [dif_pos hex]
    have hkeq : Classical.choose hex = i := by
      have hspec := Classical.choose_spec hex
      by_contra hne
      have hval := congrFun hspec i
      simp [Function.update_self, Function.update_of_ne (Ne.symm hne)] at hval
    rw [hkeq]
  have hL_far_eq : ∀ σ, 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card → L σ = L_far σ := by
    intro σ h2
    dsimp [L]
    rw [dif_neg]
    rintro ⟨i, rfl⟩
    have := hdiff_card_1 i
    omega
  refine ⟨L, ?_, hL_far_eq, fun i => by rw [hL_adj i]; exact hu_dist i, ?_⟩
  · intro σ hne
    by_cases h1 : ∃ i : Fin r, σ = Function.update σ₀ i (!(σ₀ i))
    · obtain ⟨i, rfl⟩ := h1
      rw [hL_adj i]; exact ⟨hu_norm i, hu_orth i⟩
    · have hcard2 : 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card := by
        let D := Finset.univ.filter fun i => σ i ≠ σ₀ i
        have hDne : D.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hne; ext i
          by_contra hdi
          have : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        by_contra hlt; push Not at hlt
        have hD1 : D.card = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hDne)
        obtain ⟨i, hiD⟩ := Finset.card_eq_one.mp hD1
        apply h1; refine ⟨i, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          have hmem : j ∈ D := by rw [hiD]; exact Finset.mem_singleton_self j
          have hne_j : σ j ≠ σ₀ j := (Finset.mem_filter.mp hmem).2
          rw [Function.update_self]
          cases h1' : σ j <;> cases h2' : σ₀ j <;> simp_all
        · rw [Function.update_of_ne hji]
          by_contra hne_j
          have hmem : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
          rw [hiD, Finset.mem_singleton] at hmem
          exact hji hmem
      rw [hL_far_eq σ hcard2]
      exact hL_far σ hcard2
  · -- Illumination of frontier F by {L σ | σ ≠ σ₀}
    intro x hxfr
    have hOT_iff := (orthantTransversal_iff_exists_illuminating_orthant (by omega) hf hFbody).mp hF
    obtain ⟨σ, hσ⟩ := hOT_iff x hxfr
    by_cases hσ0 : σ ≠ σ₀
    · have hLσ_orth : L σ ∈ openOrthant f σ := by
        by_cases h1 : ∃ i : Fin r, σ = Function.update σ₀ i (!(σ₀ i))
        · obtain ⟨i, rfl⟩ := h1; rw [hL_adj i]; exact hu_orth i
        · have hcard2 : 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card := by
            let D := Finset.univ.filter fun i => σ i ≠ σ₀ i
            have hDne : D.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              apply hσ0; ext i; by_contra hdi
              have : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
              rw [hemp] at this; exact Finset.notMem_empty i this
            by_contra hlt; push Not at hlt
            have hD1 : D.card = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hDne)
            obtain ⟨i, hiD⟩ := Finset.card_eq_one.mp hD1
            apply h1; refine ⟨i, funext fun j => ?_⟩
            by_cases hji : j = i
            · subst hji
              have hmem : j ∈ D := by rw [hiD]; exact Finset.mem_singleton_self j
              have hne_j : σ j ≠ σ₀ j := (Finset.mem_filter.mp hmem).2
              rw [Function.update_self]; cases h1' : σ j <;> cases h2' : σ₀ j <;> simp_all
            · rw [Function.update_of_ne hji]
              by_contra hne_j
              have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
              rw [hiD, Finset.mem_singleton] at this; exact hji this
          rw [hL_far_eq σ hcard2]; exact (hL_far σ hcard2).2
      exact ⟨L σ, Finset.mem_image_of_mem L (Finset.mem_erase.mpr ⟨hσ0, Finset.mem_univ σ⟩),
        hσ (L σ) hLσ_orth⟩
    · -- Case σ = σ₀: pick coordinate i realizing maxGap x ≥ γ, and use L (update σ₀ i !(σ₀ i))!
      push Not at hσ0; subst hσ0
      have hxF : x ∈ F := hFbody.frontier_subset hxfr
      have hγx : γ ≤ maxGap x := hvmin_le hxF
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hne_fin (gapCoord x)
      have hgap_i : γ ≤ gapCoord x i := by rwa [← hi_eq]
      let σ_i : Fin r → Bool := Function.update σ₀ i (!(σ₀ i))
      have hσ_i_ne : σ_i ≠ σ₀ := fun h => by
        have := congrFun h i; simp [σ_i] at this
      refine ⟨L σ_i, Finset.mem_image_of_mem L (Finset.mem_erase.mpr ⟨hσ_i_ne, Finset.mem_univ σ_i⟩), ?_⟩
      rw [hL_adj i]
      have hu_ne : u_adj i ≠ 0 := fun h0 => by have := hu_norm i; rw [h0, norm_zero] at this; norm_num at this
      rw [illuminates_iff_forall_outwardNormal_neg hFbody hxfr hu_ne]
      intro N hN
      -- Every outward normal N at x has signVal (τ₀ j) * N (eDual j) ≥ 0
      have hN_sign : ∀ j : Fin r, 0 ≤ signVal (τ₀ j) * N (eDual j) := by
        intro j
        by_contra hneg; push Not at hneg
        -- Construct v(t) ∈ openOrthant f σ₀ approaching signVal (σ₀ j) • eDual j
        let S : ℝ := ∑ k : Fin r, |N (eDual k)| + 1
        let t : ℝ := (- (signVal (τ₀ j) * N (eDual j))) / (2 * S)
        have ht_pos : 0 < t := div_pos (by linarith) (by positivity)
        let v : Euc r := ∑ k : Fin r, ((if k = j then (1 : ℝ) else t) * signVal (σ₀ k)) • eDual k
        have hv_orth : v ∈ openOrthant f σ₀ := by
          intro k
          dsimp [v]; rw [map_sum]
          have hfk : ∑ l : Fin r, f k (((if l = j then (1 : ℝ) else t) * signVal (σ₀ l)) • eDual l) =
              (if k = j then (1 : ℝ) else t) * signVal (σ₀ k) := by
            rw [Finset.sum_eq_single k]
            · rw [map_smul, smul_eq_mul, formsDualBasis_apply, if_pos rfl, mul_one]
            · intro l _ hlk; rw [map_smul, smul_eq_mul, formsDualBasis_apply, if_neg hlk.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k) h
          rw [hfk]
          have hsq : signVal (σ₀ k) * signVal (σ₀ k) = 1 := by cases σ₀ k <;> simp [signVal]
          calc signVal (σ₀ k) * ((if k = j then (1 : ℝ) else t) * signVal (σ₀ k))
              = (if k = j then (1 : ℝ) else t) * (signVal (σ₀ k) * signVal (σ₀ k)) := by ring
            _ = if k = j then (1 : ℝ) else t := by rw [hsq, mul_one]
            _ > 0 := by split_ifs <;> linarith
        have hNv_lt : N v < 0 :=
          (illuminates_iff_forall_outwardNormal_neg hFbody hxfr
            (fun h0 => by have := hv_orth ⟨0, by omega⟩; rw [h0, map_zero, mul_zero] at this; exact lt_irrefl 0 this)).mp
            (hσ v hv_orth) N hN
        have hNv_ge : 0 ≤ N v := by
          dsimp [v]; rw [map_sum]
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun k : Fin r => N (((if k = j then (1 : ℝ) else t) * signVal (σ₀ k)) • eDual k))
            (Finset.mem_univ j)
          rw [← hsplit]
          have hjterm : N (((if j = j then (1 : ℝ) else t) * signVal (σ₀ j)) • eDual j) =
              -(signVal (τ₀ j) * N (eDual j)) := by
            simp only [↓reduceIte, one_mul, map_smul, smul_eq_mul, hsign_neg j]; ring
          have hrest : -(t * S) ≤ ∑ k ∈ Finset.univ.erase j,
              N (((if k = j then (1 : ℝ) else t) * signVal (σ₀ k)) • eDual k) := by
            have h1 : ∀ k ∈ Finset.univ.erase j,
                -(t * |N (eDual k)|) ≤ N (((if k = j then (1 : ℝ) else t) * signVal (σ₀ k)) • eDual k) := by
              intro k hk
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              simp only [hkj, ↓reduceIte, map_smul, smul_eq_mul]
              have habs : |signVal (σ₀ k) * N (eDual k)| = |N (eDual k)| := by
                rw [abs_mul]; cases σ₀ k <;> simp [signVal]
              have hneg_le : -|N (eDual k)| ≤ signVal (σ₀ k) * N (eDual k) := by
                rw [← habs]; exact neg_abs_le _
              nlinarith
            calc -(t * S)
                ≤ -(t * ∑ k ∈ Finset.univ.erase j, |N (eDual k)|) := by
                  have hsub : ∑ k ∈ Finset.univ.erase j, |N (eDual k)| ≤ S := by
                    dsimp [S]
                    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                      (fun k _ _ => abs_nonneg (N (eDual k)))
                    linarith
                  nlinarith
              _ = ∑ k ∈ Finset.univ.erase j, -(t * |N (eDual k)|) := by
                  rw [Finset.mul_sum, Finset.sum_neg_distrib]
              _ ≤ ∑ k ∈ Finset.univ.erase j,
                  N (((if k = j then (1 : ℝ) else t) * signVal (σ₀ k)) • eDual k) :=
                  Finset.sum_le_sum h1
          have htS : t * S = (-(signVal (τ₀ j) * N (eDual j))) / 2 := by
            dsimp [t]; field_simp [show S ≠ 0 by positivity]
          linarith
        linarith
      -- Now evaluate N on w = b_adj i + (ε_adj i * signVal (τ₀ i)) • eDual i
      let w_vec : Euc r := b_adj i + (ε_adj i * signVal (τ₀ i)) • eDual i
      have hw_norm_pos : 0 < ‖w_vec‖ := by
        by_contra hle; push Not at hle
        have h0 : w_vec = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        have hu0 : u_adj i = 0 := by rw [hu_eq i]; change ‖w_vec‖⁻¹ • w_vec = 0; rw [h0, smul_zero]
        exact hu_ne hu0
      rw [hu_eq i, map_smul, smul_eq_mul]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr hw_norm_pos) ?_
      -- Pick z ∈ F attaining the extreme of f i on the τ₀ i side
      let wj : Fin r → ℝ := fun j => signVal (τ₀ j) * N (eDual j)
      have hN_w : ∀ v : Euc r, N v = ∑ j : Fin r, wj j * (signVal (τ₀ j) * f j v) := fun v => by
        rw [linearMap_eq_sum_forms hf N v]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [wj, eDual]
        have hsq : signVal (τ₀ j) * signVal (τ₀ j) = 1 := by cases τ₀ j <;> simp [signVal]
        calc N (formsDualBasis hf j) * f j v
            = (signVal (τ₀ j) * signVal (τ₀ j)) * N (formsDualBasis hf j) * f j v := by rw [hsq, one_mul]
          _ = signVal (τ₀ j) * N (formsDualBasis hf j) * (signVal (τ₀ j) * f j v) := by ring
      obtain ⟨z, hzF, hfz_gap⟩ : ∃ z ∈ F, γ * (b i - a i) ≤ signVal (τ₀ i) * (f i z - f i x) := by
        cases hτi : τ₀ i
        · obtain ⟨za, hzaF, hza⟩ := hex_a i
          refine ⟨za, hzaF, ?_⟩
          simp only [gapCoord, hτi, Bool.false_eq_true, ↓reduceIte, hΦ_coord] at hgap_i
          simp only [signVal, hτi, Bool.false_eq_true, ↓reduceIte, hza]
          have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
          have := (le_div_iff₀ hpos).mp hgap_i
          linarith
        · obtain ⟨zb, hzbF, hzb⟩ := hex_b i
          refine ⟨zb, hzbF, ?_⟩
          simp only [gapCoord, hτi, ↓reduceIte, hΦ_coord] at hgap_i
          simp only [signVal, hτi, ↓reduceIte, hzb]
          have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
          have h1 : 1 - (f i x - a i) / (b i - a i) = (b i - f i x) / (b i - a i) := by
            field_simp [hpos.ne']; ring
          rw [h1] at hgap_i
          have := (le_div_iff₀ hpos).mp hgap_i
          linarith
      have hNz_le : N (z - x) ≤ 0 := by rw [map_sub]; linarith [hN.2.2 z hzF]
      rw [hN_w (z - x)] at hNz_le
      have hsplit_z := Finset.add_sum_erase Finset.univ
        (fun j : Fin r => wj j * (signVal (τ₀ j) * f j (z - x))) (Finset.mem_univ i)
      rw [← hsplit_z] at hNz_le
      have hwi_bound : wj i * (γ * (b i - a i)) ≤ ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) := by
        have h1 : wj i * (γ * (b i - a i)) ≤ wj i * (signVal (τ₀ i) * f i (z - x)) := by
          rw [map_sub]; exact mul_le_mul_of_nonneg_left hfz_gap (hN_sign i)
        have h2 : ∑ j ∈ Finset.univ.erase i, -(wj j * (signVal (τ₀ j) * f j (z - x))) ≤
            ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_sub]
          have hxz : -(signVal (τ₀ j) * (f j z - f j x)) ≤ b j - a j := by
            have hzx_b := hF_Icc j z hzF
            have hxx_b := hF_Icc j x hxF
            cases τ₀ j <;> simp [signVal] <;> linarith [hzx_b.1, hzx_b.2, hxx_b.1, hxx_b.2]
          have := mul_le_mul_of_nonneg_left hxz (hN_sign j)
          linarith
        rw [Finset.sum_neg_distrib] at h2
        linarith
      -- Express N w_vec explicitly
      have hNw_eq : N w_vec = wj i * ε_adj i -
          ∑ j ∈ Finset.univ.erase i, wj j * (signVal (σ₀ j) * f j (b_adj i)) := by
        rw [hN_w w_vec]
        have hsp := Finset.add_sum_erase Finset.univ
          (fun j : Fin r => wj j * (signVal (τ₀ j) * f j w_vec)) (Finset.mem_univ i)
        rw [← hsp]
        have hiterm : wj i * (signVal (τ₀ i) * f i w_vec) = wj i * ε_adj i := by
          dsimp [w_vec]
          rw [map_add, (hb_adj i).2.1, zero_add, map_smul, smul_eq_mul, formsDualBasis_apply,
            if_pos rfl, mul_one]
          have hsq : signVal (τ₀ i) * signVal (τ₀ i) = 1 := by cases τ₀ i <;> simp [signVal]
          calc wj i * (signVal (τ₀ i) * (ε_adj i * signVal (τ₀ i)))
              = wj i * (ε_adj i * (signVal (τ₀ i) * signVal (τ₀ i))) := by ring
            _ = wj i * ε_adj i := by rw [hsq, mul_one]
        have hother : ∑ j ∈ Finset.univ.erase i, wj j * (signVal (τ₀ j) * f j w_vec) =
            -(∑ j ∈ Finset.univ.erase i, wj j * (signVal (σ₀ j) * f j (b_adj i))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          dsimp [w_vec]
          rw [map_add, map_smul, smul_eq_mul, formsDualBasis_apply, if_neg hji, mul_zero, add_zero,
            hsign_neg j]
          ring
        rw [hiterm, hother]; ring
      rw [hNw_eq]
      -- Since N ≠ 0, some j ≠ i has wj j > 0
      have hex_pos : ∃ j ∈ Finset.univ.erase i, 0 < wj j := by
        by_contra hall; push Not at hall
        have h0_other : ∀ j ∈ Finset.univ.erase i, wj j = 0 := fun j hj =>
          le_antisymm (hall j hj) (hN_sign j)
        have hsum0 : ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [h0_other j hj, zero_mul]
        have hwi0 : wj i = 0 := by
          have hle0 : wj i * (γ * (b i - a i)) ≤ 0 := hsum0 ▸ hwi_bound
          have hpos_prod : 0 < γ * (b i - a i) := mul_pos hγ_pos (sub_pos.mpr (hab i))
          have : wj i ≤ 0 := nonpos_of_mul_nonpos_left hle0 hpos_prod
          exact le_antisymm this (hN_sign i)
        apply hN.2.1
        ext v
        rw [hN_w v]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hji : j = i
        · subst hji; rw [hwi0, zero_mul]
        · rw [h0_other j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩), zero_mul]
      obtain ⟨j₀, hj₀, hwj₀_pos⟩ := hex_pos
      have hterm_lt : wj i * ε_adj i <
          ∑ j ∈ Finset.univ.erase i, wj j * (signVal (σ₀ j) * f j (b_adj i)) := by
        have h1 : ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) * (ε_adj i / (γ * (b i - a i))) <
            ∑ j ∈ Finset.univ.erase i, wj j * (signVal (σ₀ j) * f j (b_adj i)) := by
          refine Finset.sum_lt_sum (fun j hj => ?_) ⟨j₀, hj₀, ?_⟩
          · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hlt := hε_lt i j hji
            have hpos1 : 0 < γ * (b i - a i) := mul_pos hγ_pos (sub_pos.mpr (hab i))
            have hpos2 : 0 < b j - a j := sub_pos.mpr (hab j)
            have hdiv : ε_adj i / (γ * (b i - a i)) < (signVal (σ₀ j) * f j (b_adj i)) / (b j - a j) :=
              (div_lt_iff₀ hpos1).mpr (by linarith)
            have hmul : (b j - a j) * (ε_adj i / (γ * (b i - a i))) ≤ signVal (σ₀ j) * f j (b_adj i) := by
              have := (lt_div_iff₀ hpos2).mp hdiv; linarith
            calc wj j * (b j - a j) * (ε_adj i / (γ * (b i - a i)))
                = wj j * ((b j - a j) * (ε_adj i / (γ * (b i - a i)))) := by ring
              _ ≤ wj j * (signVal (σ₀ j) * f j (b_adj i)) := mul_le_mul_of_nonneg_left hmul (hN_sign j)
          · have hj₀i : j₀ ≠ i := (Finset.mem_erase.mp hj₀).1
            have hlt := hε_lt i j₀ hj₀i
            have hpos1 : 0 < γ * (b i - a i) := mul_pos hγ_pos (sub_pos.mpr (hab i))
            have hpos2 : 0 < b j₀ - a j₀ := sub_pos.mpr (hab j₀)
            have hdiv : ε_adj i / (γ * (b i - a i)) < (signVal (σ₀ j₀) * f j₀ (b_adj i)) / (b j₀ - a j₀) :=
              (div_lt_iff₀ hpos1).mpr (by linarith)
            have hmul : (b j₀ - a j₀) * (ε_adj i / (γ * (b i - a i))) < signVal (σ₀ j₀) * f j₀ (b_adj i) := by
              have := (lt_div_iff₀ hpos2).mp hdiv; linarith
            calc wj j₀ * (b j₀ - a j₀) * (ε_adj i / (γ * (b i - a i)))
                = wj j₀ * ((b j₀ - a j₀) * (ε_adj i / (γ * (b i - a i)))) := by ring
              _ < wj j₀ * (signVal (σ₀ j₀) * f j₀ (b_adj i)) := mul_lt_mul_of_pos_left hmul hwj₀_pos
        have hpos1 : 0 < γ * (b i - a i) := mul_pos hγ_pos (sub_pos.mpr (hab i))
        have h2 : wj i * ε_adj i ≤
            ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) * (ε_adj i / (γ * (b i - a i))) := by
          have hcancel : wj i * (γ * (b i - a i)) * (ε_adj i / (γ * (b i - a i))) = wj i * ε_adj i := by
            rw [mul_assoc, mul_div_cancel₀ _ hpos1.ne']
          calc wj i * ε_adj i
              = wj i * (γ * (b i - a i)) * (ε_adj i / (γ * (b i - a i))) := hcancel.symm
            _ ≤ (∑ j ∈ Finset.univ.erase i, wj j * (b j - a j)) * (ε_adj i / (γ * (b i - a i))) :=
                mul_le_mul_of_nonneg_right hwi_bound (div_nonneg (hε_pos i).le hpos1.le)
            _ = ∑ j ∈ Finset.univ.erase i, wj j * (b j - a j) * (ε_adj i / (γ * (b i - a i))) :=
                Finset.sum_mul _ _ _
        linarith
      linarith

theorem planar_orthant_missing_corner_saving
    {f : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)} {C : Set (Euc 2)}
    (hC : IsOrthantTransversalBody f C) (hnotpar : ¬ IsParallelotope C) :
    ∃ (σ₀ : Fin 2 → Bool) (L : (Fin 2 → Bool) → Euc 2),
      (∀ σ, σ ≠ σ₀ → ‖L σ‖ = 1 ∧ L σ ∈ openOrthant f σ) ∧
      IlluminatesSet C ((Finset.univ.erase σ₀).image L) (frontier C) := by
  have hf : LinearIndependent ℝ f := hC.1
  have hnotbox : ¬ ∃ a b : Fin 2 → ℝ, (∀ i, a i < b i) ∧
      C = {v : Euc 2 | ∀ i, f i v ∈ Set.Icc (a i) (b i)} := by
    rintro ⟨a, b, hab, hCeq⟩
    apply hnotpar
    let g : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ) := fun i => (b i - a i)⁻¹ • f i
    have hg_ind : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin 2, (c i * (b i - a i)⁻¹) • f i = 0 := by simpa [g, smul_smul] using hc
      have h0 := (Fintype.linearIndependent_iff.mp hf) _ hc'
      intro i
      rcases mul_eq_zero.mp (h0 i) with hci | hinv
      · exact hci
      · exfalso; exact inv_ne_zero (sub_ne_zero.mpr (hab i).ne') hinv
    let Llin : Euc 2 ≃ₗ[ℝ] Euc 2 := (formsLinearEquiv hg_ind).trans (eucToFun 2).symm
    let shift : Euc 2 := WithLp.toLp 2 (fun i => -(a i / (b i - a i)))
    let Φ : Euc 2 ≃ᵃ[ℝ] Euc 2 := Llin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Euc 2) shift)
    refine ⟨Φ.symm, ?_⟩
    rw [hCeq]
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      have h1 : (Φ (Φ.symm u)) i = (f i (Φ.symm u) - a i) / (b i - a i) := by
        change -(a i / (b i - a i)) + (b i - a i)⁻¹ * f i (Φ.symm u) = _; ring
      rw [AffineEquiv.apply_symm_apply] at h1
      have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
      have hui := hu i
      rw [h1] at hui
      exact ⟨by have := (le_div_iff₀ hpos).mp hui.1; linarith,
             by have := (div_le_iff₀ hpos).mp hui.2; linarith⟩
    · intro hv
      refine ⟨Φ v, fun i => ?_, AffineEquiv.symm_apply_apply Φ v⟩
      have h1 : (Φ v) i = (f i v - a i) / (b i - a i) := by
        change -(a i / (b i - a i)) + (b i - a i)⁻¹ * f i v = _; ring
      rw [h1]
      have hpos : 0 < b i - a i := sub_pos.mpr (hab i)
      exact ⟨div_nonneg (sub_nonneg.mpr (hv i).1) hpos.le,
             (div_le_one hpos).mpr (by linarith [(hv i).2])⟩
  obtain ⟨σ₀, hsave⟩ := orthant_missing_corner_saving (r := 2) le_rfl hC hnotbox
  let eDual : Fin 2 → Euc 2 := formsDualBasis hf
  have heDual_ne : ∀ i : Fin 2, eDual i ≠ 0 := fun i h0 => by
    have h1 := formsDualBasis_apply hf i i
    change f i (eDual i) = if i = i then 1 else 0 at h1
    rw [h0, map_zero, if_pos rfl] at h1
    norm_num at h1
  let L_far : (Fin 2 → Bool) → Euc 2 := fun σ =>
    let w := signVal (σ 0) • eDual 0 + signVal (σ 1) • eDual 1
    ‖w‖⁻¹ • w
  have hL_far : ∀ σ, 2 ≤ (Finset.univ.filter fun i => σ i ≠ σ₀ i).card →
      ‖L_far σ‖ = 1 ∧ L_far σ ∈ openOrthant f σ := by
    intro σ _
    let w := signVal (σ 0) • eDual 0 + signVal (σ 1) • eDual 1
    have hfw : ∀ i : Fin 2, f i w = signVal (σ i) := fun i => by
      dsimp [w]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        formsDualBasis_apply, formsDualBasis_apply]
      fin_cases i <;> simp
    have hw_ne : w ≠ 0 := fun h0 => by
      have h1 := hfw 0; rw [h0, map_zero] at h1; cases hσ : σ 0 <;> simp [signVal, hσ] at h1
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨?_, fun i => ?_⟩
    · dsimp [L_far]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
    · dsimp [L_far]; rw [map_smul, smul_eq_mul, hfw i]
      have hsq : signVal (σ i) * signVal (σ i) = 1 := by cases σ i <;> simp [signVal]
      calc signVal (σ i) * (‖w‖⁻¹ * signVal (σ i))
          = ‖w‖⁻¹ * (signVal (σ i) * signVal (σ i)) := by ring
        _ = ‖w‖⁻¹ := by rw [hsq, mul_one]
        _ > 0 := inv_pos.mpr hw_pos
  let otherIdx : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  let b_adj : Fin 2 → Euc 2 := fun i =>
    let w := signVal (σ₀ (otherIdx i)) • eDual (otherIdx i)
    ‖w‖⁻¹ • w
  have hb_adj : ∀ i : Fin 2, ‖b_adj i‖ = 1 ∧ f i (b_adj i) = 0 ∧
      ∀ j, j ≠ i → 0 < signVal (σ₀ j) * f j (b_adj i) := by
    intro i
    let k := otherIdx i
    have hki : k ≠ i := by fin_cases i <;> simp [k, otherIdx]
    let w := signVal (σ₀ k) • eDual k
    have hsign_ne : signVal (σ₀ k) ≠ 0 := by cases σ₀ k <;> simp [signVal]
    have hw_ne : w ≠ 0 := smul_ne_zero hsign_ne (heDual_ne k)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨?_, ?_, fun j hji => ?_⟩
    · dsimp [b_adj]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
    · dsimp [b_adj]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, formsDualBasis_apply,
        if_neg hki.symm, mul_zero, mul_zero]
    · have hjk : j = k := by fin_cases i <;> fin_cases j <;> simp [k, otherIdx] at hji ⊢
      rw [hjk]
      dsimp [b_adj]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, formsDualBasis_apply,
        if_pos rfl, mul_one]
      have hsq : signVal (σ₀ k) * signVal (σ₀ k) = 1 := by cases σ₀ k <;> simp [signVal]
      calc signVal (σ₀ k) * (‖w‖⁻¹ * signVal (σ₀ k))
          = ‖w‖⁻¹ * (signVal (σ₀ k) * signVal (σ₀ k)) := by ring
        _ = ‖w‖⁻¹ := by rw [hsq, mul_one]
        _ > 0 := inv_pos.mpr hw_pos
  obtain ⟨L, hL_orth, _, _, hL_ill⟩ := hsave L_far hL_far b_adj hb_adj 1 one_pos
  exact ⟨σ₀, L, hL_orth, hL_ill⟩

theorem parallelotope_fiber_adjacent_compatible {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (_hπ : Function.Surjective π)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    {p : Euc n} (hp : IsBoxFiber π ι K p)
    (hcomp : ∃ x ∈ vertSet (fiber π K p), ∃ y ∈ vertSet (fiber π K p), x ≠ y ∧ AreCompatible K x y) :
    ∃ (z₀ : Euc (n + r)) (e : Euc r ≃ᵃ[ℝ] Euc r),
      z₀ ∈ fiber π K p ∧ e '' unitCube r = ι ⁻¹' fiberInKer π K z₀ ∧
      ∃ (b₁ b₂ : Fin r → Bool),
        (Finset.univ.filter fun i => b₁ i ≠ b₂ i).card = 1 ∧
        AreCompatible K (z₀ + (ι (e (cubeCorner b₁)) : Euc (n + r)))
                        (z₀ + (ι (e (cubeCorner b₂)) : Euc (n + r))) := by
  obtain ⟨z₀, hz₀, e, he⟩ := hp
  -- Characterize vertSet (fiber π K p)
  have h1 : ∀ u : Euc r, (z₀ + (ι (e u) : Euc (n + r)) ∈ K) ↔ u ∈ unitCube r := by
    intro u
    change e u ∈ ι ⁻¹' fiberInKer π K z₀ ↔ u ∈ unitCube r
    rw [← he, e.injective.mem_set_image]
  let φ : Euc r →ᵃ[ℝ] Euc (n + r) :=
    { toFun := fun u => z₀ + (ι (e u) : Euc (n + r))
      linear := (LinearMap.ker π).subtype.comp (ι.toLinearMap.comp e.linear.toLinearMap)
      map_vadd' := fun u v => by
        have h1' := e.map_vadd u v
        simp only [vadd_eq_add] at h1' ⊢
        change z₀ + (ι (e (v + u)) : Euc (n + r)) = (ι (e.linear v) : Euc (n + r)) + (z₀ + (ι (e u) : Euc (n + r)))
        rw [h1', map_add ι, Submodule.coe_add]; abel }
  have hφ_inj : Function.Injective φ := fun u₁ u₂ h =>
    e.injective (ι.injective (Subtype.ext (add_left_cancel h)))
  have hφ_img : φ '' unitCube r = fiber π K p := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(h1 u).mpr hu, ?_⟩
      show π (z₀ + (ι (e u) : Euc (n + r))) = p
      rw [map_add, (ι (e u)).2, add_zero]
      exact hz₀.2
    · rintro ⟨hzK, hzp⟩
      have hdiff_ker : z - z₀ ∈ LinearMap.ker π := by
        show π (z - z₀) = 0; rw [map_sub, hzp, hz₀.2, sub_self]
      let v : Euc r := ι.symm ⟨z - z₀, hdiff_ker⟩
      have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := by
        show z₀ + (ι v : Euc (n + r)) ∈ K
        have : (ι v : Euc (n + r)) = z - z₀ := by simp [v]
        rw [this]; simpa using hzK
      rw [← he] at hv_mem
      obtain ⟨u, hu, hue⟩ := hv_mem
      refine ⟨u, hu, ?_⟩
      change z₀ + (ι (e u) : Euc (n + r)) = z
      rw [hue]
      have : (ι v : Euc (n + r)) = z - z₀ := by simp [v]
      rw [this]; abel
  have hvert_eq : vertSet (fiber π K p) = Set.range (fun b : Fin r → Bool => φ (cubeCorner b)) := by
    rw [vertSet, ← hφ_img, extremePoints_image_of_injective φ hφ_inj, unitCube_extremePoints_eq r]
    ext z; simp
  refine ⟨z₀, e, hz₀, he, ?_⟩
  by_contra hno_adj
  push Not at hno_adj
  -- In particular, b₀ = false is incompatible with every bj = update b₀ j true
  have hadj : ∀ j : Fin r, ¬ AreCompatible K
      (z₀ + (ι (e (cubeCorner (fun _ => false))) : Euc (n + r)))
      (z₀ + (ι (e (cubeCorner (Function.update (fun _ => false) j true))) : Euc (n + r))) := by
    intro j
    apply hno_adj (fun _ => false) (Function.update (fun _ => false) j true)
    have hfilt : (Finset.univ.filter fun i : Fin r =>
        (fun _ => false) i ≠ Function.update (fun _ => false) j true i) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hfilt, Finset.card_singleton]
  obtain ⟨Φ, hΦ_K, hΦ_fiber⟩ := exists_box_coords_of_adjacent_antipodal hr π ι hK hz₀ he hadj
  -- Then every pair of distinct corners is antipodal in K, contradicting hcomp!
  obtain ⟨x, hx, y, hy, hxy, hcompat⟩ := hcomp
  rw [hvert_eq] at hx hy
  obtain ⟨b₁, rfl⟩ := hx
  obtain ⟨b₂, rfl⟩ := hy
  have hbne : b₁ ≠ b₂ := fun h => hxy (congrArg (fun b => φ (cubeCorner b)) h)
  have hex_j : ∃ j : Fin r, b₁ j ≠ b₂ j := by
    by_contra h; push Not at h; exact hbne (funext h)
  obtain ⟨j, hj⟩ := hex_j
  let ℓ : Euc (n + r) →ₗ[ℝ] ℝ :=
    { toFun := fun z => (Φ.linear z) j
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have hℓ_diff : ∀ z₁ z₂ : Euc (n + r), (Φ z₁) j - (Φ z₂) j = ℓ (z₁ - z₂) := fun z₁ z₂ => by
    have h1 := Φ.map_vadd z₂ (z₁ - z₂)
    simp only [vadd_eq_add, sub_add_cancel] at h1
    have h2 := congrArg (fun w : Euc r => w j) h1
    change (Φ z₁) j = (Φ.linear (z₁ - z₂)) j + (Φ z₂) j at h2
    change (Φ z₁) j - (Φ z₂) j = (Φ.linear (z₁ - z₂)) j
    linarith
  have hΦ_b1 : (Φ (φ (cubeCorner b₁))) j = if b₁ j then (1 : ℝ) else 0 := by
    change (Φ (z₀ + (ι (e (cubeCorner b₁)) : Euc (n + r)))) j = _; rw [hΦ_fiber]; rfl
  have hΦ_b2 : (Φ (φ (cubeCorner b₂))) j = if b₂ j then (1 : ℝ) else 0 := by
    change (Φ (z₀ + (ι (e (cubeCorner b₂)) : Euc (n + r)))) j = _; rw [hΦ_fiber]; rfl
  have hmem1 : φ (cubeCorner b₁) ∈ K := (h1 (cubeCorner b₁)).mpr (cubeCorner_mem_unitCube b₁)
  have hmem2 : φ (cubeCorner b₂) ∈ K := (h1 (cubeCorner b₂)).mpr (cubeCorner_mem_unitCube b₂)
  have hantip : AreAntipodal K (φ (cubeCorner b₁)) (φ (cubeCorner b₂)) := by
    cases hb1 : b₁ j <;> cases hb2 : b₂ j
    · exact absurd (hb1.trans hb2.symm) hj
    · refine ⟨hmem1, hmem2, ℓ, ?_, fun z hz => ?_⟩
      · have h1 := hℓ_diff (φ (cubeCorner b₂)) (φ (cubeCorner b₁))
        rw [hΦ_b1, hΦ_b2, hb1, hb2, map_sub] at h1; simp at h1; linarith
      · have h1 := hℓ_diff z (φ (cubeCorner b₁))
        have h2 := hℓ_diff (φ (cubeCorner b₂)) z
        rw [hΦ_b1, hb1, map_sub] at h1; rw [hΦ_b2, hb2, map_sub] at h2
        simp at h1 h2
        have hΦz := hΦ_K z hz j
        exact ⟨by linarith [hΦz.1], by linarith [hΦz.2]⟩
    · refine ⟨hmem1, hmem2, -ℓ, ?_, fun z hz => ?_⟩
      · have h1 := hℓ_diff (φ (cubeCorner b₁)) (φ (cubeCorner b₂))
        rw [hΦ_b1, hΦ_b2, hb1, hb2, map_sub] at h1; simp at h1
        change -ℓ (φ (cubeCorner b₁)) < -ℓ (φ (cubeCorner b₂)); linarith
      · have h1 := hℓ_diff (φ (cubeCorner b₁)) z
        have h2 := hℓ_diff z (φ (cubeCorner b₂))
        rw [hΦ_b1, hb1, map_sub] at h1; rw [hΦ_b2, hb2, map_sub] at h2
        simp at h1 h2
        have hΦz := hΦ_K z hz j
        change -ℓ (φ (cubeCorner b₁)) ≤ -ℓ z ∧ -ℓ z ≤ -ℓ (φ (cubeCorner b₂))
        exact ⟨by linarith [hΦz.2], by linarith [hΦz.1]⟩
    · exact absurd (hb1.trans hb2.symm) hj
  exact not_areCompatible_of_areAntipodal hantip hcompat

set_option maxHeartbeats 600000 in
theorem product_rigidity {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (_hπ : Function.Surjective π)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hbox : ∀ p ∈ vertSet (π '' K), IsBoxFiber π ι K p)
    (hantip : ∀ p ∈ vertSet (π '' K), ∀ x ∈ vertSet (fiber π K p), ∀ y ∈ vertSet (fiber π K p),
      x ≠ y → ¬ AreCompatible K x y) :
    IsAffineProductWithBox (r := r) K (π '' K) := by
  -- Every vertex p ∈ vertSet (π '' K) has a coordinate affine map Φ_p : Euc (n+r) →ᵃ Euc r
  have hΦ_all : ∀ p ∈ vertSet (π '' K), ∃ (z₀ : Euc (n + r)) (e : Euc r ≃ᵃ[ℝ] Euc r)
      (Φ : Euc (n + r) →ᵃ[ℝ] Euc r),
      z₀ ∈ fiber π K p ∧ e '' unitCube r = ι ⁻¹' fiberInKer π K z₀ ∧
      (∀ z ∈ K, Φ z ∈ unitCube r) ∧
      (∀ u : Euc r, Φ (z₀ + (ι (e u) : Euc (n + r))) = u) := by
    intro p hp
    obtain ⟨z₀, hz₀, e, he⟩ := hbox p hp
    have hKmem : ∀ u : Euc r, (z₀ + (ι (e u) : Euc (n + r)) ∈ K) ↔ u ∈ unitCube r := by
      intro u
      change e u ∈ ι ⁻¹' fiberInKer π K z₀ ↔ u ∈ unitCube r
      rw [← he, e.injective.mem_set_image]
    let φ : Euc r →ᵃ[ℝ] Euc (n + r) :=
      { toFun := fun u => z₀ + (ι (e u) : Euc (n + r))
        linear := (LinearMap.ker π).subtype.comp (ι.toLinearMap.comp e.linear.toLinearMap)
        map_vadd' := fun u v => by
          have h1 := e.map_vadd u v
          simp only [vadd_eq_add] at h1 ⊢
          change z₀ + (ι (e (v + u)) : Euc (n + r)) = (ι (e.linear v) : Euc (n + r)) + (z₀ + (ι (e u) : Euc (n + r)))
          rw [h1, map_add ι, Submodule.coe_add]; abel }
    have hφ_inj : Function.Injective φ := fun u₁ u₂ h =>
      e.injective (ι.injective (Subtype.ext (add_left_cancel h)))
    have hφ_img : φ '' unitCube r = fiber π K p := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(hKmem u).mpr hu, ?_⟩
        show π (z₀ + (ι (e u) : Euc (n + r))) = p
        rw [map_add, (ι (e u)).2, add_zero]; exact hz₀.2
      · rintro ⟨hzK, hzp⟩
        have hdiff_ker : z - z₀ ∈ LinearMap.ker π := by
          show π (z - z₀) = 0; rw [map_sub, hzp, hz₀.2, sub_self]
        let v : Euc r := ι.symm ⟨z - z₀, hdiff_ker⟩
        have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := by
          show z₀ + (ι v : Euc (n + r)) ∈ K
          have : (ι v : Euc (n + r)) = z - z₀ := by simp [v]
          rw [this]; simpa using hzK
        rw [← he] at hv_mem
        obtain ⟨u, hu, hue⟩ := hv_mem
        refine ⟨u, hu, ?_⟩
        change z₀ + (ι (e u) : Euc (n + r)) = z
        rw [hue]; have : (ι v : Euc (n + r)) = z - z₀ := by simp [v]
        rw [this]; abel
    have hvert_mem : ∀ b : Fin r → Bool, z₀ + (ι (e (cubeCorner b)) : Euc (n + r)) ∈ vertSet (fiber π K p) := by
      intro b
      rw [vertSet, ← hφ_img, extremePoints_image_of_injective φ hφ_inj, unitCube_extremePoints_eq r]
      exact ⟨cubeCorner b, ⟨b, rfl⟩, rfl⟩
    have hadj : ∀ j : Fin r, ¬ AreCompatible K
        (z₀ + (ι (e (cubeCorner (fun _ => false))) : Euc (n + r)))
        (z₀ + (ι (e (cubeCorner (Function.update (fun _ => false) j true))) : Euc (n + r))) := by
      intro j
      refine hantip p hp _ (hvert_mem _) _ (hvert_mem _) fun heq => ?_
      have h1 := cubeCorner_injective r (hφ_inj heq)
      have h2 := congrFun h1 j; simp at h2
    obtain ⟨Φ, hΦ_K, hΦ_fib⟩ := exists_box_coords_of_adjacent_antipodal hr π ι hK hz₀ he hadj
    exact ⟨z₀, e, Φ, hz₀, he, hΦ_K, hΦ_fib⟩
  -- Pick any vertex p₀ of π '' K
  have hvert_ne : (vertSet (π '' K)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 := hB_poly.convexHull_extremePoints
    rw [vertSet] at hemp
    rw [hemp, convexHull_empty] at h1
    exact hB_body.nonempty.ne_empty h1.symm
  obtain ⟨p₀, hp₀⟩ := hvert_ne
  obtain ⟨z₀, e₀, Φ₀, hz₀, he₀, hΦ₀_K, hΦ₀_fib⟩ := hΦ_all p₀ hp₀
  -- Show Φ₀.linear ∘ ι = e₀.linear.symm
  have hΦ₀_lin : ∀ v : Euc r, Φ₀.linear (ι v : Euc (n + r)) = e₀.linear.symm v := by
    intro v
    let u := e₀.linear.symm v
    have h1 : Φ₀ (z₀ + (ι (e₀ u) : Euc (n + r))) = u := hΦ₀_fib u
    have h2 : Φ₀ (z₀ + (ι (e₀ 0) : Euc (n + r))) = 0 := hΦ₀_fib 0
    have heu : e₀ u = e₀ 0 + v := by
      have := e₀.toAffineMap.map_vadd 0 u
      simpa [u, vadd_eq_add, add_comm] using this
    rw [heu, map_add ι, Submodule.coe_add] at h1
    have hadd : z₀ + ((ι (e₀ 0) : Euc (n + r)) + (ι v : Euc (n + r))) =
        (z₀ + (ι (e₀ 0) : Euc (n + r))) + (ι v : Euc (n + r)) := by abel
    rw [hadd] at h1
    have haff := Φ₀.map_vadd (z₀ + (ι (e₀ 0) : Euc (n + r))) (ι v : Euc (n + r))
    have haff' : Φ₀ ((z₀ + (ι (e₀ 0) : Euc (n + r))) + (ι v : Euc (n + r))) =
        Φ₀.linear (ι v : Euc (n + r)) + Φ₀ (z₀ + (ι (e₀ 0) : Euc (n + r))) := by
      simpa [vadd_eq_add, add_comm] using haff
    rw [h1, h2, add_zero] at haff'
    exact haff'.symm
  -- Build affine equivalence Ψ : Euc (n + r) ≃ᵃ[ℝ] Euc n × Euc r via z ↦ (π z, Φ₀ z)
  let Ψlin : Euc (n + r) →ₗ[ℝ] Euc n × Euc r :=
    { toFun := fun v => (π v, Φ₀.linear v)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun c a => by simp [map_smul] }
  have hΨlin_inj : Function.Injective Ψlin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hπv : π v = 0 := congrArg Prod.fst hv
    have hΦv : Φ₀.linear v = 0 := congrArg Prod.snd hv
    let w : Euc r := ι.symm ⟨v, hπv⟩
    have hwv : (ι w : Euc (n + r)) = v := by simp [w]
    rw [← hwv, hΦ₀_lin w] at hΦv
    have hw0 : w = 0 := e₀.linear.symm.injective (hΦv.trans (map_zero _).symm)
    rw [← hwv, hw0, map_zero]; rfl
  have hfin_eq : Module.finrank ℝ (Euc (n + r)) = Module.finrank ℝ (Euc n × Euc r) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  let ΨlinEquiv : Euc (n + r) ≃ₗ[ℝ] Euc n × Euc r :=
    LinearEquiv.ofBijective Ψlin
      ⟨hΨlin_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΨlin_inj⟩
  let Ψ : Euc (n + r) ≃ᵃ[ℝ] Euc n × Euc r :=
    { toFun := fun z => (π z, Φ₀ z)
      invFun := fun y => ΨlinEquiv.symm (y.1, y.2 - Φ₀ 0)
      left_inv := fun z => by
        apply ΨlinEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        have h1 := Φ₀.map_vadd 0 z
        simp only [vadd_eq_add, add_zero] at h1
        change (π z, Φ₀ z - Φ₀ 0) = (π z, Φ₀.linear z)
        rw [h1, add_sub_cancel_right]
      right_inv := fun y => by
        have h1 := LinearEquiv.apply_symm_apply ΨlinEquiv (y.1, y.2 - Φ₀ 0)
        have hp1 : π (ΨlinEquiv.symm (y.1, y.2 - Φ₀ 0)) = y.1 := congrArg Prod.fst h1
        have hp2 : Φ₀.linear (ΨlinEquiv.symm (y.1, y.2 - Φ₀ 0)) = y.2 - Φ₀ 0 := congrArg Prod.snd h1
        have haff := Φ₀.map_vadd 0 (ΨlinEquiv.symm (y.1, y.2 - Φ₀ 0))
        simp only [vadd_eq_add, add_zero] at haff
        ext
        · exact congrArg (fun v : Euc n => v _) hp1
        · have : Φ₀ (ΨlinEquiv.symm (y.1, y.2 - Φ₀ 0)) = y.2 := by rw [haff, hp2]; abel
          exact congrArg (fun v : Euc r => v _) this
      linear := ΨlinEquiv
      map_vadd' := fun z v => by
        refine Prod.ext ?_ ?_
        · exact map_add π v z
        · exact Φ₀.map_vadd z v }
  -- Volume comparison for every vertex q ∈ vertSet (π '' K): Φ₀ '' fiber π K q = unitCube r
  let cubeFun : Set (Fin r → ℝ) := eucToFun r '' unitCube r
  have hcubeFun_body : IsConvexBody cubeFun :=
    (witness_unitCube_isConvexBody r).1.affine_image (eucToFun r).toAffineEquiv
  have hvol_cube_pos : 0 < volume cubeFun :=
    (isOpen_interior.measure_pos volume hcubeFun_body.interior_nonempty).trans_le
      (measure_mono interior_subset)
  have hvol_cube_fin : volume cubeFun ≠ ⊤ := hcubeFun_body.isCompact.measure_lt_top.ne
  have hdet_le : ∀ (q₁ q₂ : Euc n) (hq₁ : q₁ ∈ vertSet (π '' K)) (hq₂ : q₂ ∈ vertSet (π '' K)),
      ∀ (e₁ e₂ : Euc r ≃ᵃ[ℝ] Euc r),
      (∃ z₁ ∈ fiber π K q₁, e₁ '' unitCube r = ι ⁻¹' fiberInKer π K z₁) →
      (∃ z₂ ∈ fiber π K q₂, e₂ '' unitCube r = ι ⁻¹' fiberInKer π K z₂) →
      ∀ (Φ₁ : Euc (n + r) →ᵃ[ℝ] Euc r),
      (∀ z ∈ K, Φ₁ z ∈ unitCube r) →
      (∀ v : Euc r, Φ₁.linear (ι v : Euc (n + r)) = e₁.linear.symm v) →
      |LinearMap.det ((eucToFun r).toLinearMap.comp ((e₁.linear.symm.toLinearMap.comp e₂.linear.toLinearMap).comp (eucToFun r).symm.toLinearMap))| ≤ 1 := by
    intro q₁ q₂ _ _ e₁ e₂ _ ⟨z₂, hz₂, he₂⟩ Φ₁ hΦ₁_K hΦ₁_lin
    let T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      (eucToFun r).toLinearMap.comp ((e₁.linear.symm.toLinearMap.comp e₂.linear.toLinearMap).comp (eucToFun r).symm.toLinearMap)
    let c₀ : Fin r → ℝ := eucToFun r (Φ₁ (z₂ + (ι (e₂ 0) : Euc (n + r))))
    have himg_sub : (fun x => c₀ + T x) '' cubeFun ⊆ cubeFun := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hmem : z₂ + (ι (e₂ u) : Euc (n + r)) ∈ K := by
        change e₂ u ∈ ι ⁻¹' fiberInKer π K z₂; rw [← he₂]; exact ⟨u, hu, rfl⟩
      have hΦ_eq : c₀ + T (eucToFun r u) = eucToFun r (Φ₁ (z₂ + (ι (e₂ u) : Euc (n + r)))) := by
        have heu : e₂ u = e₂ 0 + e₂.linear u := by
          have := e₂.toAffineMap.map_vadd 0 u; simpa [vadd_eq_add, add_comm] using this
        rw [heu, map_add ι, Submodule.coe_add]
        have hadd : z₂ + ((ι (e₂ 0) : Euc (n + r)) + (ι (e₂.linear u) : Euc (n + r))) =
            (z₂ + (ι (e₂ 0) : Euc (n + r))) + (ι (e₂.linear u) : Euc (n + r)) := by abel
        rw [hadd]
        have haff := Φ₁.map_vadd (z₂ + (ι (e₂ 0) : Euc (n + r))) (ι (e₂.linear u) : Euc (n + r))
        have haff' : Φ₁ ((z₂ + (ι (e₂ 0) : Euc (n + r))) + (ι (e₂.linear u) : Euc (n + r))) =
            Φ₁.linear (ι (e₂.linear u) : Euc (n + r)) + Φ₁ (z₂ + (ι (e₂ 0) : Euc (n + r))) := by
          simpa [vadd_eq_add, add_comm] using haff
        rw [haff', hΦ₁_lin (e₂.linear u), map_add]
        have hTu : T (eucToFun r u) = eucToFun r (e₁.linear.symm (e₂.linear u)) := by
          change eucToFun r (e₁.linear.symm (e₂.linear ((eucToFun r).symm (eucToFun r u)))) = _
          rw [LinearEquiv.symm_apply_apply]
        rw [hTu, add_comm]
      change c₀ + T (eucToFun r u) ∈ cubeFun
      rw [hΦ_eq]
      exact ⟨Φ₁ (z₂ + (ι (e₂ u) : Euc (n + r))), hΦ₁_K _ hmem, rfl⟩
    have hvol_img : volume ((fun x => c₀ + T x) '' cubeFun) =
        ENNReal.ofReal |LinearMap.det T| * volume cubeFun := by
      have h1 : (fun x => c₀ + T x) '' cubeFun = (fun y => c₀ + y) '' (T '' cubeFun) := by
        ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [h1]
      have h2 : volume ((fun y => c₀ + y) '' (T '' cubeFun)) = volume (T '' cubeFun) := by
        simpa using Measure.addHaar_image_add_left volume (T '' cubeFun) c₀
      rw [h2, Measure.addHaar_image_linearMap volume T cubeFun]
    have hle : ENNReal.ofReal |LinearMap.det T| * volume cubeFun ≤ 1 * volume cubeFun := by
      rw [one_mul, ← hvol_img]; exact measure_mono himg_sub
    have hdet_enn : ENNReal.ofReal |LinearMap.det T| ≤ ENNReal.ofReal 1 := by
      simpa using (ENNReal.mul_le_mul_iff_left hvol_cube_pos.ne' hvol_cube_fin).mp hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hdet_enn
  have hfiber_full : ∀ q ∈ vertSet (π '' K), ∀ u ∈ unitCube r, (q, u) ∈ Ψ '' K := by
    intro q hq
    obtain ⟨z_q, e_q, Φ_q, hz_q, he_q, hΦ_q_K, hΦ_q_fib⟩ := hΦ_all q hq
    have hΦ_q_lin : ∀ v : Euc r, Φ_q.linear (ι v : Euc (n + r)) = e_q.linear.symm v := by
      intro v
      let u := e_q.linear.symm v
      have h1 := hΦ_q_fib u; have h2 := hΦ_q_fib 0
      have heu : e_q u = e_q 0 + v := by
        have := e_q.toAffineMap.map_vadd 0 u; simpa [u, vadd_eq_add, add_comm] using this
      rw [heu, map_add ι, Submodule.coe_add] at h1
      have hadd : z_q + ((ι (e_q 0) : Euc (n + r)) + (ι v : Euc (n + r))) =
          (z_q + (ι (e_q 0) : Euc (n + r))) + (ι v : Euc (n + r)) := by abel
      rw [hadd] at h1
      have haff := Φ_q.map_vadd (z_q + (ι (e_q 0) : Euc (n + r))) (ι v : Euc (n + r))
      have haff' : Φ_q ((z_q + (ι (e_q 0) : Euc (n + r))) + (ι v : Euc (n + r))) =
          Φ_q.linear (ι v : Euc (n + r)) + Φ_q (z_q + (ι (e_q 0) : Euc (n + r))) := by
        simpa [vadd_eq_add, add_comm] using haff
      rw [h1, h2, add_zero] at haff'
      exact haff'.symm
    let T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      (eucToFun r).toLinearMap.comp ((e₀.linear.symm.toLinearMap.comp e_q.linear.toLinearMap).comp (eucToFun r).symm.toLinearMap)
    let Tinv : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      (eucToFun r).toLinearMap.comp ((e_q.linear.symm.toLinearMap.comp e₀.linear.toLinearMap).comp (eucToFun r).symm.toLinearMap)
    have hT_le : |LinearMap.det T| ≤ 1 := hdet_le p₀ q hp₀ hq e₀ e_q ⟨z₀, hz₀, he₀⟩ ⟨z_q, hz_q, he_q⟩ Φ₀ hΦ₀_K hΦ₀_lin
    have hTinv_le : |LinearMap.det Tinv| ≤ 1 := hdet_le q p₀ hq hp₀ e_q e₀ ⟨z_q, hz_q, he_q⟩ ⟨z₀, hz₀, he₀⟩ Φ_q hΦ_q_K hΦ_q_lin
    have hprod_id : T.comp Tinv = LinearMap.id := by
      apply LinearMap.ext; intro x; ext i
      change (eucToFun r (e₀.linear.symm (e_q.linear ((eucToFun r).symm
        (eucToFun r (e_q.linear.symm (e₀.linear ((eucToFun r).symm x)))))))) i = x i
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.apply_symm_apply]
    have hdet_mul : LinearMap.det T * LinearMap.det Tinv = 1 := by
      rw [← LinearMap.det_comp, hprod_id, LinearMap.det_id]
    have hdet_eq1 : |LinearMap.det T| = 1 := by
      have h1 : |LinearMap.det T| * |LinearMap.det Tinv| = 1 := by
        rw [← abs_mul, hdet_mul, abs_one]
      have hnn1 : 0 ≤ |LinearMap.det T| := abs_nonneg _
      have hnn2 : 0 ≤ |LinearMap.det Tinv| := abs_nonneg _
      nlinarith
    -- Now A = (fun x => c₀ + T x) '' cubeFun ⊆ cubeFun is closed with the same volume, hence A = cubeFun!
    let c₀ : Fin r → ℝ := eucToFun r (Φ₀ (z_q + (ι (e_q 0) : Euc (n + r))))
    let A : Set (Fin r → ℝ) := (fun x => c₀ + T x) '' cubeFun
    have hA_sub : A ⊆ cubeFun := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hmem : z_q + (ι (e_q u) : Euc (n + r)) ∈ K := by
        change e_q u ∈ ι ⁻¹' fiberInKer π K z_q; rw [← he_q]; exact ⟨u, hu, rfl⟩
      have hΦ_eq : c₀ + T (eucToFun r u) = eucToFun r (Φ₀ (z_q + (ι (e_q u) : Euc (n + r)))) := by
        have heu : e_q u = e_q 0 + e_q.linear u := by
          have := e_q.toAffineMap.map_vadd 0 u; simpa [vadd_eq_add, add_comm] using this
        rw [heu, map_add ι, Submodule.coe_add]
        have hadd : z_q + ((ι (e_q 0) : Euc (n + r)) + (ι (e_q.linear u) : Euc (n + r))) =
            (z_q + (ι (e_q 0) : Euc (n + r))) + (ι (e_q.linear u) : Euc (n + r)) := by abel
        rw [hadd]
        have haff := Φ₀.map_vadd (z_q + (ι (e_q 0) : Euc (n + r))) (ι (e_q.linear u) : Euc (n + r))
        have haff' : Φ₀ ((z_q + (ι (e_q 0) : Euc (n + r))) + (ι (e_q.linear u) : Euc (n + r))) =
            Φ₀.linear (ι (e_q.linear u) : Euc (n + r)) + Φ₀ (z_q + (ι (e_q 0) : Euc (n + r))) := by
          simpa [vadd_eq_add, add_comm] using haff
        rw [haff', hΦ₀_lin (e_q.linear u), map_add]
        have hTu : T (eucToFun r u) = eucToFun r (e₀.linear.symm (e_q.linear u)) := by
          change eucToFun r (e₀.linear.symm (e_q.linear ((eucToFun r).symm (eucToFun r u)))) = _
          rw [LinearEquiv.symm_apply_apply]
        rw [hTu, add_comm]
      change c₀ + T (eucToFun r u) ∈ cubeFun
      rw [hΦ_eq]; exact ⟨Φ₀ _, hΦ₀_K _ hmem, rfl⟩
    have hA_closed : IsClosed A :=
      (hcubeFun_body.isCompact.image (continuous_const.add T.continuous_of_finiteDimensional)).isClosed
    have hA_vol : volume A = volume cubeFun := by
      have h1 : A = (fun y => c₀ + y) '' (T '' cubeFun) := by
        ext y; simp only [A, Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [h1]
      have h2 : volume ((fun y => c₀ + y) '' (T '' cubeFun)) = volume (T '' cubeFun) := by
        simpa using Measure.addHaar_image_add_left volume (T '' cubeFun) c₀
      rw [h2, Measure.addHaar_image_linearMap volume T cubeFun, hdet_eq1, ENNReal.ofReal_one, one_mul]
    have hA_eq : A = cubeFun := eq_of_isClosed_subset_of_volume_eq hcubeFun_body hA_closed hA_sub hA_vol
    intro u hu
    have huA : eucToFun r u ∈ A := by rw [hA_eq]; exact ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := huA
    have hmem : z_q + (ι (e_q v) : Euc (n + r)) ∈ K := by
      change e_q v ∈ ι ⁻¹' fiberInKer π K z_q; rw [← he_q]; exact ⟨v, hv, rfl⟩
    refine ⟨z_q + (ι (e_q v) : Euc (n + r)), hmem, ?_⟩
    have hπeq : π (z_q + (ι (e_q v) : Euc (n + r))) = q := by
      rw [map_add, (ι (e_q v)).2, add_zero]; exact hz_q.2
    have hΦeq : Φ₀ (z_q + (ι (e_q v) : Euc (n + r))) = u := by
      apply (eucToFun r).injective
      rw [← hvu]
      have hev : e_q v = e_q 0 + e_q.linear v := by
        have := e_q.toAffineMap.map_vadd 0 v; simpa [vadd_eq_add, add_comm] using this
      rw [hev, map_add ι, Submodule.coe_add]
      have hadd : z_q + ((ι (e_q 0) : Euc (n + r)) + (ι (e_q.linear v) : Euc (n + r))) =
          (z_q + (ι (e_q 0) : Euc (n + r))) + (ι (e_q.linear v) : Euc (n + r)) := by abel
      rw [hadd]
      have haff := Φ₀.map_vadd (z_q + (ι (e_q 0) : Euc (n + r))) (ι (e_q.linear v) : Euc (n + r))
      have haff' : Φ₀ ((z_q + (ι (e_q 0) : Euc (n + r))) + (ι (e_q.linear v) : Euc (n + r))) =
          Φ₀.linear (ι (e_q.linear v) : Euc (n + r)) + Φ₀ (z_q + (ι (e_q 0) : Euc (n + r))) := by
        simpa [vadd_eq_add, add_comm] using haff
      rw [haff', hΦ₀_lin (e_q.linear v), map_add]
      have hTv : T (eucToFun r v) = eucToFun r (e₀.linear.symm (e_q.linear v)) := by
        change eucToFun r (e₀.linear.symm (e_q.linear ((eucToFun r).symm (eucToFun r v)))) = _
        rw [LinearEquiv.symm_apply_apply]
      change eucToFun r (e₀.linear.symm (e_q.linear v)) + c₀ = c₀ + T (eucToFun r v)
      rw [hTv, add_comm]
    exact Prod.ext hπeq hΦeq
  -- Conclude Ψ '' K = (π '' K) ×ˢ unitCube r by convexity!
  refine ⟨unitCube r, ⟨AffineEquiv.refl ℝ (Euc r), by simp⟩, Ψ, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hΦ₀_K z hz⟩
  · rintro ⟨b, u⟩ ⟨hb, hu⟩
    have hb_hull : b ∈ convexHull ℝ (vertSet (π '' K)) := by
      rw [vertSet, hB_poly.convexHull_extremePoints]; exact hb
    let Vfin := hB_poly.extremePoints_finite.toFinset
    have hVeq : (Vfin : Set (Euc n)) = vertSet (π '' K) := hB_poly.extremePoints_finite.coe_toFinset
    rw [← hVeq] at hb_hull
    obtain ⟨w, hw0, hw1, hsum⟩ := (mem_convexHull_finset_iff Vfin).mp hb_hull
    have hpair : (b, u) = ∑ q ∈ Vfin, w q • (q, u) := by
      ext
      · change b _ = (∑ q ∈ Vfin, w q • (q, u)).1 _
        rw [Prod.fst_sum]; simp only [Prod.smul_fst]; rw [hsum]
      · change u _ = (∑ q ∈ Vfin, w q • (q, u)).2 _
        rw [Prod.snd_sum]; simp only [Prod.smul_snd]
        rw [← Finset.sum_smul, hw1, one_smul]
    rw [hpair]
    exact (hK.convex.affine_image Ψ.toAffineMap).sum_mem hw0 hw1 fun q hq =>
      hfiber_full q (hVeq ▸ Finset.mem_coe.mpr hq) u hu

theorem illuminationNumber_le_of_isAffineProductWithBox {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {K : Set (Euc (n + r))} {B : Set (Euc n)}
    (hB : IsConvexBody B) (hBpoly : IsPolytope B)
    (hprod : IsAffineProductWithBox (r := r) K B) :
    illuminationNumber K ≤ 2 ^ r * illuminationNumber B ∧
    illuminationNumber K ≤ 2 ^ r * (vertSet B).ncard ∧
    ((vertSet B).ncard ≤ 2 ^ n →
      illuminationNumber K ≤ 2 ^ (n + r) ∧
      (illuminationNumber K = 2 ^ (n + r) ↔ IsParallelotope K)) := by
  have : Nontrivial (Euc n) := ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), fun h => by
    have := congrArg (fun v : Euc n => v ⟨0, hn⟩) h; simp at this⟩⟩
  have : Nontrivial (Euc r) := ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hr⟩ 1), fun h => by
    have := congrArg (fun v : Euc r => v ⟨0, hr⟩) h; simp at this⟩⟩
  obtain ⟨F, ⟨eF, heF⟩, eK, heK⟩ := hprod
  -- Transfer K to B ×ˢ unitCube r via eProd : Euc (n + r) ≃ᵃ Euc n × Euc r
  let eProd : Euc (n + r) ≃ᵃ[ℝ] Euc n × Euc r :=
    eK.trans (AffineEquiv.refl ℝ (Euc n) |>.prodCongr eF.symm)
  have heProd_img : eProd '' K = B ×ˢ unitCube r := by
    have h1 : eProd '' K = (AffineEquiv.refl ℝ (Euc n) |>.prodCongr eF.symm) '' (eK '' K) := by
      ext y; simp [eProd]
    rw [h1, heK]
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod, AffineEquiv.prodCongr_apply,
      AffineEquiv.refl_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
      refine ⟨ha, ?_⟩
      rw [← heF] at hb; obtain ⟨u, hu, rfl⟩ := hb
      rwa [AffineEquiv.symm_apply_apply]
    · rintro ⟨hx, hy⟩
      exact ⟨(x, eF y), ⟨hx, heF ▸ ⟨y, hy, rfl⟩⟩, rfl, AffineEquiv.symm_apply_apply eF y⟩
  have hIK_eq : illuminationNumber K = illuminationNumber (B ×ˢ unitCube r) := by
    rw [← heProd_img, illuminationNumber_affine_image]
  -- Standard Euclidean product equivalence Euc n × Euc r ≃ᵃ Euc (n + r)
  let prodToEuc : (Euc n × Euc r) ≃ₗ[ℝ] Euc (n + r) :=
    { toFun := fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
      invFun := fun z =>
        (WithLp.toLp 2 (fun i : Fin n => z (Fin.castAdd r i)),
         WithLp.toLp 2 (fun j : Fin r => z (Fin.natAdd n j)))
      map_add' := fun a b => by
        ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
      map_smul' := fun c a => by
        ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
      left_inv := fun p => by
        ext i <;> simp
      right_inv := fun z => by
        ext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k }
  -- Part 1: illuminationNumber (B ×ˢ unitCube r) ≤ 2^r * illuminationNumber B
  have hIB_le_prod : illuminationNumber (B ×ˢ unitCube r) ≤ 2 ^ r * illuminationNumber B := by
    obtain ⟨U, hUcard, hUill⟩ := exists_minLights_attained hB hB.frontier_subset
    have hU_all : IlluminatesSet B U B :=
      illuminates_of_illuminates_extremePoints hB fun x hx =>
        hUill x (hB.extremePoints_subset_frontier hx)
    -- Center of unitCube r
    let center : Euc r := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
    have hcenter : center ∈ interior (unitCube r) := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨1 / 4, by norm_num, fun y hy i => ?_⟩
      have hdist : ‖y - center‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hcoord : |y i - 1 / 2| ≤ ‖y - center‖ := by
        simpa [Real.norm_eq_abs, center] using PiLp.norm_apply_le (y - center) i
      have habs : |y i - 1 / 2| < 1 / 4 := lt_of_le_of_lt hcoord hdist
      rw [abs_lt] at habs; constructor <;> linarith
    let Cfin : Finset (Euc r) := Finset.univ.image cubeCorner
    let W : Finset (Euc (n + r)) :=
      (U.product Cfin).image (fun p => prodToEuc (p.1, center - p.2))
    have hCcube : IsConvexBody (unitCube r) := (witness_unitCube_isConvexBody r).1
    have hPbody : IsConvexBody (prodToEuc '' (B ×ˢ unitCube r)) :=
      (hB.prod hCcube).affine_image prodToEuc.toAffineEquiv
    have hW_ill : IlluminatesSet (prodToEuc '' (B ×ˢ unitCube r)) W
        ((prodToEuc '' (B ×ˢ unitCube r)).extremePoints ℝ) := by
      intro z hz
      have hz' : z ∈ (prodToEuc.toAffineEquiv.toAffineMap '' (B ×ˢ unitCube r)).extremePoints ℝ := hz
      rw [extremePoints_image_of_injective prodToEuc.toAffineEquiv.toAffineMap prodToEuc.injective] at hz'
      obtain ⟨⟨x, y⟩, hxy_ext, rfl⟩ := hz'
      have hx_ext : x ∈ B.extremePoints ℝ := by
        refine ⟨hxy_ext.1.1, fun a ha b hb hseg => ?_⟩
        obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
        have hseg' : (x, y) ∈ openSegment ℝ (a, y) (b, y) :=
          ⟨t, s, ht, hs, hts, Prod.ext hcomb (by change t • y + s • y = y; rw [← add_smul, hts, one_smul])⟩
        have hpair_eq := hxy_ext.2 (x₁ := (a, y)) (x₂ := (b, y)) ⟨ha, hxy_ext.1.2⟩ ⟨hb, hxy_ext.1.2⟩ hseg'
        exact congrArg Prod.fst hpair_eq
      have hy_ext : y ∈ (unitCube r).extremePoints ℝ := by
        refine ⟨hxy_ext.1.2, fun a ha b hb hseg => ?_⟩
        obtain ⟨t, s, ht, hs, hts, hcomb⟩ := hseg
        have hseg' : (x, y) ∈ openSegment ℝ (x, a) (x, b) :=
          ⟨t, s, ht, hs, hts, Prod.ext (by change t • x + s • x = x; rw [← add_smul, hts, one_smul]) hcomb⟩
        have hpair_eq := hxy_ext.2 (x₁ := (x, a)) (x₂ := (x, b)) ⟨hxy_ext.1.1, ha⟩ ⟨hxy_ext.1.1, hb⟩ hseg'
        exact congrArg Prod.snd hpair_eq
      obtain ⟨u, huU, hu_ne, s₁, hs₁, hxs₁⟩ := hU_all x hx_ext.1
      rw [unitCube_extremePoints_eq r] at hy_ext
      obtain ⟨b, rfl⟩ := hy_ext
      have hyC : cubeCorner b ∈ Cfin := Finset.mem_image_of_mem _ (Finset.mem_univ b)
      have hcy_ne : center - cubeCorner b ≠ 0 := by
        have hfr : cubeCorner b ∈ frontier (unitCube r) :=
          hCcube.extremePoints_subset_frontier (by rw [unitCube_extremePoints_eq r]; exact ⟨b, rfl⟩)
        exact sub_ne_zero.mpr (fun h => hfr.2 (h ▸ hcenter))
      have hmemW : prodToEuc (u, center - cubeCorner b) ∈ W :=
        Finset.mem_image.mpr ⟨(u, cubeCorner b), Finset.mem_product.mpr ⟨huU, hyC⟩, rfl⟩
      refine ⟨prodToEuc (u, center - cubeCorner b), hmemW, ?_⟩
      let s := min s₁ 1
      have hs : 0 < s := lt_min hs₁ one_pos
      have h1 : x + s • u ∈ interior B :=
        Illuminates.mono hB.convex hx_ext.1 hs₁ hxs₁ hs (min_le_left _ _)
      have h2 : cubeCorner b + s • (center - cubeCorner b) ∈ interior (unitCube r) :=
        Illuminates.mono hCcube.convex (cubeCorner_mem_unitCube b) one_pos (by simpa using hcenter)
          hs (min_le_right _ _)
      refine ⟨fun h0 => hu_ne (congrArg Prod.fst (prodToEuc.injective (h0.trans (map_zero _).symm))),
        s, hs, ?_⟩
      have himg : prodToEuc '' (B ×ˢ unitCube r) = (linearEquivHomeo prodToEuc) '' (B ×ˢ unitCube r) := rfl
      rw [himg, ← (linearEquivHomeo prodToEuc).image_interior (B ×ˢ unitCube r), interior_prod_eq]
      refine ⟨(x + s • u, cubeCorner b + s • (center - cubeCorner b)), ⟨h1, h2⟩, ?_⟩
      change prodToEuc (x + s • u, cubeCorner b + s • (center - cubeCorner b)) =
        prodToEuc (x, cubeCorner b) + s • prodToEuc (u, center - cubeCorner b)
      rw [← map_smul, ← map_add]; rfl
    have hcardW : W.card ≤ 2 ^ r * illuminationNumber B := by
      have hCcard : Cfin.card = 2 ^ r := by
        rw [Finset.card_image_of_injective _ (cubeCorner_injective r), Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc W.card ≤ (U.product Cfin).card := Finset.card_image_le
        _ = U.card * Cfin.card := Finset.card_product U Cfin
        _ = 2 ^ r * illuminationNumber B := by rw [hUcard, hCcard, mul_comm]; rfl
    have hIeq : illuminationNumber (B ×ˢ unitCube r) =
        illuminationNumber (prodToEuc '' (B ×ˢ unitCube r)) :=
      (illuminationNumber_affine_image (B ×ˢ unitCube r) prodToEuc.toAffineEquiv).symm
    rw [hIeq]
    exact (illuminationNumber_le_of_illuminates_extremePoints hPbody hW_ill).trans hcardW
  -- Part 2: illuminationNumber B ≤ (vertSet B).ncard
  have hIB_le_v : illuminationNumber B ≤ (vertSet B).ncard := by
    let hfin := hBpoly.extremePoints_finite
    let X := hfin.toFinset
    have hXeq : (X : Set (Euc n)) = B.extremePoints ℝ := hfin.coe_toFinset
    obtain ⟨p₀, hp₀⟩ := hB.interior_nonempty
    let U := X.image (fun x => p₀ - x)
    have hU : IlluminatesSet B U (B.extremePoints ℝ) := fun x hx => by
      have hxX : x ∈ X := hfin.mem_toFinset.mpr hx
      have hxfr := hB.extremePoints_subset_frontier hx
      exact ⟨p₀ - x, Finset.mem_image_of_mem _ hxX,
        sub_ne_zero.mpr (fun h => hxfr.2 (h ▸ hp₀)), 1, one_pos, by simpa using hp₀⟩
    calc illuminationNumber B ≤ U.card := illuminationNumber_le_of_illuminates_extremePoints hB hU
      _ ≤ X.card := Finset.card_image_le
      _ = (vertSet B).ncard := by rw [vertSet, ← hXeq, Set.ncard_coe_finset]
  refine ⟨hIK_eq ▸ hIB_le_prod,
    (hIK_eq ▸ hIB_le_prod).trans (Nat.mul_le_mul_left (2 ^ r) hIB_le_v),
    fun hv => ?_⟩
  have hIK_le : illuminationNumber K ≤ 2 ^ (n + r) := by
    calc illuminationNumber K ≤ 2 ^ r * (vertSet B).ncard :=
          (hIK_eq ▸ hIB_le_prod).trans (Nat.mul_le_mul_left (2 ^ r) hIB_le_v)
      _ ≤ 2 ^ r * 2 ^ n := Nat.mul_le_mul_left (2 ^ r) hv
      _ = 2 ^ (n + r) := by rw [Nat.pow_add, mul_comm]
  refine ⟨hIK_le, ⟨fun hEq => ?_, fun hPar => hPar.illuminationNumber (by omega)⟩⟩
  -- If illuminationNumber K = 2^(n+r), then illuminationNumber B = 2^n, so B is a parallelotope!
  have hIB_eq : illuminationNumber B = 2 ^ n := by
    have hle : illuminationNumber B ≤ 2 ^ n := hIB_le_v.trans hv
    have hge : 2 ^ (n + r) ≤ 2 ^ r * illuminationNumber B := hEq ▸ (hIK_eq ▸ hIB_le_prod)
    rw [Nat.pow_add, mul_comm] at hge
    have hpos : 0 < 2 ^ r := by positivity
    exact le_antisymm hle (Nat.le_of_mul_le_mul_left hge hpos)
  have hBpar : IsParallelotope B := isParallelotope_of_polytope_card_antipodal hn hB hBpoly hv hIB_eq
  obtain ⟨eB, heB⟩ := hBpar
  let eAll : Euc (n + r) ≃ᵃ[ℝ] Euc (n + r) :=
    prodToEuc.symm.toAffineEquiv.trans ((eB.prodCongr (AffineEquiv.refl ℝ (Euc r))).trans eProd.symm)
  refine ⟨eAll, ?_⟩
  have h1 : prodToEuc.symm '' unitCube (n + r) = unitCube n ×ˢ unitCube r := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨z, hz, hzeq⟩
      have hx : x = WithLp.toLp 2 (fun i : Fin n => z (Fin.castAdd r i)) := (congrArg Prod.fst hzeq).symm
      have hy : y = WithLp.toLp 2 (fun j : Fin r => z (Fin.natAdd n j)) := (congrArg Prod.snd hzeq).symm
      exact ⟨fun i => by rw [hx]; exact hz (Fin.castAdd r i),
             fun j => by rw [hy]; exact hz (Fin.natAdd n j)⟩
    · rintro ⟨hx, hy⟩
      refine ⟨prodToEuc (x, y), fun k => ?_, LinearEquiv.symm_apply_apply prodToEuc (x, y)⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa [prodToEuc] using hx i
      · simpa [prodToEuc] using hy j
  have h2 : (eB.prodCongr (AffineEquiv.refl ℝ (Euc r))) '' (unitCube n ×ˢ unitCube r) =
      B ×ˢ unitCube r := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod, AffineEquiv.prodCongr_apply,
      AffineEquiv.refl_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl⟩
      exact ⟨heB ▸ ⟨a, ha, rfl⟩, hb⟩
    · rintro ⟨hx, hy⟩
      rw [← heB] at hx; obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨(a, y), ⟨ha, hy⟩, rfl, rfl⟩
  have h3 : eProd.symm '' (B ×ˢ unitCube r) = K := by
    rw [← heProd_img]; ext z; simp
  calc eAll '' unitCube (n + r)
      = eProd.symm '' ((eB.prodCongr (AffineEquiv.refl ℝ (Euc r))) ''
          (prodToEuc.symm '' unitCube (n + r))) := by
        ext z; simp only [eAll, Set.mem_image, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(eB.prodCongr (AffineEquiv.refl ℝ (Euc r))) (prodToEuc.symm x),
            ⟨prodToEuc.symm x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
    _ = K := by rw [h1, h2, h3]

end HadwigerChromatic
