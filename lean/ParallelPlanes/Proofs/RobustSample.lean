-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Orbit
public import ParallelPlanes.Proofs.CompactPack
public import ParallelPlanes.Proofs.PackTuple
public import ParallelPlanes.Proofs.CoincidentAngle

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

private theorem compact_boundary {t : ℕ} {C : Family t} (hc : Bodies C) :
    CompactSpace (Boundary C) := by
  have hS : IsCompact {x : Fin t × Plane | x.2 ∈ frontier (C x.1)} := by
    have heq : {x : Fin t × Plane | x.2 ∈ frontier (C x.1)} =
        ⋃ i : Fin t, ({i} : Set (Fin t)) ×ˢ frontier (C i) := by
      ext x
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun h => ⟨x.1, rfl, h⟩, fun ⟨i, hi, h⟩ => by rw [hi]; exact h⟩
    rw [heq]
    refine isCompact_iUnion fun i => isCompact_singleton.prod ?_
    exact (hc i).isCompact.of_isClosed_subset isClosed_frontier (hc i).frontier_subset
  exact isCompact_iff_compactSpace.mp hS

private theorem isOpen_lit {t : ℕ} (C : Family t) (q : ℝ) :
    IsOpen {x : Boundary C | Lit x q} := by
  have hU : IsOpen (⋃ i : Fin t, ({i} : Set (Fin t)) ×ˢ
      {y : Plane | Illuminates (C i) (unitVecDeg q) y}) :=
    isOpen_iUnion fun i => (isOpen_discrete _).prod (isOpen_illuminated_points (C i) (unitVecDeg q))
  have heq : {x : Boundary C | Lit x q} =
      Subtype.val ⁻¹' (⋃ i : Fin t, ({i} : Set (Fin t)) ×ˢ
        {y : Plane | Illuminates (C i) (unitVecDeg q) y}) := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨x.1.1, rfl, h⟩, fun ⟨i, hi, h⟩ => by dsimp only [Lit]; rw [hi]; exact h⟩
  rw [heq]
  exact hU.preimage continuous_subtype_val

private theorem continuous_unitVecDeg : Continuous unitVecDeg := by
  have hdeg : Continuous degToRad := by
    change Continuous fun θ : ℝ => θ * (Real.pi / 180)
    exact continuous_id.mul continuous_const
  rw [Metric.continuous_iff]
  intro a ε hε
  have hcont : Continuous (fun b : ℝ => 2 - 2 * Real.cos (degToRad (b - a))) :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (hdeg.comp (continuous_id.sub continuous_const))))
  have h0 : (2 : ℝ) - 2 * Real.cos (degToRad (a - a)) = 0 := by
    simp [degToRad]
  rcases (Metric.continuous_iff.mp hcont) a (ε ^ 2) (pow_pos hε 2) with ⟨δ, hδ, h⟩
  refine ⟨δ, hδ, fun b hb => ?_⟩
  have h1 := h b hb
  rw [h0, Real.dist_eq, sub_zero] at h1
  have hsq : ‖unitVecDeg b - unitVecDeg a‖ ^ 2 = 2 - 2 * Real.cos (degToRad (b - a)) := by
    rw [norm_sub_sq_real, unitVecDeg_norm, unitVecDeg_norm, unitVecDeg_inner]
    ring
  have h2 : dist (unitVecDeg b) (unitVecDeg a) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm, hsq]
    exact lt_of_le_of_lt (le_abs_self _) h1
  by_contra hge
  push_neg at hge
  have hd : 0 ≤ dist (unitVecDeg b) (unitVecDeg a) := dist_nonneg
  nlinarith

private theorem isOpen_lit_angle {t : ℕ} {C : Family t} (x : Boundary C) :
    IsOpen {q : ℝ | Lit x q} :=
  (isOpen_illuminating_dirs (C x.val.1) x.val.2).preimage continuous_unitVecDeg

private theorem exists_triple {t k : ℕ} {C : Family t} (hc : Bodies C) (hk : packing C ≤ k)
    (f : Fin (k + 1) → Boundary C) :
    ∃ (i j : Fin (k + 1)) (q : Fin 3 → ℝ),
      i ≠ j ∧ (∀ u, Lit (f i) (q u) ∧ Lit (f j) (q u)) ∧
        ∀ u v, unitVecDeg (q u) = unitVecDeg (q v) → u = v := by
  have hex : ∃ i j : Fin (k + 1), i ≠ j ∧ ∃ q0 : ℝ, Lit (f i) q0 ∧ Lit (f j) q0 := by
    by_contra h
    have hle := packing_tuple hc (k + 1) f (fun i j hij hq => h ⟨i, j, hij, hq⟩)
    omega
  rcases hex with ⟨i, j, hij, q0, hqi, hqj⟩
  have hopen : IsOpen ({q : ℝ | Lit (f i) q} ∩ {q : ℝ | Lit (f j) q}) :=
    (isOpen_lit_angle (f i)).inter (isOpen_lit_angle (f j))
  rcases Metric.isOpen_iff.mp hopen q0 ⟨hqi, hqj⟩ with ⟨δ, hδ, hball⟩
  set ε : ℝ := min (δ / 4) 1
  have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε_le_δ : ε ≤ δ / 4 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  refine ⟨i, j, fun u : Fin 3 => q0 + (u.val : ℝ) * ε, hij, ?_, ?_⟩
  · intro u
    have hu : (u.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ u.isLt
    have hu0 : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg u.val
    have hsub : q0 + (u.val : ℝ) * ε - q0 = (u.val : ℝ) * ε := by ring
    have hdist : dist (q0 + (u.val : ℝ) * ε) q0 < δ := by
      rw [Real.dist_eq, hsub, abs_of_nonneg (mul_nonneg hu0 hε_pos.le)]
      nlinarith
    exact hball (Metric.mem_ball.mpr hdist)
  · intro u v he
    rcases coincident_angle he with ⟨m, hm⟩
    have hu : (u.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ u.isLt
    have hv : (v.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ v.isLt
    have hu0 : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg u.val
    have hv0 : (0 : ℝ) ≤ (v.val : ℝ) := Nat.cast_nonneg v.val
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hml : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith
      · have hmg : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at hm
    have hmul : ((u.val : ℝ) - (v.val : ℝ)) * ε = 0 := by
      rw [sub_mul]
      linarith
    have hval : (u.val : ℝ) = (v.val : ℝ) := by
      rcases mul_eq_zero.mp hmul with hsub | hε0
      · linarith
      · linarith
    exact Fin.ext (Nat.cast_injective hval)

theorem robust_sample (hc : Bodies C) (hk : packing C ≤ k) :
    ∃ D, RobustSample C k D := by
  haveI : CompactSpace (Boundary C) := compact_boundary hc
  choose i j q h using fun f : Fin (k + 1) → Boundary C => exists_triple hc hk f
  let U : (Fin (k + 1) → Boundary C) → Set (Fin (k + 1) → Boundary C) := fun f =>
    ⋂ u : Fin 3,
      ((fun g : Fin (k + 1) → Boundary C => g (i f)) ⁻¹' {x : Boundary C | Lit x (q f u)}) ∩
      ((fun g : Fin (k + 1) → Boundary C => g (j f)) ⁻¹' {x : Boundary C | Lit x (q f u)})
  have hU_open : ∀ f, IsOpen (U f) := fun f =>
    isOpen_iInter_of_finite fun u =>
      ((isOpen_lit C (q f u)).preimage (continuous_apply (i f))).inter
        ((isOpen_lit C (q f u)).preimage (continuous_apply (j f)))
  have hcover : (univ : Set (Fin (k + 1) → Boundary C)) ⊆ ⋃ f, U f := by
    intro f _
    refine mem_iUnion.mpr ⟨f, mem_iInter.mpr fun u => ?_⟩
    exact (h f).2.1 u
  rcases isCompact_univ.elim_finite_subcover U hU_open hcover with ⟨F, hF⟩
  refine ⟨F.biUnion fun f => Finset.univ.image (q f), ?_⟩
  intro g
  have hg : g ∈ ⋃ f ∈ F, U f := hF (mem_univ g)
  rcases mem_iUnion₂.mp hg with ⟨f, hf, hgu⟩
  refine ⟨i f, j f, (h f).1, q f, fun u => ?_, (h f).2.2⟩
  have hlit : Lit (g (i f)) (q f u) ∧ Lit (g (j f)) (q f u) := mem_iInter.mp hgu u
  exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩,
    hlit.1, hlit.2⟩

end ParallelPlanes
