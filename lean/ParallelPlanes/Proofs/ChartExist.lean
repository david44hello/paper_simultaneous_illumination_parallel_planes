-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Sliding
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane}

theorem chart_exist (hM : IsConvexBody M) (hf : (M.extremePoints ℝ).Finite)
    (hc : (M.extremePoints ℝ).ncard = 3) : TriangleChart M := by
  obtain ⟨S, hS⟩ : ∃ S : Finset Plane, (S : Set Plane) = M.extremePoints ℝ :=
    ⟨hf.toFinset, hf.coe_toFinset⟩
  have hcard : S.card = 3 := by
    have h1 : (S : Set Plane).ncard = 3 := by
      rw [hS]
      exact hc
    simpa using h1
  obtain ⟨o, p, q, -, -, -, hSpq⟩ := Finset.card_eq_three.mp hcard
  have hM_hull : convexHull ℝ ({o, p, q} : Set Plane) = M := by
    have hcoe : (({o, p, q} : Finset Plane) : Set Plane) = ({o, p, q} : Set Plane) := by simp
    rw [← hcoe, ← hSpq, hS]
    exact convexHull_extremePoints_eq hM.isCompact hM.convex
  let u : Plane := p - o
  let w : Plane := q - o
  have hM_mem : ∀ z : Plane,
      z ∈ M ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z - o = a • u + b • w := by
    intro z
    constructor
    · intro hz
      let T : Set Plane :=
        {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x - o = a • u + b • w}
      have hT_conv : Convex ℝ T := by
        intro x hx y hy s t hs ht hst
        rcases hx with ⟨a₁, b₁, ha₁, hb₁, hab₁, hx⟩
        rcases hy with ⟨a₂, b₂, ha₂, hb₂, hab₂, hy⟩
        refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        calc (s • x + t • y) - o
            = (s • x + t • y) - (s + t) • o := by rw [hst, one_smul]
          _ = s • (x - o) + t • (y - o) := by simp only [add_smul, smul_sub]; abel
          _ = s • (a₁ • u + b₁ • w) + t • (a₂ • u + b₂ • w) := by rw [hx, hy]
          _ = (s * a₁ + t * a₂) • u + (s * b₁ + t * b₂) • w := by
              simp only [smul_add, smul_smul, add_smul]; abel
      have hsub : ({o, p, q} : Set Plane) ⊆ T := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp [u]⟩
        · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp [w]⟩
      have hMT : M ⊆ T := by
        rw [← hM_hull]
        exact convexHull_min hsub hT_conv
      exact hMT hz
    · rintro ⟨a, b, ha, hb, hab, hz⟩
      have ho : o ∈ M := by
        rw [← hM_hull]
        exact subset_convexHull ℝ ({o, p, q} : Set Plane) (by simp)
      have hp : p ∈ M := by
        rw [← hM_hull]
        exact subset_convexHull ℝ ({o, p, q} : Set Plane) (by simp)
      have hq : q ∈ M := by
        rw [← hM_hull]
        exact subset_convexHull ℝ ({o, p, q} : Set Plane) (by simp)
      have hz_eq : z = (1 - (a + b)) • o + a • p + b • q := by
        have h1 : z = o + (a • u + b • w) := by rw [← hz]; abel
        rw [h1]
        dsimp only [u, w]
        simp only [sub_smul, smul_sub, one_smul, add_smul]
        abel
      by_cases hs : a + b = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [hz_eq, hs, ha0, hb0]
        simpa using ho
      · have hs_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hs)
        have hcomb : (a / (a + b)) • p + (b / (a + b)) • q ∈ M := by
          apply hM.convex hp hq (div_nonneg ha hs_pos.le) (div_nonneg hb hs_pos.le)
          rw [← add_div, div_self hs]
        have hma : (a + b) * (a / (a + b)) = a := by
          rw [← mul_div_assoc, div_eq_iff hs]; ring
        have hmb : (a + b) * (b / (a + b)) = b := by
          rw [← mul_div_assoc, div_eq_iff hs]; ring
        have hz_eq2 :
            z = (1 - (a + b)) • o + (a + b) • ((a / (a + b)) • p + (b / (a + b)) • q) := by
          rw [hz_eq, smul_add, smul_smul, smul_smul, hma, hmb]
          abel
        rw [hz_eq2]
        exact hM.convex ho hcomb (by linarith) hs_pos.le (by ring)
  have hspan : ∀ v : Plane, ∃ a b : ℝ, a • u + b • w = v := by
    obtain ⟨x₀, hx₀⟩ := hM.interior_nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    have hx₀_mem : x₀ ∈ M := hball (Metric.mem_ball_self hε)
    obtain ⟨a₀, b₀, -, -, -, hx₀_eq⟩ := (hM_mem x₀).mp hx₀_mem
    intro v
    by_cases hv : v = 0
    · exact ⟨0, 0, by simp [hv]⟩
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let c : ℝ := ε / (2 * ‖v‖)
      have hc_pos : 0 < c := div_pos hε (mul_pos (by norm_num) hv_pos)
      have hy_ball : x₀ + c • v ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc_pos.le]
        have hmul : c * ‖v‖ = ε / 2 := by
          dsimp only [c]
          rw [mul_comm, ← mul_div_assoc,
            div_eq_div_iff (mul_ne_zero (by norm_num) hv_pos.ne') (by norm_num)]
          ring
        linarith
      obtain ⟨a₁, b₁, -, -, -, hy_eq⟩ := (hM_mem (x₀ + c • v)).mp (hball hy_ball)
      have hcv : c • v = (a₁ - a₀) • u + (b₁ - b₀) • w := by
        calc c • v
            = ((x₀ + c • v) - o) - (x₀ - o) := by abel
          _ = (a₁ • u + b₁ • w) - (a₀ • u + b₀ • w) := by rw [hy_eq, hx₀_eq]
          _ = (a₁ - a₀) • u + (b₁ - b₀) • w := by simp only [sub_smul]; abel
      refine ⟨c⁻¹ * (a₁ - a₀), c⁻¹ * (b₁ - b₀), ?_⟩
      calc (c⁻¹ * (a₁ - a₀)) • u + (c⁻¹ * (b₁ - b₀)) • w
          = c⁻¹ • ((a₁ - a₀) • u + (b₁ - b₀) • w) := by simp only [smul_add, smul_smul]
        _ = c⁻¹ • (c • v) := by rw [← hcv]
        _ = v := inv_smul_smul₀ hc_pos.ne' v
  have hadd : ∀ (x y : Plane) (i : Fin 2), (x + y) i = x i + y i := by intros; simp
  have hsmul : ∀ (c : ℝ) (x : Plane) (i : Fin 2), (c • x) i = c * x i := by intros; simp
  let d : ℝ := u 0 * w 1 - u 1 * w 0
  have hd : d ≠ 0 := by
    intro hd0
    have hdet_u : ∀ v : Plane, v 0 * u 1 - v 1 * u 0 = 0 := by
      intro v
      obtain ⟨a, b, hab⟩ := hspan v
      have h0 : v 0 = a * u 0 + b * w 0 := by
        rw [← hab, hadd, hsmul, hsmul]
      have h1 : v 1 = a * u 1 + b * w 1 := by
        rw [← hab, hadd, hsmul, hsmul]
      rw [h0, h1]
      have hpoly : (a * u 0 + b * w 0) * u 1 - (a * u 1 + b * w 1) * u 0 = -b * d := by
        dsimp only [d]; ring
      rw [hpoly, hd0, mul_zero]
    have hdet_w : ∀ v : Plane, v 0 * w 1 - v 1 * w 0 = 0 := by
      intro v
      obtain ⟨a, b, hab⟩ := hspan v
      have h0 : v 0 = a * u 0 + b * w 0 := by
        rw [← hab, hadd, hsmul, hsmul]
      have h1 : v 1 = a * u 1 + b * w 1 := by
        rw [← hab, hadd, hsmul, hsmul]
      rw [h0, h1]
      have hpoly : (a * u 0 + b * w 0) * w 1 - (a * u 1 + b * w 1) * w 0 = a * d := by
        dsimp only [d]; ring
      rw [hpoly, hd0, mul_zero]
    let e₀ : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
    let e₁ : Plane := WithLp.toLp 2 (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0)
    have he₀0 : e₀ 0 = 1 := by simp [e₀]
    have he₀1 : e₀ 1 = 0 := by simp [e₀]
    have he₁0 : e₁ 0 = 0 := by simp [e₁]
    have he₁1 : e₁ 1 = 1 := by simp [e₁]
    have hu1 : u 1 = 0 := by
      have h := hdet_u e₀
      rw [he₀0, he₀1] at h
      linarith
    have hu0 : u 0 = 0 := by
      have h := hdet_u e₁
      rw [he₁0, he₁1] at h
      linarith
    have hw1 : w 1 = 0 := by
      have h := hdet_w e₀
      rw [he₀0, he₀1] at h
      linarith
    have hw0 : w 0 = 0 := by
      have h := hdet_w e₁
      rw [he₁0, he₁1] at h
      linarith
    obtain ⟨a, b, hab⟩ := hspan e₀
    have h0 : e₀ 0 = a * u 0 + b * w 0 := by
      rw [← hab, hadd, hsmul, hsmul]
    rw [he₀0, hu0, hw0] at h0
    linarith
  let f : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun v => (v 0 * w 1 - v 1 * w 0) / d
      map_add' := fun x y => by simp only [hadd]; ring
      map_smul' := fun c x => by simp only [hsmul, RingHom.id_apply, smul_eq_mul]; ring }
  let g : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun v => (u 0 * v 1 - u 1 * v 0) / d
      map_add' := fun x y => by simp only [hadd]; ring
      map_smul' := fun c x => by simp only [hsmul, RingHom.id_apply, smul_eq_mul]; ring }
  have hf_eval : ∀ a b : ℝ, f (a • u + b • w) = a := by
    intro a b
    change ((a • u + b • w) 0 * w 1 - (a • u + b • w) 1 * w 0) / d = a
    simp only [hadd, hsmul]
    rw [div_eq_iff hd]
    dsimp only [d]
    ring
  have hg_eval : ∀ a b : ℝ, g (a • u + b • w) = b := by
    intro a b
    change (u 0 * (a • u + b • w) 1 - u 1 * (a • u + b • w) 0) / d = b
    simp only [hadd, hsmul]
    rw [div_eq_iff hd]
    dsimp only [d]
    ring
  have hrecon : ∀ v : Plane, f v • u + g v • w = v := by
    intro v
    have hcoord : ∀ i : Fin 2, (f v • u + g v • w) i = v i := by
      rw [Fin.forall_fin_two]
      constructor
      · rw [hadd, hsmul, hsmul]
        change (v 0 * w 1 - v 1 * w 0) / d * u 0 + (u 0 * v 1 - u 1 * v 0) / d * w 0 = v 0
        calc (v 0 * w 1 - v 1 * w 0) / d * u 0 + (u 0 * v 1 - u 1 * v 0) / d * w 0
            = ((v 0 * w 1 - v 1 * w 0) * u 0 + (u 0 * v 1 - u 1 * v 0) * w 0) / d := by ring
          _ = v 0 := by rw [div_eq_iff hd]; dsimp only [d]; ring
      · rw [hadd, hsmul, hsmul]
        change (v 0 * w 1 - v 1 * w 0) / d * u 1 + (u 0 * v 1 - u 1 * v 0) / d * w 1 = v 1
        calc (v 0 * w 1 - v 1 * w 0) / d * u 1 + (u 0 * v 1 - u 1 * v 0) / d * w 1
            = ((v 0 * w 1 - v 1 * w 0) * u 1 + (u 0 * v 1 - u 1 * v 0) * w 1) / d := by ring
          _ = v 1 := by rw [div_eq_iff hd]; dsimp only [d]; ring
    ext i
    exact hcoord i
  refine ⟨o, f, g, ?_, ?_⟩
  · intro a b
    exact ⟨a • u + b • w, hf_eval a b, hg_eval a b⟩
  · intro z
    rw [hM_mem z]
    constructor
    · rintro ⟨a, b, ha, hb, hab, hz⟩
      rw [hz, hf_eval a b, hg_eval a b]
      exact ⟨ha, hb, hab⟩
    · rintro ⟨hfz, hgz, hfgz⟩
      exact ⟨f (z - o), g (z - o), hfz, hgz, hfgz, (hrecon (z - o)).symm⟩

end ParallelPlanes
