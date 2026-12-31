-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AlignChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

theorem width_chart {N : Set Plane} (ha : LongEdge A x y g)
    (hw : ∃ f : Plane →ₗ[ℝ] ℝ, f x < f y ∧ ChordBound A f (f y-f x) ∧
      ChordBound M f (f y-f x) ∧ ChordBound W f (f y-f x) ∧ ChordBound N f (f y-f x)) :
    ∃ L : Plane ≃ₗ[ℝ] Z, L (y-x) = (1,0) ∧ (∀ z, (L z).2 = g z) ∧
    (∀ z ∈ A, ∀ w ∈ A, (L (z-w)).1 ≤ 1) ∧
    (∀ z ∈ M, ∀ w ∈ M, (L (z-w)).1 ≤ 1) ∧
    (∀ z ∈ W, ∀ w ∈ W, (L (z-w)).1 ≤ 1) ∧
    (∀ z ∈ N, ∀ w ∈ N, (L (z-w)).1 ≤ 1) := by
  obtain ⟨m,hm,hA,hM,hW,hN⟩ := hw
  have hp : 0 < m y - m x := sub_pos.mpr hm
  let u := (m y - m x)⁻¹ • m
  have hu : u (y-x) = 1 := by
    change (m y - m x)⁻¹ * m (y-x) = 1
    rw [map_sub,inv_mul_cancel₀ hp.ne']
  obtain ⟨z,hz⟩ : ∃ z, g z ≠ 0 := by
    by_contra! hh
    exact ha.nz (LinearMap.ext hh)
  let v := (g z)⁻¹ • z
  have hv : g v = 1 := by unfold v; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hz]
  obtain ⟨L,hL⟩ := make_chart u g (y-x) (v - u v • (y-x)) hu ha.ker
    (by rw [map_sub,map_smul u (u v) (y-x),hu,smul_eq_mul,mul_one,sub_self])
    (by rw [map_sub,map_smul g (u v) (y-x),ha.ker,smul_zero,sub_zero,hv])
  have hh {D : Set Plane} (hd : ChordBound D m (m y - m x)) :
      ∀ z ∈ D, ∀ w ∈ D, (L (z-w)).1 ≤ 1 := by
    intro z h1 w h2
    rw [hL]
    change (m y - m x)⁻¹ * m (z-w) ≤ 1
    rw [map_sub,← div_eq_inv_mul,div_le_iff₀ hp,one_mul]
    exact hd w h2 z h1
  exact ⟨L,by rw [hL,hu,ha.ker],fun z => by rw [hL],hh hA,hh hM,hh hW,hh hN⟩

theorem parallel_form (ha : Aligned A M x y c d g)
    (hj : j ≠ 0) (he : j (d-c) = 0)
    (hg : ∀ z, (L z).2 = g z) : ∃ t : ℝ, t ≠ 0 ∧ ∀ z, j z = t * g z := by
  let v := L.symm (0,1)
  have hv : g v = 1 := by rw [← hg]; simp [v]
  have hs (z : Plane) : j z = j v * g z := by
    have hz : (-g) (z - g z • v) = 0 := by simp [hv]
    obtain ⟨t,ht⟩ := ha.second.span hz
    have hh := congrArg j ht
    rw [map_smul,he,smul_zero,map_sub,map_smul,smul_eq_mul] at hh
    linarith
  refine ⟨j v,?_,hs⟩
  intro h0
  apply hj
  apply LinearMap.ext
  intro z
  rw [hs,h0,zero_mul,LinearMap.zero_apply]

theorem horizontal_edge (ha : LongEdge A x y g) (hd : L (y-x) = (1,0))
    (hg : ∀ z, (L z).2 = g z) (hw : LongEdge W c d j)
    {t : ℝ} (ht : t ≠ 0) (hj : ∀ z, j z = t * g z)
    (hm : (L (d-c)).1 ≤ 1) (hp : 0 < (L (d-c)).1)
    (hW : Dominant W M A) : L (d-c) = (1,0) := by
  have hv : (L (d-c)).2 = 0 := by
    rw [hg]
    exact (mul_eq_zero.mp ((hj _).symm.trans hw.ker)).resolve_left ht
  have hi : (L (d-c)).1⁻¹ • (d-c) = y-x := by
    apply L.injective
    rw [map_smul,hd]
    exact Prod.ext (inv_mul_cancel₀ hp.ne') (by change (L (d-c)).1⁻¹ * (L (d-c)).2 = 0; rw [hv,mul_zero])
  have hb := dominant_scale (M := A) (W := M)
    (show Dominant W A M from fun x y g he => by
      obtain ⟨m,hm,h₁,h₂,h₃⟩ := hW x y g he
      exact ⟨m,hm,h₁,h₃,h₂⟩) hw ha.anti.1 ha.anti.2.1 hi
  exact Prod.ext (hm.antisymm ((inv_le_one₀ hp).mp hb)) hv

theorem chart_range (hw : ∀ z ∈ A, ∀ w ∈ A, (L (z-w)).1 ≤ 1)
    {T : ℝ} (hl : (0,T) ∈ chartAt L o '' A) (hr : (1,T) ∈ chartAt L o '' A) :
    ∀ z ∈ chartAt L o '' A, 0 ≤ z.1 ∧ z.1 ≤ 1 := by
  obtain ⟨c,hc,he⟩ := hl
  obtain ⟨d,hd,hf⟩ := hr
  rintro _ ⟨z,hz,rfl⟩
  have h1 := hw d hd z hz
  have h2 := hw z hz c hc
  change ((chartAt L o).linear (d-z)).1 ≤ 1 at h1
  change ((chartAt L o).linear (z-c)).1 ≤ 1 at h2
  rw [chart_diff,hf,Prod.fst_sub] at h1
  rw [chart_diff,he,Prod.fst_sub] at h2
  dsimp at h1 h2
  constructor <;> linarith

end ParallelPlanes
