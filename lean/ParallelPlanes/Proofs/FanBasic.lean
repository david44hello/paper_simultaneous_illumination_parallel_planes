-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Polygon
public import ParallelPlanes.Proofs.AxisLights
public import ParallelPlanes.Proofs.AxisUnique
public import ParallelPlanes.Proofs.LineFace
public import ParallelPlanes.Proofs.SupportAngle
public import ParallelPlanes.Proofs.HalfEnumeration
public import ParallelPlanes.Proofs.OpenFan

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {p q : ℝ} {x y : Plane}

theorem polygon_sine (p q : ℝ) :
    leftForm p (unitVecDeg q) = Real.sin (degToRad (q-p)) := by
  change Real.cos (degToRad p) * Real.sin (degToRad q) -
    Real.sin (degToRad p) * Real.cos (degToRad q) = _
  rw [degToRad_sub,Real.sin_sub]
  ring

theorem fan_pos (hl : p < q) (hr : q < p+180) : 0 < leftForm p (unitVecDeg q) := by
  rw [polygon_sine]
  have hh : 0 < Real.pi / 180 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by linarith) hh
  · rw [← degToRad_180]
    exact mul_lt_mul_of_pos_right (by linarith) hh

theorem fan_neg (hl : p < q) (hr : q < p+180) : leftForm q (unitVecDeg p) < 0 := by
  have h := fan_pos hl hr
  change unitVecDeg p 0 * unitVecDeg q 1 - unitVecDeg p 1 * unitVecDeg q 0 > 0 at h
  change unitVecDeg q 0 * unitVecDeg p 1 - unitVecDeg q 1 * unitVecDeg p 0 < 0
  linarith

theorem fan_zero (p : ℝ) : leftForm p (unitVecDeg p) = 0 := by
  simp [polygon_sine,degToRad]

theorem fan_nonzero (p : ℝ) : leftForm p ≠ 0 := by
  have h := fan_pos (show p < p+90 by linarith) (by linarith)
  intro h0
  rw [h0,LinearMap.zero_apply] at h
  exact lt_irrefl _ h

theorem fan_unit (p : ℝ) : unitVecDeg p ≠ 0 := by
  intro h
  have h' := unitVecDeg_norm p
  rw [h,norm_zero] at h'
  exact zero_ne_one h'

theorem fan_line (he : leftForm p x = leftForm p y) :
    ∃ r : ℝ, y = x + r • unitVecDeg p := by
  obtain ⟨v,hv,_,hh⟩ := axis_kernel_generator _ (fan_nonzero p)
  obtain ⟨b,hb⟩ := hh (unitVecDeg p) (fan_zero p)
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hb
    exact fan_unit p hb.symm
  obtain ⟨r,hr⟩ := hh (y-x) (by rw [map_sub,he,sub_self])
  exact ⟨r/b,by rw [← hb,smul_smul,div_mul_cancel₀ _ hb0,hr]; abel⟩

theorem fan_half (p : ℝ) : leftForm (p+180) = -leftForm p := by
  apply LinearMap.ext
  intro z
  simp [leftForm, unitVecDeg, degToRad_add, degToRad_180, Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem fan_period (p : ℝ) : sideAt B (p+360) = sideAt B p := by
  simp [show p+360 = p+180+180 by ring,sideAt,fan_half]

theorem side_eq (hx : x ∈ sideAt B p) (hy : y ∈ sideAt B p) :
    leftForm p x = leftForm p y := le_antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)

theorem side_strict (hx : x ∈ sideAt B p) (hy : y ∈ interior B) : leftForm p x < leftForm p y := by
  let u := unitVecDeg (p+90)
  have hpos : 0 < leftForm p u := fan_pos (by linarith) (by linarith)
  obtain ⟨_,t,ht,hmem⟩ := illuminates_of_mem_interior (neg_ne_zero.mpr (fan_unit (p+90))) hy
  have hs := hx.2 _ (interior_subset hmem)
  rw [map_add,map_smul,map_neg,smul_eq_mul] at hs
  change 0 < leftForm p (unitVecDeg (p+90)) at hpos
  linarith [mul_pos ht hpos]

theorem side_disjoint (hb : IsConvexBody B) (hx : x ∈ sideAt B p)
    (hx' : x ∈ sideAt B (p+180)) : False := by
  obtain ⟨y,hy⟩ := hb.interior_nonempty
  have hs := side_strict hx' hy
  rw [fan_half,LinearMap.neg_apply,LinearMap.neg_apply] at hs
  linarith [side_strict hx hy]

theorem side_edge (hb : IsConvexBody B) (hp : p ∈ edgeAngles B) : Edge B (sideAt B p) := by
  have he : sideAt B p = {x ∈ B | ∀ y ∈ B, (-leftForm p) y ≤ (-leftForm p) x} := by
    ext; simp [sideAt]
  change (sideAt B p).Nontrivial at hp
  rw [he] at hp ⊢
  exact line_face hb _ (neg_ne_zero.mpr (fan_nonzero p)) hp

end ParallelPlanes
