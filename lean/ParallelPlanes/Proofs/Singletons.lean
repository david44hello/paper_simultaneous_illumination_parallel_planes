-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.VirtualFloor

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

variable {U : Finset (Space 2)} {p : Plane} {x b : ℝ}

def singleLevel (K : Set (Space 2)) (p : Plane) (b x : ℝ) :=
  (p,x,b) ∈ K ∧ ∀ y, (p,y,b) ∈ K → y = x

def singlesLit (K : Set (Space 2)) (U : Finset (Space 2)) (p : Plane) (b : ℝ) :=
  ∀ x, singleLevel K p b x → ∃ d ∈ U, Illuminates K d (p,x,b)

theorem lit_mix (hk : Convex ℝ K) {w y : Space 2} {r s : ℝ}
    (hw : ∃ d ∈ U, Illuminates K d w) (hy : y ∈ K)
    (hr : 0 < r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    ∃ d ∈ U, Illuminates K d (r • w+s • y) := by
  obtain ⟨d,hd,hd',t,ht,ht'⟩ := hw
  refine ⟨d,hd,hd',r*t,mul_pos hr ht,?_⟩
  rw [add_right_comm,← smul_smul,← smul_add]
  exact hk.combo_interior_self_mem_interior ht' hy hr hs hrs

/-- A singleton slice of a convex body forces singleton slices at each
endpoint of every representation of its base point. -/
theorem extend_singles (h : InSquare B K) (hh : ∀ p ∈ B, ∃ y, (p,y,b) ∈ K)
    (hv : ∀ p ∈ B.extremePoints ℝ, singlesLit K U p b) : ∀ p ∈ B, singlesLit K U p b := by
  let S := {p ∈ B | singlesLit K U p b}
  have hc : Convex ℝ S := by
    intro p hp q hq r s hr hs hrs
    rcases hr.eq_or_lt with he|he
    · rwa [← he,zero_smul,show s=1 by linarith,one_smul,zero_add]
    refine ⟨h.1.1.convex hp.1 hq.1 hr hs hrs,?_⟩
    intro x hx
    obtain ⟨z,hz⟩ := hh p hp.1
    obtain ⟨w,hw⟩ := hh q hq.1
    have eq (u : ℝ) (hu : (p,u,b) ∈ K) : r*u+s*w = x := by
      apply hx.2
      have hm := h.1.2.1.convex hu hw hr hs hrs
      change (r • p+s • q,r*u+s*w,r*b+s*b) ∈ K at hm
      rwa [← add_mul,hrs,one_mul] at hm
    have hsing : singleLevel K p b z := by
      refine ⟨hz,fun u hu => ?_⟩
      exact mul_left_cancel₀ he.ne' (add_right_cancel ((eq u hu).trans (eq z hz).symm))
    have hl := lit_mix h.1.2.1.convex (hp.2 z hsing) hw he hs hrs
    change ∃ d ∈ U, Illuminates K d (r • p+s • q,r*z+s*w,r*b+s*b) at hl
    rwa [← add_mul,hrs,one_mul,eq z hz] at hl
  have he : B.extremePoints ℝ ⊆ S := fun p hp => ⟨hp.1,hv _ hp⟩
  have hs : B ⊆ S := by
    rw [← convexHull_extremePoints_eq h.1.1.isCompact h.1.1.convex]
    exact convexHull_min he hc
  exact fun p hp => (hs hp).2

theorem lit_floor_of_ends (h : InSquare B K) (hx : (p,x,0) ∈ K)
    (h0 : floorLit K U p 0) (h1 : floorLit K U p 1) (hs : singlesLit K U p 0) :
    floorLit K U p x := by
  by_cases hsing : ∀ y, (p,y,0) ∈ K → y = x
  · exact hs x ⟨hx,hsing⟩
  push Not at hsing
  obtain ⟨y,hy,hne⟩ := hsing
  have hx' := (h.2 hx).2.1
  have hy' := (h.2 hy).2.1
  change x ∈ Icc (0 : ℝ) 1 at hx'
  change y ∈ Icc (0 : ℝ) 1 at hy'
  have aux (c r : ℝ) (hl : floorLit K U p c) (hr : 0 ≤ r) (hr' : r < 1)
      (he : (1-r)*c+r*y=x) : floorLit K U p x := by
    have hh := lit_mix h.1.2.1.convex hl hy (sub_pos.mpr hr') hr (sub_add_cancel _ _)
    change ∃ d ∈ U, Illuminates K d ((1-r) • p+r • p,(1-r)*c+r*y,(1-r)*0+r*0) at hh
    simpa [floorLit,← add_smul,he] using hh
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hd := sub_pos.mpr (hlt.trans_le hx'.2)
    apply aux 1 ((1-x)/(1-y)) h1 (div_nonneg (sub_nonneg.mpr hx'.2) hd.le)
      ((div_lt_one hd).mpr (by linarith))
    field_simp
    ring
  have hd := hx'.1.trans_lt hlt
  exact aux 0 (x/y) h0 (div_nonneg hx'.1 hd.le) ((div_lt_one hd).mpr hlt)
    (by rw [div_mul_cancel₀ _ hd.ne',mul_zero,zero_add])

end ParallelPlanes
