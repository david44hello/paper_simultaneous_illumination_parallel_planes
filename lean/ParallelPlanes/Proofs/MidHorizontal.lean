-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Seven

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem mid_horizontal (hm : IsConvexBody M) {z : Z} (hz : z ∈ M)
    (hx : ∃ a ∈ M, ∃ b ∈ M, a.2 < z.2 ∧ z.2 < b.2) :
    Illuminates M (1,0) z ∨ Illuminates M (-1,0) z := by
  rcases hx with ⟨p, hp, q, hq, hpz, hzq⟩
  have hp_cl : p ∈ closure (interior M) := by
    rw [hm.closure_interior_eq]
    exact hp
  have hq_cl : q ∈ closure (interior M) := by
    rw [hm.closure_interior_eq]
    exact hq
  have ho1 : IsOpen {w : Z | w.2 < z.2} := isOpen_lt continuous_snd continuous_const
  have ho2 : IsOpen {w : Z | z.2 < w.2} := isOpen_lt continuous_const continuous_snd
  obtain ⟨p', hp'2, hp'⟩ := mem_closure_iff.mp hp_cl {w : Z | w.2 < z.2} ho1 hpz
  obtain ⟨q', hq'2, hq'⟩ := mem_closure_iff.mp hq_cl {w : Z | z.2 < w.2} ho2 hzq
  change p'.2 < z.2 at hp'2
  change z.2 < q'.2 at hq'2
  let t : ℝ := (z.2 - p'.2) / (q'.2 - p'.2)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let y : Z := (1 - t) • p' + t • q'
  have hy : y ∈ interior M :=
    hm.convex.interior hp' hq' (by linarith) (by linarith) (by ring)
  have hy2 : y.2 = z.2 := by
    have hqp : q'.2 - p'.2 ≠ 0 := by linarith
    have ht_mul : t * (q'.2 - p'.2) = z.2 - p'.2 := div_mul_cancel₀ (z.2 - p'.2) hqp
    calc
      y.2 = (1 - t) * p'.2 + t * q'.2 := by simp [y] <;> ring
      _ = p'.2 + t * (q'.2 - p'.2) := by ring
      _ = p'.2 + (z.2 - p'.2) := by rw [ht_mul]
      _ = z.2 := by ring
  have h10 : ((1, 0) : Z) ≠ 0 := fun h => by
    have h1 : (1 : ℝ) = (0 : Z).1 := congrArg Prod.fst h
    rw [Prod.fst_zero] at h1
    exact one_ne_zero h1
  have hneg10 : ((-1, 0) : Z) ≠ 0 := fun h => by
    have h1 : (-1 : ℝ) = (0 : Z).1 := congrArg Prod.fst h
    rw [Prod.fst_zero] at h1
    linarith
  rcases lt_trichotomy y.1 z.1 with hlt | heq | hgt
  · right
    refine ⟨hneg10, z.1 - y.1, by linarith, ?_⟩
    have hEq : z + (z.1 - y.1) • ((-1, 0) : Z) = y := by
      apply Prod.ext
      · simp <;> ring
      · rw [hy2]
        simp
    rw [hEq]
    exact hy
  · left
    have hz_int : z ∈ interior M := by
      rw [← Prod.ext heq hy2]
      exact hy
    exact illuminates_of_mem_interior h10 hz_int
  · left
    refine ⟨h10, y.1 - z.1, by linarith, ?_⟩
    have hEq : z + (y.1 - z.1) • ((1, 0) : Z) = y := by
      apply Prod.ext
      · simp <;> ring
      · rw [hy2]
        simp
    rw [hEq]
    exact hy

end ParallelPlanes
