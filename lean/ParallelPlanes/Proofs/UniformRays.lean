-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MidHorizontal
public import ParallelPlanes.Proofs.TopBand
public import ParallelPlanes.Proofs.UniformCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

open Filter Topology

private theorem ray_open {z : Z} {m : ℝ → Z} (hm : Continuous m)
    (hl : Illuminates A (m 0) z) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → Illuminates A (m t) y := by
  obtain ⟨hne,s,hs,hz⟩ := hl
  let S : Set (Z × ℝ) := {a | m a.2 ≠ 0} ∩ {a | a.1 + s • m a.2 ∈ interior A}
  have ho : IsOpen S := (isOpen_ne_fun (hm.comp continuous_snd) continuous_const).inter
    (isOpen_interior.preimage (continuous_fst.add ((hm.comp continuous_snd).const_smul s)))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho (z,0) ⟨hne,hz⟩
  refine ⟨Metric.ball z r,r,Metric.isOpen_ball,Metric.mem_ball_self hr,hr,?_⟩
  intro y hy t ht htr
  have hmem := hball (show (y,t) ∈ Metric.ball (z,(0 : ℝ)) r by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy,by simpa [Real.dist_eq,abs_of_pos ht] using htr⟩)
  exact ⟨hmem.1,s,hs,hmem.2⟩

theorem ray_patch {z : Z} {D : ℝ → Finset Z} {m : ℝ → Z}
    (hm : Continuous m) (hd : ∀ t, m t ∈ D t) (hl : Illuminates A (m 0) z) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → y ∈ A → ∃ u ∈ D t, Illuminates A u y := by
  obtain ⟨U,r,ho,hz,hr,hh⟩ := ray_open hm hl
  exact ⟨U,r,ho,hz,hr,fun y hy t ht htr _ => ⟨_,hd t,hh y hy t ht htr⟩⟩

theorem horizontal_patch {z : Z} {D : ℝ → Finset Z}
    (ha : IsConvexBody A) (hz : z ∈ A)
    (hx : ∃ a ∈ A, ∃ b ∈ A, a.2 < z.2 ∧ z.2 < b.2)
    (hd : ∀ t, horizontalPair t ⊆ D t) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → y ∈ A → ∃ u ∈ D t, Illuminates A u y := by
  rcases mid_horizontal ha hz hx with hl|hl
  · exact ray_patch (m := fun t => (1,-t)) (by fun_prop)
      (fun t => hd t (by simp [horizontalPair])) (by simpa using hl)
  · exact ray_patch (m := fun t => (-1,-t)) (by fun_prop)
      (fun t => hd t (by simp [horizontalPair])) (by simpa using hl)

theorem top_patch {z : Z} (ha : EndRays A d) (hz : z ∈ A) (he : z.2 = 0) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → y ∈ A →
        ∃ u ∈ insert d (horizontalPair t), Illuminates A u y := by
  obtain ⟨hA,ht,ho,⟨X,hX,hend⟩,_⟩ := ha
  obtain ⟨c,hc,hc',hne⟩ : ∃ c : ℝ, 0 < c ∧ c < X ∧ c ≠ z.1 := by
    by_cases h : X/2 = z.1
    · exact ⟨X/3,by linarith,by linarith,by linarith⟩
    · exact ⟨X/2,half_pos hX,half_lt_self hX,h⟩
  obtain ⟨q,hq,hint⟩ := top_band hA ht ho hend hc hc'
  let S : Set (Z × ℝ) := {a | a.1.1 ≠ c} ∩ {a | q < a.1.2 - |a.1.1 - c| * a.2}
  have hs : IsOpen S := (isOpen_ne_fun (continuous_fst.comp continuous_fst)
    continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hs (z,0) ⟨hne.symm,by simpa [he] using hq⟩
  refine ⟨Metric.ball z r,r,Metric.isOpen_ball,Metric.mem_ball_self hr,hr,?_⟩
  intro y hy t hpos htr hyA
  obtain ⟨hneq,hgt⟩ := hball (show (y,t) ∈ Metric.ball (z,(0 : ℝ)) r by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hy,by simpa [Real.dist_eq,abs_of_pos hpos] using htr⟩)
  change y.1 ≠ c at hneq
  change q < y.2 - |y.1-c| * t at hgt
  have hlt : y.2 - |y.1-c| * t < 0 :=
    sub_neg.mpr ((ht y hyA).trans_lt (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) hpos))
  have hm := hint _ ⟨hgt,hlt⟩
  rcases hneq.lt_or_gt with hl|hl
  · refine ⟨(1,-t),by simp [horizontalPair],by simp,c-y.1,sub_pos.mpr hl,?_⟩
    rw [abs_of_neg (sub_neg.mpr hl)] at hm
    convert hm using 1
    ext <;> simp <;> ring
  · refine ⟨(-1,-t),by simp [horizontalPair],by simp,y.1-c,sub_pos.mpr hl,?_⟩
    rw [abs_of_pos (sub_pos.mpr hl)] at hm
    convert hm using 1
    ext <;> simp <;> ring

end ParallelPlanes
