-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem choose_cap {D : Set Z} {X : ℝ} (hd : StripCap D X) :
    ∃ h l r : ℝ, Cap D X h l r := by
  obtain ⟨hD, hX, h0, hX0, htop, ⟨s, hstrip⟩, hnoRect⟩ := hd
  obtain ⟨zmin, hzmin_mem, hzmin_min⟩ :=
    hD.isCompact.exists_isMinOn hD.nonempty continuous_snd.continuousOn
  let h : ℝ := -zmin.2
  have hh : h = -zmin.2 := rfl
  have hshallow : ∀ z ∈ D, -h ≤ z.2 := by
    intro z hz
    have hle : zmin.2 ≤ z.2 := hzmin_min hz
    linarith
  have hh_pos : 0 < h := by
    obtain ⟨p, hp⟩ := hD.interior_nonempty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hq_mem : (p.1, p.2 + ε / 2) ∈ D := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only
      rw [dist_self, Real.dist_eq]
      have hsub : p.2 + ε / 2 - p.2 = ε / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hε)]
      exact max_lt hε (by linarith)
    have hq_le : p.2 + ε / 2 ≤ 0 := htop _ hq_mem
    have hp_le : zmin.2 ≤ p.2 := hzmin_min (interior_subset hp)
    linarith
  let S : Set Z := D ∩ {z : Z | z.2 = -h}
  have hS_ne : S.Nonempty := ⟨zmin, hzmin_mem, (by linarith : zmin.2 = -h)⟩
  have hS_comp : IsCompact S :=
    hD.isCompact.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨zL, hzL_mem, hzL_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_fst.continuousOn
  obtain ⟨zR, hzR_mem, hzR_max⟩ := hS_comp.exists_isMaxOn hS_ne continuous_fst.continuousOn
  let l : ℝ := zL.1
  let r : ℝ := zR.1
  have hzL2 : zL.2 = -h := hzL_mem.2
  have hzR2 : zR.2 = -h := hzR_mem.2
  have hstart : (l, -h) ∈ D := by
    have hEq : (l, -h) = zL := Prod.ext rfl hzL2.symm
    rw [hEq]
    exact hzL_mem.1
  have hstop : (r, -h) ∈ D := by
    have hEq : (r, -h) = zR := Prod.ext rfl hzR2.symm
    rw [hEq]
    exact hzR_mem.1
  have hspan : ∀ z ∈ D, z.2 = -h → l ≤ z.1 ∧ z.1 ≤ r := fun z hz hz2 =>
    ⟨hzL_min ⟨hz, hz2⟩, hzR_max ⟨hz, hz2⟩⟩
  have hdef : r - l < X := by
    by_contra hlt
    have hge : X ≤ r - l := not_lt.mp hlt
    have hl_strip := hstrip (l, -h) hstart
    have hr_strip := hstrip (r, -h) hstop
    dsimp only at hl_strip hr_strip
    have hl_eq : l + s * (-h) = 0 := by linarith
    have hr_eq : r + s * (-h) = X := by linarith
    let f : Z →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + s • LinearMap.snd ℝ ℝ ℝ
    let g : Z →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
    have hf : ∀ z : Z, f z = z.1 + s * z.2 := fun z => by simp [f]
    have hg : ∀ z : Z, g z = z.2 := fun z => by simp [g]
    refine hnoRect ⟨f, g, 0, X, -h, 0, by linarith, by linarith, ?_, ?_⟩
    · intro z hz
      rw [hf, hg]
      exact ⟨(hstrip z hz).1, (hstrip z hz).2, hshallow z hz, htop z hz⟩
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · refine ⟨(l, -h), hstart, ?_, hg _⟩
        rw [hf]
        exact hl_eq
      · refine ⟨(0, 0), h0, ?_, hg _⟩
        rw [hf]
        dsimp only
        ring
      · refine ⟨(r, -h), hstop, ?_, hg _⟩
        rw [hf]
        exact hr_eq
      · refine ⟨(X, 0), hX0, ?_, hg _⟩
        rw [hf]
        dsimp only
        ring
  exact ⟨h, l, r,
    { body := hD
      wide := hX
      height := hh_pos
      top := htop
      origin := h0
      endPt := hX0
      shallow := hshallow
      start := hstart
      stop := hstop
      span := hspan
      deficit := hdef }⟩

end ParallelPlanes
