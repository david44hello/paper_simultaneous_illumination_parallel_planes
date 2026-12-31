-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.SectionChart

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem top_interval (hm : IsConvexBody M) (hbox : ¬ RectangleContacts M)
    (h0 : (0,0) ∈ M) (h1 : (1,0) ∈ M)
    (hb : ∀ z ∈ M, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2)
    (hp : ∃ z ∈ M, 0 < z.2) :
    ∃ H l r : ℝ, 0 < H ∧ (l,H) ∈ M ∧ (r,H) ∈ M ∧ r-l < 1 ∧
      (∀ z ∈ M, z.2 ≤ H) ∧ ∀ z ∈ M, z.2 = H → l ≤ z.1 ∧ z.1 ≤ r := by
  obtain ⟨zH, hzH, hmax⟩ := hm.isCompact.exists_isMaxOn ⟨(0, 0), h0⟩
    (continuous_snd.continuousOn : ContinuousOn (fun z : Z => z.2) M)
  have hH : 0 < zH.2 := by
    obtain ⟨z₀, hz₀, hz₀_pos⟩ := hp
    exact lt_of_lt_of_le hz₀_pos (hmax hz₀)
  let T : Set Z := M ∩ {z : Z | z.2 = zH.2}
  have hT_compact : IsCompact T :=
    hm.isCompact.inter_right
      (isClosed_eq (continuous_snd : Continuous fun z : Z => z.2) continuous_const)
  have hT_ne : T.Nonempty := ⟨zH, hzH, rfl⟩
  obtain ⟨zL, hzL, hmin⟩ := hT_compact.exists_isMinOn hT_ne
    (continuous_fst.continuousOn : ContinuousOn (fun z : Z => z.1) T)
  obtain ⟨zR, hzR, hmax_x⟩ := hT_compact.exists_isMaxOn hT_ne
    (continuous_fst.continuousOn : ContinuousOn (fun z : Z => z.1) T)
  have hlM : (zL.1, zH.2) ∈ M := by
    have hEq : (zL.1, zH.2) = zL := Prod.ext rfl hzL.2.symm
    rw [hEq]
    exact hzL.1
  have hrM : (zR.1, zH.2) ∈ M := by
    have hEq : (zR.1, zH.2) = zR := Prod.ext rfl hzR.2.symm
    rw [hEq]
    exact hzR.1
  have hwidth : zR.1 - zL.1 < 1 := by
    by_contra hlt
    have hge : 1 ≤ zR.1 - zL.1 := le_of_not_gt hlt
    have hl0 : zL.1 = 0 := by linarith [(hb zL hzL.1).1, (hb zR hzR.1).2.1, hge]
    have hr1 : zR.1 = 1 := by linarith [(hb zL hzL.1).1, (hb zR hzR.1).2.1, hge]
    have h0H : (0, zH.2) ∈ M := by
      rw [← hl0]
      exact hlM
    have h1H : (1, zH.2) ∈ M := by
      rw [← hr1]
      exact hrM
    apply hbox
    refine ⟨LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ, 0, 1, 0, zH.2, zero_lt_one, hH, ?_, ?_⟩
    · intro z hz
      exact ⟨(hb z hz).1, (hb z hz).2.1, (hb z hz).2.2, hmax hz⟩
    · intro x hx y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨(0, 0), h0, rfl, rfl⟩
      · exact ⟨(0, zH.2), h0H, rfl, rfl⟩
      · exact ⟨(1, 0), h1, rfl, rfl⟩
      · exact ⟨(1, zH.2), h1H, rfl, rfl⟩
  exact ⟨zH.2, zL.1, zR.1, hH, hlM, hrM, hwidth, fun z hz => hmax hz,
    fun z hz hz2 => ⟨hmin ⟨hz, hz2⟩, hmax_x ⟨hz, hz2⟩⟩⟩

end ParallelPlanes
