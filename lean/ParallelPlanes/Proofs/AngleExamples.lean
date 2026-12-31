-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.RealizeTriangles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem light_mono {K : Set Plane} {a b : ℝ} (ha : HasMinLightAngle K a) (hb : b ≤ a) :
    HasMinLightAngle K b := by
  intro x hx
  obtain ⟨θ,hθ⟩ := ha x hx
  refine ⟨θ,?_⟩
  rintro u ⟨r,⟨h1,h2⟩,rfl⟩
  exact hθ ⟨r,⟨h1,by linarith⟩,rfl⟩

theorem example_3 :
    ∃ C : Family 3, Bodies C ∧ (∀ i, HasMinLightAngle (C i) 45) ∧ 7 ≤ packing C := by
  obtain ⟨K0,hb0,hm0,hl0,hr0,ht0⟩ := realize_triangle 225 45 (by norm_num) (by norm_num)
  obtain ⟨K1,hb1,hm1,hl1,hr1,ht1⟩ := realize_triangle 270 45 (by norm_num) (by norm_num)
  obtain ⟨K2,hb2,hm2,hl2,hr2,ht2⟩ := realize_triangle 180 45 (by norm_num) (by norm_num)
  let C : Family 3 := ![K0, K1, K2]
  have hc : Bodies C := by
    intro i
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
  refine ⟨C,hc,?_,?_⟩
  · intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
  apply vertex_pack hc ![0, 45, 90, 180, 225, 270, 315] ![45, 90, 180, 225, 270, 315, 360] (by decide) (by decide)
  intro i
  fin_cases i
  · refine ⟨0,?_⟩
    have hx := rotate_vertex hr0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨1,?_⟩
    have hx := rotate_vertex hr1
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨0,?_⟩
    have hx := rotate_vertex ht0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨2,?_⟩
    have hx := hl2
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨0,?_⟩
    have hx := hl0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨1,?_⟩
    have hx := hl1
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨2,?_⟩
    have hx := hr2
    norm_num [C] at hx ⊢
    exact hx

theorem example_4 :
    ∃ C : Family 4, Bodies C ∧ (∀ i, HasMinLightAngle (C i) 30) ∧ 9 ≤ packing C := by
  obtain ⟨K0,hb0,hm0,hl0,hr0,ht0⟩ := realize_triangle 0 60 (by norm_num) (by norm_num)
  obtain ⟨K1,hb1,hm1,hl1,hr1,ht1⟩ := realize_triangle 60 30 (by norm_num) (by norm_num)
  obtain ⟨K2,hb2,hm2,hl2,hr2,ht2⟩ := realize_triangle 300 30 (by norm_num) (by norm_num)
  obtain ⟨K3,hb3,hm3,hl3,hr3,ht3⟩ := realize_triangle 180 30 (by norm_num) (by norm_num)
  let C : Family 4 := ![K0, K1, K2, K3]
  have hc : Bodies C := by
    intro i
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
  refine ⟨C,hc,?_,?_⟩
  · intro i
    fin_cases i
    · exact light_mono hm0 (by norm_num)
    · exact hm1
    · exact hm2
    · exact hm3
  apply vertex_pack hc ![0, 60, 90, 120, 180, 210, 240, 300, 330] ![60, 90, 120, 180, 210, 240, 300, 330, 360] (by decide) (by decide)
  intro i
  fin_cases i
  · refine ⟨0,?_⟩
    have hx := hl0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨1,?_⟩
    have hx := hl1
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨2,?_⟩
    have hx := rotate_vertex hr2
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨0,?_⟩
    have hx := hr0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨3,?_⟩
    have hx := hl3
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨1,?_⟩
    have hx := hr1
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨0,?_⟩
    have hx := ht0
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨2,?_⟩
    have hx := hl2
    norm_num [C] at hx ⊢
    exact hx
  · refine ⟨3,?_⟩
    have hx := hr3
    norm_num [C] at hx ⊢
    exact hx

end ParallelPlanes
