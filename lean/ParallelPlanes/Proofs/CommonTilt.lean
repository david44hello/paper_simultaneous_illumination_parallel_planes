-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Core.Parallelotope
public import ParallelPlanes.FourLists
public import ParallelPlanes.Proofs.UniformRays
public import ParallelPlanes.Proofs.SwapLight

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

theorem uniform_end (ha : EndRays A d) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      IlluminatesSet A (insert d (horizontalPair t)) A := by
  let D (t : ℝ) := insert d (horizontalPair t)
  let R (z : Z) (t : ℝ) := z ∈ A → ∃ u ∈ D t, Illuminates A u z
  have hpatch (z : Z) (hz : z ∈ A) : ∃ (U : Set Z) (r : ℝ),
      IsOpen U ∧ z ∈ U ∧ 0 < r ∧ ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → R y t := by
    rcases (ha.2.1 z hz).eq_or_lt with he|hlt
    · exact top_patch ha hz he
    by_cases hbot : Lowest A z
    · exact ray_patch (D := D) (m := fun _ => d) continuous_const (fun _ => Finset.mem_insert_self _ _)
        (ha.2.2.2.2 z hz hbot)
    unfold Lowest at hbot
    push Not at hbot
    obtain ⟨b,hb,hbz⟩ := hbot
    exact horizontal_patch (D := D) ha.1 hz ⟨b,hb,(0,0),ha.2.2.1,hbz,hlt⟩
      (fun _ => Finset.subset_insert _ _)
  obtain ⟨r,hr,h⟩ := uniform_cover ha.1.isCompact R hpatch
  exact ⟨r,hr,fun t ht htr z hz => h z hz t ht htr hz⟩

def ExtendedCross (M : Set Z) (D : Finset Z) :=
  IsConvexBody M ∧ ∀ z ∈ M, CornerPatch M z ∨ (∃ d ∈ D, Illuminates M d z) ∨
    (∃ a ∈ M, ∃ b ∈ M, a.2 < z.2 ∧ z.2 < b.2) ∨
    (∃ a ∈ M, ∃ b ∈ M, a.1 < z.1 ∧ z.1 < b.1)

theorem uniform_extended {D : Finset Z} (hm : ExtendedCross M D) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      IlluminatesSet M (D ∪ horizontalPair t ∪ verticalPair t) M := by
  let V (t : ℝ) := D ∪ horizontalPair t ∪ verticalPair t
  let R (z : Z) (t : ℝ) := z ∈ M → ∃ u ∈ V t, Illuminates M u z
  have hpatch (z : Z) (hz : z ∈ M) : ∃ (U : Set Z) (r : ℝ),
      IsOpen U ∧ z ∈ U ∧ 0 < r ∧ ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r → R y t := by
    rcases hm.2 z hz with hp|⟨u,hu,hl⟩|hh|⟨a,ha,b,hb,haz,hzb⟩
    · obtain ⟨U,r,ho,hz',hr,ht⟩ := hp
      refine ⟨U,r,ho,hz',hr,?_⟩
      intro y hy t ht0 htr hym
      obtain ⟨u,hu,hl⟩ := ht y hy t ht0 htr hym
      exact ⟨u,Finset.mem_union_left _ (Finset.mem_union_right _ hu),hl⟩
    · exact ray_patch (D := V) (m := fun _ => u) continuous_const
        (fun _ => Finset.mem_union_left _ (Finset.mem_union_left _ hu)) hl
    · exact horizontal_patch (D := V) hm.1 hz hh
        (fun _ _ hu => Finset.mem_union_left _ (Finset.mem_union_right _ hu))
    have hbody : IsConvexBody (Prod.swap '' M) :=
      hm.1.affine_image (LinearEquiv.prodComm ℝ ℝ ℝ).toAffineEquiv
    have hz' := Set.mem_image_of_mem (Prod.swap : Z → Z) hz
    rcases mid_horizontal hbody hz' ⟨_, Set.mem_image_of_mem _ ha,_,Set.mem_image_of_mem _ hb,
        haz,hzb⟩ with hl|hl
    · have hv : Illuminates M (0,1) z := (swap_light (d := (0,1))).mp hl
      exact ray_patch (D := V) (m := fun t => (-t,1)) (by fun_prop)
        (fun _ => Finset.mem_union_right _ (by simp [verticalPair])) (by simpa using hv)
    · have hv : Illuminates M (0,-1) z := (swap_light (d := (0,-1))).mp hl
      exact ray_patch (D := V) (m := fun t => (-t,-1)) (by fun_prop)
        (fun _ => Finset.mem_union_right _ (by simp [verticalPair])) (by simpa using hv)
  obtain ⟨r,hr,h⟩ := uniform_cover hm.1.isCompact R hpatch
  exact ⟨r,hr,fun t ht htr z hz => h z hz t ht htr hz⟩

theorem uniform_cross {D : Finset Z} (hm : CrossRays M D) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      IlluminatesSet M (D ∪ horizontalPair t ∪ verticalPair t) M :=
  uniform_extended ⟨hm.1,fun z hz => .inr (hm.2 z hz)⟩

theorem four_tilted_rays (ha : EndRays A d) (hw : EndRays (Prod.swap '' W) e)
    (hm : CrossRays M {d,Prod.swap e,(1,1)}) : TwoLists A M W := by
  obtain ⟨r,hr,ha'⟩ := uniform_end ha
  obtain ⟨s,hs,hw'⟩ := uniform_end hw
  obtain ⟨b,hb,hm'⟩ := uniform_cross hm
  let t := min r (min s b) / 2
  have hp := lt_min hr (lt_min hs hb)
  have ht : 0 < t := half_pos hp
  obtain ⟨ht₁,ht₂,ht₃⟩ := (show t < r ∧ t < s ∧ t < b by
    simpa only [lt_min_iff] using half_lt_self hp)
  let U := insert d (horizontalPair t)
  let V := insert ((1 : ℝ),(1 : ℝ)) (insert (Prod.swap e) (verticalPair t))
  refine ⟨U,V,?_,ha' t ht ht₁,?_,?_⟩
  · have hU := Finset.card_insert_le d (horizontalPair t)
    have hV := Finset.card_insert_le (Prod.swap e) (verticalPair t)
    have hV' := Finset.card_insert_le ((1 : ℝ),(1 : ℝ)) (insert (Prod.swap e) (verticalPair t))
    have hh : (horizontalPair t).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hv : (verticalPair t).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    unfold U V
    omega
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hw' t ht ht₂ _ (Set.mem_image_of_mem _ hz)
    refine ⟨Prod.swap u,?_,(swap_light (d := Prod.swap u)).mp (by simpa using hl)⟩
    simp only [horizontalPair,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> simp [V,verticalPair]
  · intro z hz
    obtain ⟨u,hu,hl⟩ := hm' t ht ht₃ z hz
    refine ⟨u,?_,hl⟩
    simp only [U,V,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at hu ⊢
    tauto

end ParallelPlanes
