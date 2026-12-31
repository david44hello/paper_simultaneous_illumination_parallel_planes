-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.CommonAxis
public import ParallelPlanes.Proofs.AxisLights

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- Choose a linear functional that has unique extrema on all bodies.
The two directions in its kernel serve every other boundary point. -/
theorem planar_two_extra (t : ℕ) (ht : 1 ≤ t) : planarNumber t ≤ 2*t+2 := by
  apply Nat.sInf_le
  intro C hC
  obtain ⟨g,a,b,hg,hex⟩ := common_axis ht hC
  obtain ⟨v,_,_,hl⟩ := axis_lights g hg
  have single : ∀ i : Fin t, ∀ x ∈ C i, ∃ u, Illuminates (C i) u x := by
    intro i x hx
    obtain ⟨U,hU⟩ := exists_finset_illuminates_subset (hC i) (X := C i) Subset.rfl
    obtain ⟨u,_,hu⟩ := hU x hx
    exact ⟨u,hu⟩
  choose r hr using fun i => single i (a i) (hex i).1
  choose s hs using fun i => single i (b i) (hex i).2.1
  let R := Finset.univ.image r
  let S := Finset.univ.image s
  let U := R ∪ S ∪ ({v,-v} : Finset Plane)
  apply Nat.sInf_le
  refine ⟨U,?_,?_⟩
  · have hR : R.card ≤ t := Finset.card_image_le.trans (by simp)
    have hS : S.card ≤ t := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le R S).trans ((Nat.add_le_add hR hS).trans (by omega)))
      ((Finset.card_insert_le _ _).trans (by simp)))
  intro i z hz
  obtain ⟨ha,hb,hta,htb⟩ := hex i
  by_cases hza : z = a i
  · exact ⟨r i, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hza.symm ▸ hr i⟩
  by_cases hzb : z = b i
  · exact ⟨s i, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hzb.symm ▸ hs i⟩
  have hzc := (hC i).frontier_subset hz
  rcases hl _ (hC i) _ ha _ hb z hz (htb z hzc hzb) (hta z hzc hza) with hu | hu
  · exact ⟨v, by simp [U], hu⟩
  · exact ⟨-v, by simp [U], hu⟩

end ParallelPlanes
