-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import HadwigerChromatic.Core.FiberTiltBridge

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology
theorem face_close {n : ℕ} {B : Set (Euc n)} (hb : IsPolytope B) (p : Euc n) :
    ∀ᶠ x in 𝓝 p, x ∈ B → minExposedFace B p ⊆ minExposedFace B x := by
  let V : Finset (Euc n) := hb.extremePoints_finite.toFinset
  let S : Finset (Finset (Euc n)) :=
    V.powerset.filter (fun T => p ∉ convexHull ℝ (T : Set (Euc n)))
  let C : Set (Euc n) := ⋃ T ∈ S, convexHull ℝ (T : Set (Euc n))
  have h_closed_biUnion : ∀ s : Finset (Finset (Euc n)),
      IsClosed (⋃ T ∈ s, convexHull ℝ (T : Set (Euc n))) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 :
          (⋃ T ∈ (∅ : Finset (Finset (Euc n))), convexHull ℝ (T : Set (Euc n))) = ∅ := by
        ext z
        simp
      rw [h0]
      exact isClosed_empty
    · intro T s _ ih
      have hT : IsClosed (convexHull ℝ (T : Set (Euc n))) :=
        (IsPolytope.isCompact (⟨T, rfl⟩ : IsPolytope (convexHull ℝ (T : Set (Euc n))))).isClosed
      have h_eq :
          (⋃ U ∈ insert T s, convexHull ℝ (U : Set (Euc n))) =
            convexHull ℝ (T : Set (Euc n)) ∪ ⋃ U ∈ s, convexHull ℝ (U : Set (Euc n)) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert, exists_prop]
        constructor
        · rintro ⟨U, rfl | hUs, hz⟩
          · exact Or.inl hz
          · exact Or.inr ⟨U, hUs, hz⟩
        · rintro (hz | ⟨U, hUs, hz⟩)
          · exact ⟨T, Or.inl rfl, hz⟩
          · exact ⟨U, Or.inr hUs, hz⟩
      rw [h_eq]
      exact hT.union ih
  have hC_closed : IsClosed C := h_closed_biUnion S
  have hpC : p ∉ C := by
    intro hp
    simp only [C, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨T, hTS, hpT⟩
    simp only [S, Finset.mem_filter] at hTS
    exact hTS.2 hpT
  refine Filter.mem_of_superset (hC_closed.isOpen_compl.mem_nhds hpC) ?_
  intro x hxC _hxB y hy
  rw [minExposedFace, Set.mem_sInter]
  rintro F ⟨hF, hxF⟩
  have hpF : p ∈ F := by
    by_contra hp_not_F
    have hF_eq : F = convexHull ℝ (vertSet B ∩ F) :=
      (exposedFace_isPolytope_and_verts hb hF).1
    let T : Finset (Euc n) := V.filter (fun v => v ∈ F)
    have hT_coe : (T : Set (Euc n)) = vertSet B ∩ F := by
      ext v
      simp [T, V, vertSet]
    have hF_T : F = convexHull ℝ (T : Set (Euc n)) := by
      rw [hT_coe]
      exact hF_eq
    have hTS : T ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset (fun v => v ∈ F) V, ?_⟩
      rw [← hF_T]
      exact hp_not_F
    have hx_in_C : x ∈ C := by
      simp only [C, Set.mem_iUnion, exists_prop]
      rw [hF_T] at hxF
      exact ⟨T, hTS, hxF⟩
    exact hxC hx_in_C
  rw [minExposedFace, Set.mem_sInter] at hy
  exact hy F ⟨hF, hpF⟩

end ParallelPlanes
