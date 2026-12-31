-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Dominant
public import ParallelPlanes.Proofs.CriticalThree
public import ParallelPlanes.Proofs.LiftLists

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

private theorem critical_hard [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a o : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K v)
    (ho : o ∈ fiber (r := 2) P K p) (b : Euc (n+2)) :
    HardEnd (localPlane ι K a) (localPlane ι K o) (localPlane ι K b) ∧
      ¬ IsParallelotope (localPlane ι K o) := by
  let C : Family 2 := ![localPlane ι K a, localPlane ι K o]
  have hv := hc.2.2.2.2.2.2.2.1
  have hb := plane_body ι h.2.1 ha hv.2
  have hC : Bodies C := by
    intro i
    fin_cases i
    · exact hb
    · exact plane_body ι h.2.1 ho hc.2.2.2.2.2.2.1.2
  have hno (i : Fin 2) : ¬ IsParallelotope (C i) := by
    intro hi
    have hle : simultaneous C ≤ 4 := planar_box (by decide) hC ⟨i,hi⟩
    have hgt : 7 < simultaneous C + 3 := critical_cost h hc ι ha ho hc.2.2.2.2.2.2.2.2.2.2.1
    omega
  refine ⟨⟨hb,hno 0,critical_obstruction h hc ι ha ho,?_⟩,hno 1⟩
  intro x y g hxy
  obtain ⟨_,_,L,hlt,hbound⟩ := critical_edge h hc ι ha hxy
  let f := L.comp ((LinearMap.ker P).subtype.comp ι.toLinearMap)
  have he (z : Plane) (q : Euc (n+2)) : L (planePoint ι q z) = L q + f z := map_add _ _ _
  rw [he,he] at hlt
  have hg (q : Euc (n+2)) : ChordBound (localPlane ι K q) f (f y - f x) := by
    intro u hu t ht
    have h₁ := (hbound (planePoint ι q u) hu).1
    have h₂ := (hbound (planePoint ι q t) ht).2
    rw [he,he] at h₁ h₂
    linarith
  exact ⟨f,by linarith,hg a,hg o,hg b⟩

private theorem inward_middle [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) : ∃ u, Illuminates B u v ∧ Illuminates B u p := by
  obtain ⟨_,hv,hw,_,hs,_⟩ := hc
  obtain ⟨U,hU⟩ := exists_finset_illuminates_subset (projection_body h).1
    (Set.singleton_subset_iff.mpr hv.1)
  obtain ⟨u,_,hu⟩ := hU v (Set.mem_singleton _)
  exact ⟨u,hu,segment_inward (projection_body h).1 hv.1 hw.1 hs hu⟩

/-- All remaining obstructions to the assignment bound have this
purely planar form. -/
theorem critical_reduction [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) :
    ∃ A M W : Set Plane, HardTriple A M W ∧ ¬ TwoLists A M W := by
  have hc' := hc.flip
  obtain ⟨u,hu⟩ := inward_middle h hc
  obtain ⟨t,ht⟩ := inward_middle h hc'
  have he := hc
  obtain ⟨_,_,_,_,hs,_,hp,hv,hw,_,_,h7⟩ := he
  obtain ⟨a,ha,hva⟩ := hv.1
  obtain ⟨b,hb,hwb⟩ := hw.1
  have ha' : a ∈ fiber (r := 2) P K v := ⟨ha.1,hva⟩
  have hb' : b ∈ fiber (r := 2) P K w := ⟨hb.1,hwb⟩
  obtain ⟨r,s,hr,hs,hrs,he⟩ := hs
  let o := r • a + s • b
  have ho : o ∈ fiber (r := 2) P K p := by
    refine ⟨h.2.1.convex ha.1 hb.1 hr.le hs.le hrs,?_⟩
    change P (r • a + s • b) = p
    rw [map_add,map_smul,map_smul,hva,hwb,he]
  obtain ⟨ι⟩ := kernel_plane h.1
  obtain ⟨hl,hm⟩ := critical_hard h hc ι ha' ho b
  have hright := (critical_hard h hc' ι hb' ho a).1
  exact ⟨_,_,_,⟨plane_body ι h.2.1 ho hp.2,hm,hl,hright,
      straddle_sections h.2.1 ι a b hr hs hrs⟩,
    fun hs => h7 (lift_lists h ι ha' hb' ho hv hp hw hu ht hs)⟩

theorem assignment_reduction (hn : 1 ≤ n) (h : FiniteProjection P K B)
    (ha : Assigned B (locations P K))
    (hseven : ∀ A M W, HardTriple A M W → TwoLists A M W) :
    illuminationNumber K ≤ 4*(vertSet B).ncard ∧
    (illuminationNumber K = 4*(vertSet B).ncard →
      ∃ X, antipodes K X ∧ X.card = 4*(vertSet B).ncard) ∧
    ((vertSet B).ncard ≤ 2^n → HadwigerBound K) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A,hA,hd⟩ := ha
  apply assignment_cases hn h A hA hd
  intro p v w _ hc
  obtain ⟨F,M,W,hm,hnot⟩ := critical_reduction h hc
  exact hnot (hseven F M W hm)

end ParallelPlanes
