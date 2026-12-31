-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AssignmentCases
public import ParallelPlanes.Proofs.PackedEdges

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

variable {w : Euc n}

theorem CriticalEnds.flip (h : CriticalEnds P K B p v w) : CriticalEnds P K B p w v := by
  obtain ⟨hp,hv,hw,hne,hs,hc,hpf,hvf,hwf,hv3,hw3,h7⟩ := h
  refine ⟨hp,hw,hv,hne.symm,by rwa [openSegment_symm],?_,hpf,hwf,hvf,hw3,hv3,?_⟩
  · rintro ⟨u,hu,hu'⟩
    exact hc ⟨u,hu',hu⟩
  · rwa [Set.pair_comm w v]

theorem critical_cost [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a o : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K v) (ho : o ∈ fiber (r := 2) P K p)
    {j : ℕ} (hs : SiteCover P K {w} j) :
    7 < simultaneous ![localPlane ι K a,localPlane ι K o] + j := by
  obtain ⟨_,hv,hw,_,hseg,_,hpf,hvf,_,_,_,h7⟩ := hc
  let C : Family 2 := ![localPlane ι K a,localPlane ι K o]
  have hb : Bodies C := by
    intro i
    fin_cases i
    · exact plane_body ι h.2.1 ha hvf.2
    · exact plane_body ι h.2.1 ho hpf.2
  obtain ⟨D,hD,hl⟩ := simultaneous_attained hb
  obtain ⟨U,hU⟩ := exists_finset_illuminates_subset (projection_body h).1
    (Set.singleton_subset_iff.mpr hv.1)
  obtain ⟨u,_,hu⟩ := hU v (Set.mem_singleton _)
  have hup := segment_inward (projection_body h).1 hv.1 hw.1 hseg hu
  have hpv := pair_lift h ι ho ha hpf.2 hvf.2 hup hu (hl 1) (hl 0)
  have hcov := cover_union hpv hs
  rw [Set.insert_union,Set.singleton_union,hD] at hcov
  exact lt_of_not_ge fun hle => h7 (site_increase hcov hle)

theorem critical_obstruction [NeZero n] (h : FiniteProjection P K B)
    (hc : CriticalEnds P K B p v w) (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P)
    {a o : Euc (n+2)} (ha : a ∈ fiber (r := 2) P K v) (ho : o ∈ fiber (r := 2) P K p) :
    Obstruction (localPlane ι K a) (localPlane ι K o) := by
  have hu := critical_cost h hc ι ha ho hc.2.2.2.2.2.2.2.2.2.2.1
  let C : Family 2 := ![localPlane ι K a,localPlane ι K o]
  have hb : Bodies C := by
    obtain ⟨_,_,_,_,_,_,hpf,hvf,_⟩ := hc
    intro i
    fin_cases i
    · exact plane_body ι h.2.1 ha hvf.2
    · exact plane_body ι h.2.1 ho hpf.2
  exact pair_obstruction hb (by change 7 < simultaneous C + 3 at hu; omega)

end ParallelPlanes
