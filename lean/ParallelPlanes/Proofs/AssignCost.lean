-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.PairLift
public import ParallelPlanes.Proofs.PlanarUpper
public import ParallelPlanes.Proofs.AccountSharp

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem site_increase {S : Set (Euc n)} {j m : ℕ} (hc : SiteCover P K S j)
    (hj : j ≤ m) : SiteCover P K S m := by
  obtain ⟨U,hu,hl⟩ := hc
  exact ⟨U,hu.trans hj,hl⟩

theorem site_small (h : FiniteProjection P K B) (hp : p ∈ locations P K)
    (hd : p ∉ sites P K 2) : SiteCover P K {p} 2 := by
  have hlt : fiberDim (r := 2) P K p ≤ 1 :=
    Nat.le_of_lt_succ ((projection_fiberDim_le h p).lt_of_ne (fun he => hd ⟨hp,he⟩))
  obtain ⟨hf,hc⟩ := degenerate_fiber P h.2.1 hlt
  exact site_increase (cover_marked h.2.1 hf) (hc.trans (by omega))

theorem full_when_expensive (h : FiniteProjection P K B) (hp : p ∈ locations P K)
    (hh : ¬ SiteCover P K {p} 2) : p ∈ sites P K 2 :=
  by_contra fun hn => hh (site_small h hp hn)

theorem local_box (h : FiniteProjection P K B)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) {a : Euc (n+2)}
    (ha : a ∈ fiber (r := 2) P K p) (hp : p ∈ sites P K 2)
    {u : Euc n} (hu : Illuminates B u p) (hh : ¬ SiteCover P K {p} 3) :
    IsParallelotope (localPlane ι K a) := by
  have hb := plane_body ι h.2.1 ha hp.2
  obtain ⟨D,hD,hl⟩ := exists_minLights_attained hb hb.frontier_subset
  apply (levi_planar_illumination hb).2.1.mp
  apply (levi_planar_illumination hb).1.eq_of_not_lt
  intro hlt
  have hm := pair_lift h ι ha ha hp.2 hp.2 hu hu hl hl
  rw [Set.insert_eq_of_mem (Set.mem_singleton p)] at hm
  exact hh (site_increase hm (hD.le.trans (Nat.le_of_lt_succ hlt)))

theorem pair_four (h : FiniteProjection P K B) (hp : p ∈ sites P K 2) (hv : v ∈ sites P K 2)
    {u : Euc n} (hu : Illuminates B u p) (hw : Illuminates B u v)
    (hh : ¬ SiteCover P K {p} 3 ∨ ¬ SiteCover P K {v} 3) :
    SiteCover P K {p,v} 4 := by
  obtain ⟨ι⟩ := kernel_plane h.1
  obtain ⟨a,ha,hpa⟩ := hp.1
  obtain ⟨b,hb,hvb⟩ := hv.1
  have ha' : a ∈ fiber (r := 2) P K p := ⟨ha.1,hpa⟩
  have hb' : b ∈ fiber (r := 2) P K v := ⟨hb.1,hvb⟩
  let C : Family 2 := ![localPlane ι K a,localPlane ι K b]
  have hc : Bodies C := by
    intro i
    fin_cases i
    · exact plane_body ι h.2.1 ha' hp.2
    · exact plane_body ι h.2.1 hb' hv.2
  have hbox : ∃ i, IsParallelotope (C i) := by
    rcases hh with hh|hh
    · exact ⟨0,local_box h ι ha' hp hu hh⟩
    · exact ⟨1,local_box h ι hb' hv hw hh⟩
  obtain ⟨D,hD,hl⟩ := simultaneous_attained hc
  exact site_increase (pair_lift h ι ha' hb' hp.2 hv.2 hu hw (hl 0) (hl 1))
    (hD.le.trans (planar_box (by decide) hc hbox))

theorem four_tally (h : FiniteProjection P K B) (hp : p ∈ sites P K 2)
    {u : Euc n} (hu : Illuminates B u p) (hh : ¬ SiteCover P K {p} 3) :
    (atSites P K {p}).Finite ∧ (atSites P K {p}).ncard = 4 := by
  have hs : SharpCover P K {p} 4 := by
    have hh' := sharp_group h {p} (by simpa using hp) (Finset.singleton_nonempty _)
      ⟨u,by simpa using hu⟩
    simpa using hh'
  rcases hs.2 with ⟨j,hj,hc⟩|⟨hf,hc⟩
  · exact (hh (site_increase hc (by omega))).elim
  · exact ⟨hf,le_antisymm hc (by
      by_contra! hlt
      exact hh (site_increase (cover_marked h.2.1 hf) (by omega)))⟩

end ParallelPlanes
