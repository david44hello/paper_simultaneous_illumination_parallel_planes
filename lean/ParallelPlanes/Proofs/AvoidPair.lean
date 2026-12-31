-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MissedColumn

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

def Avoidable (B E : Set Plane) := minLights B (vertSet B \ E) ≤ 2

namespace FanChain

variable (hf : FanChain B k a v)
include hf

theorem avoid_column (i : ℕ) : Avoidable B (vertexPair v k i) := by
  by_contra hn
  have hc : (vertSet B \ vertexPair v k i).Finite := hf.poly.extremePoints_finite.sdiff
  have hr : HardRegion B (vertSet B \ vertexPair v k i) :=
    ⟨hc.isCompact,fun _ hx => hx.1.1,lt_of_not_ge hn⟩
  rcases hf.hard_column hr i with hh|hh <;> exact hh.2 (by simp [vertexPair])

theorem avoid_neighbors (i : ℕ) : Avoidable B {v i,v (i+1)} := by
  have hk := hf.count
  have run (j : ℕ) : ∃ u, ∀ m, j+2 ≤ m → m ≤ j+k → Illuminates B u (v m) := by
    obtain ⟨u,hu⟩ := hf.parity_run hf.body Subset.rfl j (hf.left _).1 (hf.left _).1
    refine ⟨u,?_⟩
    intro m h1 h2
    obtain ⟨t,ht,he⟩ := hu m h1 h2
    refine ⟨?_,t,ht,he⟩
    intro hz
    rw [hz,smul_zero,add_zero] at he
    have hh := hf.body.extremePoints_subset_frontier (hf.vertex m)
    rw [hf.body.frontier_eq_sdiff] at hh
    exact hh.2 he
  obtain ⟨u,hu⟩ := run i
  obtain ⟨w,hw⟩ := run (i+k-1)
  unfold Avoidable
  refine (minLights_le_of_illuminatesSet (U := {u,w}) ?_).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  rintro p ⟨hp,hp'⟩
  obtain ⟨m,h1,h2,rfl⟩ := hf.every_vertex i hp
  have h3 : m ≠ i := by rintro rfl; exact hp' (by simp)
  have h4 : m ≠ i+1 := by rintro rfl; exact hp' (by simp)
  have h5 : m ≠ i+2*k := by rintro rfl; exact hp' (by rw [hf.periodic]; simp)
  rcases le_or_gt m (i+k) with h6|h6
  · exact ⟨u,by simp,hu m (by omega) h6⟩
  exact ⟨w,by simp,hw m (by omega) (by omega)⟩

theorem reduce_column (i : ℕ) : ∃ m < k, vertexPair v k i = vertexPair v k m := by
  have hk := hf.count
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i k with hh|hh
    · exact ⟨i,hh,rfl⟩
    obtain ⟨m,hm,he⟩ := ih (i-k) (by omega)
    refine ⟨m,hm,Eq.trans ?_ he⟩
    unfold vertexPair
    rw [show i+k=i-k+2*k by omega,hf.periodic,Nat.sub_add_cancel hh,Set.pair_comm]

private theorem separate_pairs {i j r s : ℕ} (h1 : i < r) (h2 : r < j)
    (h3 : j < s) (h4 : s < i+2*k) : Disjoint ({v i,v j} : Set Plane) {v r,v s} := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  simp only [mem_insert_iff,mem_singleton_iff] at hp hp'
  have hn1 : v i ≠ v r := hf.distinctWithin h1 (by omega)
  have hn2 : v i ≠ v s := hf.distinctWithin (by omega) h4
  have hn3 : v r ≠ v j := hf.distinctWithin h2 (by omega)
  have hn4 : v j ≠ v s := hf.distinctWithin h3 (by omega)
  rcases hp with rfl|rfl <;> rcases hp' with he|he
  · exact hn1 he
  · exact hn2 he
  · exact hn3 he.symm
  exact hn4 he

theorem separate_columns {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    Disjoint (vertexPair v k i) (vertexPair v k j) := by
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact hf.separate_pairs hh (by omega) (by omega) (by omega)
  exact (hf.separate_pairs hh (j := j+k) (s := i+k) (by omega) (by omega) (by omega)).symm

theorem separate_neighbors (i : ℕ) :
    Disjoint ({v i,v (i+1)} : Set Plane) {v (i+k),v (i+k+1)} := by
  have hk := hf.count
  apply Set.disjoint_left.mpr
  intro p hp hp'
  simp only [mem_insert_iff,mem_singleton_iff] at hp hp'
  rcases hp with rfl|rfl <;> rcases hp' with he|he <;>
    exact hf.distinctWithin (by omega) (by omega) he

end FanChain

end ParallelPlanes
