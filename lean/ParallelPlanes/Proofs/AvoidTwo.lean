-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AvoidPair

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

def rowPin (K : Set (Space 2)) (c : ℝ) : Set Plane :=
  {p | singleLevel K p 1 c}

private theorem pair_disjoint {A : Set Plane} {x y : Plane} (hx : x ∉ A) (hy : y ∉ A) :
    Disjoint ({x,y} : Set Plane) A := by
  rw [Set.disjoint_left]
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl <;> assumption

/-- Neighboring edges on opposite sides replace the two missed columns
when both are the same column. -/
theorem FanChain.avoid_two (hf : FanChain B k a v) {A C : Set Plane}
    (hd : Disjoint A C) (ha : ∀ i, v i ∈ A → v (i+k) ∉ A)
    (hc : ∀ i, v i ∈ C → v (i+k) ∉ C)
    (hx : ∃ i, Disjoint (vertexPair v k i) A) (hy : ∃ j, Disjoint (vertexPair v k j) C) :
    ∃ E F, Avoidable B E ∧ Avoidable B F ∧ Disjoint E F ∧ Disjoint E A ∧ Disjoint F C := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨i,hi,he⟩ := hf.reduce_column x
  obtain ⟨j,hj,he'⟩ := hf.reduce_column y
  rw [he] at hx
  rw [he'] at hy
  by_cases hne : i = j
  case neg => exact ⟨_,_,hf.avoid_column i,hf.avoid_column j,hf.separate_columns hi hj hne,hx,hy⟩
  subst j
  have h0 := Set.disjoint_left.mp hx (show v i ∈ vertexPair v k i by simp [vertexPair])
  have h1 := Set.disjoint_left.mp hx (show v (i+k) ∈ vertexPair v k i by simp [vertexPair])
  have h2 := Set.disjoint_left.mp hy (show v i ∈ vertexPair v k i by simp [vertexPair])
  have h3 := Set.disjoint_left.mp hy (show v (i+k) ∈ vertexPair v k i by simp [vertexPair])
  have ha' := ha (i+1)
  have hc' := hc (i+1)
  rw [show i+1+k=i+k+1 by omega] at ha' hc'
  have cases' : (v (i+1) ∉ A ∧ v (i+k+1) ∉ C) ∨ (v (i+k+1) ∉ A ∧ v (i+1) ∉ C) := by
    have h4 : v (i+1) ∈ A → v (i+1) ∉ C := fun hz => Set.disjoint_left.mp hd hz
    have h5 : v (i+k+1) ∈ A → v (i+k+1) ∉ C := fun hz => Set.disjoint_left.mp hd hz
    tauto
  rcases cases' with h|h
  · exact ⟨_,_,hf.avoid_neighbors i,hf.avoid_neighbors (i+k),hf.separate_neighbors i,
      pair_disjoint h0 h.1,pair_disjoint h3 h.2⟩
  exact ⟨_,_,hf.avoid_neighbors (i+k),hf.avoid_neighbors i,(hf.separate_neighbors i).symm,
    pair_disjoint h1 h.1,pair_disjoint h2 h.2⟩

theorem FanChain.avoid_pins (hf : FanChain B k a v) (h : InSquare B K) (hodd : Odd k)
    (ho : ∀ c ∈ corners, HardOutside B K c)
    (h0 : ¬ LargeMark B K (0,1)) (h1 : ¬ LargeMark B K (1,1)) :
    ∃ E F, Avoidable B E ∧ Avoidable B F ∧ Disjoint E F ∧
      Disjoint E (rowPin K 0) ∧ Disjoint F (rowPin K 1) := by
  have aux (c : ℝ) (hc : (c,1) ∈ corners) (hm : ¬ LargeMark B K (c,1)) :
      (∀ i, v i ∈ rowPin K c → v (i+k) ∉ rowPin K c) ∧
      ∃ i, Disjoint (vertexPair v k i) (rowPin K c) := by
    obtain ⟨i,hi⟩ := hf.missed_column hodd (hf.no_neighbors h (ho _ hc))
      (locus_subset h _) (le_of_not_gt hm)
    exact ⟨fun j hj hj' => hf.no_opposites (ho _ hc) j hj.1 hj'.1,i,
      hi.mono_right (fun _ hz => hz.1)⟩
  obtain ⟨ha,hx⟩ := aux 0 (by simp [corners]) h0
  obtain ⟨hc,hy⟩ := aux 1 (by simp [corners]) h1
  apply hf.avoid_two _ ha hc hx hy
  exact Set.disjoint_left.mpr (fun p hp hq => one_ne_zero (hp.2 1 hq.1))

end ParallelPlanes
