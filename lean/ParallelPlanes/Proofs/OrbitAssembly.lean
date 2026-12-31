-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OrbitTurn
public import ParallelPlanes.Proofs.RobustSample

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

theorem orbit_from_walk {A B : Boundary C → ℝ} (w : Walk A B)
    (hs : Sample D A B) (hd : RobustSample C k D)
    {l : ℕ} (he : w.r (l+(2*k+1)) = w.r l + 720) :
    ∃ x z, Orbit C k D x z := by
  obtain ⟨x,hm,hx,hr,ht⟩ := orbit_positions w (walk_long w hs hd) he
  let J (i : ℕ) := l + (i%(2*k+1))*(k+1)
  let z (i : ℕ) := w.label (J i)
  let m (i : ℕ) : ℤ := w.shift (J i) - (i%(2*k+1) : ℕ) + (i/(2*k+1) : ℕ)
  have low (i) : x i < A (z i) + m i * 360 := by
    rw [(orbit_residue hx i).1,hr]
    unfold m z
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    have h := w.sep (J i)
    unfold J at *
    linarith
  have high (i) : B (z i) + m i * 360 = x (i+2) := by
    rw [(orbit_residue hx i).2,ht]
    unfold m z
    simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
    have h := w.stop (J i)
    unfold J at *
    linarith
  refine ⟨x,z,hm,hx,?_,?_,?_,?_⟩
  · intro i
    simp only [z,J,Nat.add_mod_right]
  · intro i j hi hj hz
    apply different_stops hm hx hi hj (m j-m i)
    rw [← high,← high,hz,Int.cast_sub]
    ring
  · rintro i q ⟨⟨d,hd,r,rfl⟩,hl⟩
    unfold Lit at hl
    rw [angle_periodic] at hl
    obtain ⟨u,hu,hu'⟩ := hs.2.2.2.2 (z i) d hd hl
    refine ⟨u+m i-r,?_⟩
    push_cast
    constructor <;> linarith [low i,high i]
  · intro i
    have hu : Inside (A (z i)) (B (z i)) (x (i+2)) := by
      refine ⟨-m i,?_⟩
      rw [Int.cast_neg]
      constructor <;> linarith [high i,hs.2.2.1 (z i)]
    exact ⟨x (i+2),hm (by omega),le_rfl,hs.2.2.2.1 _ _ hu⟩

def Mirrored (D : Finset ℝ) :=
  ∀ d ∈ D, ∃ r ∈ D, ∃ m : ℤ, d + 180 = r + m * 360

theorem orbit_exists (hc : Bodies C) (ht : 1 ≤ t) (hk : 2*t+6 < 3*k)
    (hp : packing C ≤ k) (hi : k < simultaneous C) :
    ∃ D x z, Mirrored D ∧ RobustSample C k D ∧ Orbit C k D x z := by
  obtain ⟨g,a,b,hg,he⟩ := common_axis ht hc
  obtain ⟨u,v,hf,hcard,h0⟩ := missed_extrema hc g a b hg he
  obtain ⟨w',_⟩ := h0 ⟨0,ht⟩
  haveI : Nonempty (Boundary C) := ⟨w'⟩
  obtain ⟨E,hE⟩ := robust_sample hc hp
  let F := insert u (insert v E)
  let D := F ∪ F.image (fun d => d+180)
  have hmir : Mirrored D := by
    intro d hd
    rcases Finset.mem_union.mp hd with h|h
    · exact ⟨d+180,Finset.mem_union_right _ (Finset.mem_image_of_mem _ h),0,by simp⟩
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact ⟨r,Finset.mem_union_left _ hr,1,by push_cast; ring⟩
  have hd : RobustSample C k D := by
    intro f
    obtain ⟨i,j,hij,q,hq,hu⟩ := hE f
    exact ⟨i,j,hij,q,fun r => ⟨Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hq r).1)),(hq r).2⟩,hu⟩
  obtain ⟨A,B,hs⟩ := make_sample hc D
  have heq := trace_misses hs (u := u) (v := v) (by simp [D,F]) (by simp [D,F])
  have hf' : (Missed A B u v).Finite := heq.symm ▸ hf
  have hk' : (Missed A B u v).ncard + 6 < 3*k := by rw [heq]; omega
  have hhit : ¬ Hits A B k := fun hh => hi.not_ge (sample_hits hs hh)
  obtain ⟨w,_⟩ := greedy_exists hs.1 hs.2.1 0
  obtain ⟨i,j,hij,hj,he'⟩ := repeat_three w hs.2.2.1 hf' hk' hhit
  obtain ⟨hj',hp'⟩ := repeat_period w (walk_strict w hs.2.2.1) (walk_short w hhit)
    (walk_long w hs hd) hij hj he'
  rw [show j+1 = i+1+(2*k+1) by omega] at hp'
  obtain ⟨x,z,hh⟩ := orbit_from_walk w hs hd hp'
  exact ⟨D,x,z,hmir,hd,hh⟩

end ParallelPlanes
