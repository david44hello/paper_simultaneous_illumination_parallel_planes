-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FloorSix

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

def vertexPair (v : ℕ → Plane) (k i : ℕ) : Set Plane := {v i,v (i+k)}

private theorem opposite_lights {x y u : Plane} {t : ℝ} (hx : x ∈ sideAt B t)
    (hy : y ∈ sideAt B (t+180)) (hl : Illuminates B u x) (hr : Illuminates B u y) : False := by
  obtain ⟨_,r,hr',hh⟩ := hl
  obtain ⟨_,s,hs,hh'⟩ := hr
  have h1 := side_strict hx hh
  have h2 := side_strict hy hh'
  rw [map_add,map_smul,smul_eq_mul] at h1
  rw [fan_half,LinearMap.neg_apply,LinearMap.neg_apply,map_add,map_smul,smul_eq_mul] at h2
  have hp : 0 < leftForm t u := pos_of_mul_pos_right (by linarith : 0 < r * leftForm t u) hr'.le
  linarith [mul_pos hs hp]

namespace FanChain

variable {S : Set Plane} (hf : FanChain B k a v)
include hf

theorem column_conflict (hn : ∀ i, v i ∈ S → v (i+1) ∉ S) (i : ℕ)
    {x y u : Plane} (hx : x ∈ vertexPair v k i ∩ S) (hy : y ∈ vertexPair v k (i+1) ∩ S)
    (hl : Illuminates B u x) (hr : Illuminates B u y) : False := by
  have ht := hf.left (i+1+k)
  have ht' := hf.right (i+k)
  rw [hf.shift] at ht
  rw [show i+k+1=i+1+k by omega,hf.shift] at ht'
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  simp only [vertexPair,mem_insert_iff,mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact hn i hx' hy'
  · exact opposite_lights (hf.right i) ht hl hr
  · exact opposite_lights (hf.left (i+1)) ht' hr hl
  rw [show i+1+k=i+k+1 by omega] at hy'
  exact hn _ hx' hy'

/-- A two-light independent mark cannot meet every column. Otherwise
the two lights would color a cycle of odd length. -/
theorem missed_column (hodd : Odd k) (hn : ∀ i, v i ∈ S → v (i+1) ∉ S)
    (hs : S ⊆ B) (hc : minLights B S ≤ 2) : ∃ i, Disjoint (vertexPair v k i) S := by
  by_contra! hd
  obtain ⟨U,hU,hu⟩ := exists_minLights_attained hf.body hs
  let M (i : ℕ) := vertexPair v k i ∩ S
  have hl (i : ℕ) : ∃ d ∈ U, ∃ x ∈ M i, Illuminates B d x := by
    obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp (hd i)
    obtain ⟨d,hd',hx''⟩ := hu x hx'
    exact ⟨d,hd',x,⟨hx,hx'⟩,hx''⟩
  obtain ⟨d,hd',x,hx,hx'⟩ := hl 0
  let P (i : ℕ) := ∃ z ∈ M i, Illuminates B d z
  have hsmall : (U.erase d).card ≤ 1 := by rw [Finset.card_erase_of_mem hd']; omega
  have step (i) : P (i+1) ↔ ¬ P i := by
    constructor
    · rintro ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
      exact hf.column_conflict hn i hz hy hz' hy'
    intro hno
    by_contra hno'
    obtain ⟨u,hu',z,hz,hz'⟩ := hl i
    obtain ⟨w,hw,y,hy,hy'⟩ := hl (i+1)
    have hu'' : u ∈ U.erase d := Finset.mem_erase.mpr ⟨fun he => hno ⟨z,hz,he ▸ hz'⟩,hu'⟩
    have hw' : w ∈ U.erase d := Finset.mem_erase.mpr ⟨fun he => hno' ⟨y,hy,he ▸ hy'⟩,hw⟩
    have he := Finset.card_le_one.mp hsmall _ hu'' _ hw'
    subst w
    exact hf.column_conflict hn i hz hy hz' hy'
  have par (i) : P i ↔ Even i := by
    induction i with
    | zero => exact iff_of_true ⟨x,hx,hx'⟩ (by simp)
    | succ i ih => rw [step,ih,Nat.even_add_one]
  have he : M k = M 0 := by
    unfold M vertexPair
    rw [zero_add,show k+k=0+2*k by omega,hf.periodic,Set.pair_comm]
  exact (Nat.not_even_iff_odd.mpr hodd) ((par k).mp ⟨x,he.symm ▸ hx,hx'⟩)

end FanChain

end ParallelPlanes
