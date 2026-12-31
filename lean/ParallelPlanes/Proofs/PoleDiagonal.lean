-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Pole
public import ParallelPlanes.Proofs.Diagonal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem side_other {F : Set Z} {c : Z} (hc : c ∈ corners) (hs : FullSide F)
    (hmiss : c ∉ F) : otherCorner c ∈ F := by
  rcases c with ⟨x,y⟩
  rcases hs with ⟨a,ha,hhor|hver⟩
  · have h0 := hhor 0 ⟨le_rfl,zero_le_one⟩
    have h1 := hhor 1 ⟨zero_le_one,le_rfl⟩
    simp only [corners,mem_prod,mem_insert_iff,mem_singleton_iff] at hc ha
    rcases hc with ⟨rfl|rfl,rfl|rfl⟩ <;> rcases ha with rfl|rfl <;>
      norm_num [otherCorner] <;> first | assumption | exact (hmiss h0).elim | exact (hmiss h1).elim
  · have h0 := hver 0 ⟨le_rfl,zero_le_one⟩
    have h1 := hver 1 ⟨zero_le_one,le_rfl⟩
    simp only [corners,mem_prod,mem_insert_iff,mem_singleton_iff] at hc ha
    rcases hc with ⟨rfl|rfl,rfl|rfl⟩ <;> rcases ha with rfl|rfl <;>
      norm_num [otherCorner] <;> first | assumption | exact (hmiss h0).elim | exact (hmiss h1).elim

theorem crossed_cut {K : Set (Space 2)} {c : Z} (hc : c ∈ corners) {p : Plane}
    (hh : Horizontal (slice K p)) (hv : Vertical (slice K p))
    (hm : c ∉ slice K p) : cutAcross K c := by
  obtain ⟨a,⟨ha,ha'⟩,haK⟩ := hh
  obtain ⟨b,⟨hb,hb'⟩,hbK⟩ := hv
  have hL : (p,(0,a)) ∈ K := haK 0 ⟨le_rfl,zero_le_one⟩
  have hR : (p,(1,a)) ∈ K := haK 1 ⟨zero_le_one,le_rfl⟩
  have hB : (p,(b,0)) ∈ K := hbK 0 ⟨le_rfl,zero_le_one⟩
  have hT : (p,(b,1)) ∈ K := hbK 1 ⟨zero_le_one,le_rfl⟩
  rcases c with ⟨x,y⟩
  simp only [corners,mem_prod,mem_insert_iff,mem_singleton_iff] at hc
  rcases hc with ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num [cutAcross]
  · have ha0 : a ≠ 0 := fun e => hm (by subst a; exact hL)
    have hb0 : b ≠ 0 := fun e => hm (by subst b; exact hB)
    exact ⟨⟨_,hL,by dsimp; grind⟩,⟨_,hB,by dsimp; grind⟩⟩
  · have ha1 : a ≠ 1 := fun e => hm (by subst a; exact hL)
    have hb0 : b ≠ 0 := fun e => hm (by subst b; exact hT)
    exact ⟨⟨_,hL,by dsimp; grind⟩,⟨_,hT,by dsimp; grind⟩⟩
  · have ha0 : a ≠ 0 := fun e => hm (by subst a; exact hR)
    have hb1 : b ≠ 1 := fun e => hm (by subst b; exact hB)
    exact ⟨⟨_,hB,by dsimp; grind⟩,⟨_,hR,by dsimp; grind⟩⟩
  · have ha1 : a ≠ 1 := fun e => hm (by subst a; exact hR)
    have hb1 : b ≠ 1 := fun e => hm (by subst b; exact hT)
    exact ⟨⟨_,hT,by dsimp; grind⟩,⟨_,hR,by dsimp; grind⟩⟩

theorem corner_diagonal {B : Set Plane} {K : Set (Space 2)} (h : InSquare B K)
    (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c)
    {c : Z} (hc : c ∈ corners) (hd : cutAcross K c) :
    illuminationNumber K ≤ diagonalBudget B K c (otherCorner c) := by
  have hm := diagonal (by decide) h hs
  have h1 := fun hx => hm.1 hx (fun p hp =>
    ⟨hi p hp (0,0) (by simp [corners]),hi p hp (1,1) (by simp [corners])⟩)
  have h2 := fun hx => hm.2 hx (fun p hp =>
    ⟨hi p hp (0,1) (by simp [corners]),hi p hp (1,0) (by simp [corners])⟩)
  have swap (a b : Z) : diagonalBudget B K a b = diagonalBudget B K b a := by
    unfold diagonalBudget
    rw [min_comm]
    omega
  rcases c with ⟨x,y⟩
  simp only [corners,mem_prod,mem_insert_iff,mem_singleton_iff] at hc
  rcases hc with ⟨rfl|rfl,rfl|rfl⟩ <;> norm_num [otherCorner,cutAcross] at hd ⊢
  · exact h2 hd
  · exact h1 hd
  · rw [swap]; exact h1 hd
  · rw [swap]; exact h2 hd

end ParallelPlanes
