-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.HardParity
public import ParallelPlanes.Proofs.Diagonal
public import ParallelPlanes.Proofs.CoreLift
public import HadwigerChromatic.Core.PlanarCross

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

def AllIncident (B : Set Plane) (K : Set (Space 2)) :=
  ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c

def LargeMark (B : Set Plane) (K : Set (Space 2)) (c : Z) :=
  2 < minLights B (locus K c)

def HardOutside (B : Set Plane) (K : Set (Space 2)) (c : Z) :=
  ∃ R, HardRegion B R ∧ Disjoint (locus K c) R

structure HardDiagonal (B : Set Plane) (K : Set (Space 2)) (c d : Z) : Prop where
  first : (locus K c).Nonempty
  second : (locus K d).Nonempty
  outsideFirst : HardOutside B K c
  outsideSecond : HardOutside B K d
  large : LargeMark B K c ∨ LargeMark B K d

theorem locus_subset (h : InSquare B K) (c : Z) : locus K c ⊆ B :=
  fun p hp => (h.2 (show (p,c) ∈ K from hp)).1

theorem mark_pair (h : InSquare B K) (ho : HardOutside B K c) (hl : LargeMark B K c) :
    ∃ R, HardPair B (locus K c) R := by
  obtain ⟨R,hr,hd⟩ := ho
  have hc := h.1.1.isCompact.of_isClosed_subset (core_locus h c).2 (locus_subset h c)
  exact ⟨R,h.1.1,⟨hc,locus_subset h c,hl⟩,hr,hd⟩

theorem hard_outside (h : InSquare B K) (ho : 2 < outsideCost B (locus K c)) :
    HardOutside B K c := by
  by_contra hn
  apply ho.not_ge
  apply csSup_le
  · exact ⟨_,∅,empty_subset _,isCompact_empty,rfl⟩
  rintro _ ⟨R,hr,hc,rfl⟩
  exact le_of_not_gt (fun he => hn ⟨R,⟨hc,hr.trans sdiff_subset,he⟩,
    Set.disjoint_left.mpr (fun _ hx hy => (hr hy).2 hx)⟩)

private theorem mark_nonempty (hn : 0 < minLights B (locus K c)) : (locus K c).Nonempty := by
  by_contra h
  apply hn.not_ge
  exact (minLights_le_of_illuminatesSet (U := ∅) (fun x hx => (h ⟨x,hx⟩).elim)).trans le_rfl

theorem hard_diagonal (h : InSquare B K) (hb : illuminationNumber B ≤ 3)
    (hg : 16 < diagonalBudget B K c d) : HardDiagonal B K c d := by
  have hu (z : Z) : minLights B (locus K z) ≤ 3 :=
    (minLights_mono h.1.1 Set.Subset.rfl (locus_subset h z)).trans
      (by rw [minLights_body h.1.1]; exact hb)
  have hv (z : Z) : outsideCost B (locus K z) ≤ 3 :=
    (outside_le h.1.1 isCompact_empty (empty_subset _)).2.trans hb
  have hc := hu c
  have hd := hu d
  have hc' := hv c
  have hd' := hv d
  unfold diagonalBudget at hg
  exact ⟨mark_nonempty (B := B) (by omega),mark_nonempty (B := B) (by omega),hard_outside h (by omega),
    hard_outside h (by omega),by unfold LargeMark; omega⟩

theorem one_crossing (h : InSquare B K) (hs : HitsSides B K) :
    Crosses K (fun z => z.1 + z.2 - 1) ∨ Crosses K (fun z => z.1 - z.2) := by
  obtain ⟨p,hp⟩ := h.1.1.nonempty
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := extend_sides h hs p hp
  by_cases hl : ∃ x ∈ K, x.2.1 + x.2.2 - 1 < 0
  · by_cases hr : ∃ x ∈ K, 0 < x.2.1 + x.2.2 - 1
    · exact .inl ⟨hl,hr⟩
    have h1 : ¬ 0 < 1+b-1 := fun hh => hr ⟨(p,1,b),hb,hh⟩
    have h2 : ¬ 0 < d+1-1 := fun hh => hr ⟨(p,d,1),hd,hh⟩
    exact .inr ⟨⟨(p,d,1),hd,by dsimp; linarith⟩,⟨(p,1,b),hb,by dsimp; linarith⟩⟩
  have h1 : ¬ 0+a-1 < 0 := fun hh => hl ⟨(p,0,a),ha,hh⟩
  have h2 : ¬ c+0-1 < 0 := fun hh => hl ⟨(p,c,0),hc,hh⟩
  exact .inr ⟨⟨(p,0,a),ha,by dsimp; linarith⟩,⟨(p,c,0),hc,by dsimp; linarith⟩⟩

theorem hard_diagonals (h : InSquare B K) (hs : HitsSides B K)
    (hi : AllIncident B K) (hn : ¬ IsParallelotope B) (hg : 16 < illuminationNumber K) :
    HardDiagonal B K (0,1) (1,0) ∧ HardDiagonal B K (0,0) (1,1) := by
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.1.1
  have hb : illuminationNumber B ≤ 3 := by have := hiff.not.mpr hn; omega
  obtain ⟨h1,h2⟩ := diagonal (by decide) h hs
  have f (hc : Crosses K (fun z => z.1 + z.2 - 1)) := hard_diagonal h hb
    (hg.trans_le (h1 hc (fun p hp => ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)))
  have g (hc : Crosses K (fun z => z.1-z.2)) := hard_diagonal h hb
    (hg.trans_le (h2 hc (fun p hp => ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)))
  rcases one_crossing h hs with hc|hc
  · obtain ⟨p,hp⟩ := (f hc).first
    obtain ⟨q,hq⟩ := (f hc).second
    exact ⟨f hc,g ⟨⟨(p,0,1),hp,by norm_num⟩,⟨(q,1,0),hq,by norm_num⟩⟩⟩
  obtain ⟨p,hp⟩ := (g hc).first
  obtain ⟨q,hq⟩ := (g hc).second
  exact ⟨f ⟨⟨(p,0,0),hp,by norm_num⟩,⟨(q,1,1),hq,by norm_num⟩⟩,g hc⟩

end ParallelPlanes
