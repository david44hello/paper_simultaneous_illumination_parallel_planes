-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Corners
public import ParallelPlanes.Proofs.CardinalTests
public import ParallelPlanes.Proofs.DoubleTilt
public import ParallelPlanes.Proofs.Interpolate
public import ParallelPlanes.Proofs.LowNormal
public import ParallelPlanes.Proofs.HighNormal
public import ParallelPlanes.Proofs.Reflection

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)}

private def firstPair (K : Set (Space n)) (x : Space n) := goodE K x ∨ goodD K x
private def secondPair (K : Set (Space n)) (x : Space n) := goodN K x ∨ goodW K x

private theorem assign_pairs (h : InSquare B K) (hs : ∀ p ∈ B, FourSides (slice K p))
    (hi : ∀ p ∈ B, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1))
    {x : Space n} (hx : x ∈ K) (hf : freePoint (slice K x.1) x.2) :
    (firstPair K x ∨ secondPair K x) ∧
    (x.1 ∈ locus K (1,0) → firstPair K x) ∧ (x.1 ∈ locus K (0,1) → secondPair K x) := by
  have hb := (h.2 hx).1
  have hz : x.2 ∈ slice K x.1 := hx
  rcases le_total (x.2.1 + x.2.2) 1 with hl | hl
  · obtain ⟨ha,hb',hc⟩ := low_normal (slice_square h x.1) (hs _ hb) (hi _ hb).1 hz hf hl
    exact ⟨ha.imp (fun hw => .inl ⟨hl,hw⟩) (fun hs' => .inl ⟨hl,hs'⟩),
      fun h10 => .inl ⟨hl,hb' h10⟩, fun h01 => .inl ⟨hl,hc h01⟩⟩
  · obtain ⟨ha,hb',hc⟩ := high_normal low_normal (slice_square h x.1) (hs _ hb) (hi _ hb).2 hz hf hl
    exact ⟨ha.symm.imp (fun hn => .inr ⟨hl,hn⟩) (fun he => .inr ⟨hl,he⟩),
      fun h10 => .inr ⟨hl,hb' h10⟩, fun h01 => .inr ⟨hl,hc h01⟩⟩

theorem diagonal_forward [NeZero n] (h : InSquare B K) (hs : HitsSides B K)
    (hc : Crosses K (fun z => z.1 + z.2 - 1))
    (hi : ∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1)) :
    illuminationNumber K ≤ diagonalBudget B K (0,1) (1,0) := by
  have hs' := extend_sides h hs
  have hi' := extend_incident h hs hi
  obtain ⟨U,hu,hl⟩ := corner_cover h hs' hc
  have hf := fun x (hx : x ∈ unlit K U) => free_of_unlit h hl hx
  obtain ⟨δ,_,he,hn,hw,hd⟩ := cardinal_tests (X := unlit K U) h hs' (fun _ hx => hx.1)
    (compact_unlit h.1.2.1.isCompact) hf
  have hA : TwoTilts B K (unlit K U) (firstPair K) :=
    ⟨goodE K, goodD K, _, _, fun _ hx => hx, he, hd⟩
  have hC : TwoTilts B K (unlit K U) (secondPair K) :=
    ⟨goodN K, goodW K, _, _, fun _ hx => hx, hn, hw⟩
  have ha (x : Space n) (hx : x ∈ unlit K U) := assign_pairs h hs' hi' hx.1 (hf _ hx)
  have h10 := four_tilts h.1 U (locus K (1,0)) _ _ hA hC
    (fun x hx => (ha x hx).1) (fun x hx => (ha x hx).2.1)
  have h01 := four_tilts h.1 U (locus K (0,1)) _ _ hC hA
    (fun x hx => (ha x hx).1.symm) (fun x hx => (ha x hx).2.2)
  unfold diagonalBudget
  omega

/-- Theorem 1.6, including reflection across the horizontal midline. -/
theorem diagonal (hn : 1 ≤ n)
    (h : InSquare B K) (hs : HitsSides B K) :
    (Crosses K (fun z => z.1 + z.2 - 1) →
     (∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1)) →
       illuminationNumber K ≤ diagonalBudget B K (0,1) (1,0)) ∧
    (Crosses K (fun z => z.1 - z.2) →
     (∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,1) ∧ Incident (slice K p) (1,0)) →
       illuminationNumber K ≤ diagonalBudget B K (0,0) (1,1)) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨diagonal_forward h hs, reflect_diagonal (fun _ => diagonal_forward) h hs⟩

end ParallelPlanes
