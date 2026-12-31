-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Support
public import ParallelPlanes.Proofs.Separation
public import ParallelPlanes.Proofs.Cardinal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {K X : Set (Space n)} {B : Set (Euc n)}

theorem cardinal_tests (h : InSquare B K) (hs : ∀ p ∈ B, FourSides (slice K p))
    (hx : X ⊆ K) (hc : IsCompact X) (hf : ∀ x ∈ X, freePoint (slice K x.1) x.2) :
    ∃ δ : ℝ, 0 < δ ∧
      TiltTest B K {x ∈ X | goodE K x} (1,δ/2) ∧
      TiltTest B K {x ∈ X | goodN K x} (δ/2,1) ∧
      TiltTest B K {x ∈ X | goodW K x} (-1,-(δ/2)) ∧
      TiltTest B K {x ∈ X | goodD K x} (-(δ/2),-1) := by
  obtain ⟨δ,hd,hδ⟩ := separated h hx hc hf
  have hsign {x : Space n} {f : Dual n} (hu : UnitSupport K x f)
      (hne : ¬(f (0,1,0) = 0 ∧ f (0,0,1) = 0)) :=
    cardinal_signs (hs x.1 (h.2 hu.1).1) (slice_square h x.1) (show x.2 ∈ slice K x.1 from hu.1)
      hd (support_slice hu) hne
  have hfirst : Continuous (fun a : Flag n => a.2 (0,1,0)) :=
    continuous_snd.clm_apply continuous_const
  have hsecond : Continuous (fun a : Flag n => a.2 (0,0,1)) :=
    continuous_snd.clm_apply continuous_const
  have hsum : Continuous (fun a : Flag n => a.1.2.1 + a.1.2.2) := by fun_prop
  refine ⟨δ,hd,?_,?_,?_,?_⟩
  · apply tilt_of_sign h.1 (by simp)
      {a | a.1 ∈ X ∧ a.1.2.1 + a.1.2.2 ≤ 1 ∧ a.2 (0,1,0) ≤ 0}
    · exact (hc.isClosed.preimage continuous_fst).inter
        ((isClosed_le hsum continuous_const).inter
          (isClosed_le hfirst continuous_const))
    · rintro x ⟨hx',hl,hn⟩ f hu
      exact ⟨hx',hl,hn _ _ (support_slice hu)⟩
    · rintro x f hu ⟨hx',hl,hn⟩ hne
      rw [eval_plane]
      have := (hsign hu hne).1 hn ((hδ x hx').1 hl).2
      dsimp only
      linarith
  · apply tilt_of_sign h.1 (by simp)
      {a | a.1 ∈ X ∧ a.1.2.1 + a.1.2.2 ≤ 1 ∧ a.2 (0,0,1) ≤ 0}
    · exact (hc.isClosed.preimage continuous_fst).inter
        ((isClosed_le hsum continuous_const).inter
          (isClosed_le hsecond continuous_const))
    · rintro x ⟨hx',hl,hn⟩ f hu
      exact ⟨hx',hl,hn _ _ (support_slice hu)⟩
    · rintro x f hu ⟨hx',hl,hn⟩ hne
      rw [eval_plane]
      have := (hsign hu hne).2.1 hn ((hδ x hx').1 hl).1
      dsimp only
      linarith
  · apply tilt_of_sign h.1 (by simp)
      {a | a.1 ∈ X ∧ 1 ≤ a.1.2.1 + a.1.2.2 ∧ 0 ≤ a.2 (0,1,0)}
    · exact (hc.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const hsum).inter
          (isClosed_le continuous_const hfirst))
    · rintro x ⟨hx',hl,hn⟩ f hu
      exact ⟨hx',hl,hn _ _ (support_slice hu)⟩
    · rintro x f hu ⟨hx',hl,hn⟩ hne
      rw [eval_plane]
      have := (hsign hu hne).2.2.1 hn ((hδ x hx').2 hl).2
      dsimp only
      linarith
  · apply tilt_of_sign h.1 (by simp)
      {a | a.1 ∈ X ∧ 1 ≤ a.1.2.1 + a.1.2.2 ∧ 0 ≤ a.2 (0,0,1)}
    · exact (hc.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const hsum).inter
          (isClosed_le continuous_const hsecond))
    · rintro x ⟨hx',hl,hn⟩ f hu
      exact ⟨hx',hl,hn _ _ (support_slice hu)⟩
    · rintro x f hu ⟨hx',hl,hn⟩ hne
      rw [eval_plane]
      have := (hsign hu hne).2.2.2 hn ((hδ x hx').2 hl).1
      dsimp only
      linarith

end ParallelPlanes
