-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Tilt
public import ParallelPlanes.Proofs.Support
public import ParallelPlanes.Proofs.CornerTies
public import ParallelPlanes.Proofs.CornerSign

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)}

/-- Ties on a square diagonal force a nonzero supporting functional on the base. -/
theorem corner_test (h : InSquare B K) (hs : ∀ p ∈ B, FourSides (slice K p))
    (hc : Crosses K (fun z => z.1 + z.2 - 1)) (c d : Z)
    (hcd : (c = (0,1) ∧ d = (1,-1)) ∨ (c = (1,0) ∧ d = (-1,1))) :
    TiltTest B K {x ∈ K | x.2 = c} d := by
  have hd : d ≠ 0 := by rcases hcd with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  refine ⟨hd, {a | a.1.2 = c}, isClosed_eq (continuous_snd.comp continuous_fst) continuous_const,
    fun x hx f _ => hx.2, ?_⟩
  intro x f hu hz
  change x.2 = c at hz
  obtain ⟨h1,h2⟩ := corner_sign (hs _ (h.2 hu.1).1) (slice_square h x.1) (f (0,1,0)) (f (0,0,1))
  have hsup := support_slice hu
  rw [hz] at hsup
  have hsum : x.2.1 + x.2.2 = 1 := by
    rw [hz]
    rcases hcd with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have ht : f (0,d) ≤ 0 ∧ (f (0,d) = 0 → f (0,1,0) = f (0,0,1)) := by
    rw [eval_plane f d]
    rcases hcd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have := h1 hsup
      dsimp only
      exact ⟨by linarith, fun he => by linarith⟩
    · have := h2 hsup
      dsimp only
      exact ⟨by linarith, fun he => by linarith⟩
  refine ⟨ht.1, fun he u hl => ?_⟩
  obtain ⟨hm,hn⟩ := corner_ties h hs hc hu hsum (f (0,1,0)) (fun y => by
    simpa only [ht.2 he] using split_eval f y)
  exact base_negative f hm hn hl

theorem corner_cover [NeZero n] (h : InSquare B K) (hs : ∀ p ∈ B, FourSides (slice K p))
    (hc : Crosses K (fun z => z.1 + z.2 - 1)) :
    ∃ U : Finset (Space n),
      U.card ≤ minLights B (locus K (0,1)) + minLights B (locus K (1,0)) ∧
      IlluminatesSet K U {x ∈ K | x.2 = (0,1) ∨ x.2 = (1,0)} := by
  have get (c d : Z) (hcd : (c = (0,1) ∧ d = (1,-1)) ∨ (c = (1,0) ∧ d = (-1,1))) :
      ∃ U : Finset (Space n), U.card ≤ minLights B (locus K c) ∧
        ∀ x ∈ K, x.2 = c → ∃ u ∈ U, Illuminates K u x := by
    have hsub : locus K c ⊆ B := fun _ hx => (h.2 hx).1
    have hclosed : IsClosed (locus K c) :=
      h.1.2.1.isClosed.preimage (continuous_id.prodMk (continuous_const (y := c)))
    have hcompact := h.1.1.isCompact.of_isClosed_subset hclosed hsub
    obtain ⟨U,hu,hl⟩ := tilt_list (X := {x ∈ K | x.2 = c}) h.1.1 h.1.2.1
      (fun _ hx => hx.1) (corner_test h hs hc c d hcd) hcompact hsub
    refine ⟨U,hu,fun x hx he => hl x ⟨hx,he⟩ ?_⟩
    change (x.1,c) ∈ K
    rwa [← he]
  obtain ⟨U,hu,hl⟩ := get (0,1) (1,-1) (.inl ⟨rfl,rfl⟩)
  obtain ⟨V,hv,hr⟩ := get (1,0) (-1,1) (.inr ⟨rfl,rfl⟩)
  refine ⟨U ∪ V, (Finset.card_union_le _ _).trans (Nat.add_le_add hu hv), ?_⟩
  rintro x ⟨hx,he | he⟩
  · obtain ⟨u,hu',hux⟩ := hl x hx he
    exact ⟨u, Finset.mem_union_left _ hu', hux⟩
  · obtain ⟨v,hv',hvx⟩ := hr x hx he
    exact ⟨v, Finset.mem_union_right _ hv', hvx⟩

end ParallelPlanes
