-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Diagonal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B G : Set (Euc n)} {K : Set (Space n)}

theorem six_patch (h : InSquare B K) (hs : HitsSides B K)
    (hc : Crosses K (fun z => z.1 + z.2 - 1))
    (hi : ∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1))
    (hg : IsCompact G) (hin : Inward B G) :
    minLights K (aboveSet K G) ≤ 6 := by
  obtain ⟨u,hu⟩ := hin
  have hs' := extend_sides h hs
  have hi' := extend_incident h hs hi
  have hk := h.1.2.1
  have hl (c d : Z) (hcd : (c = (0,1) ∧ d = (1,-1)) ∨ (c = (1,0) ∧ d = (-1,1))) :=
    tilt_patch (X := {x ∈ K | x.2 = c}) hk (fun _ hx => hx.1)
      (corner_test h hs' hc c d hcd) hg hu
  obtain ⟨a,ha⟩ := hl (0,1) (1,-1) (.inl ⟨rfl,rfl⟩)
  obtain ⟨b,hb⟩ := hl (1,0) (-1,1) (.inr ⟨rfl,rfl⟩)
  let U : Finset (Space n) := {a,b}
  let X := unlit K U ∩ Prod.fst ⁻¹' G
  have hx : X ⊆ K := fun _ hx' => hx'.1.1
  have hcomp : IsCompact X := (compact_unlit hk.isCompact).inter_right
    (hg.isClosed.preimage continuous_fst)
  have hfree : ∀ x ∈ X, freePoint (slice K x.1) x.2 := by
    intro x hx'
    refine free_of_unlit_at h ?_ hx'.1
    rintro y hy hky (hc' | hc')
    · exact ⟨a, by simp [U], ha y ⟨hky,hc'⟩ (hy.symm ▸ (show x.1 ∈ G from hx'.2))⟩
    · exact ⟨b, by simp [U], hb y ⟨hky,hc'⟩ (hy.symm ▸ (show x.1 ∈ G from hx'.2))⟩
  obtain ⟨δ,_,he,hn,hw,hd⟩ := cardinal_tests h hs' hx hcomp hfree
  have hget (P : Space n → Prop) (d : Z) (ht : TiltTest B K {x ∈ X | P x} d) :
      ∃ v, ∀ x ∈ X, P x → Illuminates K v x := by
    obtain ⟨v,hv⟩ := tilt_patch (X := {x ∈ X | P x}) hk (fun _ hy => hx hy.1) ht hg hu
    exact ⟨v, fun x hy hp => hv x ⟨hy,hp⟩ hy.2⟩
  obtain ⟨e,hel⟩ := hget _ _ he
  obtain ⟨l,hnl⟩ := hget _ _ hn
  obtain ⟨w,hwl⟩ := hget _ _ hw
  obtain ⟨d,hdl⟩ := hget _ _ hd
  let V : Finset (Space n) := insert e (insert l (insert w (insert d U)))
  have hcard : V.card ≤ 6 := by
    have step (p : Space n) (T : Finset (Space n)) := Finset.card_insert_le p T
    exact (step _ _).trans (Nat.succ_le_succ ((step _ _).trans (Nat.succ_le_succ
      ((step _ _).trans (Nat.succ_le_succ ((step _ _).trans (Nat.succ_le_succ
        ((step _ _).trans (by simp)))))))))
  refine (minLights_le_of_illuminatesSet (U := V) ?_).trans hcard
  rintro x ⟨hxk,hxg⟩
  by_cases hh : ∃ t ∈ U, Illuminates K t x
  · obtain ⟨t,ht,htx⟩ := hh
    exact ⟨t, by simp [V,ht], htx⟩
  have hxx : x ∈ X := ⟨⟨hxk,hh⟩,hxg⟩
  have hzf : x.2 ∈ slice K x.1 := hxk
  have hxb := (h.2 hxk).1
  rcases le_total (x.2.1 + x.2.2) 1 with hlow | hhigh
  · rcases (low_normal (slice_square h x.1) (hs' _ hxb) (hi' _ hxb).1 hzf (hfree _ hxx) hlow).1 with h1 | h2
    · exact ⟨e, by simp [V], hel x hxx ⟨hlow,h1⟩⟩
    · exact ⟨l, by simp [V], hnl x hxx ⟨hlow,h2⟩⟩
  · rcases (high_normal low_normal (slice_square h x.1) (hs' _ hxb) (hi' _ hxb).2 hzf
      (hfree _ hxx) hhigh).1 with h1 | h2
    · exact ⟨w, by simp [V], hwl x hxx ⟨hhigh,h1⟩⟩
    · exact ⟨d, by simp [V], hdl x hxx ⟨hhigh,h2⟩⟩

end ParallelPlanes
