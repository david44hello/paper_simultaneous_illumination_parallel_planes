-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AddCorner

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

/-- Two diagonal lights, two upward tilts and two downward triples
complete a list that leaves one inward direction on the lower half. -/
theorem lower_patch (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hc : Crosses K (fun z => z.1 + z.2 - 1)) (hb : illuminationNumber B ≤ 3)
    {U : Finset (Space 2)} {u : Plane}
    (hl : ∀ x ∈ unlit K U, x.2.1 + x.2.2 ≤ 1 → Illuminates B u x.1) :
    illuminationNumber K ≤ U.card + 10 := by
  have hs' := extend_sides h hs
  have hi' := extend_incident h hs (fun p hp =>
    ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)
  have hk := h.1.2.1
  let G := Prod.fst '' {x ∈ unlit K U | x.2.1+x.2.2 ≤ 1}
  have hg : IsCompact G := ((compact_unlit hk.isCompact).inter_right
    (isClosed_le (show Continuous (fun x : Space 2 => x.2.1+x.2.2) by fun_prop)
      continuous_const)).image continuous_fst
  have hu : ∀ p ∈ G, Illuminates B u p := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    exact hl x hx hx'
  have aux (c d : Z) (hcd : (c = (0,1) ∧ d = (1,-1)) ∨ (c = (1,0) ∧ d = (-1,1))) :=
    tilt_patch (X := {x ∈ K | x.2 = c}) hk (fun _ hx => hx.1)
      (corner_test h hs' hc c d hcd) hg hu
  obtain ⟨a,ha⟩ := aux (0,1) (1,-1) (.inl ⟨rfl,rfl⟩)
  obtain ⟨b,hr⟩ := aux (1,0) (-1,1) (.inr ⟨rfl,rfl⟩)
  let V := insert a (insert b U)
  have hV : V.card ≤ U.card + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have ht (x : Space 2) (hx : x ∈ unlit K V) : x ∈ unlit K U := by
    refine ⟨hx.1,?_⟩
    rintro ⟨z,hz,hz'⟩
    exact hx.2 ⟨z,by simp [V,hz],hz'⟩
  have hcorner : IlluminatesSet K V {x ∈ K | x.2 = (0,1) ∨ x.2 = (1,0)} := by
    intro x hx
    by_contra hn
    have hx' := ht x ⟨hx.1,hn⟩
    rcases hx.2 with he|he
    · exact hn ⟨a,by simp [V],ha x ⟨hx.1,he⟩ ⟨x,⟨hx',by rw [he]; norm_num⟩,rfl⟩⟩
    exact hn ⟨b,by simp [V],hr x ⟨hx.1,he⟩ ⟨x,⟨hx',by rw [he]; norm_num⟩,rfl⟩⟩
  have hf := fun x (hx : x ∈ unlit K V) => free_of_unlit h hcorner hx
  obtain ⟨δ,_,he,hn,hw,hd⟩ := cardinal_tests (X := unlit K V) h hs' (fun _ hx => hx.1)
    (compact_unlit hk.isCompact) hf
  have hget (P : Space 2 → Prop) (d : Z) (ht' : TiltTest B K {x ∈ unlit K V | P x} d) :=
    tilt_patch (X := {x ∈ unlit K V | P x}) hk (fun _ hy => hy.1.1) ht' hg hu
  obtain ⟨e,hel⟩ := hget _ _ he
  obtain ⟨l,hnl⟩ := hget _ _ hn
  have hdown : TwoTilts B K (unlit K V) (fun x => goodW K x ∨ goodD K x) :=
    ⟨goodW K,goodD K,_,_,fun _ hx => hx,hw,hd⟩
  obtain ⟨W,hW,hwl⟩ := double_tilt (X := unlit K V) h.1.1 hk (fun _ hx => hx.1) hdown h.1.1.isCompact Subset.rfl
  rw [minLights_body h.1.1] at hW
  let T := insert e (insert l (V ∪ W))
  have hT : T.card ≤ U.card + 10 := by
    have hT' : T.card ≤ (V ∪ W).card + 2 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have := Finset.card_union_le V W
    omega
  rw [← minLights_body hk]
  refine (minLights_le_of_illuminatesSet (U := T) ?_).trans hT
  intro x hxk
  by_cases hh : ∃ t ∈ V, Illuminates K t x
  · obtain ⟨t,ht',htx⟩ := hh
    exact ⟨t,by simp [T,ht'],htx⟩
  have hxx : x ∈ unlit K V := ⟨hxk,hh⟩
  have hzf : x.2 ∈ slice K x.1 := hxk
  have hxb := (h.2 hxk).1
  rcases le_total (x.2.1 + x.2.2) 1 with hlow | hhigh
  · have hxg : x.1 ∈ G := ⟨x,⟨ht x hxx,hlow⟩,rfl⟩
    rcases (low_normal (slice_square h x.1) (hs' _ hxb) (hi' _ hxb).1 hzf (hf _ hxx) hlow).1 with h1 | h2
    · exact ⟨e,by simp [T],hel x ⟨hxx,hlow,h1⟩ hxg⟩
    exact ⟨l,by simp [T],hnl x ⟨hxx,hlow,h2⟩ hxg⟩
  have hupp := (high_normal low_normal (slice_square h x.1) (hs' _ hxb) (hi' _ hxb).2 hzf
    (hf _ hxx) hhigh).1
  obtain ⟨w,hw',hw''⟩ := hwl x hxx (hupp.imp (fun h1 => ⟨hhigh,h1⟩)
    (fun h2 => ⟨hhigh,h2⟩)) hxb
  exact ⟨w,by simp [T,hw'],hw''⟩

end ParallelPlanes
