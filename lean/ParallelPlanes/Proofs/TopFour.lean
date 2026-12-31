-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TopSign
public import ParallelPlanes.Proofs.AvoidTwo

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

private theorem top_slope (h : InSquare B K) {G : Set Plane} (hg : G.Finite)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ e : ℝ, ∀ z ∈ TopPoints K G c, -z.2.1 < e ∧ e < 1-z.2.1 := by
  have hx (z) (hz : z ∈ TopPoints K G c) : z.2.1 ∈ Icc (0 : ℝ) 1 := (h.2 hz.2.2.1.1).2.1
  have hf := (finite_top hg K c).isCompact
  have hcont : Continuous (fun z : Space 2 => z.2.1) := continuous_fst.comp continuous_snd
  rcases (TopPoints K G c).eq_empty_or_nonempty with he|he
  · exact ⟨0,by simp [he]⟩
  rcases hc with rfl|rfl
  · obtain ⟨x,hx',hm⟩ := hf.exists_isMinOn he hcont.continuousOn
    have hp := lt_of_le_of_ne (hx x hx').1 (Ne.symm hx'.2.2.2)
    refine ⟨-x.2.1/2,fun z hz => ?_⟩
    have hl : x.2.1 ≤ z.2.1 := hm hz
    constructor <;> linarith [(hx z hz).2]
  obtain ⟨x,hx',hm⟩ := hf.exists_isMaxOn he hcont.continuousOn
  have hp := lt_of_le_of_ne (hx x hx').2 hx'.2.2.2
  refine ⟨(1-x.2.1)/2,fun z hz => ?_⟩
  have hl : z.2.1 ≤ x.2.1 := hm hz
  constructor <;> linarith [(hx z hz).1]

theorem top_pair (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hp : IsPolytope B) {E : Set Plane} (he : Avoidable B E)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ U : Finset (Space 2), U.card ≤ 2 ∧ ∀ p ∈ vertSet B, p ∉ E →
      ∀ x, singleLevel K p 1 x → x ≠ c → ∃ d ∈ U, Illuminates K d (p,x,1) := by
  let G := vertSet B \ E
  let X := TopPoints K G c
  have hg : G.Finite := hp.extremePoints_finite.sdiff
  have hsub : G ⊆ B := fun _ hx => hx.1.1
  have hx : X ⊆ K := by
    rintro ⟨p,x,y⟩ ⟨_,hy,hh,_⟩
    change y=1 at hy
    subst y
    exact hh.1
  obtain ⟨e,he'⟩ := top_slope h hg c hc
  have ht : TiltTest B K X (e,-1) := by
    refine tilt_of_sign h.1 (by simp) {a | a.1 ∈ X}
      ((finite_top hg K c).isClosed.preimage continuous_fst) (fun x hx' f _ => hx') ?_
    rintro ⟨p,x,y⟩ f hf hz hne
    change (p,x,y) ∈ X at hz
    have hy : y=1 := hz.2.1
    subst y
    rw [eval_plane]
    exact top_sign h hs hi hz.1.1 hz.2.2.1 (support_slice hf) hne (he' _ hz).1 (he' _ hz).2
  obtain ⟨U,hU,hu⟩ := tilt_list h.1.1 h.1.2.1 hx ht hg.isCompact hsub
  exact ⟨U,hU.trans he,fun p hp' hE x hs' hne =>
    hu (p,x,1) ⟨⟨hp',hE⟩,rfl,hs',hne⟩ ⟨hp',hE⟩⟩

theorem top_four (h : InSquare B K) (hs : HitsSides B K) (hi : AllIncident B K)
    (hf : FanChain B k a v) (hodd : Odd k) (ho : ∀ c ∈ corners, HardOutside B K c)
    (h0 : ¬ LargeMark B K (0,1)) (h1 : ¬ LargeMark B K (1,1)) : TopCover B K := by
  obtain ⟨E,F,he,hf',hd,ha,hc⟩ := hf.avoid_pins h hodd ho h0 h1
  obtain ⟨U,hU,hu⟩ := top_pair h hs hi hf.poly he 1 (.inr rfl)
  obtain ⟨V,hV,hv⟩ := top_pair h hs hi hf.poly hf' 0 (.inl rfl)
  refine ⟨U ∪ V,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro p hp x hx
  by_cases hy : p ∉ E ∧ x ≠ 1
  · obtain ⟨d,hd',hl⟩ := hu p hp hy.1 x hx hy.2
    exact ⟨d,Finset.mem_union_left _ hd',hl⟩
  have hF : p ∉ F := by
    intro hz
    exact hy ⟨fun hm => Set.disjoint_left.mp hd hm hz,
      fun heq => Set.disjoint_left.mp hc hz (show singleLevel K p 1 1 from heq ▸ hx)⟩
  have hne : x ≠ 0 := by
    intro heq
    subst x
    exact hy ⟨fun hm => Set.disjoint_left.mp ha hm hx,zero_ne_one⟩
  obtain ⟨d,hd',hl⟩ := hv p hp hF x hx hne
  exact ⟨d,Finset.mem_union_right _ hd',hl⟩

end ParallelPlanes
