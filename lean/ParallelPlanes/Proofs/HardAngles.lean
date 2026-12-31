-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.TangentMiss

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

variable {B R S : Set Plane} {x y : Plane} {p q : ℝ}

def FixedSide (B : Set Plane) (q : ℝ) := ∃ x, ∀ᶠ p in 𝓝 q, sideAt B p = {x}

theorem between_sides {a b : ℝ} (ha : x ∈ sideAt B a) (hb : x ∈ sideAt B b)
    (hab : b < a+180) (hl : a < p) (hr : p < b) : sideAt B p = {x} := by
  have hpos := fan_pos (hl.trans hr) hab
  have hneg := fan_neg (hl.trans hr) hab
  have inc (y : Plane) (hy : y ∈ B) : leftForm p x ≤ leftForm p y ∧
      (leftForm p y ≤ leftForm p x → y = x) := by
    let s := (leftForm a y - leftForm a x) / leftForm a (unitVecDeg b)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (ha.2 _ hy)) hpos.le
    have he : leftForm a (x + s • unitVecDeg b) = leftForm a y := by
      rw [map_add,map_smul,smul_eq_mul]
      dsimp only [s]
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    obtain ⟨t,ht⟩ := fan_line he
    have hw := hb.2 _ hy
    rw [ht,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fan_zero] at hw
    have ht' := le_of_not_gt (fun hgt : 0 < t => by linarith [mul_neg_of_pos_of_neg hgt hneg])
    have h1 := fan_pos hr (by linarith)
    have h2 := fan_neg hl (by linarith)
    have h3 := mul_nonneg hs h1.le
    have h4 := mul_nonneg_of_nonpos_of_nonpos ht' h2.le
    rw [ht,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine ⟨by linarith,fun hh => ?_⟩
    have hs0 := le_antisymm (le_of_not_gt
      (fun hgt : 0 < s => by linarith [mul_pos hgt h1])) hs
    have ht0 := le_antisymm ht' (le_of_not_gt
      (fun hlt : t < 0 => by linarith [mul_pos_of_neg_of_neg hlt h2]))
    rw [hs0,ht0,zero_smul,zero_smul,add_zero,add_zero]
  exact Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨ha.1,fun y hy => (inc y hy).1⟩,fun y hy => (inc y hy.1).2 (hy.2 x ha.1)⟩

theorem fixed_opposite (hb : IsConvexBody B) (hr : HardRegion B R)
    (hmiss : Disjoint R (sideAt B p)) : FixedSide B (p+180) := by
  obtain ⟨a,b,h1,h2,h3,x,_,ha,hb'⟩ := hard_tangents hb hr hmiss
  refine ⟨x,?_⟩
  filter_upwards [Ioo_mem_nhds (show a+180 < p+180 by linarith)
    (show p+180 < b+180 by linarith)] with q hq
  exact between_sides ha hb' (by linarith) hq.1 hq.2

structure HardPair (B R S : Set Plane) : Prop where
  body : IsConvexBody B
  first : HardRegion B R
  second : HardRegion B S
  apart : Disjoint R S

namespace HardPair

variable (h : HardPair B R S)
include h

theorem flip : HardPair B S R := ⟨h.body,h.second,h.first,h.apart.symm⟩

theorem fixed_of_small (hn : p ∉ edgeAngles B) : FixedSide B (p+180) := by
  by_cases hr : Disjoint R (sideAt B p)
  · exact fixed_opposite h.body h.first hr
  apply fixed_opposite h.body h.second
  obtain ⟨x,hx,hs⟩ := Set.not_disjoint_iff.mp hr
  exact Set.disjoint_left.mpr (fun y hy hy' =>
    hn ⟨x,hs,y,hy',fun he => Set.disjoint_left.mp h.apart (he ▸ hx) hy⟩)

theorem shift (p : ℝ) : p ∈ edgeAngles B ↔ p+180 ∈ edgeAngles B := by
  have hh (q : ℝ) (hn : q ∉ edgeAngles B) : q+180 ∉ edgeAngles B := by
    obtain ⟨x,hx⟩ := h.fixed_of_small hn
    change ¬(sideAt B (q+180)).Nontrivial
    rw [hx.self_of_nhds]
    exact Set.subsingleton_singleton.not_nontrivial
  constructor
  · intro hp
    by_contra hn
    have hn' := hh _ hn
    change ¬(sideAt B (p+180+180)).Nontrivial at hn'
    rw [show p+180+180 = p+360 by ring,fan_period] at hn'
    exact hn' hp
  exact fun hp => Classical.byContradiction (fun hn => hh _ hn hp)

theorem fixed (hn : p ∉ edgeAngles B) : FixedSide B p := by
  have hn' : p-180 ∉ edgeAngles B := fun he =>
    hn (by simpa using (h.shift _).mp he)
  simpa using h.fixed_of_small hn'

theorem meets (hp : p ∈ edgeAngles B) : (R ∩ sideAt B p).Nonempty := by
  rw [← not_disjoint_iff_nonempty_inter]
  intro he
  obtain ⟨x,hx⟩ := fixed_opposite h.body h.first he
  have hn := (h.shift p).mp hp
  change (sideAt B (p+180)).Nontrivial at hn
  rw [hx.self_of_nhds] at hn
  exact Set.subsingleton_singleton.not_nontrivial hn

end HardPair

end ParallelPlanes
