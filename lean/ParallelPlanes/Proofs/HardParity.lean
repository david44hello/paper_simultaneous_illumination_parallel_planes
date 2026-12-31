-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.HardPolygon
public import ParallelPlanes.Proofs.PoleCover

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

namespace FanChain

variable {R S : Set Plane}
variable (h : FanChain B k a v)
include h

theorem side_segment (i : ℕ) : sideAt B (a (i+1)) ⊆ segment ℝ (v i) (v (i+1)) := by
  intro x hx
  obtain ⟨r,hr,he⟩ := h.forward i hx
  obtain ⟨s,hs,hf⟩ := h.backward i hx
  obtain ⟨t,ht,hg⟩ := h.step i
  have hm := hf
  rw [hg,add_assoc,← add_smul,he] at hm
  have hts : r = t+s := smul_left_injective ℝ (fan_unit _) (add_left_cancel hm)
  have hr' := (div_le_one ht).mpr (show r ≤ t by linarith)
  refine ⟨1-r/t,r/t,sub_nonneg.mpr hr',div_nonneg hr ht.le,sub_add_cancel _ _,?_⟩
  rw [he,hg,smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,
    smul_smul,div_mul_cancel₀ _ ht.ne']

theorem hard_column (hr : HardRegion B R) (i : ℕ) : v i ∈ R ∨ v (i+k) ∈ R := by
  obtain ⟨q,hq,hq'⟩ := exists_between (h.inc i.lt_succ_self)
  by_contra hne
  apply hr.2.2.not_ge
  apply pole_cover h.body hr.2.1 (leftForm q) (fan_nonzero q)
  intro x hx ht
  rcases ht with hmax|hmin
  · have hm : x ∈ sideAt B (q+180) := by
      refine ⟨hr.2.1 hx,fun y hy => ?_⟩
      rw [fan_half,LinearMap.neg_apply,LinearMap.neg_apply,neg_le_neg_iff]
      exact hmax y hy
    have hl : a (i+k) < q+180 := by rw [h.shift]; linarith
    have hh : q+180 < a (i+k+1) := by rw [show i+k+1=i+1+k by omega,h.shift]; linarith
    apply h.gap _ _ hl hh
    exact ⟨x,hm,_,h.meet (i+k) _ ⟨hl.le,hh.le⟩,fun he => hne (.inr (he ▸ hx))⟩
  exact h.gap _ q hq hq' ⟨x,⟨hr.2.1 hx,hmin⟩,_,h.meet i q ⟨hq.le,hq'.le⟩,
    fun he => hne (.inl (he ▸ hx))⟩

theorem hard_complement (hp : HardPair B R S) (i : ℕ) : v (i+k) ∈ R ↔ v i ∉ R := by
  constructor
  · intro h1 h2
    rcases h.hard_column hp.second i with h'|h'
    · exact Set.disjoint_left.mp hp.apart h2 h'
    exact Set.disjoint_left.mp hp.apart h1 h'
  exact fun h' => (h.hard_column hp.first i).resolve_left h'

theorem hard_alternate (hp : HardPair B R S) (hc : Convex ℝ R) (i : ℕ) :
    v (i+1) ∈ R ↔ v i ∉ R := by
  have aux (j) (h1 : v j ∈ R) (h2 : v (j+1) ∈ R) : False := by
    obtain ⟨x,hx,hx'⟩ := hp.flip.meets (h.side (j+1))
    exact Set.disjoint_left.mp hp.apart (hc.segment_subset h1 h2 (h.side_segment j hx')) hx
  refine ⟨fun h1 h2 => aux i h2 h1,fun h1 => ?_⟩
  by_contra hn
  exact aux (i+k) ((h.hard_complement hp i).mpr h1)
    (by rw [show i+k+1=i+1+k by omega]; exact (h.hard_complement hp _).mpr hn)

theorem hard_parity (hp : HardPair B R S) (hc : Convex ℝ R) :
    Odd k ∧ ∀ i, (v i ∈ R ↔ (Even i ↔ v 0 ∈ R)) := by
  have hh (i : ℕ) : v i ∈ R ↔ (Even i ↔ v 0 ∈ R) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [h.hard_alternate hp hc,ih,Nat.even_add_one]
      tauto
  refine ⟨?_,hh⟩
  have he := h.hard_complement hp 0
  rw [zero_add,hh k] at he
  rw [← Nat.not_even_iff_odd]
  tauto

end FanChain

end ParallelPlanes
