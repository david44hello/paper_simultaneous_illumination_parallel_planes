-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Singletons

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

def BottomCover (K : Set (Space 2)) :=
  ∃ U : Finset (Space 2), U.card ≤ 6 ∧ ∀ p x, (p,x,0) ∈ K → floorLit K U p x

def Alternates (v : ℕ → Plane) (F : Set Plane) :=
  ∀ i, (v i ∈ F ↔ (Even i ↔ v 0 ∈ F))

theorem Alternates.start {F : Set Plane} (hm : Alternates v F) :
    ∃ i, ∀ n, v (i+2*n) ∈ F := by
  by_cases h0 : v 0 ∈ F
  · exact ⟨0,fun n => (hm _).mpr (by simp [h0])⟩
  exact ⟨1,fun n => (hm _).mpr (by simp [h0,Nat.even_add])⟩

private theorem left_floor (h : InSquare B K) (hf : FanChain B k a v)
    (hk : 3 ≤ k) (hodd : Odd k) (c : ℝ) (hm : Alternates v (locus K (c,0))) :
    ∃ U : Finset (Space 2), U.card ≤ 3 ∧ ∀ p ∈ B, floorLit K U p c := by
  obtain ⟨i,hi⟩ := hm.start
  obtain ⟨hc,hcl⟩ := core_locus h (c,0)
  obtain ⟨U,hU,hu⟩ := hf.parity_cover hk hodd hc hcl (locus_subset h _) i hi
  obtain ⟨V,hV,hv⟩ := floor_lift h c hu
  refine ⟨V,hV.trans hU,fun p hp => hv _ hp _ ?_⟩
  intro q hq r _ _
  rw [sub_self,zero_div,add_zero]
  exact hq

private theorem common_floor (h : InSquare B K) (hf : FanChain B k a v)
    (hk : 3 ≤ k) (hodd : Odd k)
    (hm : Alternates v (locus K (0,0) ∩ locus K (1,0))) : BottomCover K := by
  obtain ⟨i,hi⟩ := hm.start
  obtain ⟨hc,hcl⟩ := core_locus h (0,0)
  obtain ⟨hc',hcl'⟩ := core_locus h (1,0)
  obtain ⟨U,hU,hu⟩ := hf.parity_cover hk hodd (hc.inter hc') (hcl.inter hcl')
    (inter_subset_left.trans (locus_subset h _)) i hi
  have both (q : Plane) (hq : q ∈ locus K (0,0) ∩ locus K (1,0)) (x : ℝ)
      (hx : 0 ≤ x) (hx' : x ≤ 1) : (q,x,0) ∈ K := by
    have hh := h.1.2.1.convex (show (q,0,0) ∈ K from hq.1) (show (q,1,0) ∈ K from hq.2)
      (sub_nonneg.mpr hx') hx (sub_add_cancel _ _)
    simpa [Prod.mk_add_mk,Prod.smul_mk,← add_smul] using hh
  obtain ⟨V,hV,hv⟩ := floor_lift h 0 hu
  obtain ⟨W,hW,hw⟩ := floor_lift h 1 hu
  refine ⟨V ∪ W,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro p x hx
  have hB := (h.2 hx).1
  have h' : x ∈ Icc (0 : ℝ) 1 := (h.2 hx).2.1
  rcases le_total x (1/2) with hlow|hhigh
  · have hh : floorLit K V p x := by
      apply hv _ hB
      intro q hq r hr _
      rw [sub_zero,zero_add]
      exact both q hq _ (div_nonneg h'.1 (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    obtain ⟨d,hd,hd'⟩ := hh
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  have hh : floorLit K W p x := by
    apply hw _ hB
    intro q hq r hr _
    rw [show 1+(x-1)/r = 1-(1-x)/r by ring]
    apply both q hq
    · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr h'.2) (by linarith))
  obtain ⟨d,hd,hd'⟩ := hh
  exact ⟨d,Finset.mem_union_right _ hd,hd'⟩

theorem floor_six (h : InSquare B K) (hs : HitsSides B K) (hf : FanChain B k a v)
    (hk : 3 ≤ k) (hodd : Odd k) (h0 : Alternates v (locus K (0,0)))
    (h1 : Alternates v (locus K (1,0))) : BottomCover K := by
  by_cases he : v 0 ∈ locus K (0,0) ↔ v 0 ∈ locus K (1,0)
  · apply common_floor h hf hk hodd
    intro i
    rw [mem_inter_iff,mem_inter_iff,h0 i,h1 i,he,and_self,and_self]
  obtain ⟨V,hV,hv⟩ := left_floor h hf hk hodd 0 h0
  obtain ⟨W,hW,hw⟩ := left_floor h hf hk hodd 1 h1
  have a0 (p) (hp : p ∈ B) : floorLit K (V ∪ W) p 0 := by
    obtain ⟨d,hd,hd'⟩ := hv p hp
    exact ⟨d,Finset.mem_union_left _ hd,hd'⟩
  have a1 (p) (hp : p ∈ B) : floorLit K (V ∪ W) p 1 := by
    obtain ⟨d,hd,hd'⟩ := hw p hp
    exact ⟨d,Finset.mem_union_right _ hd,hd'⟩
  have hv' : ∀ p ∈ B.extremePoints ℝ, singlesLit K (V ∪ W) p 0 := by
    intro p hp x hx
    obtain ⟨m,_,_,rfl⟩ := hf.every_vertex 0 hp
    have hm : v m ∈ locus K (0,0) ∨ v m ∈ locus K (1,0) := by
      rw [h0 m,h1 m]
      tauto
    rcases hm with hm|hm
    · rw [← hx.2 0 hm]; exact a0 _ hp.1
    rw [← hx.2 1 hm]; exact a1 _ hp.1
  have hsing := extend_singles h (fun p hp => (extend_sides h hs p hp).2.2.1) hv'
  refine ⟨V ∪ W,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro p x hx
  have hp := (h.2 hx).1
  exact lit_floor_of_ends h hx (a0 p hp) (a1 p hp) (hsing p hp)

end ParallelPlanes
