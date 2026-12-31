-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.HardPoly
public import ParallelPlanes.Proofs.FanChain

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

variable {B R S : Set Plane} {x y : Plane} {p q : ℝ}

theorem same_span (g : Plane →ₗ[ℝ] ℝ) (hg : g ≠ 0) {F : Set Plane}
    (hn : F.Nontrivial) (he : ∀ x ∈ F, ∀ y ∈ F, g x = g y) :
    vectorSpan ℝ F = LinearMap.ker g := by
  apply le_antisymm
  · unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change g (x-y) = 0
    rw [map_sub,he x hx y hy,sub_self]
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  obtain ⟨v,_,_,hv⟩ := axis_kernel_generator g hg
  obtain ⟨t,ht⟩ := hv (x-y) (by rw [map_sub,he x hx y hy,sub_self])
  have ht' : t ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at ht
    exact hxy (sub_eq_zero.mp ht.symm)
  intro u hu
  obtain ⟨s,rfl⟩ := hv u hu
  have hmem : t • v ∈ vectorSpan ℝ F := ht.symm ▸ (show x-y ∈ vectorSpan ℝ F from
    vsub_mem_vectorSpan ℝ hx hy)
  have hs := (vectorSpan ℝ F).smul_mem (s/t) hmem
  rwa [smul_smul,div_mul_cancel₀ _ ht'] at hs

namespace HardPair

variable (h : HardPair B R S)
include h

theorem opposite_edge {L : Set Plane} (he : Edge B L) :
    ∃ M, Edge B M ∧ M ≠ L ∧ vectorSpan ℝ L = vectorSpan ℝ M := by
  obtain ⟨q,_,hq,rfl⟩ := edge_normal h.body he
  have hq' := (h.shift q).mp hq
  refine ⟨_,side_edge h.body hq',?_,?_⟩
  · intro heq
    obtain ⟨x,hx,_⟩ : (sideAt B q).Nontrivial := hq
    exact side_disjoint h.body hx (by rwa [heq])
  have he1 : vectorSpan ℝ (sideAt B q) = LinearMap.ker (leftForm q) :=
    same_span _ (fan_nonzero q) hq (fun _ hx _ hy => side_eq hx hy)
  rw [he1]
  symm
  refine same_span _ (fan_nonzero q) hq' (fun _ hx _ hy => ?_)
  have he2 := side_eq hx hy
  rwa [fan_half,LinearMap.neg_apply,LinearMap.neg_apply,neg_inj] at he2

theorem paired : ∃ k, 2 ≤ k ∧ Paired B k := by
  let E := edgeAngles B
  have hs := h.shift
  let L := E ∩ Ico 0 180
  let R := E ∩ Ico 180 360
  have hf : (E ∩ Ico 0 360).Finite := h.finite
  have hu : L ∪ R = E ∩ Ico 0 360 := by
    ext q
    simp only [L,R,mem_union,mem_inter_iff,mem_Ico]
    grind
  rw [← hu] at hf
  have hd : Disjoint L R := Set.disjoint_left.mpr (fun _ hp hq => hp.2.2.not_ge hq.2.1)
  have hL := (Set.finite_union.mp hf).1
  have hR := (Set.finite_union.mp hf).2
  have hb : BijOn (fun q => q+180) L R := by
    refine ⟨fun q h => ⟨(hs q).mp h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩,
      fun _ _ _ _ he => add_right_cancel he,?_⟩
    intro q h
    refine ⟨q-180,⟨(hs _).mpr (by rw [sub_add_cancel]; exact h.1),
      by constructor <;> linarith [h.2.1,h.2.2]⟩,sub_add_cancel _ _⟩
  let k := L.ncard
  have hn : (E ∩ Ico 0 360).ncard = 2*k := by
    rw [← hu,Set.ncard_union_eq hd hL hR,← hb.ncard_eq]
    exact (two_mul _).symm

  have hk : 1 ≤ k := by
    by_contra! he
    have hempty : E ∩ Ico 0 360 = ∅ :=
      (Set.ncard_eq_zero (show (E ∩ Ico 0 360).Finite from h.finite)).mp (by omega)
    have ha := h.constant_between (show (0 : ℝ) ≤ 180 by norm_num)
      (fun q hq hE => by
        have hx : q ∈ E ∩ Ico 0 360 := ⟨hE,hq.1,by linarith [hq.2]⟩
        rw [hempty] at hx; exact hx)
    obtain ⟨z,hz,hmin⟩ := h.body.isCompact.exists_isMinOn h.body.nonempty
      (leftForm 0).continuous_of_finiteDimensional.continuousOn
    exact side_disjoint h.body (p := 0) (x := z) ⟨hz,fun _ hw => hmin hw⟩
      (by rw [zero_add,← ha]; exact ⟨hz,fun _ hw => hmin hw⟩)
  refine ⟨k,?_,h.poly,(edge_bij h.body).ncard_eq.symm.trans hn,fun _ => h.opposite_edge⟩
  by_contra! hsmall
  obtain ⟨a,hinc,hshift,_,hgap⟩ := half_enumeration hk hn hs
  have he : a 1 = a 0 + 180 := by simpa [show k = 1 by omega] using hshift 0
  obtain ⟨z,_,hz⟩ := open_fan h.body h.poly (hinc (Nat.lt_succ_self 0)) (hgap 0)
  have hl := hz _ (left_mem_Icc.mpr (hinc (Nat.lt_succ_self 0)).le)
  have hr := hz _ (right_mem_Icc.mpr (hinc (Nat.lt_succ_self 0)).le)
  rw [he] at hr
  exact side_disjoint h.body hl hr

end HardPair

end ParallelPlanes
