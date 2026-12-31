-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.FanSupport
public import ParallelPlanes.Polygon

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem region_interior (h : InSquare B K) {p : Plane} {T : Set Z}
    (hp : p ∈ interior B ∧ ∀ z ∈ T, (p,z) ∈ K)
    {z : Z} (hz : z ∈ interior T) : (p,z) ∈ interior K := by
  by_contra hn
  obtain ⟨g,_,hne,hmax⟩ := boundary_support h.1.2.1 (x := (p,z))
    (by rw [h.1.2.1.frontier_eq_sdiff]; exact ⟨hp.2 _ (interior_subset hz),hn⟩)
  have hsplit (x : Plane) (w : Z) : g (x,w) = g (x,0) + g (0,w) := by
    rw [← map_add]; simp
  have h0 : ∀ w : Z, g (0,w) = 0 := by
    apply local_max_zero hz (g := g.comp (LinearMap.inr ℝ Plane Z))
    intro w hw
    have hh := hmax (p,w) (hp.2 _ hw)
    rw [hsplit,hsplit p z] at hh
    exact le_of_add_le_add_left hh
  have h1 : ∀ x : Plane, g (x,0) = 0 := by
    apply local_max_zero hp.1 (g := g.comp (LinearMap.inl ℝ Plane Z))
    intro x hx
    rw [← h.1.2.2] at hx
    obtain ⟨⟨y,w⟩,hy,rfl⟩ := hx
    have hh := hmax _ hy
    rw [hsplit,hsplit p z,h0,h0,add_zero,add_zero] at hh
    exact hh
  apply hne
  apply LinearMap.ext
  rintro ⟨x,w⟩
  rw [hsplit,h0,h1,zero_add,LinearMap.zero_apply]

theorem core_signs (h : InSquare B K) {u : Plane} (hu : u ≠ 0) :
    ∃ U : Finset (Space 2), U.card ≤ 4 ∧
      ∀ x ∈ K, OnRoute (FullCore B K) u x.1 → ∃ v ∈ U, Illuminates K v x := by
  let D := Metric.diam B
  have hd : 0 < D+1 := by unfold D; positivity
  let ε := ‖u‖ / (2*(D+1))
  have hu' := norm_pos_iff.mpr hu
  have he : 0 < ε := div_pos hu' (by positivity)
  let d (b : Bool) := if b then ε else -ε
  let f (b : Bool × Bool) : Space 2 := (u,d b.1,d b.2)
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp),?_⟩
  rintro ⟨p,x,y⟩ hx ⟨t,ht,hr⟩
  change p+t • u ∈ FullCore B K at hr
  obtain ⟨hp,hx',hy'⟩ := h.2 hx
  have hle : dist (p+t • u) p ≤ D :=
    Metric.dist_le_diam_of_mem h.1.1.isCompact.isBounded (interior_subset hr.1) hp
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at hle
  have hsmall : t * ε < 1/2 := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have along (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : ∃ b, w+t*d b ∈ Ioo (0 : ℝ) 1 := by
    have hpos := mul_pos ht he
    rcases le_total w (1/2) with hlow|hhigh
    · exact ⟨true,by simp only [d,if_true,mem_Ioo]; constructor <;> linarith [hw.1]⟩
    exact ⟨false,by simp only [d,Bool.false_eq_true,if_false,mem_Ioo]; constructor <;> linarith [hw.2]⟩
  obtain ⟨b,hb⟩ := along x hx'
  obtain ⟨c,hc⟩ := along y hy'
  refine ⟨f (b,c),Finset.mem_image_of_mem _ (Finset.mem_univ _),
    fun h0 => hu (congrArg Prod.fst h0),t,ht,?_⟩
  apply region_interior h (T := square) hr
  rw [square,interior_prod_eq,interior_Icc]
  exact ⟨hb,hc⟩

end ParallelPlanes
