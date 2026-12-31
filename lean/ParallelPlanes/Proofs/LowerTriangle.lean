-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.AddCorner

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

def lowerTriangle : Set Z := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

theorem lower_convex : Convex ℝ lowerTriangle := by
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩ ⟨u,v⟩ ⟨hu,hv,huv⟩ r s hr hs hrs
  change 0 ≤ r*x+s*u ∧ 0 ≤ r*y+s*v ∧ r*x+s*u+(r*y+s*v) ≤ 1
  exact ⟨add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hu),
    add_nonneg (mul_nonneg hr hy) (mul_nonneg hs hv),
    by linarith [mul_le_mul_of_nonneg_left hxy hr, mul_le_mul_of_nonneg_left huv hs]⟩

theorem lower_inside {z : Z} (hx : 0 < z.1) (hy : 0 < z.2) (hs : z.1+z.2 < 1) :
    z ∈ interior lowerTriangle := by
  let T := {w : Z | 0 < w.1} ∩ ({w | 0 < w.2} ∩ {w | w.1+w.2 < 1})
  have ho : IsOpen T := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hsub : T ⊆ lowerTriangle := by
    intro w hw
    exact ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩
  exact interior_maximal hsub ho ⟨hx,hy,hs⟩

theorem lower_span {F : Set Z} (hc : Convex ℝ F) (ha : (0,0) ∈ F) (hb : (1,0) ∈ F)
    (hd : (0,1) ∈ F) : lowerTriangle ⊆ F := by
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x+y ≤ 1 at hxy
  rcases (add_nonneg hx hy).eq_or_lt with he|he
  · rw [show x = 0 by linarith,show y = 0 by linarith]
    exact ha
  have hsum : x/(x+y)+y/(x+y) = 1 := by rw [← add_div,div_self he.ne']
  have hh := hc hb hd (div_nonneg hx he.le) (div_nonneg hy he.le) hsum
  have hh' := hc ha hh (sub_nonneg.mpr hxy) he.le (sub_add_cancel _ _)
  simpa [Prod.smul_mk,Prod.mk_add_mk,mul_div_cancel₀ _ he.ne'] using hh'

theorem convex_fiber (h : InSquare B K) (p : Plane) : Convex ℝ (slice K p) := by
  intro z hz w hw r s hr hs hrs
  have hh := h.1.2.1.convex (show (p,z) ∈ K from hz) (show (p,w) ∈ K from hw) hr hs hrs
  simpa [slice,Prod.smul_mk,Prod.mk_add_mk,← add_smul,hrs] using hh

theorem extra_triangle (h : InSquare B K) {p : Plane} (hp : p ∈ FullCore B (extraCorner B K)) :
    lowerTriangle ⊆ slice K p := by
  apply lower_span (convex_fiber h p)
  · exact extra_zero h (.inl rfl) (hp.2 _ (by simp [square]))
  · exact extra_zero h (.inr rfl) (hp.2 _ (by simp [square]))
  exact extra_zero h (.inl rfl) (hp.2 _ (by simp [square]))

def LitTriangle (K : Set (Space 2)) (U : Finset (Space 2)) (p : Plane) :=
  ∀ z ∈ lowerTriangle, ∃ d ∈ U, Illuminates K d (p,z)

/-- The speeds are independent of the starting fiber. This also covers
points outside the body when they lie over a steered base point. -/
theorem lower_signs (h : InSquare B K) {u : Plane} (hu : u ≠ 0) :
    ∃ U : Finset (Space 2), U.card ≤ 3 ∧
      ∀ p ∈ B, OnRoute (FullCore B (extraCorner B K)) u p → LitTriangle K U p := by
  let D := Metric.diam B
  let ε := ‖u‖ / (6*(D+1))
  have hu' := norm_pos_iff.mpr hu
  have hd : 0 < D+1 := by unfold D; positivity
  have he : 0 < ε := div_pos hu' (by positivity)
  let U : Finset (Space 2) := {(u,ε,ε),(u,-2*ε,ε),(u,ε,-2*ε)}
  have hU : U.card ≤ 3 := by
    unfold U
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  refine ⟨U,hU,?_⟩
  rintro p hp ⟨t,ht,hr⟩ ⟨x,y⟩ ⟨hx,hy,hxy⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x+y ≤ 1 at hxy
  have hle : dist (p+t • u) p ≤ D :=
    Metric.dist_le_diam_of_mem h.1.1.isCompact.isBounded (interior_subset hr.1) hp
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at hle
  have hsmall : t * ε < 1/6 := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hpos := mul_pos ht he
  have aux (r s : ℝ) (hm : (u,r,s) ∈ U)
      (h1 : 0 < x+t*r) (h2 : 0 < y+t*s) (h3 : x+t*r+(y+t*s) < 1) :
      ∃ d ∈ U, Illuminates K d (p,x,y) := by
    refine ⟨(u,r,s),hm,fun h0 => hu (congrArg Prod.fst h0),t,ht,?_⟩
    apply region_interior h (T := lowerTriangle) (p := p+t • u)
      (z := (x+t*r,y+t*s)) ⟨hr.1,fun _ hz => extra_triangle h hr hz⟩
    exact lower_inside h1 h2 h3
  by_cases h1 : 1/3 ≤ x
  · exact aux (-2*ε) ε (by simp [U]) (by linarith) (by linarith) (by linarith)
  by_cases h2 : 1/3 ≤ y
  · exact aux ε (-2*ε) (by simp [U]) (by linarith) (by linarith) (by linarith)
  exact aux ε ε (by simp [U]) (by linarith) (by linarith) (by linarith)

end ParallelPlanes
