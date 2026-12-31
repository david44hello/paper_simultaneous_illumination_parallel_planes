-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WeightedLift

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

open Filter Topology

variable {D : Finset Z} {c : Z}

theorem lit_convex (hk : Convex ℝ K) (d : Space 2) :
    Convex ℝ {x | Illuminates K d x} := by
  rintro x ⟨hd,t,ht,ht'⟩ y ⟨_,s,hs,hs'⟩ r w hr hw hrw
  have hp : 0 < r*t+w*s := by
    rcases hr.eq_or_lt with he|he
    · rw [← he,show w=1 by linarith,zero_mul,zero_add,one_mul]; exact hs
    exact add_pos_of_pos_of_nonneg (mul_pos he ht) (mul_nonneg hw hs.le)
  refine ⟨hd,_,hp,?_⟩
  have hh := hk.interior ht' hs' hr hw hrw
  rwa [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul (r*t)] at hh

theorem weighted_hull (hk : Convex ℝ K) {u : Space 2} {p : Plane}
    (hl : ∀ b ∈ D, Illuminates K u (p,weighted c b)) :
    ∀ z ∈ convexHull ℝ (D : Set Z), Illuminates K u (p,weighted c z) := by
  let T := {z | Illuminates K u (p,weighted c z)}
  have hc : Convex ℝ T := by
    intro x hx y hy r s hr hs hrs
    have hh := lit_convex hk u (show Illuminates K u (p,weighted c x) from hx)
      (show Illuminates K u (p,weighted c y) from hy) hr hs hrs
    have he : r • (p,weighted c x)+s • (p,weighted c y) = (p,weighted c (r • x+s • y)) := by
      apply Prod.ext
      · change r • p+s • p = p; rw [← add_smul,hrs,one_smul]
      change r • weighted c x+s • weighted c y = _
      unfold weighted
      rw [show s=1-r by linarith]
      module
    rw [he] at hh
    exact hh
  exact fun _ hz => convexHull_min (show (D : Set Z) ⊆ T from fun b hb => hl b hb) hc hz

theorem FanChain.weighted_side (hf : FanChain B k a v) (hk : 3 ≤ k) (h : InSquare B K)
    (hd : ∀ b ∈ D, LargeMark B K b) (hc : c ∈ D) (i : ℕ) :
    ∃ d : Space 2, ∀ m, i+2 < m → m ≤ i+k → ∀ x ∈ sideAt B (a m),
      ∀ z ∈ convexHull ℝ (D : Set Z), Illuminates K d (x,weighted c z) := by
  obtain ⟨u,hu,hu'⟩ := hf.mark_run hk h (hd c hc) i
  obtain ⟨o,ho⟩ := h.1.2.1.interior_nonempty
  let d (ε : ℝ) : Space 2 := (u,ε • (o.2-c))
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ m : Fin (i+k+1), ∀ b : D,
      i+2 ≤ m.val → Illuminates K (d ε) (v m.val,weighted c b) := by
    refine Filter.eventually_all.mpr (fun m => Filter.eventually_all.mpr (fun b => ?_))
    by_cases hm : i+2 ≤ m.val
    · obtain ⟨h1,h2⟩ := hu' m.val hm (by omega)
      exact (weighted_lift h ho hu h1 (h2 _ (hd _ b.2))).mono fun _ hl _ => hl
    exact Eventually.of_forall fun _ h' => (hm h').elim
  obtain ⟨ε,he⟩ := hh.exists
  have serve (m : ℕ) (h1 : i+2 ≤ m) (h2 : m ≤ i+k) (z) (hz : z ∈ convexHull ℝ (D : Set Z)) :=
    weighted_hull (c := c) (p := v m) (u := d ε) h.1.2.1.convex
      (fun b hb => he ⟨m,by omega⟩ ⟨b,hb⟩ h1) z hz
  refine ⟨d ε,?_⟩
  intro m h1 h2 x hx z hz
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hf.side_segment m hx
    have hh' := lit_convex h.1.2.1.convex (d ε) (serve m (by omega) (by omega) z hz)
      (serve (m+1) (by omega) h2 z hz) hr hs hrs
    simpa only [mem_setOf_eq,Prod.smul_mk,Prod.mk_add_mk,← add_smul,hrs,one_smul] using hh'

end ParallelPlanes
