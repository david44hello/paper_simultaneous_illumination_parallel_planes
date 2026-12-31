-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.WeightedAngle

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {F : Set Plane}

def WeakRoute (F : Set Plane) (u x : Plane) :=
  ∃ t : ℝ, 0 ≤ t ∧ x+t • u ∈ F

private theorem weak_level (hc : Convex ℝ F) (hs : F ⊆ B) {s q : ℝ}
    (hl : q < s) (hr : s < q+180) {w : Plane} (hw : w ∈ sideAt B s)
    (hb : Brackets F q w) : WeakRoute F (-unitVecDeg q) w := by
  obtain ⟨⟨p,hp,hle⟩,y,hy,hge⟩ := hb
  have hs' : OrdConnected ((leftForm q) '' F) := convex_iff_ordConnected.mp (hc.linear_image _)
  obtain ⟨z,hz,he⟩ : leftForm q w ∈ (leftForm q) '' F :=
    hs'.out ⟨p,hp,rfl⟩ ⟨y,hy,rfl⟩ ⟨hle,hge⟩
  obtain ⟨r,hr'⟩ := fan_line he.symm
  have hw' := hw.2 z (hs hz)
  rw [hr',map_add,map_smul,smul_eq_mul] at hw'
  have hn : r ≤ 0 := le_of_not_gt (fun hge' =>
    by linarith [mul_neg_of_pos_of_neg hge' (fan_neg hl hr)])
  exact ⟨-r,neg_nonneg.mpr hn,by rw [neg_smul,smul_neg,neg_neg,← hr']; exact hz⟩

private theorem strict_level (hc : IsConvexBody F) (hs : F ⊆ B) {s q : ℝ}
    (hl : q < s) (hr : s < q+180) {w : Plane} (hw : w ∈ sideAt B s)
    {p y : Plane} (hp : p ∈ F) (hy : y ∈ F)
    (hle : leftForm q p < leftForm q w) (hge : leftForm q w < leftForm q y) :
    OnRoute (interior F) (-unitVecDeg q) w := by
  have hcont := (leftForm q).continuous_of_finiteDimensional
  rw [← hc.closure_interior_eq] at hp hy
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hp {x | leftForm q x < leftForm q w}
    (isOpen_lt hcont continuous_const) hle
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy {z | leftForm q w < leftForm q z}
    (isOpen_lt continuous_const hcont) hge
  exact route_level hc.convex.interior (interior_mono hs) hl hr hx' hz' hw (le_of_lt hx) (le_of_lt hz)

theorem FanChain.mark_run (hf : FanChain B k a v) (hk : 3 ≤ k)
    (h : InSquare B K) {c : Z} (hm : LargeMark B K c) (i : ℕ) :
    ∃ u : Plane, u ≠ 0 ∧ ∀ m, i+2 ≤ m → m ≤ i+k →
      OnRoute (interior (locus K c)) u (v m) ∧
      ∀ b, LargeMark B K b → WeakRoute (locus K b) u (v m) := by
  have hr := mark_region h hm
  obtain ⟨q,h1,h2,⟨p,hp,hp'⟩,y,hy,hy'⟩ := hf.mark_angle hr i
  have hc := hf.mark_body hk (core_locus h c).1 hr
  have ht : a (i+k+1) < q+180 := by rw [show i+k+1=i+1+k by omega,hf.shift]; linarith
  refine ⟨-unitVecDeg q,neg_ne_zero.mpr (fan_unit _),?_⟩
  intro m hl hh
  have hq := h2.trans_le (hf.inc.monotone hl)
  have ht' := (hf.inc (show m < i+k+1 by omega)).trans ht
  refine ⟨strict_level hc hr.2.1 hq ht' (hf.left m) hp hy ?_ ?_,?_⟩
  · exact hp'.trans_le (hf.rising hl (h2.trans (hf.inc (by omega))) ht')
  · exact lt_of_le_of_lt (hf.rising hh (hq.trans (hf.inc (by omega)))
      ((hf.inc (by omega)).trans ht)) hy'
  intro b hb
  exact weak_level (core_locus h _).1 (locus_subset h _) hq ht' (hf.left m)
    (hf.run_brackets (mark_region h hb) h1 h2 hl hh)

end ParallelPlanes
