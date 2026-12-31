-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Proofs.FanBasic

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

theorem route_level {T : Set Plane} (hc : Convex ℝ T) (hs : T ⊆ interior B)
    {s t : ℝ} (hl : t < s) (hr : s < t+180)
    {p q w : Plane} (hp : p ∈ T) (hq : q ∈ T) (hw : w ∈ sideAt B s)
    (hle : leftForm t p ≤ leftForm t w) (hge : leftForm t w ≤ leftForm t q) :
    OnRoute T (-unitVecDeg t) w := by
  have hs' : OrdConnected ((leftForm t) '' T) :=
    convex_iff_ordConnected.mp (hc.linear_image _)
  obtain ⟨z,hz,he⟩ : leftForm t w ∈ (leftForm t) '' T :=
    hs'.out ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ ⟨hle,hge⟩
  obtain ⟨r,hr'⟩ := fan_line he.symm
  have hw' := side_strict hw (hs hz)
  rw [hr',map_add,map_smul,smul_eq_mul] at hw'
  have hn : r < 0 := lt_of_not_ge (fun hge' =>
    by linarith [mul_nonpos_of_nonneg_of_nonpos hge' (fan_neg hl hr).le])
  exact ⟨-r,neg_pos.mpr hn,by rw [neg_smul,smul_neg,neg_neg,← hr']; exact hz⟩

end ParallelPlanes
