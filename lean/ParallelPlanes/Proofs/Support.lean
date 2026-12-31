-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.BaseSupport

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {K : Set (Space n)} {B : Set (Euc n)} {x : Space n} {f : Dual n}

theorem support_slice (hu : UnitSupport K x f) :
    PlanarSupport (slice K x.1) x.2 (f (0,1,0)) (f (0,0,1)) := by
  intro w hw
  have ht := hu.2.2 (x.1,w) hw
  rw [split_eval f (x.1,w), split_eval f x] at ht
  simp only at ht
  linarith

theorem slice_square (h : InSquare B K) (p : Euc n) : slice K p ⊆ square :=
  fun _ hz => (h.2 hz).2

theorem eval_plane (f : Dual n) (d : Z) :
    f (0,d) = f (0,1,0)*d.1 + f (0,0,1)*d.2 := by
  have h0 : f (0,0) = 0 := map_zero f
  simpa only [h0, zero_add] using split_eval f (0,d)

theorem base_of_zero (h : Over B K) (hu : UnitSupport K x f)
    (hz : f (0,1,0) = 0 ∧ f (0,0,1) = 0) {u : Euc n} (hl : Illuminates B u x.1) :
    f (u,0) < 0 := by
  have he (y : Space n) : f y = f (y.1,0) := by
    simpa only [hz.1,hz.2,zero_mul,add_zero] using split_eval f y
  apply base_negative f _ _ hl
  · intro q hq
    rw [← h.2.2] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    rw [← he y, ← he x]
    exact hu.2.2 _ hy
  · by_contra! hh
    have hf : f = 0 := ContinuousLinearMap.ext fun y => (he y).trans (hh y.1)
    simpa [hf] using hu.2.1

/-- On a closed test region, strict inward motion for all non-horizontal
supports leaves only supports from the base. -/
theorem tilt_of_sign {X : Set (Space n)} (h : Over B K)
    {d : Z} (hd : d ≠ 0) (R : Set (Flag n)) (hr : IsClosed R)
    (hsub : ∀ x ∈ X, ∀ f, UnitSupport K x f → (x,f) ∈ R)
    (hneg : ∀ x f, UnitSupport K x f → (x,f) ∈ R →
      ¬(f (0,1,0) = 0 ∧ f (0,0,1) = 0) → f (0,d) < 0) :
    TiltTest B K X d := by
  refine ⟨hd, R, hr, hsub, ?_⟩
  intro x f hu hx
  by_cases he : f (0,1,0) = 0 ∧ f (0,0,1) = 0
  · refine ⟨?_, fun _ u hl => base_of_zero h hu he hl⟩
    simp [eval_plane f d, he.1, he.2]
  · have hn := hneg x f hu hx he
    exact ⟨hn.le, fun heq => (hn.ne heq).elim⟩

end ParallelPlanes
