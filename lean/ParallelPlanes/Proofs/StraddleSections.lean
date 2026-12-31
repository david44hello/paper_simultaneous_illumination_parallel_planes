-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs
public import ParallelPlanes.Sliding
public import ParallelPlanes.Sections

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)} {p v : Euc n}

theorem straddle_sections (hk : IsConvexBody K)
    (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (a b : Euc (n+2)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s+t=1) :
    Straddles (localPlane ι K a) (localPlane ι K (s • a + t • b)) (localPlane ι K b) := by
  refine ⟨s, t, hs, ht, hst, fun x hx y hy => ?_⟩
  change a + (ι x : Euc (n+2)) ∈ K at hx
  change b + (ι y : Euc (n+2)) ∈ K at hy
  change (s • a + t • b) + (ι (s • x + t • y) : Euc (n+2)) ∈ K
  have heq : (s • a + t • b) + (ι (s • x + t • y) : Euc (n+2)) =
      s • (a + (ι x : Euc (n+2))) + t • (b + (ι y : Euc (n+2))) := by
    rw [map_add, map_smul, map_smul]
    change (s • a + t • b) + (s • (ι x : Euc (n+2)) + t • (ι y : Euc (n+2))) = _
    rw [smul_add, smul_add, add_add_add_comm]
  rw [heq]
  exact hk.convex hx hy (le_of_lt hs) (le_of_lt ht) hst

end ParallelPlanes
