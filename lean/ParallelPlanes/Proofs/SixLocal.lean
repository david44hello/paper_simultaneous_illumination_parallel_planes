-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SixPatch
public import ParallelPlanes.Proofs.CrossedSides
public import ParallelPlanes.Proofs.MinAffine

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {G H : Set (Euc n)} {L : Set (Space n)}

theorem six_local (hne : H.Nonempty) (h : InSquare (convexHull ℝ H) L)
    (hc : Crossed H L) (hg : IsCompact G) (hin : Inward (convexHull ℝ H) G) :
    minLights L (aboveSet L G) ≤ 6 := by
  obtain ⟨hs,hi,hcross⟩ := crossed_sides hne hc
  rcases hcross with h1 | h2
  · exact six_patch h hs h1 (fun p hp =>
      ⟨hi p hp (0,0) (by simp [corners]), hi p hp (1,1) (by simp [corners])⟩) hg hin
  · have hflip : flipSpace n '' aboveSet L G = aboveSet (flipSpace n '' L) G := by
      ext x
      constructor
      · rintro ⟨y,⟨hy,hyG⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩, hyG⟩
      · rintro ⟨⟨y,hy,rfl⟩,hyG⟩
        exact ⟨y,⟨hy,hyG⟩,rfl⟩
    rw [← cost_affine (flipSpace n) L (aboveSet L G), hflip]
    apply six_patch (flip_inSquare h) (flip_hitsSides hs) (flip_crosses h2) _ hg hin
    intro p hp
    constructor
    · exact flip_incident (hi p hp _ (by simp [flipY, corners]))
    · exact flip_incident (hi p hp _ (by simp [flipY, corners]))

end ParallelPlanes
