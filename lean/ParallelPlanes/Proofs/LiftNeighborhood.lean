-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Sections

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {a : Euc (n+2)} {p : Euc n}

theorem lift_neighborhood (ι : Plane ≃ₗᵢ[ℝ] LinearMap.ker P) (hk : IsConvexBody K)
    {w : Euc (n+2)} (hw : P w ≠ 0)
    (hinterior : ∀ y ∈ interior (localPlane ι K a), Illuminates K w (planePoint ι a y))
    {z d : Plane} (hd : Illuminates (localPlane ι K a) d z) :
    ∃ (U : Set Plane) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
      ∀ y ∈ U, ∀ t : ℝ, 0 < t → t < r →
        Illuminates K (intoKer ι d + t • w) (planePoint ι a y) := by
  obtain ⟨_, s, hs, hz⟩ := hd
  obtain ⟨_, r, hr, hzr⟩ := hinterior _ hz
  let f : Plane → Plane := fun y => y + s • d
  let g : Plane → Euc (n+2) := fun y => planePoint ι a (f y) + r • w
  have hf : Continuous f := continuous_id.add continuous_const
  have hι : Continuous (fun y : Plane => (ι (f y) : Euc (n+2))) :=
    continuous_subtype_val.comp (ι.continuous.comp hf)
  have hg : Continuous g := by
    unfold g planePoint
    exact (continuous_const.add hι).add continuous_const
  refine ⟨(f ⁻¹' interior (localPlane ι K a)) ∩ (g ⁻¹' interior K), r / s,
    (isOpen_interior.preimage hf).inter (isOpen_interior.preimage hg),
    ⟨hz, hzr⟩, div_pos hr hs, ?_⟩
  intro y hy t ht htr
  have hy₁ : y + s • d ∈ interior (localPlane ι K a) := hy.1
  have hy₂ : planePoint ι a (y + s • d) + r • w ∈ interior K := hy.2
  have hyK : y + s • d ∈ localPlane ι K a := interior_subset hy₁
  change planePoint ι a (y + s • d) ∈ K at hyK
  have hst : s * t ≤ r := by
    rw [mul_comm s t]
    exact ((lt_div_iff₀ hs).mp htr).le
  refine ⟨?_, s, hs, ?_⟩
  · intro heq
    have hker : P (intoKer ι d) = 0 := (ι d).property
    have h := congrArg (fun v => P v) heq
    change P (intoKer ι d + t • w) = P 0 at h
    rw [map_add, hker, zero_add, map_smul, map_zero] at h
    exact smul_ne_zero ht.ne' hw h
  · have hstep := Illuminates.mono hk.convex hyK hr hy₂ (mul_pos hs ht) hst
    have hshift : planePoint ι a (y + s • d) =
        planePoint ι a y + s • intoKer ι d := by
      unfold planePoint intoKer
      rw [add_assoc, map_add, map_smul] <;> rfl
    rw [smul_add, smul_smul, ← add_assoc, ← hshift]
    exact hstep

end ParallelPlanes
