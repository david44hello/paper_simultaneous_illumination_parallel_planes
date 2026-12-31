-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {K : Set (Space n)} {U : Finset (Space n)}

theorem compact_unlit (hk : IsCompact K) : IsCompact (unlit K U) := by
  have hop : IsOpen {x : Space n | ∃ u ∈ U, Illuminates K u x} := by
    have heq : {x : Space n | ∃ u ∈ U, Illuminates K u x} =
        ⋃ u ∈ U, {x : Space n | Illuminates K u x} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iUnion fun u =>
      isOpen_iUnion fun _ => isOpen_illuminated_points K u
  exact hk.inter_right hop.isClosed_compl

theorem free_of_unlit_at {B : Set (Euc n)} (h : InSquare B K)
    {x : Space n} (hU : ∀ y : Space n, y.1 = x.1 → y ∈ K →
      y.2 = (0,1) ∨ y.2 = (1,0) → ∃ u ∈ U, Illuminates K u y)
    (hx : x ∈ unlit K U) : freePoint (slice K x.1) x.2 := by
  rcases x with ⟨p, a, b⟩
  change (p,a,b) ∈ K ∧ ¬ ∃ u ∈ U, Illuminates K u (p,a,b) at hx
  have h01 : (a,b) ≠ (0,1) := by
    intro he
    exact hx.2 (hU (p,a,b) rfl hx.1 (Or.inl he))
  have h10 : (a,b) ≠ (1,0) := by
    intro he
    exact hx.2 (hU (p,a,b) rfl hx.1 (Or.inr he))
  refine ⟨h01, h10, ?_⟩
  intro hab hc
  change a + b = 1 at hab
  have ha : 0 ≤ a := (h.2 hx.1).2.1.1
  have hb : 0 ≤ b := (h.2 hx.1).2.2.1
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb
    intro he
    apply h10
    exact Prod.ext (show a = 1 by linarith) he.symm
  obtain ⟨u, hu, hl⟩ := hU (p,0,1) rfl hc.1 (.inl rfl)
  let w : Fin 2 → ℝ := ![b, a]
  let z : Fin 2 → Space n := ![(p,0,1), (p,1,0)]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i
    · exact hb
    · exact ha
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_two]
    change b + a = 1
    exact (add_comm b a).trans hab
  have hz : ∀ i, z i ∈ K := by
    intro i
    fin_cases i
    · exact hc.1
    · exact hc.2
  have hcomb : (∑ i, w i • z i) = (p,a,b) := by
    rw [Fin.sum_univ_two]
    apply Prod.ext
    · change b • p + a • p = p
      rw [← add_smul, add_comm b a, hab, one_smul]
    · apply Prod.ext
      · change b * 0 + a * 1 = a
        simp
      · change b * 1 + a * 0 = b
        simp
  have hlight := illuminates_convexComb h.1.2.1.convex
    (w := w) (z := z) hw hsum hz (i₀ := 0) hbpos hl
  rw [hcomb] at hlight
  exact hx.2 ⟨u, hu, hlight⟩

theorem free_of_unlit {B : Set (Euc n)} (h : InSquare B K)
    (hU : IlluminatesSet K U {x ∈ K | x.2 = (0,1) ∨ x.2 = (1,0)})
    {x : Space n} (hx : x ∈ unlit K U) : freePoint (slice K x.1) x.2 :=
  free_of_unlit_at h (fun y _ hy he => hU y ⟨hy,he⟩) hx

end ParallelPlanes
