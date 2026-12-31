-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.OrbitAxes

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

private theorem repeated_index {n : ℕ} (f : Fin (n+1) → Fin n) :
    ∃ u v, u < v ∧ f u = f v := by
  by_contra! h
  have hinj : Function.Injective f := by
    intro u v he
    rcases lt_trichotomy u v with h'|h'|h'
    · exact (h u v h' he).elim
    · exact h'
    · exact (h v u h' he.symm).elim
  have := Fintype.card_le_of_injective f hinj
  simp at this

/-- Two repeated colors occupy two pairs of windows. If the pairs fit
in one turn, there can be no gap between them. -/
theorem no_gap_between_pairs (hc : Bodies C) (ho : Orbit C k D x z)
    (hm : Mirrored D) (hd : RobustSample C k D)
    {i j a b : ℕ} (hij : i < j) (hja : j+2 < a) (hab : a < b)
    (hbi : b+2 ≤ i+(2*k+1))
    (he : (z i).val.1 = (z j).val.1) (he' : (z a).val.1 = (z b).val.1) :
    False := by
  obtain ⟨f,hf,h⟩ := gap_samples ho hd (a-1)
  have hu := ho.strict.monotone (show j+2 ≤ a-1 by omega)
  have hv := ho.strict.monotone (show a-1+1 ≤ a by omega)
  have hw := ho.strict.monotone hbi
  rw [ho.shift] at hw
  let g : Fin 3 → Fin 2 := fun r => if f r ≤ x i + 180 then 0 else 1
  obtain ⟨u,v,huv,hg⟩ := repeated_index (n := 2) g
  have aux (r s : Fin 3) (hrs : f r < f s) (heq : g r = g s) : False := by
    obtain ⟨hr,hr',_⟩ := h r
    obtain ⟨hs,_,hs'⟩ := h s
    by_cases hle : f s ≤ x i + 180
    · exact axes_obstruction hc ho hm hij (by omega) he (hr.half hm) (hs.half hm)
        (by linarith) (by linarith) (by linarith)
    have hn : ¬ f r ≤ x i + 180 := fun hy => by simp [g,hy,hle] at heq
    exact axes_obstruction hc ho hm hab (by omega) he' hr hs hrs (hs'.trans hv)
      (by linarith)
  rcases lt_or_gt_of_ne (hf.ne huv.ne) with hlt|hlt
  · exact aux u v hlt hg
  exact aux v u hlt hg.symm

theorem orbit_spacing (hc : Bodies C) (ho : Orbit C k D x z)
    (hm : Mirrored D) (hd : RobustSample C k D) {d : ℕ} (hdn : d+t+4 = 2*k+1)
    {i j : ℕ} (hij : i < j) (he : (z i).val.1 = (z j).val.1) :
    i+d ≤ j := by
  by_contra! h
  obtain ⟨u,v,huv,hu⟩ := repeated_index (n := t) (fun r => (z (i+d+2+r.val)).val.1)
  exact no_gap_between_pairs hc ho hm hd hij (a := i+d+2+u.val) (b := i+d+2+v.val)
    (by omega) (by omega) (by omega) he hu

theorem orbit_tight (hc : Bodies C) (ho : Orbit C k D x z)
    (hm : Mirrored D) (hd : RobustSample C k D) {d : ℕ} (hd0 : 0 < d)
    (hsmall : 2*d+4 < 2*k+1) (i : ℕ)
    (he : (z i).val.1 = (z (i+d)).val.1)
    (he' : (z (i+d+2)).val.1 = (z (i+d+2+d)).val.1) : False := by
  have h : (z (i+(2*k+1))).val.1 = (z (i+d+(2*k+1))).val.1 := by
    rw [ho.repeatLabel,ho.repeatLabel,he]
  exact no_gap_between_pairs hc ho hm hd (i := i+d+2) (j := i+d+2+d)
    (a := i+(2*k+1)) (b := i+d+(2*k+1)) (by omega) (by omega) (by omega)
    (by omega) he' h

end ParallelPlanes
