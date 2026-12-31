-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.GapSamples
public import ParallelPlanes.Proofs.AxisMinimum
public import ParallelPlanes.Proofs.AxisUnique

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t k : ℕ} {C : Family t} {D : Finset ℝ} {x : ℕ → ℝ} {z : ℕ → Boundary C}

private theorem Sampled.opposite {p : ℝ} (hp : Sampled D p) (hm : Mirrored D) :
    Sampled D (p+180) := by
  obtain ⟨d,hd,m,rfl⟩ := hp
  obtain ⟨e,he,n,hn⟩ := hm d hd
  refine ⟨e,he,n+m,?_⟩
  push_cast
  linarith

private theorem no_axis_light (ho : Orbit C k D x z) {i : ℕ} {p : ℝ}
    (hp : Sampled D p) (hl : p ≤ x i) (hr : x (i+2) < p+360) :
    ¬ Lit (z i) p := by
  intro h
  obtain ⟨m,hm,hm'⟩ := ho.inside i p ⟨hp,h⟩
  have hp' : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hp'
    exact_mod_cast (show 1 ≤ m by omega)
  linarith

private theorem orbit_axis_min (hc : Bodies C) (ho : Orbit C k D x z)
    (hm : Mirrored D) {i : ℕ} {p : ℝ} (hp : Sampled D p)
    (hl : p ≤ x i) (hr : x (i+2) < p+180) :
    ∀ y ∈ C (z i).val.1, leftForm p (z i).val.2 ≤ leftForm p y := by
  obtain ⟨q,hq,hq',h⟩ := ho.nonempty i
  refine axis_minimum (hc _) (z i).property (hl.trans_lt hq) (hq'.trans_lt hr) h
    (no_axis_light ho hp hl (by linarith)) ?_
  intro he
  obtain ⟨m,h1,h2⟩ := ho.inside i _ ⟨hp.opposite hm,he⟩
  have hm' : (m : ℝ) < 0 := by linarith
  have hm1 : (m : ℝ) ≤ -1 := by
    have : m < (0 : ℤ) := by exact_mod_cast hm'
    exact_mod_cast (show m ≤ -1 by omega)
  linarith

/-- A common body cannot supply different boundary points behind the same
two unlit axes if each point receives light on the same side of both axes. -/
theorem axes_obstruction (hc : Bodies C) (ho : Orbit C k D x z) (hm : Mirrored D)
    {i j : ℕ} (hij : i < j) (hj : j < i+(2*k+1))
    (he : (z i).val.1 = (z j).val.1)
    {p q : ℝ} (hp : Sampled D p) (hq : Sampled D q) (hpq : p < q)
    (hl : q ≤ x i) (hr : x (j+2) < p+180) : False := by
  have hi' := ho.strict.monotone (by omega : i+2 ≤ j+2)
  have hj' := ho.strict.monotone hij.le
  have h' := ho.strict (by omega : i < j+2)
  have heq (a : ℝ) (ha : Sampled D a) (hpa : p ≤ a) (haq : a ≤ q) :
      leftForm a (z i).val.2 = leftForm a (z j).val.2 := by
    have hi := orbit_axis_min hc ho hm ha (haq.trans hl) (by linarith)
    have hjm := orbit_axis_min hc ho hm ha ((haq.trans hl).trans hj') (by linarith)
    exact le_antisymm (hi _ (by rw [he]; exact (hc _).frontier_subset (z j).property))
      (hjm _ (by rw [← he]; exact (hc _).frontier_subset (z i).property))
  exact ho.distinct i j hij hj (Subtype.ext (Prod.ext he
    (axis_unique hpq (by linarith) (heq p hp le_rfl hpq.le) (heq q hq hpq.le le_rfl))))

end ParallelPlanes
