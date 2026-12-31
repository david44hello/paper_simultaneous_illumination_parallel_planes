-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SpikeBody

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t n : ℕ} {C : Family t} {a b : Fin n → ℝ}

def TraceAt (A : Set Plane) (x : Plane) (p q : ℝ) :=
  ∀ θ, Illuminates A (unitVecDeg θ) x ↔ OpenArc p q θ

structure Traces (C : Family t) (a b : Fin n → ℝ) : Prop where
  bodies : Bodies C
  corners : ∀ i, ∃ j, ∃ x ∈ frontier (C j), TraceAt (C j) x (a i) (b i)
  remaining : ∀ j, ∀ x ∈ frontier (C j),
    (∃ i, TraceAt (C j) x (a i) (b i)) ∨
    (∃ r : ℝ, ∀ θ, OpenArc r (r+180) θ → Illuminates (C j) (unitVecDeg θ) x)

def ArcColors (a b : Fin n → ℝ) (c : Fin n → Fin t) :=
  (∀ i, a i < b i ∧ b i < a i + 180) ∧
    ∀ i j, i ≠ j → c i = c j →
      ∀ m : ℤ, a i ≤ b j + m * 360 - 180 ∨ a j + m * 360 ≤ b i - 180

theorem smooth_semicircle {S : Set Plane} (hs : S.Finite) {x : Plane}
    (hx : x ∈ frontier (spiked S)) (hn : x ∉ S) :
    ∃ r : ℝ, ∀ θ, OpenArc r (r+180) θ → Illuminates (spiked S) (unitVecDeg θ) x := by
  have hbody := spiked_body hs
  by_cases hu : ∃ u, PlanarUnitSupport (spiked S) x u
  · obtain ⟨u,hu⟩ := hu
    obtain ⟨p,_,hp⟩ := exists_angle_unitVecDeg hu.1
    refine ⟨p+90,?_⟩
    intro θ hθ
    rw [unit_test hbody hx]
    intro v hv
    rw [← smooth_spike (hbody.frontier_subset hx) hn hu hv,hp]
    exact (arc_dual (by linarith) le_rfl).mp hθ p ⟨by linarith,by linarith⟩
  · exact ⟨0,fun θ _ => (unit_test hbody hx).mpr fun v hv => (hu ⟨v,hv⟩).elim⟩

theorem realize_arcs {c : Fin n → Fin t} (h : ArcColors a b c) : ∃ C, Traces (t := t) C a b := by
  let J (j : Fin t) := {i : Fin n // c i = j}
  let A (j : Fin t) (i : J j) := a i.val
  let B (j : Fin t) (i : J j) := b i.val
  have hs (j) : SeparatedArcs (A j) (B j) := by
    refine ⟨fun i => h.1 i.val,?_⟩
    intro x y hne m
    exact h.2 x.val y.val (fun he => hne (Subtype.ext he)) (x.property.trans y.property.symm) m
  let C : Family t := fun j => spikeBody (A j) (B j)
  refine ⟨C,fun j => spike_body _ _,?_,?_⟩
  · intro i
    obtain ⟨hf,ht⟩ := spike_vertex (hs (c i)) (⟨i,rfl⟩ : J (c i))
    exact ⟨_,_,hf,ht⟩
  intro j x hx
  by_cases hmem : x ∈ range (fun i => spike (A j i) (B j i))
  · obtain ⟨i,rfl⟩ := hmem
    exact .inl ⟨i.val,(spike_vertex (hs j) i).2⟩
  exact .inr (smooth_semicircle (finite_range _) hx hmem)

end ParallelPlanes
