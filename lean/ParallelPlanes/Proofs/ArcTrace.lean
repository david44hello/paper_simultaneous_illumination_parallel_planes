-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SampleHits
public import ParallelPlanes.Proofs.Between
public import ParallelPlanes.Proofs.CenterArcs
public import ParallelPlanes.Proofs.CommonAxis
public import ParallelPlanes.Proofs.AxisMiss
public import ParallelPlanes.Proofs.WalkPack

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {t : ℕ} {C : Family t}

theorem make_sample (hc : Bodies C) (D : Finset ℝ) :
    ∃ A B : Boundary C → ℝ, Sample D A B := by
  obtain ⟨E,hE⟩ := finite_angles hc
  have hp (x : Boundary C) (q : ℝ) (m : ℤ) : Lit x (q + m * 360) ↔ Lit x q := by
    simp only [Lit, angle_periodic]
  have hbet (x : Boundary C) (a b : ℝ) (ha : Lit x a) (hb : Lit x b) (hd : b-a ≤ 180) :
      ∀ q ∈ Icc a b, Lit x q :=
    arc_between (hc _) x.property ha hb hd
  obtain ⟨A,B,ha,hb,hab,hl,hr⟩ := centered_arcs Lit hp hbet (D ∪ E) (by
    intro x
    obtain ⟨q,hq,hl⟩ := hE x
    exact ⟨q,Finset.mem_union_right _ hq,hl⟩)
  exact ⟨A,B,ha,hb,hab,hl,fun x q hq => hr x q (Finset.mem_union_left _ hq)⟩

theorem trace_misses {D : Finset ℝ} {A B : Boundary C → ℝ}
    (hs : Sample D A B) {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    Missed A B u v = AxisMiss C u v := by
  ext x
  have he (q : ℝ) (hq : q ∈ D) : Inside (A x) (B x) q ↔ Lit x q :=
    ⟨hs.2.2.2.1 x q, hs.2.2.2.2 x q hq⟩
  exact and_congr (not_congr (he u hu)) (not_congr (he v hv))

theorem trace_packing (ht : 1 ≤ t) (hc : Bodies C) {k : ℕ} (hk : t+2 ≤ k)
    (hbig : k < simultaneous C) (D : Finset ℝ) :
    ∃ S : Finset (Boundary C), S.card = k+1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬∃ q ∈ D, Lit x q ∧ Lit y q := by
  obtain ⟨g,a,b,hg,he⟩ := common_axis ht hc
  obtain ⟨u,v,hf,hcard,h0⟩ := missed_extrema hc g a b hg he
  obtain ⟨z,_⟩ := h0 ⟨0,ht⟩
  haveI : Nonempty (Boundary C) := ⟨z⟩
  let D' := insert u (insert v D)
  obtain ⟨A,B,hs⟩ := make_sample hc D'
  have heq := trace_misses hs (u := u) (v := v) (by simp [D']) (by simp [D'])
  have hf' : (Missed A B u v).Finite := heq.symm ▸ hf
  have hk' : (Missed A B u v).ncard + 4 ≤ 2*k := by rw [heq]; omega
  obtain ⟨S,hs',hd⟩ := walk_packing hs.1 hs.2.1 hs.2.2.1 hf' hk'
    (fun hh => hbig.not_ge (sample_hits hs hh))
  refine ⟨S,hs',?_⟩
  rintro x hx y hy hne ⟨q,hq,hxq,hyq⟩
  have hq' : q ∈ D' := by simp [D',hq]
  exact hd x hx y hy hne ⟨q,hs.2.2.2.2 x q hq' hxq,hs.2.2.2.2 y q hq' hyq⟩

end ParallelPlanes
