-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.HardDiagonal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

theorem HardDiagonal.pair (h : InSquare B K) (hd : HardDiagonal B K c d) :
    ∃ z, (z = c ∨ z = d) ∧ ∃ R, HardPair B (locus K z) R := by
  rcases hd.large with hc|hd'
  · exact ⟨c,.inl rfl,mark_pair h hd.outsideFirst hc⟩
  exact ⟨d,.inr rfl,mark_pair h hd.outsideSecond hd'⟩

theorem HardDiagonal.all_outside (h1 : HardDiagonal B K (0,1) (1,0))
    (h2 : HardDiagonal B K (0,0) (1,1)) : ∀ c ∈ corners, HardOutside B K c := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact h2.outsideFirst
  · exact h1.outsideFirst
  · exact h1.outsideSecond
  exact h2.outsideSecond

theorem FanChain.no_neighbors {k : ℕ} {a : ℕ → ℝ} {v : ℕ → Plane} (hf : FanChain B k a v)
    (h : InSquare B K) (ho : HardOutside B K c) (i : ℕ) (hi : v i ∈ locus K c) :
    v (i+1) ∉ locus K c := by
  intro hj
  obtain ⟨R,hr,hd⟩ := ho
  have hmiss : Disjoint R (sideAt B (a (i+1))) := Set.disjoint_left.mpr (fun x hx hx' =>
    Set.disjoint_left.mp hd ((core_locus h c).1.segment_subset hi hj (hf.side_segment i hx')) hx)
  obtain ⟨x,hx⟩ := fixed_opposite hf.body hr hmiss
  have hn := hf.side (i+1+k)
  rw [hf.shift] at hn
  change (sideAt B (a (i+1)+180)).Nontrivial at hn
  rw [hx.self_of_nhds] at hn
  exact Set.subsingleton_singleton.not_nontrivial hn

theorem FanChain.no_opposites {k : ℕ} {a : ℕ → ℝ} {v : ℕ → Plane} (hf : FanChain B k a v)
    (ho : HardOutside B K c) (i : ℕ) (hi : v i ∈ locus K c) : v (i+k) ∉ locus K c := by
  intro hj
  obtain ⟨R,hr,hd⟩ := ho
  rcases hf.hard_column hr i with h|h
  · exact Set.disjoint_left.mp hd hi h
  exact Set.disjoint_left.mp hd hj h

/-- Reduction for Theorem 1.7. Over a base other than a parallelogram,
the only possible obstruction is an odd number of opposite edge pairs
with the stated incidence patterns. -/
theorem nonisolated_reduction (h : InSquare B K) (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c)
    (hn : ¬ IsParallelotope B) (hg : 16 < illuminationNumber K) :
    ∃ (k : ℕ) (a : ℕ → ℝ) (v : ℕ → Plane), 3 ≤ k ∧ Odd k ∧ Paired B k ∧ FanChain B k a v ∧
      (LargeMark B K (0,1) ∨ LargeMark B K (1,0)) ∧
      (LargeMark B K (0,0) ∨ LargeMark B K (1,1)) ∧
      ∀ c ∈ corners,
        (∀ i, v i ∈ locus K c → v (i+1) ∉ locus K c ∧ v (i+k) ∉ locus K c) ∧
        (LargeMark B K c → ∀ i, (v i ∈ locus K c ↔ (Even i ↔ v 0 ∈ locus K c))) := by
  obtain ⟨h1,h2⟩ := hard_diagonals h hs hi hn hg
  obtain ⟨c,_,R,hr⟩ := h1.pair h
  obtain ⟨k,hk,hp⟩ := hr.paired
  obtain ⟨a,v,hv⟩ := make_chain h.1.1 hp hk
  have hodd := (hv.hard_parity hr (core_locus h c).1).1
  refine ⟨k,a,v,?_,hodd,hp,hv,h1.large,h2.large,?_⟩
  · obtain ⟨_,he⟩ := hodd
    omega
  intro z hz
  have ho := h1.all_outside h2 z hz
  refine ⟨fun i h' => ⟨hv.no_neighbors h ho i h',hv.no_opposites ho i h'⟩,?_⟩
  intro hl
  obtain ⟨S,hs⟩ := mark_pair h ho hl
  exact (hv.hard_parity hs (core_locus h z).1).2

end ParallelPlanes
