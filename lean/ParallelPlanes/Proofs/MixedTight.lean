-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MixedBound

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {c d : Z}

theorem tight_diagonals (h : InSquare B K) (hs : HitsSides B K)
    (hi : AllIncident B K) (hn : ¬ IsParallelotope B) (hg : 16 ≤ illuminationNumber K) :
    TightDiagonal B K (0,1) (1,0) ∧ TightDiagonal B K (0,0) (1,1) := by
  obtain ⟨h4,hiff,_⟩ := levi_planar_illumination h.1.1
  have hb : illuminationNumber B ≤ 3 := by have := hiff.not.mpr hn; omega
  obtain ⟨h1,h2⟩ := diagonal (by decide) h hs
  have f (hc : Crosses K (fun z => z.1 + z.2 - 1)) := tight_diagonal h hb
    (hg.trans (h1 hc (fun p hp => ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)))
  have g (hc : Crosses K (fun z => z.1-z.2)) := tight_diagonal h hb
    (hg.trans (h2 hc (fun p hp => ⟨hi p hp _ (by simp [corners]),hi p hp _ (by simp [corners])⟩)))
  rcases one_crossing h hs with hc|hc
  · obtain ⟨p,hp⟩ := (f hc).1
    obtain ⟨q,hq⟩ := (f hc).2.1
    exact ⟨f hc,g ⟨⟨(p,0,1),hp,by norm_num⟩,⟨(q,1,0),hq,by norm_num⟩⟩⟩
  obtain ⟨p,hp⟩ := (g hc).1
  obtain ⟨q,hq⟩ := (g hc).2.1
  exact ⟨f ⟨⟨(p,0,0),hp,by norm_num⟩,⟨(q,1,1),hq,by norm_num⟩⟩,g hc⟩

theorem tight_marks (h : InSquare B K) (hs : HitsSides B K)
    (hi : AllIncident B K) (hn : ¬ IsParallelotope B) (hg : 16 ≤ illuminationNumber K) :
    (∀ c ∈ corners, (locus K c).Nonempty) ∧
      ((LargeMark B K (0,1) ↔ LargeMark B K (1,0)) ∧
       (LargeMark B K (0,0) ↔ LargeMark B K (1,1)) ∨
       ∃ k, 3 ≤ k ∧ Odd k ∧ Paired B k) := by
  obtain ⟨hd,he⟩ := tight_diagonals h hs hi hn hg
  constructor
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact he.1
    · exact hd.1
    · exact hd.2.1
    exact he.2.1
  by_cases hp : ∃ k, 3 ≤ k ∧ Odd k ∧ Paired B k
  · exact .inr hp
  have un (z : Z) (hl : LargeMark B K z) (ho : HardOutside B K z) : False := by
    obtain ⟨R,hr⟩ := mark_pair h ho hl
    obtain ⟨k,hk,hk'⟩ := hr.paired
    obtain ⟨a,v,hv⟩ := make_chain h.1.1 hk' hk
    have hh := (hv.hard_parity hr (core_locus h _).1).1
    obtain ⟨_,he'⟩ := id hh
    exact hp ⟨k,by omega,hh,hk'⟩
  have eq {c d : Z} (ht : TightDiagonal B K c d) : LargeMark B K c ↔ LargeMark B K d := by
    rcases ht.2.2.1 with h'|h'
    · exact iff_of_true h'.1 h'.2
    exact iff_of_false (fun h1 => un _ h1 h'.1) (fun h2 => un _ h2 h'.2)
  exact .inl ⟨eq hd,eq he⟩

end ParallelPlanes
