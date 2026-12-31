-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.SixLocal
public import ParallelPlanes.Proofs.UniversalSum
public import ParallelPlanes.Proofs.Clip
public import ParallelPlanes.Proofs.ExtremeProduct

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B G H : Set (Euc n)} {K : Set (Space n)}

/-- Theorem 3.4(a). Restrict to the base hull times the square.
This preserves the target fibers and only shrinks the illuminated body. -/
theorem universal_six (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K)
    (hgh : G ⊆ H) (hg : IsCompact G) (hin : Inward (convexHull ℝ H) G) :
    minLights K (aboveSet K G) ≤ 6 := by
  have hne : H.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hd
    simpa using hd
  let L := K ∩ (convexHull ℝ H ×ˢ square)
  obtain ⟨hl,he⟩ := clipped_body h hH hs hd hc
  have hcl : Crossed H L := by
    intro p hp
    rw [he p hp]
    exact hc p hp
  have heq : aboveSet K G = aboveSet L G := by
    ext x
    change x ∈ K ∧ x.1 ∈ G ↔ x ∈ L ∧ x.1 ∈ G
    constructor
    · rintro ⟨hx,hg'⟩
      refine ⟨show x.2 ∈ slice L x.1 from ?_,hg'⟩
      rw [he _ (hgh hg')]
      exact hx
    · exact fun hx => ⟨hx.1.1,hx.2⟩
  rw [heq]
  exact (cost_inclusion hl.1.2.1 (show L ⊆ K from inter_subset_left)
    (show aboveSet L G ⊆ L from inter_subset_left)).trans (six_local hne hl hcl hg hin)

/-- Theorem 3.4(b), including the case where the compact set contains
the projections of all extreme points. -/
theorem universal_all (hn : 1 ≤ n) (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K) :
    minLights K (aboveSet K H) ≤ 6 * illuminationNumber (convexHull ℝ H) ∧
    (Prod.fst '' K.extremePoints ℝ ⊆ H →
       convexHull ℝ H = B ∧ illuminationNumber K ≤ 6 * illuminationNumber B) := by
  have : NeZero n := ⟨by omega⟩
  have hu := universal_sum h.2.1 hH hd (fun _ hg => universal_six h hH hs hd hc hg)
  refine ⟨hu, fun he => ?_⟩
  obtain ⟨heq,hb⟩ := extreme_product h hH hs he
  rw [heq] at hu
  exact ⟨heq, hb.trans hu⟩

end ParallelPlanes
