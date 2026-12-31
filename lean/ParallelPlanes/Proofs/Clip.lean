-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.UniversalSum

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private lemma clipped_square_convex : Convex ℝ square := by
  have hI : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  exact hI.prod hI

private lemma crossed_interior_lift {n : ℕ} {H : Set (Euc n)} {K : Set (Space n)}
    (hK : Convex ℝ K) (hc : Crossed H K) (p : Euc n) (hp : p ∈ H) :
    ∃ z ∈ interior square, (p,z) ∈ K := by
  obtain ⟨_, ⟨a, ha, hhor⟩, ⟨b, hb, hver⟩⟩ := hc p hp
  have hhalf : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num [mem_Icc]
  have hx : (p, ((1/2 : ℝ), a)) ∈ K := hhor _ hhalf
  have hy : (p, (b, (1/2 : ℝ))) ∈ K := hver _ hhalf
  have hsum : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hm := hK hx hy hhalf.1 hhalf.1 hsum
  let z : Z := (1/2 : ℝ) • ((1/2 : ℝ), a) + (1/2 : ℝ) • (b, (1/2 : ℝ))
  change ((1/2 : ℝ) • p + (1/2 : ℝ) • p, z) ∈ K at hm
  rw [← add_smul, hsum, one_smul] at hm
  refine ⟨z, ?_, hm⟩
  have hI : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx' => ⟨hx'.1.le, hx'.2.le⟩
  have hsub : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆ square :=
    fun _ hx' => ⟨hI hx'.1, hI hx'.2⟩
  apply interior_maximal hsub (isOpen_Ioo.prod isOpen_Ioo)
  change (1/2 * (1/2) + 1/2 * b : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
    (1/2 * a + 1/2 * (1/2) : ℝ) ∈ Ioo (0 : ℝ) 1
  simp only [mem_Ioo]
  constructor
  · constructor <;> linarith [hb.1, hb.2]
  · constructor <;> linarith [ha.1, ha.2]

private lemma clipped_hull_lift {n : ℕ} {H : Set (Euc n)} {K : Set (Space n)}
    (hK : Convex ℝ K) (hc : Crossed H K) :
    ∀ p ∈ convexHull ℝ H, ∃ z ∈ interior square, (p,z) ∈ K := by
  let S : Set (Euc n) := {p | ∃ z ∈ interior square, (p,z) ∈ K}
  have hS : Convex ℝ S := by
    rintro p ⟨z, hz, hpz⟩ q ⟨w, hw, hqw⟩ a b ha hb hab
    exact ⟨a • z + b • w, clipped_square_convex.interior hz hw ha hb hab,
      hK hpz hqw ha hb hab⟩
  have hsub : H ⊆ S := by
    intro p hp
    exact crossed_interior_lift hK hc p hp
  intro p hp
  exact convexHull_min hsub hS hp

private lemma clipped_interior_nonempty {n : ℕ} {H : Set (Euc n)} {K : Set (Space n)}
    (hK : IsConvexBody K) (hd : (interior (convexHull ℝ H)).Nonempty)
    (hc : Crossed H K) :
    (interior (K ∩ (convexHull ℝ H ×ˢ square))).Nonempty := by
  let F := convexHull ℝ H
  obtain ⟨p, hp⟩ := hd
  obtain ⟨z, hz, hpz⟩ := clipped_hull_lift hK.convex hc p (interior_subset hp)
  have hsub : interior F ×ˢ interior square ⊆ F ×ˢ square :=
    fun _ hx => ⟨interior_subset hx.1, interior_subset hx.2⟩
  have hmem : (p,z) ∈ interior (F ×ˢ square) :=
    interior_maximal hsub (isOpen_interior.prod isOpen_interior) ⟨hp, hz⟩
  have hcl : (p,z) ∈ closure (interior K) := by
    rw [hK.closure_interior_eq]
    exact hpz
  obtain ⟨x, hx₁, hx₂⟩ :=
    mem_closure_iff.mp hcl (interior (F ×ˢ square)) isOpen_interior hmem
  refine ⟨x, ?_⟩
  change x ∈ interior (K ∩ (F ×ˢ square))
  rw [interior_inter]
  constructor <;> assumption

theorem clipped_body {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K) :
    let F := convexHull ℝ H
    let L := K ∩ (F ×ˢ square)
    InSquare F L ∧ ∀ p ∈ H, slice L p = slice K p := by
  let F := convexHull ℝ H
  let L := K ∩ (F ×ˢ square)
  change InSquare F L ∧ ∀ p ∈ H, slice L p = slice K p
  have hK : IsConvexBody K := h.2.1
  have hF : IsConvexBody F := by
    exact ⟨convex_convexHull ℝ H, compact_convex_hull hH, hd⟩
  have hL : IsConvexBody L := by
    refine ⟨hK.convex.inter (hF.convex.prod clipped_square_convex), ?_,
      clipped_interior_nonempty hK hd hc⟩
    have hclosed : IsClosed square := isClosed_Icc.prod isClosed_Icc
    exact hK.isCompact.of_isClosed_subset
      (hK.isClosed.inter (hF.isClosed.prod hclosed)) (fun _ hx => hx.1)
  have hproj : Prod.fst '' L = F := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2.1
    · intro p hp
      obtain ⟨z, hz, hpz⟩ := clipped_hull_lift hK.convex hc p hp
      exact ⟨(p,z), ⟨hpz, hp, interior_subset hz⟩, rfl⟩
  refine ⟨⟨⟨hF, hL, hproj⟩, fun _ hx => hx.2⟩, ?_⟩
  intro p hp
  apply Subset.antisymm
  · intro z hz
    exact hz.1
  · intro z hz
    exact ⟨hz, subset_convexHull ℝ H hp, (hc p hp).1 hz⟩

end ParallelPlanes
