-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {B X : Set E}

theorem compact_list (hB : IsConvexBody B) (hX : IsCompact X) (hs : X ⊆ B) :
    ∃ U : Finset E, U.card = minLights B X ∧
      ∃ G : E → Set E, (∀ u ∈ U, IsCompact (G u) ∧ G u ⊆ X ∧ ∀ p ∈ G u, Illuminates B u p) ∧
        ∀ p ∈ X, ∃ u ∈ U, p ∈ G u := by
  obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hB hs
  have hdir : ∀ x : X, ∃ u ∈ U, Illuminates B u x.val :=
    fun x => hU x.val x.property
  choose v hv hvx using hdir
  have hrad : ∀ x : X, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall x.val r ⊆ {p : E | Illuminates B (v x) p} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_illuminated_points B (v x)) x.val (hvx x)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    intro p hp
    apply hsub
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hp).trans_lt (half_lt_self hε))
  choose r hr hball using hrad
  let O : X → Set E := fun x => Metric.ball x.val (r x)
  have hO : ∀ x : X, IsOpen (O x) := fun _ => Metric.isOpen_ball
  have hcover : X ⊆ ⋃ x : X, O x := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr ⟨p, hp⟩)⟩
  obtain ⟨t, ht⟩ := hX.elim_finite_subcover O hO hcover
  let T (u : E) := t.filter (fun x => v x = u)
  let G (u : E) : Set E :=
    X ∩ ⋃ i : ↥(T u), Metric.closedBall i.val.val (r i.val)
  refine ⟨U, hcard, G, ?_, ?_⟩
  · intro u _
    have hclosed : IsClosed (⋃ i : ↥(T u), Metric.closedBall i.val.val (r i.val)) :=
      isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    refine ⟨hX.of_isClosed_subset (hX.isClosed.inter hclosed) inter_subset_left,
      inter_subset_left, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp.2
    have heq : v i.val = u := (Finset.mem_filter.mp i.property).2
    rw [← heq]
    exact hball i.val hi
  · intro p hp
    obtain ⟨x, hx⟩ := mem_iUnion.mp (ht hp)
    obtain ⟨hxt, hpx⟩ := mem_iUnion.mp hx
    have hxT : x ∈ T (v x) := Finset.mem_filter.mpr ⟨hxt, rfl⟩
    refine ⟨v x, hv x, hp, ?_⟩
    refine mem_iUnion.mpr ⟨⟨x, hxT⟩, ?_⟩
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hpx).le

private lemma body_frontier_nonempty (hB : IsConvexBody B) :
    (frontier B).Nonempty := by
  by_contra h
  have hi : interior B = B := by
    refine Set.Subset.antisymm interior_subset ?_
    intro x hx
    by_contra hxi
    apply h
    rw [hB.frontier_eq_sdiff]
    exact ⟨x, hx, hxi⟩
  have ho : IsOpen B := by
    rw [← hi]
    exact isOpen_interior
  have hc : IsClopen B := by
    constructor <;> first | exact hB.isClosed | exact ho
  have hu : B = univ := hc.eq_univ hB.nonempty
  have hcompact := hB.isCompact
  rw [hu] at hcompact
  obtain ⟨x, _, hx⟩ :=
    hcompact.exists_isMaxOn Set.univ_nonempty continuous_norm.continuousOn
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hyx : ‖y‖ ≤ ‖x‖ := hx (Set.mem_univ y)
  have hdouble : ‖(2 : ℝ) • x‖ ≤ ‖x‖ :=
    hx (Set.mem_univ ((2 : ℝ) • x))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hdouble
  linarith

theorem minLights_body (hB : IsConvexBody B) : minLights B B = illuminationNumber B := by
  unfold illuminationNumber
  apply le_antisymm
  · obtain ⟨U, hcard, hU⟩ := exists_minLights_attained hB hB.frontier_subset
    rw [← hcard]
    apply minLights_le_of_illuminatesSet
    intro x hx
    by_cases hi : x ∈ interior B
    · obtain ⟨y, hy⟩ := body_frontier_nonempty hB
      obtain ⟨u, hu, huy⟩ := hU y hy
      exact ⟨u, hu, illuminates_of_mem_interior huy.1 hi⟩
    · apply hU x
      rw [hB.frontier_eq_sdiff]
      exact ⟨hx, hi⟩
  · exact minLights_mono hB Set.Subset.rfl hB.frontier_subset

theorem outside_le {n : ℕ} [NeZero n] {F H R : Set (Euc n)}
    (hb : IsConvexBody F) (hr : IsCompact R) (hs : R ⊆ F \ H) :
    minLights F R ≤ outsideCost F H ∧ outsideCost F H ≤ illuminationNumber F := by
  let S : Set ℕ := {m | ∃ T ⊆ F \ H, IsCompact T ∧ minLights F T = m}
  have hmem : minLights F R ∈ S := ⟨R, hs, hr, rfl⟩
  have hub : ∀ m ∈ S, m ≤ illuminationNumber F := by
    rintro m ⟨T, hT, _, rfl⟩
    rw [← minLights_body hb]
    apply minLights_mono hb Set.Subset.rfl
    intro x hx
    exact (hT hx).1
  have hbdd : BddAbove S := ⟨illuminationNumber F, fun _ hm => hub _ hm⟩
  change minLights F R ≤ sSup S ∧ sSup S ≤ illuminationNumber F
  exact ⟨le_csSup hbdd hmem, csSup_le ⟨_, hmem⟩ hub⟩

end ParallelPlanes
