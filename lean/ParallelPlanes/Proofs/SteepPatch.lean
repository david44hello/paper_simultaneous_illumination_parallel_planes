-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Perturb

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

private theorem compact_patches {E : Type} [MetricSpace E] {X : Set E} (hX : IsCompact X)
    (U : Finset E) (W : E → Set E) (ho : ∀ u ∈ U, IsOpen (W u))
    (hh : ∀ x ∈ X, ∃ u ∈ U, x ∈ W u) :
    ∃ G : E → Set E, (∀ u ∈ U, IsCompact (G u) ∧ G u ⊆ X ∧ G u ⊆ W u) ∧
        ∀ p ∈ X, ∃ u ∈ U, p ∈ G u := by
  have hdir : ∀ x : X, ∃ u ∈ U, x.val ∈ W u :=
    fun x => hh x.val x.property
  choose v hv hvx using hdir
  have hrad : ∀ x : X, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall x.val r ⊆ {p : E | p ∈ W (v x)} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp (ho _ (hv x)) x.val (hvx x)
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
  refine ⟨G, ?_, ?_⟩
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

variable {n : ℕ} {K X : Set (Space n)} {w d : Space n}

def VerticalRoom (K : Set (Space n)) (d x : Space n) :=
  ∃ s : ℝ, s ≠ 0 ∧ x + s • d ∈ K

def HorizontalInward (K : Set (Space n)) (d w x : Space n) :=
  ∀ f, UnitSupport K x f → f d = 0 → f w < 0

theorem open_inward (hk : IsConvexBody K) (d w : Space n) :
    IsOpen {x | HorizontalInward K d w x} := by
  let T := {a : Flag n | UnitSupport K a.1 a.2} ∩
    {a | a.2 d = 0} ∩ {a | 0 ≤ a.2 w}
  have heval (v : Space n) : Continuous (fun a : Flag n => a.2 v) :=
    continuous_snd.clm_apply continuous_const
  have hT : IsCompact T := ((compact_support hk.isCompact).inter_right
    (isClosed_eq (heval d) continuous_const)).inter_right (isClosed_le continuous_const (heval w))
  have he : {x | HorizontalInward K d w x} = (Prod.fst '' T)ᶜ := by
    ext x
    change HorizontalInward K d w x ↔ _
    constructor
    · rintro h ⟨⟨y,f⟩,⟨⟨hf,hd⟩,hw⟩,rfl⟩
      exact hw.not_gt (h f hf hd)
    intro h f hf hd
    exact lt_of_not_ge (fun hw => h ⟨(x,f),⟨⟨hf,hd⟩,hw⟩,rfl⟩)
  rw [he]
  exact (hT.image continuous_fst).isClosed.isOpen_compl

private theorem steep_one (hk : IsConvexBody K) (hc : IsCompact X)
    (hsub : X ⊆ K) (hc' : X ⊆ {x | HorizontalInward K d w x}) (hn : ∀ t : ℝ, 0 < t → d + t • w ≠ 0) :
    ∃ v, ∀ x ∈ X, (∃ t : ℝ, 0 < t ∧ x+t • d ∈ K) → Illuminates K v x := by
  let T := {a : Flag n | UnitSupport K a.1 a.2} ∩ {a | a.1 ∈ X} ∩ {a | a.2 d ≤ 0}
  have ht : IsCompact T := ((compact_support hk.isCompact).inter_right
    (hc.isClosed.preimage continuous_fst)).inter_right
      (isClosed_le (continuous_snd.clm_apply continuous_const) continuous_const)
  obtain ⟨t,ht',hv⟩ := compact_perturb ht d w (by
    rintro ⟨x,f⟩ ⟨⟨hf,hx⟩,hd⟩
    exact ⟨hd,hc' hx f hf⟩)
  refine ⟨d+t • w,?_⟩
  rintro x hx ⟨s,hs,hs'⟩
  apply of_unit_support hk (hsub hx) (hn t ht')
  intro f hf
  have hh := hf.2.2 _ hs'
  rw [map_add,map_smul,smul_eq_mul] at hh
  exact hv (x,f) ⟨⟨hf,hx⟩,le_of_not_gt (fun h => by linarith [mul_pos hs h])⟩

theorem steep_cover (hk : IsConvexBody K) (hc : IsCompact X) (hx : X ⊆ K)
    (hd : ∀ x ∈ X, VerticalRoom K d x) {U : Finset (Space n)}
    (hh : ∀ x ∈ X, ∃ w ∈ U, HorizontalInward K d w x)
    (hn : ∀ w ∈ U, ∀ t : ℝ, 0 < t → d + t • w ≠ 0 ∧ -d + t • w ≠ 0) :
    ∃ V : Finset (Space n), V.card ≤ 2*U.card ∧ IlluminatesSet K V X := by
  obtain ⟨G,hG,hcover⟩ := compact_patches hc U (fun w => {x | HorizontalInward K d w x})
    (fun w _ => open_inward hk d w) hh
  have aux (w : U) : ∃ a b, ∀ x ∈ G w, Illuminates K a x ∨ Illuminates K b x := by
    obtain ⟨hc',hs,hi⟩ := hG w w.2
    obtain ⟨a,ha⟩ := steep_one hk hc' (hs.trans hx) hi (fun t ht => (hn w w.2 t ht).1)
    have hi' : G w ⊆ {x | HorizontalInward K (-d) w x} := by
      intro x hx' f hf he
      exact hi hx' f hf (by simpa using he)
    obtain ⟨b,hb⟩ := steep_one hk hc' (hs.trans hx) hi' (fun t ht => (hn w w.2 t ht).2)
    refine ⟨a,b,fun x hx' => ?_⟩
    obtain ⟨s,hs0,hs'⟩ := hd x (hs hx')
    rcases lt_or_gt_of_ne hs0 with hl|hl
    · exact .inr (hb x hx' ⟨-s,neg_pos.mpr hl,by rw [neg_smul,smul_neg,neg_neg]; exact hs'⟩)
    exact .inl (ha x hx' ⟨s,hl,hs'⟩)
  choose a b hab using aux
  refine ⟨U.attach.image a ∪ U.attach.image b,(Finset.card_union_le _ _).trans ?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
  intro x hx'
  obtain ⟨w,hw,hg⟩ := hcover _ hx'
  rcases hab ⟨w,hw⟩ x hg with ha|hb
  · exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),ha⟩
  exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),hb⟩

end ParallelPlanes
