-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ReadyClosed
public import ParallelPlanes.Proofs.GridSides

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

private theorem shrink_finite {X : Set Z} (hc : IsCompact X) {V : Finset Z}
    {Q : Z → Z → Prop} (h : ∀ z ∈ X, ∃ d ∈ V, ∀ᶠ w in 𝓝 z, w ∈ X → Q d w) :
    ∃ G : Z → Set Z, (∀ d, IsClosed (G d) ∧ ∀ w ∈ G d, Q d w) ∧
      ∀ z ∈ X, ∃ d ∈ V, z ∈ G d := by
  have hh : ∀ z : X, ∃ d ∈ V, ∃ r > (0 : ℝ),
      ∀ w ∈ Metric.closedBall z.val r, w ∈ X → Q d w := by
    intro z
    obtain ⟨d,hd,hw⟩ := h z.val z.property
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hw
    refine ⟨d,hd,r/2,half_pos hr,?_⟩
    exact fun w hw' => hsub (show w ∈ Metric.ball _ r from
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw').trans_lt (half_lt_self hr)))
  choose d hd r hr hQ using hh
  let O (z : X) := Metric.ball z.val (r z)
  obtain ⟨T,hT⟩ := hc.elim_finite_subcover O (fun _ => Metric.isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩)
  let I (u : Z) := T.filter (fun x => d x = u)
  let G (u : Z) := X ∩ ⋃ x : ↥(I u), Metric.closedBall x.val.val (r x.val)
  refine ⟨G,?_,?_⟩
  · intro u
    refine ⟨hc.isClosed.inter (isClosed_iUnion_of_finite fun _ =>
      Metric.isClosed_closedBall),?_⟩
    intro w hw
    obtain ⟨x,hx⟩ := mem_iUnion.mp hw.2
    rw [← (Finset.mem_filter.mp x.property).2]
    exact hQ x.val w hx hw.1
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hzt,hz'⟩ := mem_iUnion.mp hz
    refine ⟨d z,hd z,hx,mem_iUnion.mpr ⟨⟨z,Finset.mem_filter.mpr ⟨hzt,rfl⟩⟩,?_⟩⟩
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hz').le

variable {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)} {G : Finset (Euc n)}

/-- Shrink the cover on each fiber, then use one perturbation per direction
on the compact set of all its assigned flags. -/
theorem uniform_five (h : Over B K) (hc : Crossed H K) (hs : H ⊆ B)
    (hsat : ∃ p ∈ H, slice K p = square)
    (hg : ∀ p ∈ G, GridFiber (slice K p))
    (hin : Inward (convexHull ℝ H) G)
    (hfive : FiveCover (G.image (slice K))) :
    minLights K (aboveSet K G) ≤ 5 := by
  obtain ⟨u,hu⟩ := hin
  obtain ⟨V,hv,hworks⟩ := hfive
  let W := V.erase 0
  let Q (p : ↥G) (d w : Z) :=
    ∀ f : Dual n, UnitSupport K (p.val,w) f →
      f (0,d) ≤ 0 ∧ (f (0,d) = 0 → f (u,0) < 0)
  have hsuff (p : ↥G) : ∃ R : Z → Set Z, (∀ d, IsClosed (R d) ∧
      ∀ w ∈ R d, Q p d w) ∧ ∀ z ∈ slice K p.val, ∃ d ∈ W, z ∈ R d := by
    apply shrink_finite (hg p.val p.property).compact
    intro z hz
    obtain ⟨d,hd,hr⟩ := hworks _ (Finset.mem_image_of_mem _ p.property) z hz
    exact ⟨d,Finset.mem_erase.mpr ⟨hr.1,hd⟩,
      ready_local_test h hc hs hsat (hu p.val p.property) hr⟩
  choose R hR hcov using hsuff
  let A (d : Z) := ⋃ p : ↥G, ({p.val} : Set (Euc n)) ×ˢ R p d
  have hA (d : Z) : IsClosed (A d) :=
    isClosed_iUnion_of_finite fun p => isClosed_singleton.prod (hR p d).1
  have hl (d : ↥W) : ∃ v, ∀ x ∈ K, x ∈ A d.val → Illuminates K v x := by
    let S := {a : Flag n | UnitSupport K a.1 a.2} ∩ Prod.fst ⁻¹' A d.val
    have hs' : IsCompact S :=
      (compact_support h.2.1.isCompact).inter_right ((hA _).preimage continuous_fst)
    obtain ⟨t,_,ht⟩ := compact_perturb hs' (0,d.val) (u,0) (by
      rintro ⟨⟨p,w⟩,f⟩ ⟨hf,ha⟩
      obtain ⟨q,hq⟩ := mem_iUnion.mp (show (p,w) ∈ A d.val from ha)
      have he : p = q.val := hq.1
      subst p
      exact (hR q d.val).2 w hq.2 f hf)
    refine ⟨(0,d.val) + t • (u,(0 : Z)), fun x hx hxa =>
      of_unit_support h.2.1 hx ?_ (fun f hf => ht (x,f) ⟨hf,hxa⟩)⟩
    intro he
    apply (Finset.mem_erase.mp d.property).1
    simpa using congrArg Prod.snd he
  choose v hv' using hl
  have hcard : (W.attach.image v).card ≤ 5 :=
    Finset.card_image_le.trans (by rw [Finset.card_attach]; exact (Finset.card_erase_le).trans hv)
  refine (minLights_le_of_illuminatesSet (U := W.attach.image v) ?_).trans hcard
  intro x hx
  let p : ↥G := ⟨x.1,hx.2⟩
  obtain ⟨d,hd,hr⟩ := hcov p x.2 hx.1
  refine ⟨v ⟨d,hd⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
    hv' ⟨d,hd⟩ x hx.1 ?_⟩
  exact mem_iUnion.mpr ⟨p,rfl,hr⟩

end ParallelPlanes
