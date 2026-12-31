-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Perturb
public import ParallelPlanes.Proofs.CompactList

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B G : Set (Euc n)} {K X : Set (Space n)} {d : Z}

/-- A single perturbed light suffices on a compact base patch. The lifted
set itself need not be compact, since the test uses a closed set of normals. -/
theorem tilt_patch (hk : IsConvexBody K) (hx : X ⊆ K)
    (ht : TiltTest B K X d) (hg : IsCompact G)
    {u : Euc n} (hu : ∀ p ∈ G, Illuminates B u p) :
    ∃ v : Space n, ∀ x ∈ X, x.1 ∈ G → Illuminates K v x := by
  obtain ⟨hd,R,hr,hsub,hneg⟩ := ht
  let S := {a : Flag n | UnitSupport K a.1 a.2} ∩ R ∩ {a | a.1.1 ∈ G}
  have hs : IsCompact S :=
    ((compact_support hk.isCompact).inter_right hr).inter_right
      (hg.isClosed.preimage (continuous_fst.comp continuous_fst))
  obtain ⟨t,_,ht⟩ := compact_perturb hs (0,d) (u,0) (by
    rintro ⟨x,f⟩ ⟨⟨ha,hb⟩,hc⟩
    obtain ⟨h1,h2⟩ := hneg x f ha hb
    exact ⟨h1, fun he => h2 he u (hu _ hc)⟩)
  have hn : ((0,d) : Space n) + t • (u, (0 : Z)) ≠ 0 := by
    intro he
    apply hd
    simpa using congrArg Prod.snd he
  refine ⟨_, fun x hx' hG => of_unit_support hk (hx hx') hn ?_⟩
  intro f hf
  exact ht (x,f) ⟨⟨hf, hsub x hx' f hf⟩, hG⟩

/-- Lift a minimum list for the base, using one perturbation per light. -/
theorem tilt_list [NeZero n] (hb : IsConvexBody B) (hk : IsConvexBody K)
    (hx : X ⊆ K) (ht : TiltTest B K X d) (hg : IsCompact G) (hs : G ⊆ B) :
    ∃ U : Finset (Space n), U.card ≤ minLights B G ∧
      ∀ x ∈ X, x.1 ∈ G → ∃ v ∈ U, Illuminates K v x := by
  obtain ⟨V,hv,F,hf,hcover⟩ := compact_list hb hg hs
  have hsuff : ∀ u : V, ∃ v : Space n, ∀ x ∈ X, x.1 ∈ F u → Illuminates K v x := by
    intro u
    exact tilt_patch hk hx ht (hf u u.2).1 (hf u u.2).2.2
  choose v hl using hsuff
  refine ⟨V.attach.image v, Finset.card_image_le.trans (by simp [hv]), ?_⟩
  intro x hx' hG
  obtain ⟨u,hu,hfu⟩ := hcover _ hG
  exact ⟨v ⟨u,hu⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hl ⟨u,hu⟩ x hx' hfu⟩

end ParallelPlanes
