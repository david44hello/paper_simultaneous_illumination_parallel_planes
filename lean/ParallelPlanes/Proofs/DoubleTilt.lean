-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.Tilt
public import ParallelPlanes.Proofs.Unlit

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} [NeZero n] {B G : Set (Euc n)} {K X : Set (Space n)}

def TwoTilts (B : Set (Euc n)) (K X : Set (Space n)) (A : Space n → Prop) :=
  ∃ (P Q : Space n → Prop) (d e : Z),
    (∀ x, A x → P x ∨ Q x) ∧
    TiltTest B K {x ∈ X | P x} d ∧ TiltTest B K {x ∈ X | Q x} e

theorem double_tilt (hb : IsConvexBody B) (hk : IsConvexBody K)
    (hx : X ⊆ K) {A : Space n → Prop} (ht : TwoTilts B K X A)
    (hg : IsCompact G) (hs : G ⊆ B) :
    ∃ U : Finset (Space n), U.card ≤ 2 * minLights B G ∧
      ∀ x ∈ X, A x → x.1 ∈ G → ∃ v ∈ U, Illuminates K v x := by
  obtain ⟨P,Q,d,e,hpq,hp,hq⟩ := ht
  obtain ⟨U,hu,hl⟩ := tilt_list (X := {x ∈ X | P x}) hb hk (fun _ ha => hx ha.1) hp hg hs
  obtain ⟨V,hv,hr⟩ := tilt_list (X := {x ∈ X | Q x}) hb hk (fun _ ha => hx ha.1) hq hg hs
  refine ⟨U ∪ V, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro x hx' ha hG
  rcases hpq x ha with hp' | hq'
  · obtain ⟨v,hv',hvx⟩ := hl x ⟨hx',hp'⟩ hG
    exact ⟨v, Finset.mem_union_left _ hv', hvx⟩
  · obtain ⟨v,hv',hvx⟩ := hr x ⟨hx',hq'⟩ hG
    exact ⟨v, Finset.mem_union_right _ hv', hvx⟩

/-- Cover the first pair of classes over all of the base. Only the compact
projection left after these lights have been fixed needs the second pair. -/
theorem four_tilts (h : Over B K) (U : Finset (Space n))
    (H : Set (Euc n)) (A C : Space n → Prop)
    (ha : TwoTilts B K (unlit K U) A) (hc : TwoTilts B K (unlit K U) C)
    (hcases : ∀ x ∈ unlit K U, A x ∨ C x)
    (hforced : ∀ x ∈ unlit K U, x.1 ∈ H → A x) :
    illuminationNumber K ≤ U.card + 2 * illuminationNumber B + 2 * outsideCost B H := by
  have hx : unlit K U ⊆ K := fun _ hx => hx.1
  have hp : ∀ x ∈ K, x.1 ∈ B := fun x hx => h.2.2 ▸ Set.mem_image_of_mem Prod.fst hx
  obtain ⟨V,hv,hvl⟩ := double_tilt h.1 h.2.1 hx ha h.1.isCompact Subset.rfl
  rw [minLights_body h.1] at hv
  let Y := unlit K (U ∪ V)
  have hY (x : Space n) (hy : x ∈ Y) : x ∈ unlit K U ∧ ¬ A x := by
    have hxu : x ∈ unlit K U := by
      refine ⟨hy.1, ?_⟩
      rintro ⟨u,hu,hl⟩
      exact hy.2 ⟨u, Finset.mem_union_left _ hu, hl⟩
    refine ⟨hxu, fun hax => ?_⟩
    obtain ⟨v,hv',hl⟩ := hvl x hxu hax (hp x hy.1)
    exact hy.2 ⟨v, Finset.mem_union_right _ hv', hl⟩
  let R := Prod.fst '' Y
  have hr : IsCompact R := (compact_unlit h.2.1.isCompact).image continuous_fst
  have hrsub : R ⊆ B \ H := by
    rintro _ ⟨x,hx',rfl⟩
    exact ⟨hp x hx'.1, fun hi => (hY x hx').2 (hforced x (hY x hx').1 hi)⟩
  obtain ⟨W,hw,hwl⟩ := double_tilt h.1 h.2.1 hx hc hr (hrsub.trans sdiff_subset)
  have hb := (outside_le h.1 hr hrsub).1
  have hcover : IlluminatesSet K ((U ∪ V) ∪ W) (frontier K) := by
    intro x hx'
    by_cases hl : ∃ u ∈ U ∪ V, Illuminates K u x
    · obtain ⟨u,hu,hux⟩ := hl
      exact ⟨u, Finset.mem_union_left _ hu, hux⟩
    have hy : x ∈ Y := ⟨h.2.1.frontier_subset hx', hl⟩
    obtain ⟨hux,hna⟩ := hY x hy
    obtain ⟨w,hw',hlw⟩ := hwl x hux ((hcases x hux).resolve_left hna) ⟨x,hy,rfl⟩
    exact ⟨w, Finset.mem_union_right _ hw', hlw⟩
  have hcard := Finset.card_union_le U V
  exact (minLights_le_of_illuminatesSet hcover).trans ((Finset.card_union_le _ _).trans (by omega))

end ParallelPlanes
