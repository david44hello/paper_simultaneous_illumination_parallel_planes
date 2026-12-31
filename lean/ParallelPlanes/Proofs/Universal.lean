-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ReadyUniform
public import ParallelPlanes.Proofs.OpposedFive
public import ParallelPlanes.Proofs.UniversalAB
public import ParallelPlanes.Proofs.UniversalD

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

/-- A common direction on the base and at most three fibers with a full side. -/
theorem universal_five {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hs : H ⊆ B) (hc : Crossed H K)
    (hsat : ∃ p ∈ H, slice K p = square) (hf : ∀ p ∈ H, FullSide (slice K p))
    {G : Finset (Euc n)} (hg : (G : Set (Euc n)) ⊆ H) (hcard : G.card ≤ 3)
    (hin : Inward (convexHull ℝ H) G) : minLights K (aboveSet K G) ≤ 5 := by
  have hx (p : Euc n) (hp : p ∈ G) := grid_slice h.2.1 hc hf (hg hp)
  apply uniform_five h hc hs hsat hx hin
  refine five_cover ?_ (Finset.card_image_le.trans hcard)
  intro F hF
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hF
  exact hx p hp

/-- Universal illumination of crossed fibers, parts (a)–(c). -/
theorem universal {n : ℕ} (hn : 1 ≤ n) {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K) :
    (∀ G ⊆ H, IsCompact G → Inward (convexHull ℝ H) G → minLights K (aboveSet K G) ≤ 6) ∧
    minLights K (aboveSet K H) ≤ 6 * illuminationNumber (convexHull ℝ H) ∧
    (Prod.fst '' K.extremePoints ℝ ⊆ H →
       convexHull ℝ H = B ∧ illuminationNumber K ≤ 6 * illuminationNumber B) ∧
    ((∃ p ∈ H, slice K p = square) → (∀ p ∈ H, FullSide (slice K p)) →
      ∀ G : Finset (Euc n), (G : Set (Euc n)) ⊆ H → G.card = 3 →
      Inward (convexHull ℝ H) G → minLights K (aboveSet K G) ≤ 5) := by
  obtain ⟨h1,h2⟩ := universal_all hn h hH hs hd hc
  exact ⟨fun _ => universal_six h hH hs hd hc,h1,h2,
    fun hsat hf _ hg hcard => universal_five h hs hc hsat hf hg hcard.le⟩

end ParallelPlanes
