-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Normal

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

theorem high_normal
    (low : ∀ {F : Set Z} {z : Z}, F ⊆ square → FourSides F → Incident F (0,0) →
      z ∈ F → freePoint F z → z.1 + z.2 ≤ 1 →
      (WestNormal F z ∨ SouthNormal F z) ∧
      ((1,0) ∈ F → WestNormal F z) ∧ ((0,1) ∈ F → SouthNormal F z))
    {F : Set Z} {z : Z} (hf : F ⊆ square) (hs : FourSides F)
    (hi : Incident F (1,1)) (hz : z ∈ F) (hc : freePoint F z) (hl : 1 ≤ z.1 + z.2) :
    (EastNormal F z ∨ NorthNormal F z) ∧
    ((1,0) ∈ F → NorthNormal F z) ∧ ((0,1) ∈ F → EastNormal F z) := by
  let r : Z → Z := fun w => (1 - w.1, 1 - w.2)
  let G : Set Z := r ⁻¹' F
  have hinv (w : Z) : r (r w) = w := by
    apply Prod.ext <;> dsimp [r] <;> ring
  have hrev (w p : Z) (he : r w = p) : w = r p :=
    (hinv w).symm.trans (congrArg r he)
  have hmem (w : Z) (hw : w ∈ F) : r w ∈ G := by
    change r (r w) ∈ F
    rw [hinv]
    exact hw
  have h00 : (0,0) ∈ G ↔ (1,1) ∈ F := by
    simp [G, r]
  have h01 : (0,1) ∈ G ↔ (1,0) ∈ F := by
    simp [G, r]
  have h10 : (1,0) ∈ G ↔ (0,1) ∈ F := by
    simp [G, r]
  have hunit (t : ℝ) (ht : 1 - t ∈ Icc (0 : ℝ) 1) :
      t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ha, hb⟩ := ht
    constructor <;> linarith
  have hsub : G ⊆ square := by
    intro w hw
    have hw' : r w ∈ square := hf (show r w ∈ F from hw)
    exact ⟨hunit w.1 hw'.1, hunit w.2 hw'.2⟩
  have hsides : FourSides G := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩, ⟨d, hd⟩⟩ := hs
    refine ⟨⟨1 - b, ?_⟩, ⟨1 - a, ?_⟩, ⟨1 - d, ?_⟩, ⟨1 - c, ?_⟩⟩
    · simpa [r] using hmem (1,b) hb
    · simpa [r] using hmem (0,a) ha
    · simpa [r] using hmem (d,1) hd
    · simpa [r] using hmem (c,0) hc'
  have hinc : Incident G (0,0) := by
    intro hm
    obtain ⟨w, hw, hne, hside⟩ := hi (h00.mp hm)
    refine ⟨r w, hmem w hw, ?_, ?_⟩
    · intro he
      apply hne
      simpa [r] using hrev w (0,0) he
    · change w.1 = 1 ∨ w.2 = 1 at hside
      rcases hside with h | h
      · left
        simp [r, h]
      · right
        simp [r, h]
  have hfree : freePoint G (r z) := by
    refine ⟨?_, ?_, ?_⟩
    · intro he
      apply hc.2.1
      simpa [r] using hrev z (0,1) he
    · intro he
      apply hc.1
      simpa [r] using hrev z (1,0) he
    · intro he hboth
      change (1 - z.1) + (1 - z.2) = 1 at he
      exact hc.2.2 (by linarith only [he]) ⟨h10.mp hboth.2, h01.mp hboth.1⟩
  have hle : (r z).1 + (r z).2 ≤ 1 := by
    dsimp [r]
    linarith only [hl]
  obtain ⟨hdir, hwest, hsouth⟩ :=
    low (F := G) (z := r z) hsub hsides hinc (hmem z hz) hfree hle
  have hneg (u v : ℝ) (huv : PlanarSupport F z u v) :
      PlanarSupport G (r z) (-u) (-v) := by
    intro w hw
    calc
      -u * (w.1 - (r z).1) + -v * (w.2 - (r z).2) =
          u * ((r w).1 - z.1) + v * ((r w).2 - z.2) := by
            dsimp [r]
            ring
      _ ≤ 0 := huv (r w) hw
  have east (h : WestNormal G (r z)) : EastNormal F z := by
    intro u v huv
    exact neg_nonpos.mp (h (-u) (-v) (hneg u v huv))
  have north (h : SouthNormal G (r z)) : NorthNormal F z := by
    intro u v huv
    exact neg_nonpos.mp (h (-u) (-v) (hneg u v huv))
  exact ⟨hdir.imp east north,
    fun h => north (hsouth (h01.mpr h)),
    fun h => east (hwest (h10.mpr h))⟩

end ParallelPlanes
