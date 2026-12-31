-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Mirrors

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {m l : Z → Z} {F : Set Z}

theorem grid_mirror (h : Mirror m l) (hf : GridFiber F) : GridFiber (m ⁻¹' F) := by
  have hm_eq : ∀ z : Z, m z = m 0 + l z := by
    intro z
    have h0 := h.trans 0 z
    rwa [zero_add] at h0
  have hcont_l : Continuous l := by
    have hl : l = fun z : Z => z.1 • l (1, 0) + z.2 • l (0, 1) := by
      funext z
      have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
        apply Prod.ext <;> simp
      conv_lhs => rw [hz]
      rw [h.add, h.smul, h.smul]
    rw [hl]
    exact Continuous.add
      (Continuous.smul continuous_fst continuous_const)
      (Continuous.smul continuous_snd continuous_const)
  have hcont_m : Continuous m := by
    have hm : m = fun z : Z => m 0 + l z := funext hm_eq
    rw [hm]
    exact Continuous.add continuous_const hcont_l
  have hpre_eq : m ⁻¹' F = m '' F := by
    apply Set.ext
    intro z
    constructor
    · intro hz
      exact ⟨m z, mem_preimage.mp hz, h.inv z⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, h.inv w]
      exact hw
  refine
    { compact := by
        rw [hpre_eq]
        exact hf.compact.image hcont_m
      convex := by
        intro x hx y hy a b ha hb hab
        simp only [mem_preimage] at hx hy ⊢
        rw [hm_eq (a • x + b • y), h.add, h.smul, h.smul]
        have h0 : a • m 0 + b • m 0 = m 0 := by
          rw [← add_smul, hab, one_smul]
        have hcombo : m 0 + (a • l x + b • l y) = a • m x + b • m y := by
          rw [hm_eq x, hm_eq y, smul_add, smul_add]
          calc
            m 0 + (a • l x + b • l y) = (a • m 0 + b • m 0) + (a • l x + b • l y) := by rw [h0]
            _ = (a • m 0 + a • l x) + (b • m 0 + b • l y) := by abel
        rw [hcombo]
        exact hf.convex hx hy ha hb hab
      sub := by
        intro z hz
        have hmz : m z ∈ square := hf.sub (mem_preimage.mp hz)
        have hsq := h.sq (m z) hmz
        rwa [h.inv z] at hsq
      hor := (h.grid F hf.sub hf.hor hf.ver).1
      ver := (h.grid F hf.sub hf.hor hf.ver).2
      side := h.side F hf.side }

theorem ready_mirror (h : Mirror m l) {z d : Z} (hr : Ready F z d) :
    Ready (m ⁻¹' F) (m z) (l d) := by
  let L : Z →ₗ[ℝ] Z :=
    { toFun := l
      map_add' := h.add
      map_smul' := fun r x => by
        rw [RingHom.id_apply]
        exact h.smul r x }
  have hm_eq : ∀ x : Z, m x = m 0 + l x := by
    intro x
    have h0 := h.trans 0 x
    rwa [zero_add] at h0
  rcases hr with ⟨hd, hreach, hprot⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hld
    apply hd
    calc
      d = l (l d) := (h.linv d).symm
      _ = l 0 := by rw [hld]
      _ = 0 := L.map_zero
  · rcases hreach with ⟨r, hr0, hmem⟩
    refine ⟨r, hr0, ?_⟩
    rw [mem_preimage, h.trans (m z) (r • l d), h.inv z, h.smul r (l d), h.linv d]
    exact hmem
  · intro f hf0 hmax hfd
    let g : Z →ₗ[ℝ] ℝ := f.comp L
    have hfm : ∀ x : Z, f (m x) = f (m 0) + g x := by
      intro x
      rw [hm_eq x, map_add]
      rfl
    have hg0 : g ≠ 0 := by
      intro hg
      apply hf0
      apply LinearMap.ext
      intro x
      have hgx : g (l x) = 0 := by
        rw [hg]
        rfl
      change f (l (l x)) = 0 at hgx
      rw [h.linv x] at hgx
      rw [LinearMap.zero_apply]
      exact hgx
    have hgmax : ∀ w ∈ F, g w ≤ g z := by
      intro w hw
      have hmw : m w ∈ m ⁻¹' F := by
        rw [mem_preimage, h.inv w]
        exact hw
      have hle := hmax (m w) hmw
      rw [hfm w, hfm z] at hle
      linarith
    have hgd : g d = 0 := hfd
    rcases hprot g hg0 hgmax hgd with ⟨hcross, w₀, hw₀sq, hw₀lt⟩
    refine ⟨?_, m w₀, h.sq w₀ hw₀sq, ?_⟩
    · intro E hEsub hEhor hEver
      have hEsub' : m ⁻¹' E ⊆ square := by
        intro u hu
        have hmu : m u ∈ square := hEsub (mem_preimage.mp hu)
        have hsq := h.sq (m u) hmu
        rwa [h.inv u] at hsq
      have hEgrid := h.grid E hEsub hEhor hEver
      rcases hcross (m ⁻¹' E) hEsub' hEgrid.1 hEgrid.2 with ⟨u, hu, hgu⟩
      refine ⟨m u, mem_preimage.mp hu, ?_⟩
      rw [hfm z, hfm u]
      linarith
    · rw [hfm z, hfm w₀]
      linarith

theorem works_mirror (h : Mirror m l) {V : Finset Z} (hw : Works (m ⁻¹' F) V) :
    Works F (V.image l) := by
  intro z hz
  have hmz : m z ∈ m ⁻¹' F := by
    rw [mem_preimage, h.inv z]
    exact hz
  rcases hw (m z) hmz with ⟨d, hdV, hready⟩
  have hready' := ready_mirror h hready
  have hpre : m ⁻¹' (m ⁻¹' F) = F := by
    apply Set.ext
    intro x
    rw [mem_preimage, mem_preimage, h.inv x]
  rw [hpre, h.inv z] at hready'
  exact ⟨l d, Finset.mem_image.mpr ⟨d, hdV, rfl⟩, hready'⟩

theorem five_mirror (h : Mirror m l) {A : Finset (Set Z)}
    (hw : FiveCover (A.image (fun E => m ⁻¹' E))) : FiveCover A := by
  rcases hw with ⟨V, hcard, hworks⟩
  refine ⟨V.image l, le_trans Finset.card_image_le hcard, ?_⟩
  intro E hE
  exact works_mirror h (hworks (m ⁻¹' E) (Finset.mem_image.mpr ⟨E, hE, rfl⟩))

end ParallelPlanes
