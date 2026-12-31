-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LevelChart
public import ParallelPlanes.Proofs.ChartBlocks

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Plane} {x y c d o : Plane} {g j : Plane →ₗ[ℝ] ℝ}
variable {L : Plane ≃ₗ[ℝ] Z} {e f : Plane ≃ᵃ[ℝ] Z} {a X h l r : ℝ}

theorem LevelChart.mark (hc : LevelChart A M e f X a)
    (hA : IsConvexBody A) (hM : IsConvexBody M)
    (ha : Cap (e '' A) X h l r) {z : Z} (hz : z ∈ f '' M)
    (htop : ∀ p ∈ f '' M, p.2 ≤ z.2) :
    (Blocks (e '' A) (l,-h) (f '' M) (a,0) ∧
      Blocks (e '' A) (l,-h) (f '' M) (a+1,0)) ∨
    (Blocks (e '' A) (0,0) (f '' M) z ∧ Blocks (e '' A) (X,0) (f '' M) z) := by
  obtain ⟨x,y,c,d,g,hr,hx,hy,hc',hd,t,ht,hs⟩ := hc.data
  rcases hr.split with ⟨w,hw⟩|⟨w,hw⟩
  · obtain ⟨u,hu,heu⟩ := ha.start
    obtain ⟨hl,hu'⟩ := hr.extra_min hA hM hw
    have he : e w = (l,-h) := by
      have h1 := ha.shallow _ (mem_image_of_mem e (hA.isClosed.frontier_subset hw.front))
      have h2 := hs (u-w)
      rw [chart_diff,heu,map_sub,Prod.snd_sub] at h2
      have heq : g u = g w := by
        apply le_antisymm _ (hl u hu)
        by_contra! hh
        have hp := mul_pos ht (sub_pos.mpr hh)
        dsimp at h2
        linarith
      exact (congrArg e (hu' u hu heq)).symm.trans heu
    left
    rw [← he,← hc',← hd]
    exact ⟨chart_blocks hA hM hw.front hr.fc hw.miss₁ e f hc.eq,
      chart_blocks hA hM hw.front hr.fd hw.miss₂ e f hc.eq⟩
  · obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨hl,hu'⟩ := hr.flip.extra_min hM hA hw
    have he : u = w := by
      have h1 := htop _ (mem_image_of_mem f (hM.isClosed.frontier_subset hw.front))
      have h2 := hs (u-w)
      rw [hc.eq,chart_diff,map_sub,Prod.snd_sub] at h2
      apply hu' u hu
      simp only [LinearMap.neg_apply,neg_inj]
      apply le_antisymm (neg_le_neg_iff.mp (hl u hu))
      by_contra! hh
      have hp := mul_neg_of_pos_of_neg ht (sub_neg.mpr hh)
      linarith
    right
    rw [he,← hx,← hy]
    exact ⟨chart_blocks hA hM hr.fa hw.front
      (fun ⟨v,hv,hw'⟩ => hw.miss₁ ⟨v,hw',hv⟩) e f hc.eq,
      chart_blocks hA hM hr.fb hw.front
      (fun ⟨v,hv,hw'⟩ => hw.miss₂ ⟨v,hw',hv⟩) e f hc.eq⟩

/-- A chord crossing the entire height of an end, supported along its length,
bounds every parallel chord of the middle section. -/
theorem chart_height (hw : Dominant A M W) (hef : e.linear = f.linear)
    (ha : Cap (e '' A) X h l r) {k b w H : ℝ}
    (h0 : (b,0) ∈ e '' A) (h1 : (b+k*h,-h) ∈ e '' A)
    (hl : (w,H) ∈ f '' M) (hr : (w+k*H,0) ∈ f '' M)
    (m : Z →ₗ[ℝ] ℝ) (hm : m ≠ 0) (he : m (b+k*h,-h) = m (b,0))
    (hs : ∀ z ∈ e '' A, m z ≤ m (b,0)) : H ≤ h := by
  obtain ⟨x,hx,hx'⟩ := h0
  obtain ⟨y,hy,hy'⟩ := h1
  obtain ⟨c,hc,hc'⟩ := hl
  obtain ⟨d,hd,hd'⟩ := hr
  let j := (LinearMap.snd ℝ ℝ ℝ).comp e.linear.toLinearMap
  have hj (u v : Plane) : j u - j v = (e u).2 - (e v).2 := by
    rw [← map_sub]
    change (e.linear (u-v)).2 = _
    rw [chart_diff,Prod.snd_sub]
  let g := m.comp e.linear.toLinearMap
  have hg (u v : Plane) : g u - g v = m (e u) - m (e v) := by
    rw [← map_sub]
    change m (e.linear (u-v)) = _
    rw [chart_diff,map_sub]
  have hedge : LongEdge A y x g := by
    refine ⟨⟨hy,hx,j,?_,?_⟩,?_,?_,?_⟩
    · have h2 := hj x y
      rw [hx',hy'] at h2
      dsimp at h2
      linarith [ha.height]
    · intro u hu
      have h2 := hj u x
      have h3 := hj u y
      rw [hx'] at h2
      rw [hy'] at h3
      dsimp at h2 h3
      constructor <;> linarith [ha.shallow _ (mem_image_of_mem e hu),
        ha.top _ (mem_image_of_mem e hu)]
    · intro hg0
      apply hm
      apply LinearMap.ext
      intro z
      obtain ⟨u,rfl⟩ := e.linear.surjective z
      exact LinearMap.congr_fun hg0 u
    · have h2 := hg x y
      rw [hx',hy',he] at h2
      linarith
    · intro u hu
      have h2 := hg u y
      rw [hy',he] at h2
      linarith [hs _ (mem_image_of_mem e hu)]
  have hpar : (H/h) • (x-y) = c-d := by
    apply e.linear.injective
    rw [map_smul,chart_diff,hx',hy',hef,chart_diff,hc',hd']
    have hn := ha.height.ne'
    ext <;> simp <;> field_simp <;> ring
  have hb := dominant_scale hw hedge hd hc hpar
  simpa using (div_le_iff₀ ha.height).mp hb

end ParallelPlanes
