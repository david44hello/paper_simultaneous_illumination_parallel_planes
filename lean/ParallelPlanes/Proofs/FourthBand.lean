-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParallelBand
public import ParallelPlanes.Proofs.ParallelCharts

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

structure InnerBand (N : Set Z) (b : ℝ) : Prop where
  body : IsConvexBody N
  width : UnitRange N
  thick : 0 < b
  origin : (0,0) ∈ N
  right : (1,0) ∈ N
  low : (0,b) ∈ N
  high : (1,b) ∈ N

theorem inner_band {M N W : Set Plane} {T H : ℝ} {f i : Plane ≃ᵃ[ℝ] Z}
    (hn : IsConvexBody N) (hs : Straddles M N W) (hef : f.linear = i.linear)
    (hh : ∀ z ∈ N, ∀ w ∈ N, (f.linear (z-w)).1 ≤ 1)
    (hm : Band (f '' M) T H) (h0 : (0,0) ∈ i '' W) (h1 : (1,0) ∈ i '' W) :
    ∃ (k : Plane ≃ᵃ[ℝ] Z) (b : ℝ), f.linear = k.linear ∧ InnerBand (k '' N) b := by
  obtain ⟨s,t,p,hs,ht,he,hmix⟩ := chart_mix hs f f i rfl hef
  let k := f.trans (AffineEquiv.constVAdd ℝ Z (-p))
  have hm' (x) (hx : x ∈ f '' M) (y) (hy : y ∈ i '' W) : s • x + t • y ∈ k '' N := by
    obtain ⟨z,hz,hz'⟩ := hmix x hx y hy
    refine ⟨z,hz,?_⟩
    change -p + f z = _
    rw [hz']
    abel
  have hl : (0,0) ∈ k '' N := by
    convert hm' _ hm.left _ h0 using 1
    ext <;> simp
  have hr : (1,0) ∈ k '' N := by
    convert hm' _ hm.right _ h1 using 1
    ext <;> simp [he]
  refine ⟨k,s*T,rfl,hn.affine_image k,?_,mul_pos hs hm.thick,hl,hr,?_,?_⟩
  · obtain ⟨x,hx,he1⟩ := hl
    obtain ⟨y,hy,he2⟩ := hr
    rintro _ ⟨z,hz,rfl⟩
    have hL : (k.linear (y-z)).1 ≤ 1 := hh _ hy _ hz
    have hR : (k.linear (z-x)).1 ≤ 1 := hh _ hz _ hx
    rw [chart_diff,he2,Prod.fst_sub] at hL
    rw [chart_diff,he1,Prod.fst_sub] at hR
    dsimp at hL hR
    constructor <;> linarith
  · convert hm' _ hm.low _ h0 using 1
    ext <;> simp
  · convert hm' _ hm.high _ h1 using 1
    ext <;> simp [he]

variable {N : Set Z} {b : ℝ}

theorem inner_pair (hn : InnerBand N b) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      Endpoints N {(t,1),(-t,1),(t,-1),(-t,-1)} := by
  obtain ⟨x,hx,hmin⟩ := hn.body.isCompact.exists_isMinOn hn.body.nonempty continuous_snd.continuousOn
  obtain ⟨y,hy,hmax⟩ := hn.body.isCompact.exists_isMaxOn hn.body.nonempty continuous_snd.continuousOn
  have hx0 : x.2 ≤ 0 := hmin hn.origin
  have hyb : b ≤ y.2 := hmax hn.low
  have hx' : 0 < b-x.2 := by linarith [hn.thick]
  have hy' := hn.thick.trans_le hyb
  refine ⟨min ((1/2)/(b-x.2)) ((1/2)/y.2),
    lt_min (div_pos (by norm_num) hx') (div_pos (by norm_num) hy'),?_⟩
  intro t ht htr
  obtain ⟨h1,h2⟩ := lt_min_iff.mp htr
  rw [lt_div_iff₀ hx'] at h1
  rw [lt_div_iff₀ hy'] at h2
  refine ⟨hn.body,?_⟩
  intro z hz
  obtain ⟨hz0,hz1⟩ := hn.width z hz
  rcases (show x.2 ≤ z.2 from hmin hz).eq_or_lt with he|hl
  · left
    have he' : z.2 ≠ b := by linarith
    have choose (w : ℝ) (hc : 0 < z.1 + (b-z.2)*w) (hc' : z.1 + (b-z.2)*w < 1) :
        Illuminates N (w,1) z := by
      have hh := chord_through hn.body hz hn.low hn.high he' hc hc'
      have hpos : 0 < b-z.2 := by linarith
      have hv := illuminates_smul_pos (inv_pos.mpr hpos) hh
      have eq : (b-z.2)⁻¹ • ((z.1+(b-z.2)*w-z.1,b-z.2) : Z) = (w,1) := by
        ext <;> simp [hpos.ne']
      rwa [eq] at hv
    rw [he] at h1 hx'
    have hh := mul_pos hx' ht
    rcases le_total z.1 (1/2) with h|h
    · exact ⟨(t,1),by simp,choose t (by linarith) (by linarith)⟩
    · exact ⟨(-t,1),by simp,choose (-t) (by linarith) (by linarith)⟩
  rcases (show z.2 ≤ y.2 from hmax hz).eq_or_lt with he|hu
  · left
    rw [← he] at h2 hy'
    have choose (w : ℝ) (hc : 0 < z.1 + z.2*w) (hc' : z.1 + z.2*w < 1) :
        Illuminates N (w,-1) z := by
      have hh := chord_through hn.body hz hn.origin hn.right hy'.ne' hc hc'
      have hv := illuminates_smul_pos (inv_pos.mpr hy') hh
      have eq : z.2⁻¹ • ((z.1+z.2*w-z.1,0-z.2) : Z) = (w,-1) := by
        ext <;> simp [hy'.ne']
      rwa [eq] at hv
    have hh := mul_pos hy' ht
    rcases le_total z.1 (1/2) with h|h
    · exact ⟨(t,-1),by simp,choose t (by linarith) (by linarith)⟩
    · exact ⟨(-t,-1),by simp,choose (-t) (by linarith) (by linarith)⟩
  exact .inr ⟨x,hx,y,hy,hl,hu⟩

end ParallelPlanes
