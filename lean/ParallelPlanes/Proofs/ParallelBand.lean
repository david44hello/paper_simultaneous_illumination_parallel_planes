-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.ParallelRays
public import ParallelPlanes.Proofs.TopInterval

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {A M W : Set Z} {X h l r a : ℝ} {d e : Z}

/-- A unit strip with a full transverse interval above the bottom and
a single light for the shorter top interval. -/
structure Band (M : Set Z) (T H : ℝ) : Prop where
  body : IsConvexBody M
  limits : ∀ z ∈ M, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ H
  thick : 0 < T
  short : T < H
  left : (0,0) ∈ M
  right : (1,0) ∈ M
  low : (0,T) ∈ M
  high : (1,T) ∈ M
  tip : ∃ p : ℝ, (p,H) ∈ M
  ray : ∃ q : Z, ∀ z ∈ M, z.2 = H → Illuminates M q z

variable {T H k m s : ℝ}

theorem parallel_band (hm : IsConvexBody M) (hn : ¬ RectangleContacts M)
    (h0 : (0,0) ∈ M) (h1 : (1,0) ∈ M)
    (hb : ∀ z ∈ M, 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s) (hmix : MixZ A M W) :
    ∃ T H, Band M T H ∧ (h < H ∨ k < H) := by
  obtain ⟨u,v,p,hu,hv,he,hp⟩ := hmix
  have hleft : p ∈ M := by
    have hh := hp _ ha.origin _ hw.origin
    rwa [show ((0,0) : Z) = 0 from rfl,smul_zero,smul_zero,add_zero,add_zero] at hh
  have hright : (p.1 + 1,p.2) ∈ M := by
    convert hp _ ha.endPt _ hw.endPt using 1
    ext <;> simp <;> linarith
  have hx : p.1 = 0 := by
    have hhi : p.1 + 1 ≤ 1 := (hb _ hright).2.1
    linarith [(hb _ hleft).1]
  have hmid : u*h + v*k ≤ p.2 := by
    have hh := (hb _ (hp _ ha.start _ hw.start)).2.2
    simp at hh
    linarith
  have ht : 0 < p.2 :=
    (add_pos (mul_pos hu ha.height) (mul_pos hv hw.height)).trans_le hmid
  have hl : (0,p.2) ∈ M := by rw [← hx]; exact hleft
  have hr : (1,p.2) ∈ M := by simpa [hx] using hright
  obtain ⟨H,b,c,hH,hy,hy',hc,hmax,hs⟩ :=
    top_interval hm hn h0 h1 hb ⟨p,hleft,ht⟩
  have hlt : p.2 < H := by
    apply lt_of_le_of_ne (hmax _ hleft)
    intro h
    have h2 : b ≤ 0 := (hs _ hl h).1
    have h3 : 1 ≤ c := (hs _ hr h).2
    linarith
  refine ⟨p.2,H,⟨hm,fun z hz => ⟨(hb z hz).1,(hb z hz).2.1,(hb z hz).2.2,hmax z hz⟩,
    ht,hlt,h0,h1,hl,hr,⟨b,hy⟩,?_⟩,?_⟩
  · let w := (1-b-c)/2
    refine ⟨(w,-H),?_⟩
    intro z hz hh
    obtain ⟨hlo,hhi⟩ := hs z hz hh
    have hlight := chord_through hm hz h0 h1 (by rw [hh]; exact hH.ne')
      (c := z.1+w) (by unfold w; linarith) (by unfold w; linarith)
    simpa [hh] using hlight
  · by_contra! hbad
    nlinarith [mul_le_mul_of_nonneg_left hbad.1 hu.le,mul_le_mul_of_nonneg_left hbad.2 hv.le,
      congrArg (fun x => x * H) he]

theorem band_tilts (hm : Band M T H)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s)
    (hl : 0 ≤ l) (hr : r < 1) (hm' : 0 < m) (hs : s ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : ℝ) (q : Z), 0 < t ∧ t < δ ∧ EndRays A (t,1) ∧ EndRays W (-t,1) ∧
      Endpoints M {(t,1),(-t,1),q} := by
  let b := min ((1-r)/h) (min (m/k) ((1/2)/T))
  have hb : 0 < b := lt_min (div_pos (by linarith) ha.height)
    (lt_min (div_pos hm' hw.height) (div_pos (by norm_num) hm.thick))
  let t := min b δ / 2
  have ht : 0 < t := half_pos (lt_min hb hδ)
  obtain ⟨htb,htδ⟩ := lt_min_iff.mp (half_lt_self (lt_min hb hδ))
  obtain ⟨h1,h2,h3⟩ := (show t < (1-r)/h ∧ t < m/k ∧ t < (1/2)/T by
    simpa only [t,b,lt_min_iff] using htb)
  rw [lt_div_iff₀ ha.height] at h1
  rw [lt_div_iff₀ hw.height] at h2
  rw [lt_div_iff₀ hm.thick] at h3
  have he := cap_ray ha (s := t) (by nlinarith [mul_pos ha.height ht]) (by linarith)
  have he' := cap_ray hw (s := -t) (by linarith) (by nlinarith [mul_pos hw.height ht])
  obtain ⟨q,hq⟩ := hm.ray
  refine ⟨t,q,ht,htδ,he,he',hm.body,?_⟩
  intro z hz
  obtain ⟨hx,hx',hy,hy'⟩ := hm.limits _ hz
  rcases hy.eq_or_lt with hz0|hzp
  · left
    have h4 := mul_pos hm.thick ht
    rcases le_total z.1 (1/2) with ha|ha
    · exact ⟨(t,1),by simp,band_ray hm.body hz hz0.symm hm.thick hm.low hm.high
        (by linarith) (by linarith)⟩
    · exact ⟨(-t,1),by simp,band_ray hm.body hz hz0.symm hm.thick hm.low hm.high
        (by linarith) (by linarith)⟩
  rcases hy'.eq_or_lt with heq|hlt
  · exact .inl ⟨q,by simp,hq z hz heq⟩
  obtain ⟨p,hp⟩ := hm.tip
  exact .inr ⟨_,hm.left,_,hp,hzp,hlt⟩

theorem band_seven (hm : Band M T H)
    (ha : Cap A 1 h l r) (hw : Cap W 1 k m s)
    (hl : 0 ≤ l) (hr : r < 1) (hm' : 0 < m) (hs : s ≤ 1) : TwoLists A M W := by
  obtain ⟨t,q,_,_,he,he',hh⟩ := band_tilts hm ha hw hl hr hm' hs one_pos
  exact parallel_rays (q := q) he he' hh.1 hh.2

end ParallelPlanes
