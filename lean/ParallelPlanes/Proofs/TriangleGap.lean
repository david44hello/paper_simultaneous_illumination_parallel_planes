-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.LowerTriangle

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

variable {U : Finset (Space 2)} {p q : Plane}

/-- If the weight of p in the base is no larger than the weight of
its fiber in the triangle, the lights from q suffice. -/
private theorem split_weight (h : InSquare B K) (hq : LitTriangle K U q)
    {z w : Z} (hz : z ∈ lowerTriangle) (hz' : (p,z) ∈ K) (hw : w ∈ lowerTriangle)
    {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hrs : r+s = 1)
    (hu : 0 ≤ u) (htu : t+u = 1) (hle : r ≤ t) :
    ∃ d ∈ U, Illuminates K d (r • p+s • q,t • z+u • w) := by
  let y := ((t-r)/s) • z + (u/s) • w
  have hy : y ∈ lowerTriangle := lower_convex hz hw
    (div_nonneg (sub_nonneg.mpr hle) hs.le) (div_nonneg hu hs.le)
    (by rw [← add_div,show t-r+u=s by linarith,div_self hs.ne'])
  obtain ⟨d,hd,hd',b,hb,hb'⟩ := hq _ hy
  refine ⟨d,hd,hd',s*b,mul_pos hs hb,?_⟩
  have he : r • (p,z) + s • (q,y) = (r • p+s • q,t • z+u • w) := by
    refine Prod.ext rfl ?_
    change r • z + s • y = _
    unfold y
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hs.ne',
      mul_div_cancel₀ _ hs.ne',← add_assoc,← add_smul,show r+(t-r)=t by ring]
  rw [← he,add_assoc,← smul_smul,← smul_add]
  exact h.1.2.1.convex.combo_self_interior_mem_interior hz' hb' hr hs hrs

theorem triangle_gap (h : InSquare B K) (hs : HitsSides B K) (hl : LowerMarks B K)
    (ho : ∀ c ∈ corners, HardOutside B K c) (hf : FanChain B k a v) (i : ℕ)
    (hp : LitTriangle K U (v i)) (hq : LitTriangle K U (v (i+1))) :
    ∀ x ∈ sideAt B (a (i+1)), LitTriangle K U x := by
  let F (p : Plane) := lowerTriangle ∩ slice K p
  have hn (j : ℕ) : (F (v j)).Nonempty := by
    obtain ⟨y,hy⟩ := (hs _ (hf.vertex j)).1
    have hh := (slice_square h _ hy).2
    exact ⟨(0,y),⟨le_rfl,hh.1,by simpa using hh.2⟩,hy⟩
  have hc (j : ℕ) : Convex ℝ (F (v j)) := lower_convex.inter (convex_fiber h _)
  have hm (z : Z) (hz : z ∈ corners) (ht : z ∈ lowerTriangle) (hm' : LargeMark B K z) :
      z ∈ F (v i) ∪ F (v (i+1)) := by
    obtain ⟨S,hS⟩ := mark_pair h (ho _ hz) hm'
    by_cases he : v i ∈ locus K z
    · exact .inl ⟨ht,he⟩
    exact .inr ⟨ht,(hf.hard_alternate hS (core_locus h z).1 i).mpr he⟩
  have hsub : lowerTriangle ⊆ convexHull ℝ (F (v i) ∪ F (v (i+1))) := by
    apply lower_span (convex_convexHull ℝ _)
    · exact subset_convexHull ℝ _ (hm _ (by simp [corners]) (by norm_num [lowerTriangle]) hl.1)
    · exact subset_convexHull ℝ _ (hm _ (by simp [corners]) (by norm_num [lowerTriangle]) hl.2.1)
    exact subset_convexHull ℝ _ (hm _ (by simp [corners]) (by norm_num [lowerTriangle]) hl.2.2)
  rw [convexHull_union (hn _) (hn _),(hc _).convexHull_eq,(hc _).convexHull_eq] at hsub
  intro x hx z hz
  obtain ⟨r,s,hr,hs',hrs,rfl⟩ := hf.side_segment i hx
  rcases hr.eq_or_lt with hr|hr
  · rw [← hr,show s=1 by linarith,zero_smul,one_smul,zero_add]
    exact hq z hz
  rcases hs'.eq_or_lt with hs'|hs'
  · rw [← hs',show r=1 by linarith,zero_smul,one_smul,add_zero]
    exact hp z hz
  obtain ⟨y,hy,w,hw,t,u,ht,hu,htu,rfl⟩ := mem_convexJoin.mp (hsub hz)
  rcases le_total r t with he|he
  · exact split_weight h hq hy.1 hy.2 hw.1 hr.le hs' hrs hu htu he
  rw [add_comm (r • _),add_comm (t • _)]
  exact split_weight h hp hw.1 hw.2 hy.1 hs'.le hr (by linarith) ht (by linarith) (by linarith)

end ParallelPlanes
