-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.MarkRoute

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {B : Set Plane} {K : Set (Space 2)} {k : ℕ} {a : ℕ → ℝ}

variable {v : ℕ → Plane}

open Filter Topology

variable {p u : Plane} {c b : Z} {o : Space 2}

def weighted (c b : Z) := (1/4 : ℝ) • c + (3/4 : ℝ) • b

private theorem region_step (h : InSquare B K) (ho : o ∈ interior K)
    (hp : p ∈ interior (locus K c)) :
    ∃ r : ℝ, 0 < r ∧ (p,c)+r • ((0,o.2-c) : Space 2) ∈ interior K := by
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • (p-o.1) ∈ interior (locus K c) := by
    have hc : Continuous (fun t : ℝ => p + t • (p-o.1)) := by fun_prop
    exact (hc.continuousAt (x := 0)).continuousWithinAt
      (isOpen_interior.mem_nhds (by simpa using hp))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hpos.and hmem).exists
  have hq : (p+t • (p-o.1),c) ∈ K := (interior_subset ht' : p+t • (p-o.1) ∈ locus K c)
  have hd : 0 < 1+t := by positivity
  have he : 1/(1+t)+t/(1+t)=1 := by rw [← add_div,div_self hd.ne']
  refine ⟨t/(1+t),div_pos ht hd,?_⟩
  have hh := h.1.2.1.convex.combo_self_interior_mem_interior hq ho
    (div_pos one_pos hd).le (div_pos ht hd) he
  convert hh using 1
  apply Prod.ext
  · change p + _ • (0 : Plane) = (1/(1+t)) • (p+t • (p-o.1)) + (t/(1+t)) • o.1
    rw [smul_zero,add_zero,smul_add,smul_smul,show 1/(1+t)*t=t/(1+t) by ring,
      smul_sub,add_assoc,sub_add_cancel,← add_smul,he,one_smul]
  change c+(t/(1+t)) • (o.2-c) = (1/(1+t)) • c+(t/(1+t)) • o.2
  rw [show 1/(1+t) = 1-t/(1+t) by linarith,smul_sub,sub_smul,one_smul]
  abel

theorem weighted_lift (h : InSquare B K) (ho : o ∈ interior K)
    (hu : u ≠ 0) (hc : OnRoute (interior (locus K c)) u p)
    (hb : WeakRoute (locus K b) u p) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Illuminates K (u,ε • (o.2-c)) (p,weighted c b) := by
  obtain ⟨s,hs,hs'⟩ := hc
  obtain ⟨t,ht,ht'⟩ := hb
  let r := (1/4)*s+(3/4)*t
  have hr : 0 < r := by unfold r; linarith
  obtain ⟨a,ha,ha'⟩ := region_step h ho hs'
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 4*r*ε < a := by
    have hc' : Continuous (fun ε : ℝ => 4*r*ε) := by fun_prop
    exact (hc'.continuousAt (x := 0)).continuousWithinAt (gt_mem_nhds (by simpa using ha))
  filter_upwards [hpos,hsmall] with ε hε hle
  have h0 : (p+s • u,c) ∈ K := (interior_subset hs' : p+s • u ∈ locus K c)
  have he : (4*r*ε)/a ≤ 1 := (div_le_one ha).mpr hle.le
  have hnew := h.1.2.1.convex.combo_interior_self_mem_interior ha' h0
    (div_pos (by positivity : 0 < 4*r*ε) ha) (sub_nonneg.mpr he) (by ring)
  rw [smul_add,add_right_comm,← add_smul,show 4*r*ε/a+(1-4*r*ε/a)=1 by ring,one_smul,
    smul_smul,div_mul_cancel₀ _ ha.ne'] at hnew
  have h1 : (p+t • u,b) ∈ K := ht'
  have hh := h.1.2.1.convex.combo_interior_self_mem_interior hnew h1
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  refine ⟨fun hz => hu (congrArg Prod.fst hz),r,hr,?_⟩
  convert hh using 1
  apply Prod.ext
  · change p+r • u = (1/4 : ℝ) • (p+s • u+ (4*r*ε) • (0 : Plane)) + (3/4 : ℝ) • (p+t • u)
    simp only [smul_zero,add_zero,r]
    module
  change weighted c b+r • (ε • (o.2-c)) =
    (1/4 : ℝ) • (c+(4*r*ε) • (o.2-c)) + (3/4 : ℝ) • b
  unfold weighted
  module

end ParallelPlanes
