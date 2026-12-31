-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Defs

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

variable {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)}

private def canMove (B : Set (Euc n)) (x d : Euc n) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • d ∈ B

private lemma ray_weights {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t / (s + t) + s / (s + t) = 1 := by
  rw [← add_div, add_comm t s, div_self (add_pos hs ht).ne']

private lemma mix_rays (x u v : Euc n) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (t / (s + t)) • (x + s • u) + (s / (s + t)) • (x + t • v) =
      x + (t / (s + t) * s) • (u + v) := by
  have he : s / (s + t) * t = t / (s + t) * s := by ring
  rw [smul_add, smul_add, smul_smul, smul_smul, he, add_add_add_comm,
    ← add_smul, ray_weights hs ht, one_smul, smul_add]

private lemma canMove_zero {x : Euc n} (hx : x ∈ B) : canMove B x 0 := by
  exact ⟨1, one_pos, by simpa using hx⟩

private lemma canMove_add (hB : Convex ℝ B) {x u v : Euc n}
    (hu : canMove B x u) (hv : canMove B x v) : canMove B x (u + v) := by
  obtain ⟨s, hs, hsu⟩ := hu
  obtain ⟨t, ht, htv⟩ := hv
  have hst := add_pos hs ht
  have hm := hB hsu htv (div_pos ht hst).le (div_pos hs hst).le (ray_weights hs ht)
  rw [mix_rays x u v hs ht] at hm
  exact ⟨t / (s + t) * s, mul_pos (div_pos ht hst) hs, hm⟩

private lemma canMove_pos_smul {x d : Euc n} {r : ℝ} (hr : 0 < r)
    (hd : canMove B x d) : canMove B x (r • d) := by
  obtain ⟨t, ht, htd⟩ := hd
  refine ⟨t / r, div_pos ht hr, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ hr.ne']
  exact htd

/-- The directions of line segments through a point form a vector space. -/
private def directionsAt (hB : Convex ℝ B) {x : Euc n} (hx : x ∈ B) :
    Submodule ℝ (Euc n) where
  carrier := {d | canMove B x d ∧ canMove B x (-d)}
  zero_mem' := by
    change canMove B x 0 ∧ canMove B x (-0)
    rw [neg_zero]
    exact ⟨canMove_zero hx, canMove_zero hx⟩
  add_mem' := by
    intro u v hu hv
    change canMove B x u ∧ canMove B x (-u) at hu
    change canMove B x v ∧ canMove B x (-v) at hv
    change canMove B x (u + v) ∧ canMove B x (-(u + v))
    rw [neg_add]
    exact ⟨canMove_add hB hu.1 hv.1, canMove_add hB hu.2 hv.2⟩
  smul_mem' := by
    intro r d hd
    change canMove B x d ∧ canMove B x (-d) at hd
    change canMove B x (r • d) ∧ canMove B x (-(r • d))
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · constructor
      · simpa only [neg_smul, smul_neg, neg_neg] using
          canMove_pos_smul (neg_pos.mpr hr) hd.2
      · rw [← neg_smul]
        exact canMove_pos_smul (neg_pos.mpr hr) hd.1
    · rw [zero_smul, neg_zero]
      exact ⟨canMove_zero hx, canMove_zero hx⟩
    · constructor
      · exact canMove_pos_smul hr hd.1
      · rw [← smul_neg]
        exact canMove_pos_smul hr hd.2

private lemma canMove_mix (hB : Convex ℝ B) {x y z d : Euc n} {a b : ℝ}
    (hz : z ∈ B) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : a • y + b • z = x) (hd : canMove B y d) :
    canMove B x d := by
  obtain ⟨t, ht, htd⟩ := hd
  have hm := hB htd hz ha.le hb hab
  rw [smul_add, smul_smul, add_right_comm, he] at hm
  exact ⟨a * t, mul_pos ha ht, hm⟩

private lemma directionsAt_lt (hB : Convex ℝ B) {x y z d : Euc n} {a b : ℝ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : a • y + b • z = x)
    (hd : canMove B x d) (hd' : canMove B x (-d)) (hstop : ¬ canMove B y d) :
    directionsAt hB hy < directionsAt hB hx := by
  refine lt_of_le_not_ge ?_ ?_
  · intro v hv
    change canMove B y v ∧ canMove B y (-v) at hv
    exact ⟨canMove_mix hB hz ha hb hab he hv.1,
      canMove_mix hB hz ha hb hab he hv.2⟩
  · intro hle
    have hv : d ∈ directionsAt hB hy :=
      hle (show d ∈ directionsAt hB hx from ⟨hd, hd'⟩)
    change canMove B y d ∧ canMove B y (-d) at hv
    exact hstop hv.1

/-- Compactness gives the last point of the body along a nonconstant ray. -/
private lemma ray_endpoint (hB : IsConvexBody B) {x d : Euc n}
    (hd : d ≠ 0) (hm : canMove B x d) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ B ∧ ¬ canMove B (x + t • d) d := by
  obtain ⟨s, hs, hxs⟩ := hm
  obtain ⟨R, hR⟩ := hB.isCompact.isBounded.exists_norm_le
  have hbound : ∀ t : ℝ, 0 ≤ t → x + t • d ∈ B → t ≤ (R + ‖x‖) / ‖d‖ := by
    intro t ht hxt
    apply (le_div_iff₀ (norm_pos_iff.mpr hd)).2
    calc
      t * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
      _ = ‖(x + t • d) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • d‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ R + ‖x‖ := add_le_add (hR _ hxt) le_rfl
  let D : Set ℝ :=
    Icc 0 ((R + ‖x‖) / ‖d‖) ∩ (fun t : ℝ => x + t • d) ⁻¹' B
  have hcont : Continuous (fun t : ℝ => x + t • d) := by fun_prop
  have hD : IsCompact D :=
    isCompact_Icc.inter_right (hB.isClosed.preimage hcont)
  have hsD : s ∈ D := ⟨⟨hs.le, hbound s hs.le hxs⟩, hxs⟩
  obtain ⟨t, ht, htmax⟩ := hD.exists_isMaxOn ⟨s, hsD⟩ continuous_id.continuousOn
  have htpos : 0 < t := lt_of_lt_of_le hs (htmax hsD)
  refine ⟨t, htpos, ht.2, ?_⟩
  rintro ⟨u, hu, huB⟩
  rw [add_assoc, ← add_smul] at huB
  have htu : t + u ∈ D :=
    ⟨⟨(add_pos htpos hu).le, hbound _ (add_pos htpos hu).le huB⟩, huB⟩
  have hle : t + u ≤ t := htmax htu
  exact (not_le_of_gt (lt_add_of_pos_right t hu)) hle

private lemma extreme_of_no_line {x : Euc n} (hx : x ∈ B)
    (h : ∀ d : Euc n, canMove B x d → canMove B x (-d) → d = 0) :
    x ∈ B.extremePoints ℝ := by
  have hpair : ∀ {u v : Euc n}, x ∈ openSegment ℝ u v →
      u ∈ B → v ∈ B → u = x ∧ v = x := by
    intro u v hseg hu hv
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    have h₁ : canMove B x (u - v) := by
      refine ⟨b, hb, ?_⟩
      have he₁ : x + b • (u - v) = u := by
        rw [← he, smul_sub]
        calc
          a • u + b • v + (b • u - b • v) = a • u + b • u := by abel
          _ = u := by rw [← add_smul, hab, one_smul]
      rw [he₁]
      exact hu
    have h₂ : canMove B x (-(u - v)) := by
      refine ⟨a, ha, ?_⟩
      have he₂ : x + a • (-(u - v)) = v := by
        rw [← he, smul_neg, smul_sub]
        calc
          a • u + b • v + -(a • u - a • v) = a • v + b • v := by abel
          _ = v := by rw [← add_smul, hab, one_smul]
      rw [he₂]
      exact hv
    have huv : u = v := sub_eq_zero.mp (h (u - v) h₁ h₂)
    subst v
    rw [← add_smul, hab, one_smul] at he
    exact ⟨he, he⟩
  refine ⟨hx, ?_⟩
  intro y hy z hz hseg
  obtain ⟨h₁, h₂⟩ := hpair hseg (by assumption) (by assumption)
  simp [h₁, h₂]

/-- Minkowski's theorem, by descent on the dimension of the directions
of segments through a point. -/
private lemma minkowski_extremePoints (hB : IsConvexBody B) :
    convexHull ℝ (B.extremePoints ℝ) = B := by
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ hx => hx.1) hB.convex
  let S := convexHull ℝ (B.extremePoints ℝ)
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have he : B.extremePoints ℝ ⊆ S := subset_convexHull ℝ _
  intro x hx
  change x ∈ S
  by_contra hn
  let P : ℕ → Prop := fun k =>
    ∃ (p : Euc n) (hp : p ∈ B), p ∉ S ∧
      Module.finrank ℝ (directionsAt hB.convex hp) = k
  have hex : ∃ k, P k := ⟨_, x, hx, hn, rfl⟩
  obtain ⟨p, hp, hnp, hk⟩ := Nat.find_spec hex
  have hmin : ∀ (y : Euc n) (hy : y ∈ B),
      directionsAt hB.convex hy < directionsAt hB.convex hp → y ∈ S := by
    intro y hy hlt
    by_contra hny
    have hle : Nat.find hex ≤ Module.finrank ℝ (directionsAt hB.convex hy) :=
      Nat.find_min' hex ⟨y, hy, hny, rfl⟩
    exact hlt.ne (Submodule.eq_of_le_of_finrank_le hlt.le (hk.le.trans hle))
  apply hnp
  apply he
  apply extreme_of_no_line hp
  intro d hd hd'
  by_contra hne
  obtain ⟨s, hs, hy, hys⟩ := ray_endpoint hB hne hd
  obtain ⟨t, ht, hz, hzs⟩ := ray_endpoint hB (neg_ne_zero.mpr hne) hd'
  have ha : 0 < t / (s + t) := div_pos ht (add_pos hs ht)
  have hb : 0 < s / (s + t) := div_pos hs (add_pos hs ht)
  have hab := ray_weights hs ht
  have hmix :
      (t / (s + t)) • (p + s • d) + (s / (s + t)) • (p + t • (-d)) = p := by
    rw [mix_rays p d (-d) hs ht, add_neg_cancel, smul_zero, add_zero]
  have hyS : p + s • d ∈ S :=
    hmin _ hy (directionsAt_lt hB.convex hp hy hz ha hb.le hab hmix hd hd' hys)
  have hzS : p + t • (-d) ∈ S := by
    apply hmin _ hz
    apply directionsAt_lt hB.convex hp hz hy hb ha.le
      ((add_comm _ _).trans hab) ((add_comm _ _).trans hmix) hd' _ hzs
    simpa only [neg_neg] using hd
  have hm := hS hyS hzS ha.le hb.le hab
  rw [hmix] at hm
  exact hnp hm

private lemma extend_from_extreme {S : Set (Euc n)} (hB : IsConvexBody B)
    (hS : Convex ℝ S) (he : B.extremePoints ℝ ⊆ S) : B ⊆ S := by
  have hM : convexHull ℝ (B.extremePoints ℝ) = B :=
    minkowski_extremePoints hB
  rw [← hM]
  exact convexHull_min he hS

private lemma mix_fixed_fst (hK : Convex ℝ K) {p q : Euc n} {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : (c,x) ∈ slice K p) (hy : (c,y) ∈ slice K q) :
    (c, a * x + b * y) ∈ slice K (a • p + b • q) := by
  have hm : (a * c + b * c, a * x + b * y) ∈ slice K (a • p + b • q) :=
    hK (show (p,(c,x)) ∈ K from hx) (show (q,(c,y)) ∈ K from hy) ha hb hab
  rw [← add_mul, hab, one_mul] at hm
  exact hm

private lemma mix_fixed_snd (hK : Convex ℝ K) {p q : Euc n} {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : (x,c) ∈ slice K p) (hy : (y,c) ∈ slice K q) :
    (a * x + b * y, c) ∈ slice K (a • p + b • q) := by
  have hm : (a * x + b * y, a * c + b * c) ∈ slice K (a • p + b • q) :=
    hK (show (p,(x,c)) ∈ K from hx) (show (q,(y,c)) ∈ K from hy) ha hb hab
  rw [← add_mul, hab, one_mul] at hm
  exact hm

private lemma mix_fourSides (hK : Convex ℝ K) {p q : Euc n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : FourSides (slice K p)) (hq : FourSides (slice K q)) :
    FourSides (slice K (a • p + b • q)) := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩, ⟨d, hd⟩, ⟨u, hu⟩⟩ := hp
  obtain ⟨⟨l', hl'⟩, ⟨r', hr'⟩, ⟨d', hd'⟩, ⟨u', hu'⟩⟩ := hq
  exact ⟨⟨a * l + b * l', mix_fixed_fst hK ha hb hab hl hl'⟩,
    ⟨a * r + b * r', mix_fixed_fst hK ha hb hab hr hr'⟩,
    ⟨a * d + b * d', mix_fixed_snd hK ha hb hab hd hd'⟩,
    ⟨a * u + b * u', mix_fixed_snd hK ha hb hab hu hu'⟩⟩

theorem extend_sides (h : InSquare B K) (hs : HitsSides B K) :
    ∀ p ∈ B, FourSides (slice K p) := by
  have hc : Convex ℝ {p | FourSides (slice K p)} := by
    intro p hp q hq a b ha hb hab
    exact mix_fourSides h.1.2.1.convex ha hb hab hp hq
  intro p hp
  exact extend_from_extreme h.1.1 hc (fun x hx => hs x hx) hp

private lemma corner_contacts {F : Set Z} {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hf : FourSides F) :
    (∃ y, (c,y) ∈ F) ∧ (∃ x, (x,c) ∈ F) := by
  rcases hc with rfl | rfl
  · exact ⟨hf.1, hf.2.2.1⟩
  · exact ⟨hf.2.1, hf.2.2.2⟩

private lemma second_contact {F : Set Z} {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hf : FourSides F) (hi : Incident F (c,c)) :
    (∃ y, (c,y) ∈ F ∧ y ≠ c) ∨ (∃ x, (x,c) ∈ F ∧ x ≠ c) := by
  by_cases hcc : (c,c) ∈ F
  · obtain ⟨⟨x,y⟩, hxy, hne, hside⟩ := hi hcc
    change x = c ∨ y = c at hside
    rcases hside with hx | hy
    · subst x
      exact Or.inl ⟨y, hxy, fun hy => hne (Prod.ext rfl hy)⟩
    · subst y
      exact Or.inr ⟨x, hxy, fun hx => hne (Prod.ext hx rfl)⟩
  · obtain ⟨y, hy⟩ := (corner_contacts hc hf).1
    refine Or.inl ⟨y, hy, ?_⟩
    intro he
    subst y
    exact hcc hy

private lemma mix_ne_endpoint {a b c x y : ℝ} (hc : c = 0 ∨ c = 1)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hne : x ≠ c) :
    a * x + b * y ≠ c := by
  rcases hc with rfl | rfl
  · have hx' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
    exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha hx') (mul_nonneg hb hy.1))
  · have hx' : x < 1 := lt_of_le_of_ne hx.2 hne
    have hlt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)
    rw [mul_one, mul_one, hab] at hlt
    exact ne_of_lt hlt

private lemma slice_in_square (h : InSquare B K) {p : Euc n} {z : Z}
    (hz : z ∈ slice K p) : z ∈ square :=
  (h.2 (show (p,z) ∈ K from hz)).2

private lemma mix_incident (h : InSquare B K) {p q : Euc n} {a b c : ℝ}
    (hc : c = 0 ∨ c = 1) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : FourSides (slice K p)) (hq : FourSides (slice K q))
    (hi : Incident (slice K p) (c,c)) :
    Incident (slice K (a • p + b • q)) (c,c) := by
  intro _
  obtain ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ := corner_contacts hc hq
  have hK := h.1.2.1.convex
  rcases second_contact hc hp hi with ⟨u, hu, hne⟩ | ⟨v, hv, hne⟩
  · have hne' : a * u + b * y ≠ c :=
      mix_ne_endpoint hc ha hb hab (slice_in_square h hu).2
        (slice_in_square h hy).2 hne
    exact ⟨(c, a * u + b * y), mix_fixed_fst hK ha.le hb hab hu hy,
      fun he => hne' (congrArg Prod.snd he), Or.inl rfl⟩
  · have hne' : a * v + b * x ≠ c :=
      mix_ne_endpoint hc ha hb hab (slice_in_square h hv).1
        (slice_in_square h hx).1 hne
    exact ⟨(a * v + b * x, c), mix_fixed_snd hK ha.le hb hab hv hx,
      fun he => hne' (congrArg Prod.fst he), Or.inr rfl⟩

theorem extend_incident (h : InSquare B K) (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1)) :
    ∀ p ∈ B, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1) := by
  let S : Set (Euc n) := {p | FourSides (slice K p) ∧
    Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1)}
  have hc : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    rcases ha.eq_or_lt with ha0 | hap
    · have hb1 : b = 1 := by
        simpa only [← ha0, zero_add] using hab
      rw [← ha0, hb1, zero_smul, one_smul, zero_add]
      exact hq
    · change FourSides (slice K p) ∧
        Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1) at hp
      change FourSides (slice K q) ∧
        Incident (slice K q) (0,0) ∧ Incident (slice K q) (1,1) at hq
      exact ⟨mix_fourSides h.1.2.1.convex hap.le hb hab hp.1 hq.1,
        mix_incident h (Or.inl rfl) hap hb hab hp.1 hq.1 hp.2.1,
        mix_incident h (Or.inr rfl) hap hb hab hp.1 hq.1 hp.2.2⟩
  have he : B.extremePoints ℝ ⊆ S := by
    intro p hp
    exact ⟨hs p hp, hi p hp⟩
  intro p hp
  have hmem : p ∈ S := extend_from_extreme h.1.1 hc he hp
  exact hmem.2

end ParallelPlanes
