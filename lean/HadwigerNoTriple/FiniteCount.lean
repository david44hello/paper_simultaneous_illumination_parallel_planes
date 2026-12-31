-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import HadwigerNoTriple.Comb
public import HadwigerNoTriple.MeasurePass

/-!
# Section 14: Finite-Set Light Count and Connected-Support Gain (Proposition 14.1)

Proves Section 14 of version 2 of the paper:
- `exists_odd_pairing`, `litMap`, `shiftMap`, `validPartialMaps_lit_shift`, `odd_count_ineq`:
  shared odd-component pairing and finite image counting machinery (`\eqref{L-count}`).
- `finite_odd_bound` (`\eqref{L-odd}`): for odd `T ⊆ S` (`#T = 2p + 1`) with no lit triple
  and finite `F ⊆ int K`, `#(F + T) ≥ (p + 1) · #F`.
- `finite_light_bound`: `#(F + S) ≥ m(S) · #F` for all finite `F ⊆ int K`, hence
  `m(S) ≤ V_μ(S)` for every interior Borel probability measure `μ`.
- `proposition_13_1_proof` (`\label{L-connected}`): for extreme no-lit-triple `S` with a
  compatible pair and connected `C = int K ∩ supp μ`, there exists nonempty relatively open
  `W ⊆ C` depending only on `K, C, S` with `V_μ(S) ≥ m(S) + 2^{-#S} μ(W)`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.FiniteCount

section OddPairingAndCount

/-- A short pair in `T`: distinct points `x, y` with `2 • (y - x) ∈ int K - int K`. -/
def IsShortPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ v ∈ interior K, ∃ v' ∈ interior K, (2 : ℝ) • (y - x) = v' - v

theorem IsShortPair.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y : E} (h : IsShortPair K x y) : IsShortPair K y x := by
  obtain ⟨hne, v, hv, v', hv', heq⟩ := h
  refine ⟨hne.symm, v', hv', v, hv, ?_⟩
  have : (2 : ℝ) • (x - y) = -((2 : ℝ) • (y - x)) := by rw [← smul_neg, neg_sub]
  rw [this, heq, neg_sub]

/-- Short pairs in a no-lit-triple set `T ⊆ ∂K` are pairwise disjoint (form a matching). -/
theorem short_pairs_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T : Set E}
    (hT : T ⊆ frontier K) (hNoT : NoLitTriple K T)
    {x y z : E} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy : IsShortPair K x y) (hxz : IsShortPair K x z) : y = z := by
  by_contra hyz
  obtain ⟨hxy_ne, v, hv, v', hv', hveq⟩ := hxy
  obtain ⟨hxz_ne, w, hw, w', hw', hweq⟩ := hxz
  let u : E := (1 / 2 : ℝ) • (v + w) - x
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmem : x ∈ interior K := by
      have hx_eq : x = (1 / 2 : ℝ) • (v + w) := (sub_eq_zero.mp h0).symm
      rw [hx_eq, smul_add]
      exact hK.1.interior hv hw (by norm_num) (by norm_num) (by norm_num)
    exact (hT hx).2 hmem
  have hill_x : Illuminates K u x := by
    refine ⟨hu_ne, 1, one_pos, ?_⟩
    rw [one_smul]
    have : x + u = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w := by dsimp [u]; rw [smul_add]; abel
    rw [this]
    exact hK.1.interior hv hw (by norm_num) (by norm_num) (by norm_num)
  have hill_y : Illuminates K u y := by
    refine ⟨hu_ne, 1, one_pos, ?_⟩
    rw [one_smul]
    have : y + u = (1 / 2 : ℝ) • v' + (1 / 2 : ℝ) • w := by
      have h1 : y - x = (1 / 2 : ℝ) • (v' - v) := by
        rw [← hveq, smul_smul]; norm_num
      dsimp [u]
      calc y + ((1 / 2 : ℝ) • (v + w) - x) = (y - x) + (1 / 2 : ℝ) • (v + w) := by abel
        _ = (1 / 2 : ℝ) • (v' - v) + (1 / 2 : ℝ) • (v + w) := by rw [h1]
        _ = (1 / 2 : ℝ) • v' + (1 / 2 : ℝ) • w := by rw [smul_sub, smul_add]; abel
    rw [this]
    exact hK.1.interior hv' hw (by norm_num) (by norm_num) (by norm_num)
  have hill_z : Illuminates K u z := by
    refine ⟨hu_ne, 1, one_pos, ?_⟩
    rw [one_smul]
    have : z + u = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w' := by
      have h1 : z - x = (1 / 2 : ℝ) • (w' - w) := by
        rw [← hweq, smul_smul]; norm_num
      dsimp [u]
      calc z + ((1 / 2 : ℝ) • (v + w) - x) = (z - x) + (1 / 2 : ℝ) • (v + w) := by abel
        _ = (1 / 2 : ℝ) • (w' - w) + (1 / 2 : ℝ) • (v + w) := by rw [h1]
        _ = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w' := by rw [smul_sub, smul_add]; abel
    rw [this]
    exact hK.1.interior hv hw' (by norm_num) (by norm_num) (by norm_num)
  rcases hNoT u x hx y hy z hz hill_x hill_y hill_z with h | h | h
  · exact hxy_ne h
  · exact hxz_ne h
  · exact hyz h

/-- Existence of a pairing `e : Comb.PairedLabel p ≃ T` on an odd finset `T` (`#T = 2p + 1`)
extending any partial matching relation `R` (symmetric, irreflexive, functional). -/
private theorem exists_pairing_extending_matching {α : Type*} [DecidableEq α]
    (p : ℕ) (T : Finset α) (hcard : T.card = 2 * p + 1)
    (R : α → α → Prop) (hR_irrefl : ∀ x, ¬ R x x)
    (hR_symm : ∀ x y, R x y → R y x)
    (hR_uniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, R x y → R x z → y = z) :
    ∃ e : Comb.PairedLabel p ≃ T,
      ∀ u v : Comb.PairedLabel p, R (e u).1 (e v).1 →
        ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b) := by
  induction p generalizing T with
  | zero =>
    have h1 : T.card = 1 := by omega
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨{
      toFun := fun _ => ⟨z, Finset.mem_singleton_self z⟩
      invFun := fun _ => none
      left_inv := fun u => by rcases u with _ | ⟨k, _⟩; rfl; exact k.elim0
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.2).symm
    }, fun u v hR => ?_⟩
    rcases u with _ | ⟨k, _⟩
    · rcases v with _ | ⟨k', _⟩
      · exact (hR_irrefl z hR).elim
      · exact k'.elim0
    · exact k.elim0
  | succ p ih =>
    -- Pick a pair `(a, b)` in `T`: if any `R`-pair exists in `T`, pick it; else any two distinct elements!
    have hpair : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
        ∀ x ∈ T, ∀ y ∈ T, R x y → (x ∈ ({a, b} : Finset α) ↔ y ∈ ({a, b} : Finset α)) := by
      by_cases hex : ∃ a ∈ T, ∃ b ∈ T, R a b
      · obtain ⟨a, ha, b, hb, hab⟩ := hex
        refine ⟨a, ha, b, hb, fun h => hR_irrefl a (h ▸ hab), fun x hx y hy hxy => ?_⟩
        constructor
        · intro hxin
          rcases Finset.mem_insert.mp hxin with hxa | hxb
          · rw [hxa] at hxy
            have hyb := hR_uniq a ha y hy b hb hxy hab
            rw [hyb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          · rw [Finset.mem_singleton.mp hxb] at hxy
            have hya := hR_uniq b hb y hy a ha hxy (hR_symm a b hab)
            rw [hya]; exact Finset.mem_insert_self a {b}
        · intro hyin
          rcases Finset.mem_insert.mp hyin with hya | hyb
          · rw [hya] at hxy
            have hxb := hR_uniq a ha x hx b hb (hR_symm x a hxy) hab
            rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          · rw [Finset.mem_singleton.mp hyb] at hxy
            have hxa := hR_uniq b hb x hx a ha (hR_symm x b hxy) (hR_symm a b hab)
            rw [hxa]; exact Finset.mem_insert_self a {b}
      · push Not at hex
        have hgt : 1 < T.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact ⟨a, ha, b, hb, hab, fun x hx y hy hxy => (hex x hx y hy hxy).elim⟩
    obtain ⟨a, ha, b, hb, hab, hclosed⟩ := hpair
    let T' := (T.erase a).erase b
    have hT'_sub : T' ⊆ T := (Finset.erase_subset b _).trans (Finset.erase_subset a T)
    have hb_in : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hT'_card : T'.card = 2 * p + 1 := by
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha]; omega
    obtain ⟨e', he'⟩ := ih T' hT'_card (fun x hx y hy z hz =>
      hR_uniq x (hT'_sub hx) y (hT'_sub hy) z (hT'_sub hz))
    have hmem_iff : ∀ x : α, x ∈ T ↔ x = a ∨ x = b ∨ x ∈ T' := fun x => by
      simp only [T', Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · by_cases hxb : x = b
        · subst hxb; simp [hb]
        · simp [hxa, hxb]
    -- Extend `e'` by placing `(a, b)` at pair `Fin.last p` (false ↦ a, true ↦ b)!
    let toF : Comb.PairedLabel (p + 1) → T
      | none => ⟨(e' none).1, hT'_sub (e' none).2⟩
      | some (k, bl) =>
        if hk : k.1 < p then
          ⟨(e' (some (⟨k.1, hk⟩, bl))).1, hT'_sub (e' (some (⟨k.1, hk⟩, bl))).2⟩
        else if bl = false then ⟨a, ha⟩ else ⟨b, hb⟩
    let invF : T → Comb.PairedLabel (p + 1) := fun x =>
      if hxa : x.1 = a then some (Fin.last p, false)
      else if hxb : x.1 = b then some (Fin.last p, true)
      else
        have hx' : x.1 ∈ T' := by
          have := (hmem_iff x.1).mp x.2; tauto
        match e'.symm ⟨x.1, hx'⟩ with
        | none => none
        | some (k, bl) => some (k.castSucc, bl)
    have hnot_ab : ∀ w : Comb.PairedLabel p, (e' w).1 ≠ a ∧ (e' w).1 ≠ b := fun w =>
      ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (h ▸ (e' w).2)).2).1 rfl,
       fun h => (Finset.mem_erase.mp (h ▸ (e' w).2)).1 rfl⟩
    have hleft : Function.LeftInverse invF toF := by
      intro u
      rcases u with _ | ⟨k, bl⟩
      · obtain ⟨hne_a, hne_b⟩ := hnot_ab none
        dsimp only [toF, invF]
        simp only [hne_a, hne_b, ↓reduceDIte]
        have hsub_eq : (⟨(e' none).1, (by have := (hmem_iff (e' none).1).mp (hT'_sub (e' none).2); tauto)⟩ : T') =
            e' none := Subtype.ext rfl
        rw [hsub_eq, Equiv.symm_apply_apply]
      · dsimp only [toF]
        by_cases hk : k.1 < p
        · simp only [hk, ↓reduceDIte]
          obtain ⟨hne_a, hne_b⟩ := hnot_ab (some (⟨k.1, hk⟩, bl))
          dsimp only [invF]
          simp only [hne_a, hne_b, ↓reduceDIte]
          have hsub_eq : (⟨(e' (some (⟨k.1, hk⟩, bl))).1,
              (by have := (hmem_iff (e' (some (⟨k.1, hk⟩, bl))).1).mp (hT'_sub (e' (some (⟨k.1, hk⟩, bl))).2); tauto)⟩ : T') =
              e' (some (⟨k.1, hk⟩, bl)) := Subtype.ext rfl
          rw [hsub_eq, Equiv.symm_apply_apply]
          dsimp only; congr 1
        · simp only [hk, ↓reduceDIte]
          have hk_eq : k = Fin.last p := Fin.ext (by dsimp [Fin.last]; omega)
          cases bl
          · simp only [↓reduceIte, invF, ↓reduceDIte, hk_eq]
          · simp only [Bool.true_eq_false, ↓reduceIte, invF, hab.symm, ↓reduceDIte, hk_eq]
    have hright : Function.RightInverse invF toF := by
      intro x
      dsimp only [invF]
      by_cases hxa : x.1 = a
      · simp only [hxa, ↓reduceDIte, toF, Fin.val_last, lt_self_iff_false, ↓reduceIte]
        exact Subtype.ext hxa.symm
      · by_cases hxb : x.1 = b
        · have hba : b ≠ a := hab.symm
          simp only [hxb, hba, ↓reduceDIte, toF, Fin.val_last, lt_self_iff_false,
            Bool.true_eq_false, ↓reduceIte]
          exact Subtype.ext hxb.symm
        · simp only [hxa, hxb, ↓reduceDIte]
          have hx' : x.1 ∈ T' := by have := (hmem_iff x.1).mp x.2; tauto
          generalize hsym : e'.symm ⟨x.1, hx'⟩ = w
          have hw : e' w = ⟨x.1, hx'⟩ := by rw [← hsym, Equiv.apply_symm_apply]
          rcases w with _ | ⟨k, bl⟩
          · dsimp only [toF]
            have hval : (e' none).1 = x.1 := congrArg Subtype.val hw
            exact Subtype.ext hval
          · dsimp only [toF]
            have hk : (k.castSucc : Fin (p + 1)).1 < p := k.2
            simp only [hk, ↓reduceDIte]
            have hval : (e' (some (⟨k.castSucc.1, hk⟩, bl))).1 = x.1 := congrArg Subtype.val hw
            exact Subtype.ext hval
    refine ⟨⟨toF, invF, hleft, hright⟩, fun u v hR => ?_⟩
    have hto_in : ∀ w : Comb.PairedLabel (p + 1),
        (toF w).1 ∈ ({a, b} : Finset α) ↔ ∃ bl : Bool, w = some (Fin.last p, bl) := by
      intro w
      rcases w with _ | ⟨k, bl⟩
      · constructor
        · intro hmem
          obtain ⟨hna, hnb⟩ := hnot_ab none
          rcases Finset.mem_insert.mp hmem with h | h
          · exact (hna h).elim
          · exact (hnb (Finset.mem_singleton.mp h)).elim
        · rintro ⟨_, h⟩; cases h
      · dsimp only [toF]
        by_cases hk : k.1 < p
        · simp only [hk, ↓reduceDIte]
          constructor
          · intro hmem
            obtain ⟨hna, hnb⟩ := hnot_ab (some (⟨k.1, hk⟩, bl))
            rcases Finset.mem_insert.mp hmem with h | h
            · exact (hna h).elim
            · exact (hnb (Finset.mem_singleton.mp h)).elim
          · rintro ⟨_, h⟩
            have h1 := congrArg (fun x => match x with | some (j, _) => j.1 | none => 0) h
            dsimp [Fin.last] at h1; omega
        · simp only [hk, ↓reduceDIte]
          have hk_eq : k = Fin.last p := Fin.ext (by dsimp [Fin.last]; omega)
          cases bl
          · simp only [↓reduceIte, Finset.mem_insert_self, true_iff]
            exact ⟨false, by rw [hk_eq]⟩
          · simp only [Bool.true_eq_false, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              or_true, true_iff]
            exact ⟨true, by rw [hk_eq]⟩
    by_cases huab : (toF u).1 ∈ ({a, b} : Finset α)
    · have hvab : (toF v).1 ∈ ({a, b} : Finset α) := (hclosed _ (toF u).2 _ (toF v).2 hR).mp huab
      obtain ⟨bu, rfl⟩ := (hto_in u).mp huab
      obtain ⟨bv, rfl⟩ := (hto_in v).mp hvab
      have hne_b : bu ≠ bv := by
        rintro rfl; exact hR_irrefl _ hR
      refine ⟨Fin.last p, bu, rfl, ?_⟩
      cases bu <;> cases bv
      · exact (hne_b rfl).elim
      · rfl
      · rfl
      · exact (hne_b rfl).elim
    · have hvab : (toF v).1 ∉ ({a, b} : Finset α) := fun hv =>
        huab ((hclosed _ (toF u).2 _ (toF v).2 hR).mpr hv)
      -- Both `u` and `v` come from `T'`, pull back through `e'`
      have hpull : ∀ w : Comb.PairedLabel (p + 1), (toF w).1 ∉ ({a, b} : Finset α) →
          ∃ w' : Comb.PairedLabel p, (e' w').1 = (toF w).1 ∧
            match w' with
            | none => w = none
            | some (k, bl) => w = some (k.castSucc, bl) := by
        intro w hw
        rcases w with _ | ⟨k, bl⟩
        · exact ⟨none, rfl, rfl⟩
        · have hk : k.1 < p := by
            by_contra hnot
            apply hw; exact (hto_in (some (k, bl))).mpr ⟨bl, by congr 1; ext; dsimp [Fin.last]; omega; rfl⟩
          refine ⟨some (⟨k.1, hk⟩, bl), ?_, ?_⟩
          · dsimp only [toF]; simp [hk]
          · congr 1
      obtain ⟨u', hu'_eq, hu'_m⟩ := hpull u huab
      obtain ⟨v', hv'_eq, hv'_m⟩ := hpull v hvab
      have hR' : R (e' u').1 (e' v').1 := by rw [hu'_eq, hv'_eq]; exact hR
      obtain ⟨k, bl, rfl, rfl⟩ := he' u' v' hR'
      exact ⟨k.castSucc, bl, hu'_m, hv'_m⟩

/-- Every odd no-lit-triple `T ⊆ ∂K` (`#T = 2p + 1`) admits a pairing `e : Comb.PairedLabel p ≃ T`
such that every short pair in `T` is one of the `p` mate pairs. -/
theorem exists_odd_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    {p : ℕ} (hcard : T.card = 2 * p + 1) :
    ∃ e : Comb.PairedLabel p ≃ T,
      ∀ u v : Comb.PairedLabel p, IsShortPair K (e u).1 (e v).1 →
        ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b) :=
  exists_pairing_extending_matching p T hcard (IsShortPair K)
    (fun _ h => h.1 rfl) (fun _ _ h => h.symm)
    (fun _ hx _ hy _ hz => short_pairs_unique hK hT hNoT hx hy hz)

/-- The illumination partial map `L_t` on `Comb.PairedLabel p`: `L_t u = some v` iff
`v ≠ u` and `t - e u` illuminates `e v`. -/
noncomputable def litMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) (t : E)
    (u : Comb.PairedLabel p) : Option (Comb.PairedLabel p) :=
  if h : ∃ v : Comb.PairedLabel p, v ≠ u ∧ Illuminates K (t - (e u).1) (e v).1 then
    some (Classical.choose h)
  else none

/-- The translate-shift partial map `D_t` on `Comb.PairedLabel p`: `D_t u = some v` iff
`v ≠ u` and `t + e v - e u ∈ F`. -/
noncomputable def shiftMap {E : Type*} [AddCommGroup E]
    (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T) (t : E)
    (u : Comb.PairedLabel p) : Option (Comb.PairedLabel p) :=
  if h : ∃ v : Comb.PairedLabel p, v ≠ u ∧ t + (e v).1 - (e u).1 ∈ F then
    some (Classical.choose h)
  else none

/-- Characterization of `litMap`: under `NoLitTriple K T` and `t ∈ int K`, `t - e u` illuminates
at most one `e v` with `v ≠ u`. -/
theorem litMap_eq_some_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T : Finset E} (hT : (T : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (T : Set E)) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    {t : E} (ht : t ∈ interior K) (u v : Comb.PairedLabel p) :
    litMap K e t u = some v ↔ v ≠ u ∧ Illuminates K (t - (e u).1) (e v).1 := by
  have hu_lit : Illuminates K (t - (e u).1) (e u).1 := by
    have hne : (e u).1 ≠ t := fun h => (hT (e u).2).2 (h ▸ ht)
    exact illuminates_sub_of_mem_interior hne ht
  constructor
  · intro h
    unfold litMap at h
    split_ifs at h with hex
    have hv : Classical.choose hex = v := Option.some.inj h
    rw [← hv]; exact Classical.choose_spec hex
  · rintro ⟨hvu, hlit⟩
    have hex : ∃ w, w ≠ u ∧ Illuminates K (t - (e u).1) (e w).1 := ⟨v, hvu, hlit⟩
    unfold litMap; simp only [hex, ↓reduceDIte]
    congr 1
    set w := Classical.choose hex
    have hw : w ≠ u ∧ Illuminates K (t - (e u).1) (e w).1 := Classical.choose_spec hex
    by_contra hne
    have h1 : (e u).1 ≠ (e v).1 := fun h => hvu (e.injective (Subtype.ext h.symm))
    have h2 : (e u).1 ≠ (e w).1 := fun h => hw.1 (e.injective (Subtype.ext h.symm))
    have h3 : (e v).1 ≠ (e w).1 := fun h => hne (e.injective (Subtype.ext h.symm))
    rcases hNoT (t - (e u).1) (e u).1 (e u).2 (e v).1 (e v).2 (e w).1 (e w).2
      hu_lit hlit hw.2 with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h

/-- Characterization of `shiftMap`: `D_t u = some v ↔ v ≠ u ∧ t + e v - e u ∈ F`. -/
theorem shiftMap_eq_some_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T F : Finset E} (hT : (T : Set E) ⊆ frontier K)
    (hNoT : NoLitTriple K (T : Set E)) (hF : (F : Set E) ⊆ interior K)
    {p : ℕ} (e : Comb.PairedLabel p ≃ T) {t : E} (ht : t ∈ interior K)
    (u v : Comb.PairedLabel p) :
    shiftMap F e t u = some v ↔ v ≠ u ∧ t + (e v).1 - (e u).1 ∈ F := by
  have himp_lit : ∀ w : Comb.PairedLabel p, w ≠ u → t + (e w).1 - (e u).1 ∈ F →
      Illuminates K (t - (e u).1) (e w).1 := by
    intro w _ hmem
    have hne : t - (e u).1 ≠ 0 := fun h => (hT (e u).2).2 ((sub_eq_zero.mp h) ▸ ht)
    refine ⟨hne, 1, one_pos, ?_⟩
    rw [one_smul]
    have : (e w).1 + (t - (e u).1) = t + (e w).1 - (e u).1 := by abel
    rw [this]; exact hF hmem
  constructor
  · intro h
    unfold shiftMap at h
    split_ifs at h with hex
    have hv : Classical.choose hex = v := Option.some.inj h
    rw [← hv]; exact Classical.choose_spec hex
  · rintro ⟨hvu, hmem⟩
    have hex : ∃ w, w ≠ u ∧ t + (e w).1 - (e u).1 ∈ F := ⟨v, hvu, hmem⟩
    unfold shiftMap; simp only [hex, ↓reduceDIte]
    congr 1
    set w := Classical.choose hex
    have hw := Classical.choose_spec hex
    have h1 := (litMap_eq_some_iff hT hNoT e ht u w).mpr ⟨hw.1, himp_lit w hw.1 hw.2⟩
    have h2 := (litMap_eq_some_iff hT hNoT e ht u v).mpr ⟨hvu, himp_lit v hvu hmem⟩
    exact Option.some.inj (h1.symm.trans h2)

/-- `litMap` and `shiftMap` satisfy `Comb.ValidPartialMaps` at every `t ∈ F` when `e` extends
short pairs! -/
theorem validPartialMaps_lit_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b))
    {t : E} (ht : t ∈ F) :
    Comb.ValidPartialMaps (litMap K e t) (shiftMap F e t) := by
  have ht_int : t ∈ interior K := hF ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `sub`: `D_t u = some v → L_t u = some v`
    intro u v hD
    obtain ⟨hvu, hmem⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int u v).mp hD
    refine (litMap_eq_some_iff hT hNoT e ht_int u v).mpr ⟨hvu, ?_⟩
    have hne : t - (e u).1 ≠ 0 := fun h => (hT (e u).2).2 ((sub_eq_zero.mp h) ▸ ht_int)
    refine ⟨hne, 1, one_pos, ?_⟩
    rw [one_smul]
    have : (e v).1 + (t - (e u).1) = t + (e v).1 - (e u).1 := by abel
    rw [this]; exact hF hmem
  · -- `irrefl`
    intro u hL
    exact ((litMap_eq_some_iff hT hNoT e ht_int u u).mp hL).1 rfl
  · -- `no_tri`: no directed triangle in `D_t`
    intro u v w huv hvw hwu
    obtain ⟨hvu, h1⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int u v).mp huv
    obtain ⟨hwv, h2⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int v w).mp hvw
    obtain ⟨huw, h3⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int w u).mp hwu
    let a : E := (1 / 3 : ℝ) • ((e u).1 + (e v).1 + (e w).1)
    let dir : E := t - a
    have hdir_ne : dir ≠ 0 := by
      intro h0
      have hta : t = a := sub_eq_zero.mp h0
      -- `a` lies in `K` (convex combination of `e u, e v, e w`), wait: what if `a ∈ int K`?
      -- Even simpler: if `dir = 0`, then `e u + (t - a) = e u ∉ int K`, contradiction with below!
      have hmem_u : (e u).1 + dir ∈ interior K := by
        have heq : (e u).1 + dir = (2 / 3 : ℝ) • (t + (e u).1 - (e w).1) +
            (1 / 3 : ℝ) • (t + (e w).1 - (e v).1) := by
          dsimp [dir, a]; rw [smul_add, smul_add, smul_sub, smul_sub, smul_add, smul_add]
          module
        rw [heq]
        exact hK.1.interior (hF h3) (hF h2) (by norm_num) (by norm_num) (by norm_num)
      rw [h0, add_zero] at hmem_u
      exact (hT (e u).2).2 hmem_u
    have hill : ∀ x y z : Comb.PairedLabel p,
        t + (e x).1 - (e z).1 ∈ F → t + (e z).1 - (e y).1 ∈ F →
        a = (1 / 3 : ℝ) • ((e x).1 + (e y).1 + (e z).1) →
        Illuminates K dir (e x).1 := by
      intro x y z hxz hzy ha_eq
      refine ⟨hdir_ne, 1, one_pos, ?_⟩
      rw [one_smul]
      have heq : (e x).1 + dir = (2 / 3 : ℝ) • (t + (e x).1 - (e z).1) +
          (1 / 3 : ℝ) • (t + (e z).1 - (e y).1) := by
        dsimp [dir]; rw [ha_eq]; module
      rw [heq]
      exact hK.1.interior (hF hxz) (hF hzy) (by norm_num) (by norm_num) (by norm_num)
    have hlu := hill u v w h3 h2 rfl
    have hlv := hill v w u h1 h3 (by dsimp [a]; congr 1; abel)
    have hlw := hill w u v h2 h1 (by dsimp [a]; congr 1; abel)
    rcases hNoT dir (e u).1 (e u).2 (e v).1 (e v).2 (e w).1 (e w).2 hlu hlv hlw with h | h | h
    · exact hvu (e.injective (Subtype.ext h.symm))
    · exact huw (e.injective (Subtype.ext h))
    · exact hwv (e.injective (Subtype.ext h.symm))
  · -- `sep_recip`: reciprocal `D_t` pair is a short pair, hence paired by `e`
    intro u v huv hvu
    obtain ⟨hne, h1⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int u v).mp huv
    obtain ⟨_, h2⟩ := (shiftMap_eq_some_iff hT hNoT hF e ht_int v u).mp hvu
    refine he u v ⟨fun h => hne (e.injective (Subtype.ext h.symm)),
      t + (e u).1 - (e v).1, hF h2, t + (e v).1 - (e u).1, hF h1, ?_⟩
    module

/-- The uncounted points `J_q` in `(F + T) \ (F + Q_q)` that have no representation `t + e a`
with `t ∈ F` and `a ∈ Comb.Uset (litMap K e t) q`. -/
noncomputable def uncountedSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (K : Set E) (F : Finset E) {T : Finset E} {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (q : Fin p → Bool) : Finset E :=
  ((F + T) \ (F + (Comb.Qset q).image (fun u => (e u).1))).filter (fun z =>
    ∀ t ∈ F, ∀ a ∈ Comb.Uset (litMap K e t) q, t + (e a).1 ≠ z)

/-- **Finite image count `\eqref{L-count}`:** For every choice `q : Fin p → Bool`,
`(2p + 1) * #F + ∑_{t ∈ F} Φ(q; t) + 2 * #J_q ≤ 2 * #(F + T)`. -/
theorem odd_count_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {K : Set E} (hK : IsConvexBody K) {T F : Finset E}
    (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    (hF : (F : Set E) ⊆ interior K) {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b))
    (q : Fin p → Bool) :
    (2 * p + 1) * F.card +
      (∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q) +
      2 * (uncountedSet K F e q).card ≤ 2 * (F + T).card := by
  let Qq : Finset E := (Comb.Qset q).image (fun u => (e u).1)
  have he_inj : Function.Injective (fun u : Comb.PairedLabel p => (e u).1) :=
    fun u₁ u₂ h => e.injective (Subtype.ext h)
  have hQq_sub : Qq ⊆ T := by
    intro x hx; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (e u).2
  have hQq_card : Qq.card = p := by
    rw [Finset.card_image_of_injective _ he_inj, Comb.card_Qset]
  -- Part 1: Inclusion-exclusion on `F + Qq` (`2 * p * #F ≤ 2 * #(F + Qq) + ∑_t eCount D_t (Qset q)`)
  have hpart1 : 2 * p * F.card ≤
      2 * (F + Qq).card + ∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Qset q) := by
    let mult (z : E) : ℕ := (F.filter (fun t => ∃ u ∈ Comb.Qset q, t + (e u).1 = z)).card
    have hsum_mult : ∑ z ∈ F + Qq, mult z = p * F.card := by
      have hbi : ∑ z ∈ F + Qq, mult z = (F ×ˢ Comb.Qset q).card := by
        have hmap : ∀ p' ∈ F ×ˢ Comb.Qset q, p'.1 + (e p'.2).1 ∈ F + Qq := fun p' hp' =>
          Finset.mem_add.mpr ⟨p'.1, (Finset.mem_product.mp hp').1, (e p'.2).1,
            Finset.mem_image_of_mem _ (Finset.mem_product.mp hp').2, rfl⟩
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        dsimp [mult]
        symm
        refine Finset.card_bij (fun p' _ => p'.1) ?_ ?_ ?_
        · intro p' hp'
          obtain ⟨hp'm, hp'z⟩ := Finset.mem_filter.mp hp'
          obtain ⟨ht, hu⟩ := Finset.mem_product.mp hp'm
          exact Finset.mem_filter.mpr ⟨ht, p'.2, hu, hp'z⟩
        · intro p₁ hp₁ p₂ hp₂ h1
          have hz1 := (Finset.mem_filter.mp hp₁).2
          have hz2 := (Finset.mem_filter.mp hp₂).2
          have h2 : (e p₁.2).1 = (e p₂.2).1 := add_left_cancel (by rw [← h1] at hz2; exact hz1.trans hz2.symm)
          exact Prod.ext h1 (he_inj h2)
        · intro t ht
          obtain ⟨htF, u, hu, htu⟩ := Finset.mem_filter.mp ht
          exact ⟨(t, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hu⟩, htu⟩, rfl⟩
      rw [hbi, Finset.card_product, Comb.card_Qset, mul_comm]
    have hsum_pairs : ∑ z ∈ F + Qq, mult z * (mult z - 1) =
        ∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Qset q) := by
      -- Both sides count triples `(t, u, v)` with `t ∈ F`, `u, v ∈ Qset q`, `u ≠ v`, `t + e u - e v ∈ F`!
      let P := (F ×ˢ Comb.Qset q ×ˢ Comb.Qset q).filter
        (fun x => x.2.1 ≠ x.2.2 ∧ x.1 + (e x.2.1).1 - (e x.2.2).1 ∈ F)
      have hLHS : ∑ z ∈ F + Qq, mult z * (mult z - 1) = P.card := by
        have hmap : ∀ x ∈ P, x.1 + (e x.2.1).1 ∈ F + Qq := fun x hx => by
          have hm := (Finset.mem_filter.mp hx).1
          exact Finset.mem_add.mpr ⟨x.1, (Finset.mem_product.mp hm).1, (e x.2.1).1,
            Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_product.mp hm).2).1, rfl⟩
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        let Fz := F.filter (fun t => ∃ u ∈ Comb.Qset q, t + (e u).1 = z)
        have hcard_off : (Fz.offDiag).card = mult z * (mult z - 1) := by
          rw [Finset.offDiag_card]; dsimp [mult, Fz]
          have : Fz.card * Fz.card - Fz.card = Fz.card * (Fz.card - 1) := by
            cases h : Fz.card with
            | zero => simp
            | succ n => simp [Nat.mul_succ]
          exact this
        rw [← hcard_off]
        symm
        refine Finset.card_bij (fun x hx => (x.1, x.1 + (e x.2.1).1 - (e x.2.2).1)) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxP, hxz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxm, hne, hmem⟩ := Finset.mem_filter.mp hxP
          obtain ⟨htF, huv⟩ := Finset.mem_product.mp hxm
          obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
          refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨htF, x.2.1, hu, hxz⟩,
            Finset.mem_filter.mpr ⟨hmem, x.2.2, hv, by rw [← hxz, sub_add_cancel]⟩, ?_⟩
          intro heq
          have : (e x.2.1).1 = (e x.2.2).1 := by
            have : x.1 + (e x.2.1).1 - (e x.2.2).1 = x.1 := heq.symm
            have h' : (e x.2.1).1 - (e x.2.2).1 = 0 := by
              calc (e x.2.1).1 - (e x.2.2).1 = (x.1 + (e x.2.1).1 - (e x.2.2).1) - x.1 := by abel
                _ = x.1 - x.1 := by rw [this]
                _ = 0 := sub_self x.1
            exact sub_eq_zero.mp h'
          exact hne (he_inj this)
        · intro x₁ hx₁ x₂ hx₂ heq
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
          have hz1 := (Finset.mem_filter.mp hx₁).2
          have hz2 := (Finset.mem_filter.mp hx₂).2
          have hu : x₁.2.1 = x₂.2.1 := he_inj (add_left_cancel (by rw [← h1] at hz2; exact hz1.trans hz2.symm))
          have hv : x₁.2.2 = x₂.2.2 := by
            apply he_inj
            rw [h1, hu] at h2
            exact sub_right_injective h2
          exact Prod.ext h1 (Prod.ext hu hv)
        · intro p' hp'
          obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp'
          obtain ⟨ht1, u, hu, hzu⟩ := Finset.mem_filter.mp hp1
          obtain ⟨ht2, v, hv, hzv⟩ := Finset.mem_filter.mp hp2
          have hne_uv : u ≠ v := by
            rintro rfl; exact hne (add_right_cancel (hzu.trans hzv.symm))
          have heq2 : p'.1 + (e u).1 - (e v).1 = p'.2 := by
            rw [hzu, ← hzv]; abel
          refine ⟨(p'.1, u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht1, Finset.mem_product.mpr ⟨hu, hv⟩⟩,
              hne_uv, heq2.symm ▸ ht2⟩, hzu⟩, Prod.ext rfl heq2⟩
      have hRHS : ∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Qset q) = P.card := by
        have hmap : ∀ x ∈ P, x.1 ∈ F := fun x hx =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        unfold Comb.eCount
        symm
        refine Finset.card_bij (fun x _ => x.2.2) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxP, hxt⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxm, hne, hmem⟩ := Finset.mem_filter.mp hxP
          obtain ⟨_, huv⟩ := Finset.mem_product.mp hxm
          obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
          refine Finset.mem_filter.mpr ⟨hv, ?_⟩
          have hsh : shiftMap F e t x.2.2 = some x.2.1 :=
            (shiftMap_eq_some_iff hT hNoT hF e (hF ht) x.2.2 x.2.1).mpr ⟨hne, hxt ▸ hmem⟩
          rw [hsh]; exact hu
        · intro x₁ hx₁ x₂ hx₂ hv
          have ht1 : x₁.1 = t := (Finset.mem_filter.mp hx₁).2
          have ht2 : x₂.1 = t := (Finset.mem_filter.mp hx₂).2
          obtain ⟨_, hne1, hmem1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1
          obtain ⟨_, hne2, hmem2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1
          have h1 := (shiftMap_eq_some_iff hT hNoT hF e (hF ht) x₁.2.2 x₁.2.1).mpr ⟨hne1, ht1 ▸ hmem1⟩
          have h2 := (shiftMap_eq_some_iff hT hNoT hF e (hF ht) x₂.2.2 x₂.2.1).mpr ⟨hne2, ht2 ▸ hmem2⟩
          rw [hv] at h1
          have hu : x₁.2.1 = x₂.2.1 := Option.some.inj (h1.symm.trans h2)
          exact Prod.ext (ht1.trans ht2.symm) (Prod.ext hu hv)
        · intro v hv
          obtain ⟨hvQ, hmatch⟩ := Finset.mem_filter.mp hv
          cases hsh : shiftMap F e t v with
          | none => simp [hsh] at hmatch
          | some u =>
            simp only [hsh] at hmatch
            obtain ⟨huv, hmem⟩ := (shiftMap_eq_some_iff hT hNoT hF e (hF ht) v u).mp hsh
            exact ⟨(t, u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨hmatch, hvQ⟩⟩, huv, hmem⟩, rfl⟩, rfl⟩
      omega
    have hpoint : ∀ z ∈ F + Qq, 2 * mult z ≤ 2 + mult z * (mult z - 1) := by
      intro z _
      rcases mult z with _ | _ | m
      · simp
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith
    have hsum := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
      hsum_mult, hsum_pairs] at hsum
    have hmul : 2 * p * F.card = 2 * (p * F.card) := by ring
    omega
  -- Part 2: Counted pairs `(t, a)` with `t ∈ F`, `a ∈ Uset L_t q` mapping into `Cq = ((F + T) \ (F + Qq)) \ J_q`
  let Jq := uncountedSet K F e q
  let Cq := ((F + T) \ (F + Qq)) \ Jq
  have hFQ_sub : F + Qq ⊆ F + T := Finset.add_subset_add Finset.Subset.rfl hQq_sub
  have hJq_sub : Jq ⊆ (F + T) \ (F + Qq) := Finset.filter_subset _ _
  have hmaps_Cq : ∀ t ∈ F, ∀ a ∈ Comb.Uset (litMap K e t) q, t + (e a).1 ∈ Cq := by
    intro t ht a ha
    have haR : a ∈ Comb.Rset q := (Finset.mem_filter.mp ha).1
    have hnotLit : ∀ u ∈ Comb.Qset q, litMap K e t u ≠ some a := (Finset.mem_filter.mp ha).2
    have hnotFQ : t + (e a).1 ∉ F + Qq := by
      intro hmem
      obtain ⟨t', ht', x, hxQq, htx⟩ := Finset.mem_add.mp hmem
      obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hxQq
      have hau : a ≠ u := by
        rintro rfl
        have h1 := (Finset.mem_filter.mp haR).2
        have h2 := (Finset.mem_filter.mp huQ).2
        simp [h1] at h2
      have hne : t - (e u).1 ≠ 0 := fun h => (hT (e u).2).2 ((sub_eq_zero.mp h) ▸ hF ht)
      have hlit : Illuminates K (t - (e u).1) (e a).1 := by
        refine ⟨hne, 1, one_pos, ?_⟩
        rw [one_smul]
        have : (e a).1 + (t - (e u).1) = t' := by
          calc (e a).1 + (t - (e u).1) = (t + (e a).1) - (e u).1 := by abel
            _ = (t' + (e u).1) - (e u).1 := by rw [htx]
            _ = t' := by abel
        rw [this]; exact hF ht'
      exact hnotLit u huQ ((litMap_eq_some_iff hT hNoT e (hF ht) u a).mpr ⟨hau, hlit⟩)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_add.mpr ⟨t, ht, (e a).1, (e a).2, rfl⟩, hnotFQ⟩, ?_⟩
    intro hJ
    exact (Finset.mem_filter.mp hJ).2 t ht a ha rfl
  -- Key persistence lemma for coincidences `t + e a = t' + e b` of counted pairs
  have hpersist : ∀ t ∈ F, ∀ a ∈ Comb.Uset (litMap K e t) q,
      ∀ t' ∈ F, ∀ b ∈ Comb.Uset (litMap K e t') q,
      t + (e a).1 = t' + (e b).1 → a ≠ b →
      b ∈ Comb.Uset (litMap K e t) q ∧ shiftMap F e t b = some a := by
    intro t ht a ha t' ht' b hb hteq hab
    have hbR : b ∈ Comb.Rset q := (Finset.mem_filter.mp hb).1
    have hb_in_Ut : b ∈ Comb.Uset (litMap K e t) q := by
      refine Finset.mem_filter.mpr ⟨hbR, fun u huQ hL => ?_⟩
      obtain ⟨hbu, _, s, hs, hmem⟩ := (litMap_eq_some_iff hT hNoT e (hF ht) u b).mp hL
      have hne' : t' - (e u).1 ≠ 0 := fun h => (hT (e u).2).2 ((sub_eq_zero.mp h) ▸ hF ht')
      have hlit' : Illuminates K (t' - (e u).1) (e b).1 := by
        refine ⟨hne', s / (1 + s), div_pos hs (by linarith), ?_⟩
        have h1s : (0 : ℝ) < 1 + s := by linarith
        have hcomb : (e b).1 + (s / (1 + s)) • (t' - (e u).1) =
            (1 / (1 + s)) • ((e b).1 + s • (t - (e u).1)) + (s / (1 + s)) • (e a).1 := by
          have ht'_eq : t' = t + (e a).1 - (e b).1 := by
            calc t' = (t' + (e b).1) - (e b).1 := by abel
              _ = (t + (e a).1) - (e b).1 := by rw [← hteq]
          rw [ht'_eq]
          have hsum : (1 : ℝ) / (1 + s) + s / (1 + s) = 1 := by field_simp [h1s.ne']
          have hcoef : (1 / (1 + s)) * s = s / (1 + s) := by ring
          calc (e b).1 + (s / (1 + s)) • (t + (e a).1 - (e b).1 - (e u).1)
              = (1 : ℝ) • (e b).1 + (s / (1 + s)) • ((t - (e u).1) + (e a).1 - (e b).1) := by
                rw [one_smul]; congr 2; abel
            _ = ((1 / (1 + s)) + s / (1 + s)) • (e b).1 +
                  (s / (1 + s)) • (t - (e u).1) + (s / (1 + s)) • (e a).1 - (s / (1 + s)) • (e b).1 := by
                rw [hsum, smul_sub, smul_add]; abel
            _ = (1 / (1 + s)) • (e b).1 + ((1 / (1 + s)) * s) • (t - (e u).1) + (s / (1 + s)) • (e a).1 := by
                rw [add_smul, hcoef]; abel
            _ = (1 / (1 + s)) • ((e b).1 + s • (t - (e u).1)) + (s / (1 + s)) • (e a).1 := by
                rw [smul_add, smul_smul]
        rw [hcomb]
        exact hK.1.openSegment_interior_closure_subset_interior hmem
          (subset_closure (hK.frontier_subset (hT (e a).2)))
          ⟨1 / (1 + s), s / (1 + s), div_pos one_pos h1s, div_pos hs h1s, by field_simp [h1s.ne'], rfl⟩
      exact (Finset.mem_filter.mp hb).2 u huQ ((litMap_eq_some_iff hT hNoT e (hF ht') u b).mpr ⟨hbu, hlit'⟩)
    refine ⟨hb_in_Ut, (shiftMap_eq_some_iff hT hNoT hF e (hF ht) b a).mpr ⟨hab, ?_⟩⟩
    have : t + (e a).1 - (e b).1 = t' := by rw [hteq]; abel
    rwa [this]
  have hpart2 : 2 * (∑ t ∈ F, (Comb.Uset (litMap K e t) q).card) ≤
      2 * Cq.card + ∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q) := by
    let Pairs := (F ×ˢ (Finset.univ : Finset (Comb.PairedLabel p))).filter
      (fun x => x.2 ∈ Comb.Uset (litMap K e x.1) q)
    let mult (z : E) : ℕ := (Pairs.filter (fun x => x.1 + (e x.2).1 = z)).card
    have hsum_mult : ∑ z ∈ Cq, mult z = ∑ t ∈ F, (Comb.Uset (litMap K e t) q).card := by
      have hmap : ∀ x ∈ Pairs, x.1 + (e x.2).1 ∈ Cq := fun x hx => by
        obtain ⟨hm, hU⟩ := Finset.mem_filter.mp hx
        exact hmaps_Cq x.1 (Finset.mem_product.mp hm).1 x.2 hU
      have h1 : ∑ z ∈ Cq, mult z = Pairs.card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : Pairs.card = ∑ t ∈ F, (Comb.Uset (litMap K e t) q).card := by
        have hmap1 : ∀ x ∈ Pairs, x.1 ∈ F := fun x hx =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap1]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxP, hxt⟩ := Finset.mem_filter.mp hx
          exact hxt ▸ (Finset.mem_filter.mp hxP).2
        · intro x₁ hx₁ x₂ hx₂ h2
          exact Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) h2
        · intro a ha
          exact ⟨(t, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_univ a⟩, ha⟩, rfl⟩, rfl⟩
      exact h1.trans h2
    have hsum_pairs : ∑ z ∈ Cq, mult z * (mult z - 1) ≤
        ∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q) := by
      -- Map ordered distinct coincidences `((t, a), (t', b))` with `t + e a = t' + e b` injectively into
      -- `Σ t ∈ F, {b ∈ Uset L_t q | D_t b ∈ Uset L_t q}` via `(t, b)`!
      let OffPairs := (Pairs ×ˢ Pairs).filter (fun xy => xy.1 ≠ xy.2 ∧ xy.1.1 + (e xy.1.2).1 = xy.2.1 + (e xy.2.2).1)
      have hLHS : ∑ z ∈ Cq, mult z * (mult z - 1) = OffPairs.card := by
        have hmap : ∀ xy ∈ OffPairs, xy.1.1 + (e xy.1.2).1 ∈ Cq := fun xy hxy => by
          have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1
          exact hmaps_Cq xy.1.1 (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).1 xy.1.2
            (Finset.mem_filter.mp hm).2
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        let Pz := Pairs.filter (fun x => x.1 + (e x.2).1 = z)
        have hoff : Pz.offDiag.card = mult z * (mult z - 1) := by
          rw [Finset.offDiag_card]; dsimp [mult, Pz]
          cases h : Pz.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        rw [← hoff]
        congr 1; ext xy
        simp only [Pz, OffPairs, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨h1, hz1⟩, ⟨h2, hz2⟩, hne⟩
          exact ⟨⟨⟨h1, h2⟩, hne, hz1.trans hz2.symm⟩, hz1⟩
        · rintro ⟨⟨⟨h1, h2⟩, hne, heq⟩, hz1⟩
          exact ⟨⟨h1, hz1⟩, ⟨h2, heq.symm.trans hz1⟩, hne⟩
      have hmap_t : ∀ xy ∈ OffPairs, xy.1.1 ∈ F := fun xy hxy =>
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1).1).1
      rw [hLHS, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmap_t]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      unfold Comb.eCount
      refine Finset.card_le_card_of_injOn (fun xy => xy.2.2) ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_coe] at hxy ⊢
        obtain ⟨hxyO, hxt⟩ := Finset.mem_filter.mp hxy
        obtain ⟨hprod, hne, hsum_eq⟩ := Finset.mem_filter.mp hxyO
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
        have ht1 : xy.1.1 = t := hxt
        have haU : xy.1.2 ∈ Comb.Uset (litMap K e t) q := ht1 ▸ (Finset.mem_filter.mp h1).2
        have ht2F : xy.2.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
        have hbU' : xy.2.2 ∈ Comb.Uset (litMap K e xy.2.1) q := (Finset.mem_filter.mp h2).2
        have hab : xy.1.2 ≠ xy.2.2 := by
          intro heq
          apply hne
          rw [heq] at hsum_eq
          exact Prod.ext (add_right_cancel hsum_eq) heq
        obtain ⟨hbU, hsh⟩ := hpersist t ht xy.1.2 haU xy.2.1 ht2F xy.2.2 hbU' (ht1 ▸ hsum_eq) hab
        refine Finset.mem_filter.mpr ⟨hbU, ?_⟩
        rw [hsh]; exact haU
      · intro xy₁ hxy₁ xy₂ hxy₂ hb_eq
        simp only [Finset.mem_coe] at hxy₁ hxy₂
        obtain ⟨hxyO1, hxt1⟩ := Finset.mem_filter.mp hxy₁
        obtain ⟨hprod1, hne1, hsum1⟩ := Finset.mem_filter.mp hxyO1
        obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hprod1
        obtain ⟨hxyO2, hxt2⟩ := Finset.mem_filter.mp hxy₂
        obtain ⟨hprod2, hne2, hsum2⟩ := Finset.mem_filter.mp hxyO2
        obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hprod2
        have hab1 : xy₁.1.2 ≠ xy₁.2.2 := fun heq => by
          rw [heq] at hsum1; exact hne1 (Prod.ext (add_right_cancel hsum1) heq)
        have hab2 : xy₂.1.2 ≠ xy₂.2.2 := fun heq => by
          rw [heq] at hsum2; exact hne2 (Prod.ext (add_right_cancel hsum2) heq)
        have hsh1 := (hpersist t ht xy₁.1.2 (hxt1 ▸ (Finset.mem_filter.mp h1a).2) xy₁.2.1
          (Finset.mem_product.mp (Finset.mem_filter.mp h1b).1).1 xy₁.2.2
          (Finset.mem_filter.mp h1b).2 (hxt1 ▸ hsum1) hab1).2
        have hsh2 := (hpersist t ht xy₂.1.2 (hxt2 ▸ (Finset.mem_filter.mp h2a).2) xy₂.2.1
          (Finset.mem_product.mp (Finset.mem_filter.mp h2b).1).1 xy₂.2.2
          (Finset.mem_filter.mp h2b).2 (hxt2 ▸ hsum2) hab2).2
        dsimp only at hb_eq
        rw [hb_eq] at hsh1
        have ha_eq : xy₁.1.2 = xy₂.1.2 := Option.some.inj (hsh1.symm.trans hsh2)
        have ht2_eq : xy₁.2.1 = xy₂.2.1 := add_right_cancel (by
          rw [← hsum1, hxt1, ha_eq, ← hxt2, hsum2, ← hb_eq])
        exact Prod.ext (Prod.ext (hxt1.trans hxt2.symm) ha_eq) (Prod.ext ht2_eq hb_eq)
    have hpoint : ∀ z ∈ Cq, 2 * mult z ≤ 2 + mult z * (mult z - 1) := by
      intro z _
      rcases mult z with _ | _ | m
      · simp
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith
    have hsum := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
      hsum_mult] at hsum
    omega
  -- Combine Part 1, Part 2, and `Comb.Phi`!
  have hCq_card : Cq.card + Jq.card + (F + Qq).card = (F + T).card := by
    have h1 : Cq.card + Jq.card = ((F + T) \ (F + Qq)).card := by
      dsimp [Cq]; rw [Finset.card_sdiff_add_card_eq_card hJq_sub]
    rw [h1, Finset.card_sdiff_add_card_eq_card hFQ_sub]
  have hphi_sum : (∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q) +
      F.card + (∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Qset q)) +
      (∑ t ∈ F, Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q)) =
      2 * (∑ t ∈ F, (Comb.Uset (litMap K e t) q).card) := by
    have hpt : ∀ t ∈ F,
        Comb.Phi (litMap K e t) (shiftMap F e t) q + 1 +
        Comb.eCount (shiftMap F e t) (Comb.Qset q) +
        Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q) =
        2 * (Comb.Uset (litMap K e t) q).card := by
      intro t ht
      have hval := validPartialMaps_lit_shift hK hT hNoT hF e he ht
      have h1 := Comb.first_bracket_nonneg hval q
      have h2 := Comb.second_bracket_nonneg (L := litMap K e t) (D := shiftMap F e t) q
      unfold Comb.Phi
      omega
    have hs := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at hs
    exact hs
  have hmul : (2 * p + 1) * F.card = 2 * p * F.card + F.card := by ring
  change (2 * p + 1) * F.card + (∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q) + 2 * Jq.card ≤
    2 * (F + T).card
  omega

end OddPairingAndCount

section MainBounds

/-- Finite-set odd-subset expansion bound `\eqref{L-odd}`: for `T ⊆ ∂K` of size `2p + 1`
with no lit triple and finite `F ⊆ int K`, `#(F + T) ≥ (p + 1) · #F`. -/
theorem finite_odd_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K)
    {T : Finset E} (hT : (T : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (T : Set E))
    {p : ℕ} (hcard : T.card = 2 * p + 1)
    {F : Finset E} (hF : (F : Set E) ⊆ interior K) :
    (p + 1) * F.card ≤ (F + T).card := by
  obtain ⟨e, he⟩ := exists_odd_pairing hK hT hNoT hcard
  have hsum_q : ∑ _q : Fin p → Bool, ((2 * p + 1) * F.card) +
      ∑ q : Fin p → Bool, ∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q ≤
      ∑ _q : Fin p → Bool, (2 * (F + T).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hq := odd_count_ineq hK hT hNoT hF e he q
    omega
  rw [Finset.sum_comm] at hsum_q
  have hcomb : ∑ t ∈ F, 2 ^ p ≤ ∑ t ∈ F, ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q :=
    Finset.sum_le_sum fun t ht => Comb.lemma_comb (validPartialMaps_lit_shift hK hT hNoT hF e he ht)
  have hcard_q : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by simp
  simp only [Finset.sum_const, smul_eq_mul, hcard_q] at hsum_q hcomb
  have h2p_pos : 0 < 2 ^ p := Nat.two_pow_pos p
  have h1 : 2 ^ p * ((2 * p + 1) * F.card) + F.card * 2 ^ p ≤ 2 ^ p * (2 * (F + T).card) := by omega
  have h2 : 2 ^ p * (2 * ((p + 1) * F.card)) ≤ 2 ^ p * (2 * (F + T).card) := by
    have : 2 ^ p * (2 * ((p + 1) * F.card)) = 2 ^ p * ((2 * p + 1) * F.card) + F.card * 2 ^ p := by ring
    omega
  have h3 := Nat.le_of_mul_le_mul_left h2 h2p_pos
  omega

/-- Finite-set light-count lower bound: `#(F + S) ≥ m(S) · #F` for any finite no-lit-triple
`S ⊆ ∂K` and any finite `F ⊆ int K`. -/
theorem finite_light_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (S : Set E))
    {F : Finset E} (hF : (F : Set E) ⊆ interior K) :
    minLights K (S : Set E) * F.card ≤ (F + S).card := by
  let G := compatGraph K S
  obtain ⟨B, hB_odd, hB_eq⟩ := Comb.exists_tutte_berge_all_odd G
  let H := G.induce {v : S | v ∉ B}
  -- Component finsets in `E`
  let compSet (C : H.ConnectedComponent) : Finset E :=
    S.filter (fun x => ∃ (hx : x ∈ S) (hB : ⟨x, hx⟩ ∉ B),
      H.connectedComponentMk ⟨⟨x, hx⟩, hB⟩ = C)
  have hcomp_sub : ∀ C : H.ConnectedComponent, compSet C ⊆ S := fun _ => Finset.filter_subset _ _
  have hcomp_card : ∀ C : H.ConnectedComponent, (compSet C).card = Nat.card C.supp := by
    intro C
    have : (compSet C).card = (Finset.univ.filter (fun v : {v : S | v ∉ B} =>
        H.connectedComponentMk v = C)).card := by
      refine Finset.card_bij (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        (Finset.mem_filter.mp hx).2.choose_spec.choose⟩) ?_ ?_ ?_
      · intro x hx
        have hspec := (Finset.mem_filter.mp hx).2.choose_spec.choose_spec
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec⟩
      · intro x₁ _ x₂ _ h
        exact congrArg (fun v => v.1.1) h
      · intro v hv
        have hvC := (Finset.mem_filter.mp hv).2
        exact ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2, hvC⟩, by rfl⟩
    rw [this, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter (fun v : {v : S | v ∉ B} => H.connectedComponentMk v = C))
      (fun v => by simp [SimpleGraph.ConnectedComponent.mem_supp_iff])]
  -- Different components have disjoint translate sums `F + compSet C`!
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set H.ConnectedComponent) (fun C => F + compSet C) := by
    intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, ht₁, x₁, hx₁, rfl⟩ := Finset.mem_add.mp hz1
    obtain ⟨t₂, ht₂, x₂, hx₂, hteq⟩ := Finset.mem_add.mp hz2
    obtain ⟨hx₁S, _, hx₁B, hC₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂S, _, hx₂B, hC₂⟩ := Finset.mem_filter.mp hx₂
    have hcomp_ne : (⟨⟨x₁, hx₁S⟩, hx₁B⟩ : {v : S | v ∉ B}) ≠ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ := by
      intro h; apply hne; rw [← hC₁, ← hC₂, h]
    have hx_ne : x₁ ≠ x₂ := fun h => hcomp_ne (Subtype.ext (Subtype.ext h))
    have hcompat : AreCompatible K x₁ x₂ :=
      (areCompatible_iff_inter_interior_nonempty hK (hK.frontier_subset (hS hx₁S))
        (hK.frontier_subset (hS hx₂S)) hx_ne).mpr
        ⟨t₁ + x₁, ⟨t₁, hF ht₁, rfl⟩, ⟨t₂, hF ht₂, hteq⟩⟩
    have hadj : H.Adj ⟨⟨x₁, hx₁S⟩, hx₁B⟩ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ := hcompat
    exact hne (hC₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC₂))
  have hunion_sub : Finset.univ.biUnion (fun C : H.ConnectedComponent => F + compSet C) ⊆ F + S := by
    intro z hz
    obtain ⟨C, _, hzC⟩ := Finset.mem_biUnion.mp hz
    exact Finset.add_subset_add Finset.Subset.rfl (hcomp_sub C) hzC
  have hsum_card_le : ∑ C : H.ConnectedComponent, (F + compSet C).card ≤ (F + S).card := by
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
    exact Finset.card_le_card hunion_sub
  -- Each component `C` has odd size `2 * p_C + 1`, giving `((compSet C).card + 1) / 2 * #F ≤ #(F + compSet C)`
  have hcomp_bound : ∀ C : H.ConnectedComponent,
      ((compSet C).card + 1) * F.card ≤ 2 * (F + compSet C).card := by
    intro C
    obtain ⟨pC, hpC⟩ := hB_odd C
    have hcardC : (compSet C).card = 2 * pC + 1 := (hcomp_card C).trans hpC
    have hodd := finite_odd_bound hK ((Finset.coe_subset.mpr (hcomp_sub C)).trans hS)
      (fun u a ha b hb c hc => hNoT u a (hcomp_sub C ha) b (hcomp_sub C hb) c (hcomp_sub C hc))
      hcardC hF
    rw [hcardC]
    have hmul : (2 * pC + 1 + 1) * F.card = 2 * ((pC + 1) * F.card) := by ring
    omega
  have hsum_comp_sizes : ∑ C : H.ConnectedComponent, (compSet C).card = S.card - B.card := by
    have hdisj_c : Set.PairwiseDisjoint (Set.univ : Set H.ConnectedComponent) compSet := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hx1S, _, hx1B, hC1⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, _, _, hC2⟩ := Finset.mem_filter.mp hx2
      exact hne (hC1.symm.trans hC2)
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj_c (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
    have hbi_eq : Finset.univ.biUnion compSet = S \ B.image Subtype.val := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨C, hxS, _, hxB, _⟩
        exact ⟨hxS, fun ⟨y, hyB, hyx⟩ => hxB (by
          have : (⟨x, hxS⟩ : S) = y := Subtype.ext hyx.symm
          rwa [this])⟩
      · rintro ⟨hxS, hnotB⟩
        have hxB : (⟨x, hxS⟩ : S) ∉ B := fun h => hnotB ⟨⟨x, hxS⟩, h, rfl⟩
        exact ⟨H.connectedComponentMk ⟨⟨x, hxS⟩, hxB⟩, hxS, hxS, hxB, rfl⟩
    rw [hbi_eq, Finset.card_sdiff_of_subset (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2),
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hmin : minLights K (S : Set E) = S.card - Comb.maxMatchingCard G :=
    minLights_eq_sub_maxMatchingCard hdim hK hS hNoT
  have hsum_ineq : (∑ C : H.ConnectedComponent, ((compSet C).card + 1)) * F.card ≤
      2 * (F + S).card := by
    rw [Finset.sum_mul]
    calc ∑ C : H.ConnectedComponent, ((compSet C).card + 1) * F.card
        ≤ ∑ C : H.ConnectedComponent, 2 * (F + compSet C).card := Finset.sum_le_sum fun C _ => hcomp_bound C
      _ = 2 * ∑ C : H.ConnectedComponent, (F + compSet C).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (F + S).card := Nat.mul_le_mul_left 2 hsum_card_le
  rw [Finset.sum_add_distrib, hsum_comp_sizes, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum_ineq
  rw [Fintype.card_coe] at hB_eq
  rw [hmin]
  have h2m : 2 * (S.card - Comb.maxMatchingCard G) = S.card - B.card + Nat.card H.ConnectedComponent := hB_eq
  rw [← h2m, mul_assoc] at hsum_ineq
  omega

/-- First inequality of Theorem 1.6 (polymorphic): `m(S) ≤ V_μ(S)` for every interior Borel
probability measure `μ`. -/
theorem envelope_ge_minLights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsConvexBody K)
    {S : Finset E} (hS : (S : Set E) ⊆ frontier K) (hNoT : NoLitTriple K (S : Set E))
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (S : Set E) : ℝ) ≤ translateEnvelope μ (S : Set E) := by
  by_cases hSemp : S = ∅
  · subst hSemp; simp [minLights_empty, translateEnvelope_empty]
  have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSemp
  have hL := MeasurePass.lemma_L_pass hSne isOpen_interior.measurableSet MeasurableSet.empty
    (Set.empty_subset _) (minLights K (S : Set E) : ℝ) 0
    (fun F hF => by
      have h1 := finite_light_bound hdim hK hS hNoT hF
      have h1R : (minLights K (S : Set E) : ℝ) * (F.card : ℝ) ≤ ((F + S).card : ℝ) := by exact_mod_cast h1
      linarith) μ inferInstance hμ
  simpa using hL

end MainBounds

section ConnectedSupport

/-- Separating linear functional at an extreme point of `convexHull ℝ T`: if `x ∈ ext(conv T)`
and `x ∈ T`, then there is `ℓ : E →L[ℝ] ℝ` with `∀ y ∈ T, y ≠ x → ℓ y < ℓ x`. -/
theorem exists_strict_max_linear_of_extreme {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : Finset E} {x : E}
    (_hxT : x ∈ T) (hx_ext : x ∈ (convexHull ℝ (T : Set E)).extremePoints ℝ) :
    ∃ ℓ : E →L[ℝ] ℝ, ∀ y ∈ T, y ≠ x → ℓ y < ℓ x := by
  by_cases hother : (T.erase x).Nonempty
  · have hnotmem : x ∉ convexHull ℝ ((T.erase x : Finset E) : Set E) := by
      intro hmem
      rw [Finset.convexHull_eq] at hmem
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hmem
      have hex_pos : ∃ y₀ ∈ T.erase x, 0 < w y₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ y ∈ T.erase x, w y = 0 :=
          Finset.sum_eq_zero fun y hy => le_antisymm (hall y hy) (hw_nn y hy)
        linarith
      obtain ⟨y₀, hy₀, hwy₀⟩ := hex_pos
      have hwy₀_le : w y₀ ≤ 1 := by
        have := Finset.single_le_sum hw_nn hy₀; linarith
      rcases eq_or_lt_of_le hwy₀_le with h1 | hlt1
      · have hrest0 : ∀ y ∈ (T.erase x).erase y₀, w y = 0 := by
          intro y hy
          have hsum_er : w y₀ + ∑ z ∈ (T.erase x).erase y₀, w z = 1 := by
            rw [Finset.add_sum_erase _ _ hy₀]; exact hw_sum
          have hsum0 : ∑ z ∈ (T.erase x).erase y₀, w z = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => hw_nn z (Finset.mem_of_mem_erase hz))).mp
            hsum0 y hy
        have hx_y0 : x = y₀ := by
          rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ hy₀,
            Finset.sum_eq_zero (fun y hy => by rw [hrest0 y hy, zero_smul]), add_zero, h1, one_smul]
          rfl
        exact (Finset.mem_erase.mp hy₀).1 hx_y0.symm
      · -- `0 < w y₀ < 1`: write `x` as an open segment combination of `y₀` and `z ∈ conv T`!
        let rest := (T.erase x).erase y₀
        have hrest_sum : ∑ y ∈ rest, w y = 1 - w y₀ := by
          have := Finset.add_sum_erase (T.erase x) w hy₀; linarith
        let w' : E → ℝ := fun y => w y / (1 - w y₀)
        have h1m_pos : 0 < 1 - w y₀ := sub_pos.mpr hlt1
        have hw'_nn : ∀ y ∈ rest, 0 ≤ w' y := fun y hy =>
          div_nonneg (hw_nn y (Finset.mem_of_mem_erase hy)) h1m_pos.le
        have hw'_sum : ∑ y ∈ rest, w' y = 1 := by
          dsimp [w']; rw [← Finset.sum_div, hrest_sum, div_self h1m_pos.ne']
        let z : E := rest.centerMass w' id
        have hz_mem : z ∈ convexHull ℝ (T : Set E) := by
          have hsub : (rest : Set E) ⊆ (T : Set E) :=
            Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          exact convexHull_mono hsub (Finset.centerMass_mem_convexHull rest hw'_nn (by linarith) fun _ h => h)
        have hy0_mem : y₀ ∈ convexHull ℝ (T : Set E) :=
          subset_convexHull ℝ (T : Set E) (Finset.mem_of_mem_erase hy₀)
        have hopen : x ∈ openSegment ℝ y₀ z := by
          refine ⟨w y₀, 1 - w y₀, hwy₀, h1m_pos, by ring, ?_⟩
          rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ hy₀]
          congr 1
          dsimp [z]; rw [Finset.centerMass_eq_of_sum_1 _ id hw'_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [w', id]; rw [smul_smul, mul_div_cancel₀ _ h1m_pos.ne']
        exact (Finset.mem_erase.mp hy₀).1 (hx_ext.2 hy0_mem hz_mem hopen)
    have hcomp_sing : IsCompact ({x} : Set E) := isCompact_singleton
    have hclosed_hull : IsClosed (convexHull ℝ ((T.erase x : Finset E) : Set E)) :=
      ((T.erase x).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hdisj : Disjoint (convexHull ℝ ((T.erase x : Finset E) : Set E)) {x} :=
      Set.disjoint_singleton_right.mpr hnotmem
    obtain ⟨ℓ, u, v, h1, huv, h2⟩ := geometric_hahn_banach_closed_compact
      (convex_convexHull ℝ _) hclosed_hull (convex_singleton x) hcomp_sing hdisj
    refine ⟨ℓ, fun y hy hne => ?_⟩
    have hy_hull : y ∈ convexHull ℝ ((T.erase x : Finset E) : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hy⟩))
    linarith [h1 y hy_hull, h2 x rfl]
  · refine ⟨0, fun y hy hne => ?_⟩
    exfalso; exact hother ⟨y, Finset.mem_erase.mpr ⟨hne, hy⟩⟩

/-- Perturbing a continuous linear functional `ℓ₀` by `< δ` on a finite set `T` to make it
injective on `T`. -/
theorem exists_injective_perturb_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Finset E) (ℓ₀ : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ℓ : E →L[ℝ] ℝ, (∀ y ∈ T, |ℓ y - ℓ₀ y| < δ) ∧ Set.InjOn ℓ (T : Set E) := by
  let col (ℓ : E →L[ℝ] ℝ) : Finset (E × E) :=
    (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ℓ p.1 = ℓ p.2)
  suffices h : ∀ (k : ℕ) (ℓ : E →L[ℝ] ℝ) (δ' : ℝ), 0 < δ' → (col ℓ).card ≤ k →
      ∃ ℓ' : E →L[ℝ] ℝ, (∀ y ∈ T, |ℓ' y - ℓ y| < δ') ∧ Set.InjOn ℓ' (T : Set E) by
    exact h (col ℓ₀).card ℓ₀ δ hδ le_rfl
  intro k
  induction k with
  | zero =>
    intro ℓ _ _ hcard
    refine ⟨ℓ, fun _ _ => by simpa, fun a ha b hb hab => ?_⟩
    by_contra hne
    have hmem : (a, b) ∈ col ℓ := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne, hab⟩
    have := Finset.card_pos.mpr ⟨(a, b), hmem⟩
    omega
  | succ k ih =>
    intro ℓ δ' hδ' hcard
    by_cases hemp : (col ℓ).Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hemp
      obtain ⟨hab_prod, hab_ne, hab_eq⟩ := Finset.mem_filter.mp hab
      obtain ⟨g, hgab⟩ := geometric_hahn_banach_point_point hab_ne
      -- Choose `ε > 0` small enough that `|ε * g y| < δ' / 2` on `T` and all non-colliding pairs stay distinct!
      let M : ℝ := 1 + ∑ y ∈ T, |g y|
      have hM_pos : 0 < M := by
        dsimp [M]; linarith [Finset.sum_nonneg (s := T) (f := fun y => |g y|) (fun _ _ => abs_nonneg _)]
      let noncol := (T ×ˢ T).filter (fun p => ℓ p.1 ≠ ℓ p.2)
      obtain ⟨m, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ noncol, m ≤ |ℓ p.1 - ℓ p.2| := by
        by_cases hnc : noncol.Nonempty
        · refine ⟨noncol.inf' hnc (fun p => |ℓ p.1 - ℓ p.2|), ?_, fun p hp => Finset.inf'_le _ hp⟩
          obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hnc (fun p => |ℓ p.1 - ℓ p.2|)
          rw [hpeq]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
        · exact ⟨1, one_pos, fun p hp => (hnc ⟨p, hp⟩).elim⟩
      let ε : ℝ := min (δ' / (4 * M)) (m / (4 * M))
      have hε_pos : 0 < ε := lt_min (div_pos hδ' (by positivity)) (div_pos hm_pos (by positivity))
      let ℓ₁ : E →L[ℝ] ℝ := ℓ + ε • g
      have hdiff : ∀ y ∈ T, |ℓ₁ y - ℓ y| < δ' / 2 := by
        intro y hy
        have hgy : |g y| ≤ M := by
          dsimp [M]; linarith [Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _) hy]
        have : ℓ₁ y - ℓ y = ε * g y := by simp [ℓ₁]
        rw [this, abs_mul, abs_of_pos hε_pos]
        calc ε * |g y| ≤ (δ' / (4 * M)) * M :=
              mul_le_mul (min_le_left _ _) hgy (abs_nonneg _) (div_nonneg hδ'.le (by positivity))
          _ = δ' / 4 := by field_simp [hM_pos.ne']
          _ < δ' / 2 := by linarith
      have hsub : col ℓ₁ ⊆ (col ℓ).erase (a, b) := by
        intro p hp
        obtain ⟨hp_prod, hp_ne, hp_eq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hp_prod, hp_ne, ?_⟩⟩
        · intro heq; subst heq
          have : ℓ a + ε * g a = ℓ b + ε * g b := by simpa [ℓ₁] using hp_eq
          rw [hab_eq] at this; nlinarith
        · by_contra hℓne
          have hp_nc : p ∈ noncol := Finset.mem_filter.mpr ⟨hp_prod, hℓne⟩
          have hgap := hm_le p hp_nc
          have h1 : |g p.1| ≤ M := by
            dsimp [M]; linarith [Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _)
              (Finset.mem_product.mp hp_prod).1]
          have h2 : |g p.2| ≤ M := by
            dsimp [M]; linarith [Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _)
              (Finset.mem_product.mp hp_prod).2]
          have heq' : ℓ p.1 - ℓ p.2 = -(ε * (g p.1 - g p.2)) := by
            have : ℓ p.1 + ε * g p.1 = ℓ p.2 + ε * g p.2 := by simpa [ℓ₁] using hp_eq
            linarith
          have habs : |ℓ p.1 - ℓ p.2| ≤ ε * (2 * M) := by
            rw [heq', abs_neg, abs_mul, abs_of_pos hε_pos]
            have : |g p.1 - g p.2| ≤ 2 * M := by
              calc |g p.1 - g p.2| ≤ |g p.1| + |g p.2| := abs_sub _ _
                _ ≤ 2 * M := by linarith
            exact mul_le_mul_of_nonneg_left this hε_pos.le
          have hlt : ε * (2 * M) < m := by
            calc ε * (2 * M) ≤ (m / (4 * M)) * (2 * M) :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
              _ = m / 2 := by field_simp [hM_pos.ne']; ring
              _ < m := half_lt_self hm_pos
          linarith
      have hcard₁ : (col ℓ₁).card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hab] at h1
        omega
      obtain ⟨ℓ', hℓ'_close, hℓ'_inj⟩ := ih ℓ₁ (δ' / 2) (half_pos hδ') hcard₁
      refine ⟨ℓ', fun y hy => ?_, hℓ'_inj⟩
      calc |ℓ' y - ℓ y| = |(ℓ' y - ℓ₁ y) + (ℓ₁ y - ℓ y)| := by ring_nf
        _ ≤ |ℓ' y - ℓ₁ y| + |ℓ₁ y - ℓ y| := abs_add_le _ _
        _ < δ' / 2 + δ' / 2 := add_lt_add (hℓ'_close y hy) (hdiff y hy)
        _ = δ' := add_halves δ'
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine ⟨ℓ, fun _ _ => by simpa, fun a ha b hb hab => ?_⟩
      by_contra hne
      have hmem : (a, b) ∈ col ℓ := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne, hab⟩
      rw [hemp] at hmem; simp at hmem

/-- Helper: `measureSupport μ` is closed and has full measure `1` in `Fin d → ℝ` for any
Borel probability measure `μ`. -/
private theorem measure_support_eq_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsClosed (measureSupport μ) ∧ μ (measureSupport μ) = 1 := by
  have hcompl_eq : (measureSupport μ)ᶜ = ⋃ U : {U : Set (Fin d → ℝ) // IsOpen U ∧ μ U = 0}, U.1 := by
    ext x; simp only [Set.mem_compl_iff, measureSupport, Set.mem_ofPred_eq, not_forall,
      Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨U, hUo, hxU, hnot⟩
      exact ⟨U, ⟨hUo, nonpos_iff_eq_zero.mp (not_lt.mp hnot)⟩, hxU⟩
    · rintro ⟨U, ⟨hUo, hU0⟩, hxU⟩
      exact ⟨U, hUo, hxU, by rw [hU0]; exact lt_irrefl 0⟩
  have hopen_compl : IsOpen (measureSupport μ)ᶜ := by
    rw [hcompl_eq]; exact isOpen_iUnion fun U => U.2.1
  have hclosed : IsClosed (measureSupport μ) := isOpen_compl_iff.mp hopen_compl
  have hnull : μ (measureSupport μ)ᶜ = 0 := by
    rw [hcompl_eq]
    obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun U : {U : Set (Fin d → ℝ) // IsOpen U ∧ μ U = 0} => U.1) (fun U => U.2.1)
    rw [← hs_eq]
    exact (MeasureTheory.measure_biUnion_null_iff hs_count).mpr fun U _ => U.2.2
  have hfull : μ (measureSupport μ) = 1 := by
    rw [← prob_compl_eq_zero_iff hclosed.measurableSet]; exact hnull
  exact ⟨hclosed, hfull⟩

/-- Helper: for a nonempty subset `C ⊆ K` (`K` compact) and continuous `ℓ : E →L[ℝ] ℝ`,
the top slice `{t ∈ C | sSup (ℓ '' C) - η < ℓ t}` is nonempty and relatively open in `C`! -/
private theorem exists_top_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} (hK : IsConvexBody K) (hCsub : C ⊆ interior K) (hCne : C.Nonempty)
    (ℓ : E →L[ℝ] ℝ) {η : ℝ} (hη : 0 < η) :
    let M := sSup (ℓ '' C)
    let W := {t ∈ C | M - η < ℓ t}
    (∀ t ∈ C, ℓ t ≤ M) ∧ W ⊆ C ∧ W.Nonempty ∧ (∃ U : Set E, IsOpen U ∧ W = C ∩ U) := by
  intro M W
  have hbdd : BddAbove (ℓ '' C) := by
    obtain ⟨x_max, _, hmax⟩ := hK.2.1.exists_isMaxOn hK.nonempty ℓ.continuous.continuousOn
    exact ⟨ℓ x_max, fun r hr => by obtain ⟨t, ht, rfl⟩ := hr; exact hmax (interior_subset (hCsub ht))⟩
  have hle : ∀ t ∈ C, ℓ t ≤ M := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hWne : W.Nonempty := by
    obtain ⟨r, ⟨t, htC, rfl⟩, hrt⟩ := exists_lt_of_lt_csSup (hCne.image ℓ) (show M - η < M by linarith)
    exact ⟨t, htC, hrt⟩
  refine ⟨hle, fun _ h => h.1, hWne, {t | M - η < ℓ t}, isOpen_lt continuous_const ℓ.continuous, rfl⟩

/-- Helper: bottom slice `{t ∈ C | ℓ t < sInf (ℓ '' C) + η}` is nonempty and relatively open in `C`. -/
private theorem exists_bot_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} (hK : IsConvexBody K) (hCsub : C ⊆ interior K) (hCne : C.Nonempty)
    (ℓ : E →L[ℝ] ℝ) {η : ℝ} (hη : 0 < η) :
    let m := sInf (ℓ '' C)
    let W := {t ∈ C | ℓ t < m + η}
    (∀ t ∈ C, m ≤ ℓ t) ∧ W ⊆ C ∧ W.Nonempty ∧ (∃ U : Set E, IsOpen U ∧ W = C ∩ U) := by
  intro m W
  have hbdd : BddBelow (ℓ '' C) := by
    obtain ⟨x_min, _, hmin⟩ := hK.2.1.exists_isMinOn hK.nonempty ℓ.continuous.continuousOn
    exact ⟨ℓ x_min, fun r hr => by obtain ⟨t, ht, rfl⟩ := hr; exact hmin (interior_subset (hCsub ht))⟩
  have hge : ∀ t ∈ C, m ≤ ℓ t := fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩
  have hWne : W.Nonempty := by
    obtain ⟨r, ⟨t, htC, rfl⟩, hrt⟩ := exists_lt_of_csInf_lt (hCne.image ℓ) (show m < m + η by linarith)
    exact ⟨t, htC, hrt⟩
  refine ⟨hge, fun _ h => h.1, hWne, {t | ℓ t < m + η}, isOpen_lt ℓ.continuous continuous_const, rfl⟩

/-- Helper for Proposition 14.1 (B2a): when the first bracket vanishes for `q`, `L` has no `none`
on `Qset q`, agrees with `D` on `Qset q → Qset q`, and is injective on `Qset q → Rset q`. -/
private theorem first_bracket_zero_props {p : ℕ}
    {L D : Comb.PairedLabel p → Option (Comb.PairedLabel p)}
    (hval : Comb.ValidPartialMaps L D) (q : Fin p → Bool)
    (hfirst0 : (Comb.Uset L q).card = 1 + Comb.eCount D (Comb.Qset q)) :
    (∀ u ∈ Comb.Qset q, L u ≠ none) ∧
    (∀ u ∈ Comb.Qset q, ∀ w ∈ Comb.Qset q, L u = some w → D u = some w) ∧
    (∀ u₁ ∈ Comb.Qset q, ∀ u₂ ∈ Comb.Qset q, ∀ r ∈ Comb.Rset q,
      L u₁ = some r → L u₂ = some r → u₁ = u₂) := by
  let Q := Comb.Qset q
  let R := Comb.Rset q
  let Q_none := Q.filter (fun u => L u = none)
  let Q_in := Q.filter (fun u => match L u with | some w => w ∈ Q | none => false)
  let Q_out := Q.filter (fun u => match L u with | some r => r ∈ R | none => false)
  let hits := R.filter (fun r => ∃ u ∈ Q, L u = some r)
  have hQR_part : ∀ w : Comb.PairedLabel p, (w ∈ Q ∧ w ∉ R) ∨ (w ∈ R ∧ w ∉ Q) := by
    intro w; unfold Q R Comb.Qset Comb.Rset; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases Comb.inQ q w <;> simp
  have hQ_split : Q_none.card + Q_in.card + Q_out.card = p := by
    have hd1 : Disjoint Q_none Q_in := Finset.disjoint_filter.mpr fun u _ h1 h2 => by simp [h1] at h2
    have hd2 : Disjoint (Q_none ∪ Q_in) Q_out := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with h1 | h1
      · simp [(Finset.mem_filter.mp h1).2] at h2
      · have h1' := (Finset.mem_filter.mp h1).2
        cases hLu : L u with
        | none => simp [hLu] at h2
        | some w =>
          simp only [hLu] at h1' h2
          rcases hQR_part w with ⟨_, hnr⟩ | ⟨_, hnq⟩
          · exact hnr h2
          · exact hnq h1'
    have hun : (Q_none ∪ Q_in) ∪ Q_out = Q := by
      ext u; simp only [Q_none, Q_in, Q_out, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hu
        cases hLu : L u with
        | none => exact Or.inl (Or.inl ⟨hu, rfl⟩)
        | some w =>
          rcases hQR_part w with ⟨hwQ, _⟩ | ⟨hwR, _⟩
          · exact Or.inl (Or.inr ⟨hu, hwQ⟩)
          · exact Or.inr ⟨hu, hwR⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun, Comb.card_Qset]
  have hR_split : (Comb.Uset L q).card + hits.card = p + 1 := by
    have hd : Disjoint (Comb.Uset L q) hits := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      obtain ⟨_, hno⟩ := Finset.mem_filter.mp hr1
      obtain ⟨_, u, hu, hLu⟩ := Finset.mem_filter.mp hr2
      exact hno u hu hLu
    have hun : Comb.Uset L q ∪ hits = R := by
      ext r; simp only [Comb.Uset, hits, Finset.mem_union, Finset.mem_filter]
      by_cases hr : r ∈ R
      · simp only [hr, true_and, iff_true]
        by_cases h : ∃ u ∈ Q, L u = some r
        · exact Or.inr h
        · push Not at h; exact Or.inl ⟨hr, h⟩
      · simp only [hr, false_and, or_false, iff_false]
        intro h; exact hr h.1
    rw [← Finset.card_union_of_disjoint hd, hun, Comb.card_Rset]
  let DQ := Q.filter (fun u => match D u with | some w => w ∈ Q | none => false)
  have hDQ_sub : DQ ⊆ Q_in := by
    intro u hu
    obtain ⟨huQ, hD⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨huQ, ?_⟩
    cases hDu : D u with
    | none => simp [hDu] at hD
    | some w => simp only [hDu] at hD; rw [hval.sub u w hDu]; exact hD
  have hDQ_card : Comb.eCount D Q = DQ.card := rfl
  have hfirst0' : (Comb.Uset L q).card = 1 + DQ.card := hfirst0
  have hDQ_le : DQ.card ≤ Q_in.card := Finset.card_le_card hDQ_sub
  have hhits_le : hits.card ≤ Q_out.card := by
    have hsurj : hits ⊆ Q_out.image (fun u => match L u with | some r => r | none => none) := by
      intro r hr
      obtain ⟨hrR, u, huQ, hLu⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, by rw [hLu]; exact hrR⟩, by simp [hLu]⟩
    exact (Finset.card_le_card hsurj).trans Finset.card_image_le
  have hnone0 : Q_none.card = 0 := by omega
  have hin_eq : DQ.card = Q_in.card := by omega
  have hout_eq : hits.card = Q_out.card := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro u huQ hLu
    have : u ∈ Q_none := Finset.mem_filter.mpr ⟨huQ, hLu⟩
    have := Finset.card_pos.mpr ⟨u, this⟩; omega
  · intro u huQ w hwQ hLu
    have hEq : DQ = Q_in := Finset.eq_of_subset_of_card_le hDQ_sub (by omega)
    have hu_in : u ∈ Q_in := Finset.mem_filter.mpr ⟨huQ, by rw [hLu]; exact hwQ⟩
    rw [← hEq] at hu_in
    have hD := (Finset.mem_filter.mp hu_in).2
    cases hDu : D u with
    | none => simp [hDu] at hD
    | some w' =>
      have hLw' := hval.sub u w' hDu
      have : w' = w := Option.some.inj (hLw'.symm.trans hLu)
      exact congrArg some this
  · intro u₁ hu₁ u₂ hu₂ r hrR hL1 hL2
    let f : Comb.PairedLabel p → Comb.PairedLabel p := fun u => match L u with | some x => x | none => none
    have himg_eq : Q_out.image f = hits := by
      ext x; simp only [Q_out, hits, f, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨huQ, huR⟩, rfl⟩
        cases hLu : L u with
        | none => simp [hLu] at huR
        | some y => simp only [hLu] at huR ⊢; exact ⟨huR, u, huQ, hLu⟩
      · rintro ⟨hxR, u, huQ, hLu⟩
        exact ⟨u, ⟨huQ, by rw [hLu]; exact hxR⟩, by simp [hLu]⟩
    have hinj : Set.InjOn f (Q_out : Set (Comb.PairedLabel p)) := by
      rw [← Finset.card_image_iff, himg_eq]; exact hout_eq
    have hu1_out : u₁ ∈ Q_out := Finset.mem_filter.mpr ⟨hu₁, by rw [hL1]; exact hrR⟩
    have hu2_out : u₂ ∈ Q_out := Finset.mem_filter.mpr ⟨hu₂, by rw [hL2]; exact hrR⟩
    exact hinj hu1_out hu2_out (by simp [f, hL1, hL2])

/-- Subcase B2a of Proposition 14.1: when some paired label `i'` has
`(C + {e i'}) ∩ (C + {e none}) = ∅`. -/
private theorem proposition_13_1_B2a {d : ℕ} {K C : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hCsub : C ⊆ interior K) (hCconn : IsConnected C)
    {T : Finset (Fin d → ℝ)} (hT_front : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hT_noT : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hT_convpos : (T : Set (Fin d → ℝ)) ⊆ (convexHull ℝ (T : Set (Fin d → ℝ))).extremePoints ℝ)
    {p : ℕ} (e : Comb.PairedLabel p ≃ T)
    (he : ∀ u v : Comb.PairedLabel p, IsShortPair K (e u).1 (e v).1 →
      ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b))
    (k : Fin p) (b : Bool)
    (hdisj_i' : Disjoint (C + {(e (some (k, b))).1}) (C + {(e none).1})) :
    ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
          ((2 : ℝ) ^ (p + 1))⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
          ((F + T).card : ℝ) := by
  let i' : Comb.PairedLabel p := some (k, b)
  let i : Comb.PairedLabel p := some (k, !b)
  obtain ⟨ℓ₀, hℓ₀_max⟩ := exists_strict_max_linear_of_extreme (e i).2 (hT_convpos (e i).2)
  have hT_erase_ne : (T.erase (e i).1).Nonempty := by
    refine ⟨(e none).1, Finset.mem_erase.mpr ⟨fun h => ?_, (e none).2⟩⟩
    have h1 := e.injective (Subtype.ext h); dsimp [i] at h1; cases h1
  let gap₀ : ℝ := ℓ₀ (e i).1 - (T.erase (e i).1).sup' hT_erase_ne ℓ₀
  have hgap₀_pos : 0 < gap₀ := by
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hT_erase_ne ℓ₀
    dsimp [gap₀]; rw [hyeq]
    linarith [hℓ₀_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
  obtain ⟨ℓ, hℓ_close, hℓ_inj⟩ := exists_injective_perturb_linear T ℓ₀ (show 0 < gap₀ / 3 by linarith)
  have hℓ_max : ∀ u : Comb.PairedLabel p, u ≠ i → ℓ (e u).1 < ℓ (e i).1 := by
    intro u hui
    have hne : (e u).1 ≠ (e i).1 := fun h => hui (e.injective (Subtype.ext h))
    have h1 : ℓ₀ (e u).1 ≤ ℓ₀ (e i).1 - gap₀ := by
      dsimp [gap₀]; linarith [Finset.le_sup' ℓ₀ (Finset.mem_erase.mpr ⟨hne, (e u).2⟩)]
    have hc1 := abs_lt.mp (hℓ_close (e u).1 (e u).2)
    have hc2 := abs_lt.mp (hℓ_close (e i).1 (e i).2)
    linarith
  let offT := T.offDiag
  have hoff_ne : offT.Nonempty := ⟨((e i).1, (e none).1), Finset.mem_offDiag.mpr
    ⟨(e i).2, (e none).2, fun h => by have h1 := e.injective (Subtype.ext h); dsimp [i] at h1; cases h1⟩⟩
  let η : ℝ := offT.inf' hoff_ne (fun xy => |ℓ xy.1 - ℓ xy.2|)
  have hη_pos : 0 < η := by
    obtain ⟨xy, hxy, hxyeq⟩ := Finset.exists_mem_eq_inf' hoff_ne (fun xy => |ℓ xy.1 - ℓ xy.2|)
    dsimp [η]; rw [hxyeq]
    obtain ⟨hx1, hx2, hne⟩ := Finset.mem_offDiag.mp hxy
    exact abs_pos.mpr (sub_ne_zero.mpr fun heq => hne (hℓ_inj hx1 hx2 heq))
  have hη_le : ∀ u v : Comb.PairedLabel p, u ≠ v → η ≤ |ℓ (e u).1 - ℓ (e v).1| := by
    intro u v huv
    have hne : (e u).1 ≠ (e v).1 := fun h => huv (e.injective (Subtype.ext h))
    exact Finset.inf'_le (f := fun xy : (Fin d → ℝ) × (Fin d → ℝ) => |ℓ xy.1 - ℓ xy.2|)
      (b := ((e u).1, (e v).1)) (Finset.mem_offDiag.mpr ⟨(e u).2, (e v).2, hne⟩)
  obtain ⟨hm_le, hWC, hWne, hWopen⟩ := exists_bot_slice hK hCsub hCconn.nonempty ℓ hη_pos
  let m := sInf (ℓ '' C)
  let W := {t ∈ C | ℓ t < m + η}
  refine ⟨W, hWC, hWne, hWopen, fun F hF => ?_⟩
  let FW := F.filter (fun t => t ∈ W)
  have hD_inc : ∀ t ∈ FW, ∀ u v : Comb.PairedLabel p,
      shiftMap F e t u = some v → ℓ (e u).1 < ℓ (e v).1 := by
    intro t htFW u v hD
    obtain ⟨htF, htC, htlt⟩ := Finset.mem_filter.mp htFW
    obtain ⟨hvu, hmem⟩ := (shiftMap_eq_some_iff hT_front hT_noT (hF.trans hCsub) e (hCsub htC) u v).mp hD
    have h1 : m ≤ ℓ (t + (e v).1 - (e u).1) := hm_le _ (hF hmem)
    rw [map_sub, map_add] at h1
    have hgap := hη_le u v hvu.symm
    rcases le_or_gt (ℓ (e v).1) (ℓ (e u).1) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap; linarith
    · exact hlt
  have hDi_none : ∀ t ∈ FW, shiftMap F e t i = none := by
    intro t htFW
    cases hD : shiftMap F e t i with
    | none => rfl
    | some v =>
      have hinc := hD_inc t htFW i v hD
      have hne : v ≠ i := ((shiftMap_eq_some_iff hT_front hT_noT (hF.trans hCsub) e
        (hCsub (hF (Finset.mem_filter.mp htFW).1)) i v).mp hD).1
      linarith [hℓ_max v hne]
  have hsecond_pos : ∀ t ∈ FW, ∀ q : Fin p → Bool,
      1 ≤ (Comb.Uset (litMap K e t) q).card -
        Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q) := by
    intro t htFW q
    have htF := (Finset.mem_filter.mp htFW).1
    have hval := validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he htF
    have hUne : (Comb.Uset (litMap K e t) q).Nonempty :=
      Finset.card_pos.mp (by have := Comb.first_bracket_nonneg hval q; omega)
    obtain ⟨u_max, hu_mem, hu_max⟩ := Finset.exists_mem_eq_sup' hUne (fun u => ℓ (e u).1)
    let E_U := (Comb.Uset (litMap K e t) q).filter
        (fun u => match shiftMap F e t u with | some w => w ∈ Comb.Uset (litMap K e t) q | none => false)
    have hnot_in : u_max ∉ E_U := by
      intro hmem
      have hcond := (Finset.mem_filter.mp hmem).2
      cases hD : shiftMap F e t u_max with
      | none => simp [hD] at hcond
      | some w =>
        simp only [hD] at hcond
        have hlt := hD_inc t htFW u_max w hD
        have hle : ℓ (e w).1 ≤ ℓ (e u_max).1 := by
          rw [← hu_max]; exact Finset.le_sup' (fun u => ℓ (e u).1) hcond
        linarith
    have hsub : E_U ⊆ (Comb.Uset (litMap K e t) q).erase u_max := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hnot_in (h ▸ hu), (Finset.mem_filter.mp hu).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu_mem] at hc
    have hE_eq : Comb.eCount (shiftMap F e t) (Comb.Uset (litMap K e t) q) = E_U.card := rfl
    have hUpos : 1 ≤ (Comb.Uset (litMap K e t) q).card := Finset.card_pos.mpr hUne
    omega
  let FW_flat := FW.filter (fun t => ∀ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q = 1)
  let FW_hi := FW \ FW_flat
  have hhi_sum : ∀ t ∈ FW_hi, 2 ^ p + 1 ≤
      ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
    intro t ht
    have htFW : t ∈ FW := (Finset.mem_sdiff.mp ht).1
    have hnot : ¬ ∀ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q = 1 :=
      fun hall => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨htFW, hall⟩)
    push Not at hnot
    obtain ⟨q₀, hq₀⟩ := hnot
    have hge1 : ∀ q : Fin p → Bool, 1 ≤ Comb.Phi (litMap K e t) (shiftMap F e t) q := fun q => by
      unfold Comb.Phi; have := hsecond_pos t htFW q; omega
    have hq₀_ge2 : 2 ≤ Comb.Phi (litMap K e t) (shiftMap F e t) q₀ := by
      have := hge1 q₀; omega
    have h1 := Finset.add_sum_erase Finset.univ
      (fun q => Comb.Phi (litMap K e t) (shiftMap F e t) q) (Finset.mem_univ q₀)
    have hrest : (Finset.univ.erase q₀).card ≤
        ∑ q ∈ Finset.univ.erase q₀, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
      calc (Finset.univ.erase q₀).card = ∑ _q ∈ Finset.univ.erase q₀, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q _ => hge1 q
    rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ] at hrest
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hrest
    have h2p : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  have hflat_ex : ∀ t ∈ FW_flat, ∃ v : Comb.PairedLabel p,
      (v = i' ∨ v = none) ∧
      litMap K e t i = some v ∧
      (∀ t' ∈ F, ∀ u : Comb.PairedLabel p, t' + (e u).1 = t + (e v).1 → t' = t ∧ u = v) := by
    intro t ht_fl
    have htFW : t ∈ FW := (Finset.mem_filter.mp ht_fl).1
    have htF : t ∈ F := (Finset.mem_filter.mp htFW).1
    have hphi1 : ∀ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q = 1 :=
      (Finset.mem_filter.mp ht_fl).2
    have hfirst0 : ∀ q : Fin p → Bool,
        (Comb.Uset (litMap K e t) q).card = 1 + Comb.eCount (shiftMap F e t) (Comb.Qset q) := by
      intro q
      have h1 := hphi1 q
      have h2 := hsecond_pos t htFW q
      have hval := validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he htF
      have h3 := Comb.first_bracket_nonneg hval q
      unfold Comb.Phi at h1; omega
    have hq_decomp : ∀ q : Fin p → Bool,
        (∀ u ∈ Comb.Qset q, litMap K e t u ≠ none) ∧
        (∀ u ∈ Comb.Qset q, ∀ w ∈ Comb.Qset q, litMap K e t u = some w → shiftMap F e t u = some w) ∧
        (∀ u₁ ∈ Comb.Qset q, ∀ u₂ ∈ Comb.Qset q, ∀ r ∈ Comb.Rset q,
          litMap K e t u₁ = some r → litMap K e t u₂ = some r → u₁ = u₂) := fun q =>
      first_bracket_zero_props (validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he htF)
        q (hfirst0 q)
    let q₀ : Fin p → Bool := fun _ => !b
    have hi_q₀ : i ∈ Comb.Qset q₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i, q₀, Comb.inQ]⟩
    have hLi_ne : litMap K e t i ≠ none := (hq_decomp q₀).1 i hi_q₀
    cases hLi : litMap K e t i with
    | none => exact (hLi_ne hLi).elim
    | some v =>
      have hvi : v ≠ i := ((litMap_eq_some_iff hT_front hT_noT e (hCsub (hF htF)) i v).mp hLi).1
      have hv_in : v = i' ∨ v = none := by
        rcases v with _ | ⟨kv, bv⟩
        · exact Or.inr rfl
        · by_cases hkv : kv = k
          · subst hkv
            have hbv : bv = b := by cases b <;> cases bv <;> simp_all [i]
            subst hbv; exact Or.inl rfl
          · let q₁ : Fin p → Bool := fun j => if j = k then !b else bv
            have hi_q1 : i ∈ Comb.Qset q₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i, q₁, Comb.inQ]⟩
            have hv_q1 : some (kv, bv) ∈ Comb.Qset q₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q₁, hkv, Comb.inQ]⟩
            have hDi := (hq_decomp q₁).2.1 i hi_q1 (some (kv, bv)) hv_q1 hLi
            rw [hDi_none t htFW] at hDi; cases hDi
      refine ⟨v, hv_in, rfl, fun t' ht' u hteq => ?_⟩
      by_cases huv : u = v
      · subst huv; exact ⟨add_right_cancel hteq, rfl⟩
      · exfalso
        have hDu : shiftMap F e t u = some v :=
          (shiftMap_eq_some_iff hT_front hT_noT (hF.trans hCsub) e (hCsub (hF htF)) u v).mpr
            ⟨Ne.symm huv, by
              have : t + (e v).1 - (e u).1 = t' := by rw [← hteq]; abel
              rwa [this]⟩
        have hval := validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he htF
        have hLu : litMap K e t u = some v := hval.sub u v hDu
        by_cases hui : u = i
        · rw [hui, hDi_none t htFW] at hDu; cases hDu
        · by_cases hu_other : u = i' ∨ u = none
          · have hmem_inter : t + (e v).1 ∈ (C + {(e i').1}) ∩ (C + {(e none).1}) := by
              rcases hv_in with rfl | rfl <;> rcases hu_other with rfl | rfl
              · exact (huv rfl).elim
              · exact ⟨⟨t, hF htF, (e i').1, Set.mem_singleton _, rfl⟩,
                  ⟨t', hF ht', (e none).1, Set.mem_singleton _, hteq⟩⟩
              · exact ⟨⟨t', hF ht', (e i').1, Set.mem_singleton _, hteq⟩,
                  ⟨t, hF htF, (e none).1, Set.mem_singleton _, rfl⟩⟩
              · exact (huv rfl).elim
            exact Set.disjoint_left.mp hdisj_i' hmem_inter.1 hmem_inter.2
          · rcases u with _ | ⟨ku, bu⟩
            · exact hu_other (Or.inr rfl)
            · have hku : ku ≠ k := by
                rintro rfl; cases b <;> cases bu <;> simp_all [i, i']
              let q₂ : Fin p → Bool := fun j => if j = k then !b else bu
              have hi_q2 : i ∈ Comb.Qset q₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i, q₂, Comb.inQ]⟩
              have hu_q2 : some (ku, bu) ∈ Comb.Qset q₂ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q₂, hku, Comb.inQ]⟩
              have hv_R2 : v ∈ Comb.Rset q₂ := by
                rcases hv_in with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i', q₂, Comb.inQ]⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Comb.inQ]⟩
              exact hui ((hq_decomp q₂).2.2 (some (ku, bu)) hu_q2 i hi_q2 v hv_R2 hLu hLi)
  have hJ_ge : ∀ q : Fin p → Bool, q k = !b → FW_flat.card ≤ (uncountedSet K F e q).card := by
    intro q hqk
    let f_flat : (Fin d → ℝ) → (Fin d → ℝ) := fun t =>
      if h : t ∈ FW_flat then t + (e (Classical.choose (hflat_ex t h))).1 else t
    refine Finset.card_le_card_of_injOn f_flat ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe] at ht ⊢
      dsimp only [f_flat]; simp only [ht, ↓reduceDIte]
      set v := Classical.choose (hflat_ex t ht)
      obtain ⟨hv_in, hLi, huniq⟩ := Classical.choose_spec (hflat_ex t ht)
      have htF : t ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have hi_Q : i ∈ Comb.Qset q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i, hqk, Comb.inQ]⟩
      have hv_notQ : v ∉ Comb.Qset q := by
        change Classical.choose (hflat_ex t ht) ∉ Comb.Qset q
        rcases hv_in with hv1 | hv1 <;> rw [hv1]
        · intro hmem; have := (Finset.mem_filter.mp hmem).2; simp [i', hqk, Comb.inQ] at this
        · intro hmem; have := (Finset.mem_filter.mp hmem).2; simp [Comb.inQ] at this
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_add.mpr ⟨t, htF, (e v).1, (e v).2, rfl⟩, ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨t', ht', x, hxQ, htx⟩ := Finset.mem_add.mp hmem
        obtain ⟨u, huQ, rfl⟩ := Finset.mem_image.mp hxQ
        have ⟨_, huv⟩ := huniq t' ht' u htx
        exact hv_notQ (by dsimp only [v]; rw [← huv]; exact huQ)
      · intro t' ht' a haU hta
        obtain ⟨rfl, rfl⟩ := huniq t' ht' a hta
        exact (Finset.mem_filter.mp haU).2 i hi_Q hLi
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe] at ht₁ ht₂
      dsimp only [f_flat] at heq
      simp only [ht₁, ht₂, ↓reduceDIte] at heq
      obtain ⟨_, _, huniq2⟩ := Classical.choose_spec (hflat_ex t₂ ht₂)
      have ht1F : t₁ ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).1
      exact (huniq2 t₁ ht1F (Classical.choose (hflat_ex t₁ ht₁)) heq).1
  have hsum_J : FW_flat.card ≤ ∑ q : Fin p → Bool, 2 * (uncountedSet K F e q).card := by
    let q₀ : Fin p → Bool := fun _ => !b
    have h1 := hJ_ge q₀ rfl
    have h2 : 2 * (uncountedSet K F e q₀).card ≤
        ∑ q : Fin p → Bool, 2 * (uncountedSet K F e q).card :=
      Finset.single_le_sum (f := fun q => 2 * (uncountedSet K F e q).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
    omega
  have hsum_q : ∑ _q : Fin p → Bool, ((2 * p + 1) * F.card) +
      (∑ q : Fin p → Bool, ∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q) +
      (∑ q : Fin p → Bool, 2 * (uncountedSet K F e q).card) ≤
      ∑ _q : Fin p → Bool, (2 * (F + T).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => odd_count_ineq hK hT_front hT_noT (hF.trans hCsub) e he q
  rw [Finset.sum_comm] at hsum_q
  have hphi_ge : F.card * 2 ^ p + FW_hi.card ≤
      ∑ t ∈ F, ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
    have hpt : ∀ t ∈ F, (2 ^ p + if t ∈ FW_hi then 1 else 0) ≤
        ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
      intro t ht
      split_ifs with hthi
      · exact hhi_sum t hthi
      · exact Comb.lemma_comb (validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he ht)
    have hs := Finset.sum_le_sum hpt
    have hsub_hi : FW_hi ⊆ F := (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub_hi, Finset.sum_const, smul_eq_mul, mul_one] at hs
    exact hs
  have hFW_split : FW_hi.card + FW_flat.card = FW.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcard_q : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by simp
  simp only [Finset.sum_const, smul_eq_mul, hcard_q] at hsum_q
  have hN : 2 ^ (p + 1) * (p + 1) * F.card + FW.card ≤ 2 ^ (p + 1) * (F + T).card := by
    have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by ring
    have h1 : 2 ^ p * ((2 * p + 1) * F.card) + (F.card * 2 ^ p + FW.card) ≤
        2 ^ p * (2 * (F + T).card) := by omega
    have h2 : 2 ^ (p + 1) * (p + 1) * F.card = 2 ^ p * ((2 * p + 1) * F.card) + F.card * 2 ^ p := by
      rw [hpow]; ring
    have h3 : 2 ^ (p + 1) * (F + T).card = 2 ^ p * (2 * (F + T).card) := by
      rw [hpow]; ring
    omega
  have hR : ((2 : ℝ) ^ (p + 1)) * ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + (FW.card : ℝ) ≤
      ((2 : ℝ) ^ (p + 1)) * ((F + T).card : ℝ) := by exact_mod_cast hN
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
  have hdiv := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr h2pos.le)
  have hsimpL : ((2 : ℝ) ^ (p + 1))⁻¹ * (((2 : ℝ) ^ (p + 1)) * ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + (FW.card : ℝ)) =
      ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + ((2 : ℝ) ^ (p + 1))⁻¹ * (FW.card : ℝ) := by
    field_simp [h2pos.ne']
  have hsimpR : ((2 : ℝ) ^ (p + 1))⁻¹ * (((2 : ℝ) ^ (p + 1)) * ((F + T).card : ℝ)) = ((F + T).card : ℝ) := by
    field_simp [h2pos.ne']
  have hFW_eq' : ∀ (inst : DecidablePred (fun t => t ∈ W)),
      ((@Finset.filter _ (fun t => t ∈ W) inst F).card : ℝ) = (FW.card : ℝ) := fun _ =>
    congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext t; simp [FW])
  rw [hFW_eq']
  linarith

/-- Subcase B2b of Proposition 14.1: when every paired label `i` meets `none` in `C` and
`C ⊆ ⋃_{j ≠ i} closure (O i j)`. -/
private theorem proposition_13_1_B2b {d : ℕ} {K C : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hCsub : C ⊆ interior K) (hCconn : IsConnected C)
    {T : Finset (Fin d → ℝ)} (hT_front : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hT_noT : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hT_convpos : (T : Set (Fin d → ℝ)) ⊆ (convexHull ℝ (T : Set (Fin d → ℝ))).extremePoints ℝ)
    {p : ℕ} (hp_pos : 1 ≤ p) (e : Comb.PairedLabel p ≃ T)
    (hcover : ∀ (k : Fin p) (b : Bool),
      C ⊆ ⋃ j ∈ (Finset.univ.erase (some (k, b))),
        closure {t ∈ C | Illuminates K (t - (e (some (k, b))).1) (e j).1})
    (hpair_meet : ∀ (k : Fin p) (b : Bool),
      ((C + {(e (some (k, b))).1}) ∩ (C + {(e none).1})).Nonempty) :
    ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
          ((2 : ℝ) ^ (p + 1))⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
          ((F + T).card : ℝ) := by
  let O (i j : Comb.PairedLabel p) : Set (Fin d → ℝ) :=
    {t ∈ C | Illuminates K (t - (e i).1) (e j).1}
  have hpaired_disj : ∀ (k₁ : Fin p) (b₁ : Bool) (k₂ : Fin p) (b₂ : Bool),
      (k₁, b₁) ≠ (k₂, b₂) →
      Disjoint (C + {(e (some (k₁, b₁))).1}) (C + {(e (some (k₂, b₂))).1}) := by
    intro k₁ b₁ k₂ b₂ hne
    let i : Comb.PairedLabel p := some (k₁, b₁)
    let Aset : Set (Fin d → ℝ) := closure (O i none)
    let Bset : Set (Fin d → ℝ) :=
      ⋃ j ∈ ((Finset.univ.erase i).erase none), closure (O i j)
    have hA_cl : IsClosed Aset := isClosed_closure
    have hB_cl : IsClosed Bset := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hCA_ne : (C ∩ Aset).Nonempty := by
      obtain ⟨z, ⟨t₁, ht₁, _, rfl, h1⟩, ⟨t₂, ht₂, _, rfl, h2⟩⟩ := hpair_meet k₁ b₁
      refine ⟨t₂, ht₂, subset_closure ⟨ht₂, ?_⟩⟩
      have hne_dir : t₂ - (e i).1 ≠ 0 := fun h0 =>
        (hT_front (e i).2).2 ((sub_eq_zero.mp h0) ▸ hCsub ht₂)
      refine ⟨hne_dir, 1, one_pos, ?_⟩
      rw [one_smul]
      have heq : t₁ + (e i).1 = t₂ + (e none).1 := h1.trans h2.symm
      have : (e none).1 + (t₂ - (e i).1) = t₁ := by
        calc (e none).1 + (t₂ - (e i).1) = (t₂ + (e none).1) - (e i).1 := by abel
          _ = (t₁ + (e i).1) - (e i).1 := by rw [← heq]
          _ = t₁ := by abel
      rw [this]; exact hCsub ht₁
    have hCAB_empty : C ∩ Aset ∩ Bset = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro t ⟨⟨htC, htA⟩, htB⟩
      obtain ⟨j, hj_mem, htj⟩ := Set.mem_iUnion₂.mp htB
      have hj_ne_none : j ≠ none := (Finset.mem_erase.mp hj_mem).1
      have hj_ne_i : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).1
      rcases j with _ | ⟨kj, bj⟩
      · exact hj_ne_none rfl
      have hcompat_jn : AreCompatible K (e (some (kj, bj))).1 (e none).1 := by
        obtain ⟨z, ⟨t₁, ht₁, _, rfl, h1⟩, ⟨t₂, ht₂, _, rfl, h2⟩⟩ := hpair_meet kj bj
        have hne_jn : (e (some (kj, bj))).1 ≠ (e none).1 := fun h => by
          have := e.injective (Subtype.ext h); cases this
        exact (areCompatible_iff_inter_interior_nonempty hK
          (hK.frontier_subset (hT_front (e (some (kj, bj))).2))
          (hK.frontier_subset (hT_front (e none).2)) hne_jn).mpr
          ⟨z, ⟨t₁, hCsub ht₁, h1⟩, ⟨t₂, hCsub ht₂, h2⟩⟩
      obtain ⟨_, w, hwj, hwn⟩ := hcompat_jn
      let u : Fin d → ℝ := t - (e i).1
      have hui : Illuminates K u (e i).1 :=
        illuminates_sub_of_mem_interior
          (fun h0 => (hT_front (e i).2).2 (h0 ▸ hCsub htC)) (hCsub htC)
      have hcont_u : Continuous (fun ε : ℝ => u + ε • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hopen_ε : IsOpen {ε : ℝ | Illuminates K (u + ε • w) (e i).1} :=
        (isOpen_illuminating_dirs K (e i).1).preimage hcont_u
      have h0_mem : (0 : ℝ) ∈ {ε : ℝ | Illuminates K (u + ε • w) (e i).1} := by
        simpa using hui
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen_ε 0 h0_mem
      let ε : ℝ := δ / 2
      have hεpos : 0 < ε := half_pos hδpos
      have hill_i : Illuminates K (u + ε • w) (e i).1 :=
        hδball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos]; dsimp [ε]; linarith)
      have hsub_cl : ∀ x : Comb.PairedLabel p, t ∈ closure (O i x) →
          u ∈ closure {v : Fin d → ℝ | Illuminates K v (e x).1} := by
        intro x htx
        have himg := image_closure_subset_closure_image (f := fun s : Fin d → ℝ => s - (e i).1)
          (continuous_id.sub continuous_const) (Set.mem_image_of_mem _ htx)
        refine closure_mono ?_ himg
        rintro _ ⟨s, ⟨_, hslit⟩, rfl⟩; exact hslit
      have hill_n : Illuminates K (u + ε • w) (e none).1 := by
        rw [add_comm]
        exact illuminates_add_closure hK.1 (hT_front (e none).2) hK.isClosed
          (illuminates_smul_pos hεpos hwn) (hsub_cl none htA)
      have hill_j : Illuminates K (u + ε • w) (e (some (kj, bj))).1 := by
        rw [add_comm]
        exact illuminates_add_closure hK.1 (hT_front (e (some (kj, bj))).2) hK.isClosed
          (illuminates_smul_pos hεpos hwj) (hsub_cl (some (kj, bj)) htj)
      have hne_in : (e i).1 ≠ (e none).1 := fun h => by
        have h1 := e.injective (Subtype.ext h); dsimp [i] at h1; cases h1
      have hne_ij : (e i).1 ≠ (e (some (kj, bj))).1 := fun h =>
        hj_ne_i (e.injective (Subtype.ext h)).symm
      have hne_nj : (e none).1 ≠ (e (some (kj, bj))).1 := fun h => by
        have := e.injective (Subtype.ext h); cases this
      rcases hT_noT (u + ε • w) (e i).1 (e i).2 (e none).1 (e none).2
        (e (some (kj, bj))).1 (e (some (kj, bj))).2 hill_i hill_n hill_j with h | h | h
      · exact hne_in h
      · exact hne_ij h
      · exact hne_nj h
    have hC_sub_AB : C ⊆ Aset ∪ Bset := by
      intro t htC
      obtain ⟨j, hj_er, htj⟩ := Set.mem_iUnion₂.mp (hcover k₁ b₁ htC)
      by_cases hjn : j = none
      · subst hjn; exact Or.inl htj
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjn, hj_er⟩, htj⟩)
    have hCB_empty : C ∩ Bset = ∅ := by
      by_contra hne_CB
      have hCB_non : (C ∩ Bset).Nonempty := Set.ne_empty_iff_nonempty.mp hne_CB
      have hconn_contra := hCconn.isPreconnected Bsetᶜ Asetᶜ hB_cl.isOpen_compl hA_cl.isOpen_compl
        (fun t htC => by
          by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
          have : t ∈ C ∩ Aset ∩ Bset := ⟨⟨htC, hnot.2⟩, hnot.1⟩
          rw [hCAB_empty] at this; exact this)
        (let ⟨t, htC, htA⟩ := hCA_ne; ⟨t, htC, fun htB => by
          have : t ∈ C ∩ Aset ∩ Bset := ⟨⟨htC, htA⟩, htB⟩
          rw [hCAB_empty] at this; exact this⟩)
        (let ⟨t, htC, htB⟩ := hCB_non; ⟨t, htC, fun htA => by
          have : t ∈ C ∩ Aset ∩ Bset := ⟨⟨htC, htA⟩, htB⟩
          rw [hCAB_empty] at this; exact this⟩)
      obtain ⟨t, htC, htnotB, htnotA⟩ := hconn_contra
      rcases hC_sub_AB htC with hA | hB
      · exact htnotA hA
      · exact htnotB hB
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, _, rfl, h1⟩ ⟨t₂, ht₂, _, rfl, h2⟩
    have hj_mem : (some (k₂, b₂) : Comb.PairedLabel p) ∈ (Finset.univ.erase i).erase none := by
      refine Finset.mem_erase.mpr ⟨by simp, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩⟩
      exact hne (Option.some.inj h).symm
    have ht₂_in : t₂ ∈ O i (some (k₂, b₂)) := by
      refine ⟨ht₂, fun h0 => (hT_front (e i).2).2 ((sub_eq_zero.mp h0) ▸ hCsub ht₂), 1, one_pos, ?_⟩
      rw [one_smul]
      have heq : t₁ + (e i).1 = t₂ + (e (some (k₂, b₂))).1 := h1.trans h2.symm
      have : (e (some (k₂, b₂))).1 + (t₂ - (e i).1) = t₁ := by
        calc (e (some (k₂, b₂))).1 + (t₂ - (e i).1) = (t₂ + (e (some (k₂, b₂))).1) - (e i).1 := by abel
          _ = (t₁ + (e i).1) - (e i).1 := by rw [← heq]
          _ = t₁ := by abel
      rw [this]; exact hCsub ht₁
    have hcontra : t₂ ∈ C ∩ Bset :=
      ⟨ht₂, Set.mem_iUnion₂.mpr ⟨some (k₂, b₂), hj_mem, subset_closure ht₂_in⟩⟩
    rw [hCB_empty] at hcontra; exact hcontra
  obtain ⟨ℓ, hℓ_max⟩ := exists_strict_max_linear_of_extreme (e none).2 (hT_convpos (e none).2)
  have hT_erase_ne : (T.erase (e none).1).Nonempty := by
    let k₀ : Fin p := ⟨0, by omega⟩
    refine ⟨(e (some (k₀, false))).1, Finset.mem_erase.mpr ⟨fun h => ?_, (e (some (k₀, false))).2⟩⟩
    have := e.injective (Subtype.ext h); cases this
  let η : ℝ := ℓ (e none).1 - (T.erase (e none).1).sup' hT_erase_ne ℓ
  have hη_pos : 0 < η := by
    obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hT_erase_ne ℓ
    dsimp [η]; rw [hyeq]
    linarith [hℓ_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
  obtain ⟨hM_ge, hWC, hWne, hWopen⟩ := exists_top_slice hK hCsub hCconn.nonempty ℓ hη_pos
  let M := sSup (ℓ '' C)
  let W := {t ∈ C | M - η < ℓ t}
  refine ⟨W, hWC, hWne, hWopen, fun F hF => ?_⟩
  let FW := F.filter (fun t => t ∈ W)
  let paired_union := (Finset.univ : Finset (Fin p × Bool)).biUnion
    (fun kb => F.image (· + (e (some kb)).1))
  have hpair_disj_F : Set.PairwiseDisjoint (Set.univ : Set (Fin p × Bool))
      (fun kb => F.image (· + (e (some kb)).1)) := by
    intro kb₁ _ kb₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨t₂, ht₂, hteq⟩ := Finset.mem_image.mp hz2
    exact Set.disjoint_left.mp (hpaired_disj kb₁.1 kb₁.2 kb₂.1 kb₂.2 hne)
      ⟨t₁, hF ht₁, (e (some kb₁)).1, Set.mem_singleton _, rfl⟩
      ⟨t₂, hF ht₂, (e (some kb₂)).1, Set.mem_singleton _, hteq⟩
  have hpaired_card : paired_union.card = 2 * p * F.card := by
    dsimp [paired_union]
    rw [Finset.card_biUnion (fun a _ b _ h => hpair_disj_F (Set.mem_univ a) (Set.mem_univ b) h)]
    calc ∑ kb : Fin p × Bool, (F.image (· + (e (some kb)).1)).card
        = ∑ _kb : Fin p × Bool, F.card := Finset.sum_congr rfl fun kb _ =>
          Finset.card_image_of_injective _ (add_left_injective _)
      _ = (Finset.univ : Finset (Fin p × Bool)).card * F.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * p * F.card := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hW_disj_paired : Disjoint (FW.image (· + (e none).1)) paired_union := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, htFW, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨kb, _, hz_kb⟩ := Finset.mem_biUnion.mp hz2
    obtain ⟨t', ht'F, hteq⟩ := Finset.mem_image.mp hz_kb
    have hne : (e (some kb)).1 ≠ (e none).1 := fun h => by
      have := e.injective (Subtype.ext h); cases this
    have hy_le : ℓ (e (some kb)).1 ≤ ℓ (e none).1 - η := by
      dsimp [η]; linarith [Finset.le_sup' ℓ (Finset.mem_erase.mpr ⟨hne, (e (some kb)).2⟩)]
    have ht_gt : M - η < ℓ t := (Finset.mem_filter.mp htFW).2.2
    have ht'_le : ℓ t' ≤ M := hM_ge t' (hF ht'F)
    have hℓeq : ℓ t' + ℓ (e (some kb)).1 = ℓ t + ℓ (e none).1 := by rw [← map_add, ← map_add, hteq]
    linarith
  have hunion_sub : FW.image (· + (e none).1) ∪ paired_union ⊆ F + T := by
    intro z hz
    rcases Finset.mem_union.mp hz with h1 | h2
    · obtain ⟨t, htFW, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_add.mpr ⟨t, (Finset.mem_filter.mp htFW).1, (e none).1, (e none).2, rfl⟩
    · obtain ⟨kb, _, hzkb⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hzkb
      exact Finset.mem_add.mpr ⟨t, htF, (e (some kb)).1, (e (some kb)).2, rfl⟩
  have htot_card : (p + 1) * F.card + FW.card ≤ (F + T).card := by
    have h1 : FW.card + 2 * p * F.card ≤ (F + T).card := by
      calc FW.card + 2 * p * F.card
          = (FW.image (· + (e none).1)).card + paired_union.card := by
            rw [Finset.card_image_of_injective _ (add_left_injective _), hpaired_card]
        _ = (FW.image (· + (e none).1) ∪ paired_union).card :=
            (Finset.card_union_of_disjoint hW_disj_paired).symm
        _ ≤ (F + T).card := Finset.card_le_card hunion_sub
    have h2p_ge : p + 1 ≤ 2 * p := by omega
    have := Nat.mul_le_mul_right F.card h2p_ge
    omega
  have htot_R : ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + (FW.card : ℝ) ≤ ((F + T).card : ℝ) := by
    exact_mod_cast htot_card
  have hinv_le : ((2 : ℝ) ^ (p + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hFW_eq' : ∀ (inst : DecidablePred (fun t => t ∈ W)),
      ((@Finset.filter _ (fun t => t ∈ W) inst F).card : ℝ) = (FW.card : ℝ) := fun _ =>
    congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext t; simp [FW])
  rw [hFW_eq']
  nlinarith [Nat.cast_nonneg (α := ℝ) FW.card]

/-- Odd-component connected-support gain `\eqref{L-gap}` for Proposition 14.1. -/
private theorem proposition_13_1_odd_gap {d : ℕ} {K C : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hCsub : C ⊆ interior K) (hCconn : IsConnected C)
    {T : Finset (Fin d → ℝ)} (hT_front : (T : Set (Fin d → ℝ)) ⊆ frontier K)
    (hT_noT : NoLitTriple K (T : Set (Fin d → ℝ)))
    (hT_convpos : (T : Set (Fin d → ℝ)) ⊆ (convexHull ℝ (T : Set (Fin d → ℝ))).extremePoints ℝ)
    {p : ℕ} (hp_pos : 1 ≤ p) (hT_card : T.card = 2 * p + 1) :
    ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
          ((2 : ℝ) ^ (p + 1))⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
          ((F + T).card : ℝ) := by
  obtain ⟨e, he⟩ := exists_odd_pairing hK hT_front hT_noT hT_card
  let O (i j : Comb.PairedLabel p) : Set (Fin d → ℝ) :=
    {t ∈ C | Illuminates K (t - (e i).1) (e j).1}
  by_cases hB1 : ∃ (k : Fin p) (b : Bool),
      (C \ ⋃ j ∈ (Finset.univ.erase (some (k, b))), closure (O (some (k, b)) j)).Nonempty
  · obtain ⟨k, b, hWne⟩ := hB1
    let i : Comb.PairedLabel p := some (k, b)
    let U : Set (Fin d → ℝ) := (⋃ j ∈ (Finset.univ.erase i), closure (O i j))ᶜ
    have hUo : IsOpen U := isOpen_compl_iff.mpr
      (isClosed_biUnion_finset fun _ _ => isClosed_closure)
    let W : Set (Fin d → ℝ) := C ∩ U
    refine ⟨W, Set.inter_subset_left, hWne, ⟨U, hUo, rfl⟩, fun F hF => ?_⟩
    let FW := F.filter (fun t => t ∈ W)
    have hLnone : ∀ t ∈ FW, litMap K e t i = none := by
      intro t htFW
      obtain ⟨htF, htC, htU⟩ := Finset.mem_filter.mp htFW
      cases hL : litMap K e t i with
      | none => rfl
      | some j =>
        obtain ⟨hji, hlit⟩ := (litMap_eq_some_iff hT_front hT_noT e (hCsub htC) i j).mp hL
        exfalso; apply htU
        refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
        exact subset_closure ⟨htC, hlit⟩
    have hsum_q : ∑ _q : Fin p → Bool, ((2 * p + 1) * F.card) +
        ∑ q : Fin p → Bool, ∑ t ∈ F, Comb.Phi (litMap K e t) (shiftMap F e t) q ≤
        ∑ _q : Fin p → Bool, (2 * (F + T).card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      exact (Nat.le_add_right _ _).trans (odd_count_ineq hK hT_front hT_noT (hF.trans hCsub) e he q)
    rw [Finset.sum_comm] at hsum_q
    have hphi_ge : F.card * 2 ^ p + FW.card ≤
        ∑ t ∈ F, ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
      have hpt : ∀ t ∈ F, (2 ^ p + if t ∈ FW then 1 else 0) ≤
          ∑ q : Fin p → Bool, Comb.Phi (litMap K e t) (shiftMap F e t) q := by
        intro t ht
        have hval := validPartialMaps_lit_shift hK hT_front hT_noT (hF.trans hCsub) e he ht
        split_ifs with htW
        · exact Comb.lemma_comb_strict hval k b (hLnone t htW)
        · exact Comb.lemma_comb hval
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul, mul_one] at hs
      exact hs
    have hcard_q : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by simp
    simp only [Finset.sum_const, smul_eq_mul, hcard_q] at hsum_q
    have hN : 2 ^ (p + 1) * (p + 1) * F.card + FW.card ≤ 2 ^ (p + 1) * (F + T).card := by
      have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by ring
      have h1 : 2 ^ p * ((2 * p + 1) * F.card) + (F.card * 2 ^ p + FW.card) ≤
          2 ^ p * (2 * (F + T).card) := by omega
      have h2 : 2 ^ (p + 1) * (p + 1) * F.card = 2 ^ p * ((2 * p + 1) * F.card) + F.card * 2 ^ p := by
        rw [hpow]; ring
      have h3 : 2 ^ (p + 1) * (F + T).card = 2 ^ p * (2 * (F + T).card) := by
        rw [hpow]; ring
      omega
    have hR : ((2 : ℝ) ^ (p + 1)) * ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + (FW.card : ℝ) ≤
        ((2 : ℝ) ^ (p + 1)) * ((F + T).card : ℝ) := by exact_mod_cast hN
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
    have hdiv := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr h2pos.le)
    have hsimpL : ((2 : ℝ) ^ (p + 1))⁻¹ * (((2 : ℝ) ^ (p + 1)) * ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + (FW.card : ℝ)) =
        ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) + ((2 : ℝ) ^ (p + 1))⁻¹ * (FW.card : ℝ) := by
      field_simp [h2pos.ne']
    have hsimpR : ((2 : ℝ) ^ (p + 1))⁻¹ * (((2 : ℝ) ^ (p + 1)) * ((F + T).card : ℝ)) = ((F + T).card : ℝ) := by
      field_simp [h2pos.ne']
    have hFW_eq' : ∀ (inst : DecidablePred (fun t => t ∈ W)),
        ((@Finset.filter _ (fun t => t ∈ W) inst F).card : ℝ) = (FW.card : ℝ) := fun _ =>
      congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext t; simp [FW])
    rw [hFW_eq']
    linarith
  · have hcover : ∀ (k : Fin p) (b : Bool),
        C ⊆ ⋃ j ∈ (Finset.univ.erase (some (k, b))), closure (O (some (k, b)) j) := by
      intro k b t htC
      by_contra hnot
      exact hB1 ⟨k, b, ⟨t, htC, hnot⟩⟩
    by_cases hB2a : ∃ (k : Fin p) (b : Bool),
        Disjoint (C + {(e (some (k, b))).1}) (C + {(e none).1})
    · obtain ⟨k, b, hdisj_i'⟩ := hB2a
      exact proposition_13_1_B2a hK hCsub hCconn hT_front hT_noT hT_convpos e he k b hdisj_i'
    · push Not at hB2a
      exact proposition_13_1_B2b hK hCsub hCconn hT_front hT_noT hT_convpos hp_pos e hcover
        (fun k b => Set.not_disjoint_iff_nonempty_inter.mp (hB2a k b))

/-- Tutte–Berge component decomposition helper for `proposition_13_1_proof`. -/
private theorem tutte_berge_decomp_props {d : ℕ} (hd : 1 ≤ d) {K C : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hCsub : C ⊆ interior K)
    {S : Finset (Fin d → ℝ)} (hS_front : (S : Set (Fin d → ℝ)) ⊆ frontier K)
    (hNoTriple : NoLitTriple K (S : Set (Fin d → ℝ))) :
    ∃ (ι : Type) (_ : Fintype ι) (B : Finset (Fin d → ℝ)) (comp : ι → Finset (Fin d → ℝ)),
      B ⊆ S ∧
      (∀ i, comp i ⊆ S \ B) ∧
      (∀ i, Odd (comp i).card) ∧
      (2 * minLights K (S : Set (Fin d → ℝ)) = ∑ i : ι, ((comp i).card + 1)) ∧
      (∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        Set.PairwiseDisjoint (Set.univ : Set ι) (fun i => F + comp i)) ∧
      (∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        ∀ i, ((comp i).card + 1) * F.card ≤ 2 * (F + comp i).card) ∧
      (B = ∅ → ∀ x ∈ S, ∀ y ∈ S, AreCompatible K x y → ∃ i, x ∈ comp i ∧ y ∈ comp i) := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa [Module.finrank_fin_fun] using hd
  let G := compatGraph K S
  obtain ⟨B, hB_odd, hB_eq⟩ := Comb.exists_tutte_berge_all_odd G
  let H := G.induce {v : S | v ∉ B}
  let compSet (C' : H.ConnectedComponent) : Finset (Fin d → ℝ) :=
    S.filter (fun x => ∃ (hx : x ∈ S) (hB : ⟨x, hx⟩ ∉ B),
      H.connectedComponentMk ⟨⟨x, hx⟩, hB⟩ = C')
  have hcomp_sub : ∀ C' : H.ConnectedComponent, compSet C' ⊆ S := fun _ => Finset.filter_subset _ _
  have hcomp_card : ∀ C' : H.ConnectedComponent, (compSet C').card = Nat.card C'.supp := by
    intro C'
    have : (compSet C').card = (Finset.univ.filter (fun v : {v : S | v ∉ B} =>
        H.connectedComponentMk v = C')).card := by
      refine Finset.card_bij (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        (Finset.mem_filter.mp hx).2.choose_spec.choose⟩) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec.choose_spec⟩
      · intro _ _ _ _ h; exact congrArg (fun v => v.1.1) h
      · intro v hv
        exact ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    rw [this, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      (Finset.univ.filter (fun v : {v : S | v ∉ B} => H.connectedComponentMk v = C'))
      (fun v => by simp [SimpleGraph.ConnectedComponent.mem_supp_iff])]
  refine ⟨H.ConnectedComponent, inferInstance, B.image Subtype.val, compSet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
  · intro C' x hx
    obtain ⟨hxS, _, hxB, _⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
    intro hmem
    obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp hmem
    have : (⟨x, hxS⟩ : S) = y := Subtype.ext hyx.symm
    exact hxB (this ▸ hyB)
  · intro C'; rw [hcomp_card C']; exact hB_odd C'
  · rw [minLights_eq_sub_maxMatchingCard hdim hK hS_front hNoTriple]
    rw [Fintype.card_coe] at hB_eq
    rw [hB_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    congr 1
    have hdisj_c : Set.PairwiseDisjoint (Set.univ : Set H.ConnectedComponent) compSet := by
      intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, _, hC1⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, _, _, hC2⟩ := Finset.mem_filter.mp hx2
      exact hne (hC1.symm.trans hC2)
    rw [← Finset.card_biUnion (fun C₁ _ C₂ _ h => hdisj_c (Set.mem_univ C₁) (Set.mem_univ C₂) h)]
    have hbi_eq : Finset.univ.biUnion compSet = S \ B.image Subtype.val := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨_, hxS, _, hxB, _⟩
        exact ⟨hxS, fun ⟨y, hyB, hyx⟩ => hxB (by
          have : (⟨x, hxS⟩ : S) = y := Subtype.ext hyx.symm
          rwa [this])⟩
      · rintro ⟨hxS, hnotB⟩
        have hxB : (⟨x, hxS⟩ : S) ∉ B := fun h => hnotB ⟨⟨x, hxS⟩, h, rfl⟩
        exact ⟨H.connectedComponentMk ⟨⟨x, hxS⟩, hxB⟩, hxS, hxS, hxB, rfl⟩
    rw [hbi_eq, Finset.card_sdiff_of_subset (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2),
      Finset.card_image_of_injective _ Subtype.val_injective]
  · intro F hF C₁ _ C₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨t₁, ht₁, x₁, hx₁, rfl⟩ := Finset.mem_add.mp hz1
    obtain ⟨t₂, ht₂, x₂, hx₂, hteq⟩ := Finset.mem_add.mp hz2
    obtain ⟨hx₁S, _, hx₁B, hC₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂S, _, hx₂B, hC₂⟩ := Finset.mem_filter.mp hx₂
    have hcomp_ne : (⟨⟨x₁, hx₁S⟩, hx₁B⟩ : {v : S | v ∉ B}) ≠ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ := by
      intro h; apply hne; rw [← hC₁, ← hC₂, h]
    have hx_ne : x₁ ≠ x₂ := fun h => hcomp_ne (Subtype.ext (Subtype.ext h))
    have hcompat := (areCompatible_iff_inter_interior_nonempty hK
      (hK.frontier_subset (hS_front hx₁S)) (hK.frontier_subset (hS_front hx₂S)) hx_ne).mpr
      ⟨t₁ + x₁, ⟨t₁, hCsub (hF ht₁), rfl⟩, ⟨t₂, hCsub (hF ht₂), hteq⟩⟩
    exact hne (hC₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
      (show H.Adj ⟨⟨x₁, hx₁S⟩, hx₁B⟩ ⟨⟨x₂, hx₂S⟩, hx₂B⟩ from hcompat).reachable).trans hC₂))
  · intro F hF C'
    obtain ⟨pC, hpC⟩ := hB_odd C'
    have hcardC : (compSet C').card = 2 * pC + 1 := (hcomp_card C').trans hpC
    have hodd := finite_odd_bound hK ((Finset.coe_subset.mpr (hcomp_sub C')).trans hS_front)
      (fun u a ha b hb c hc => hNoTriple u a (hcomp_sub C' ha) b (hcomp_sub C' hb) c (hcomp_sub C' hc))
      hcardC (hF.trans hCsub)
    have hodd' : (pC + 1) * F.card ≤ (F + compSet C').card := by convert hodd
    rw [hcardC]
    have hmul : (2 * pC + 1 + 1) * F.card = 2 * ((pC + 1) * F.card) := by ring
    omega
  · intro hBimg x hxS y hyS hcompat
    have hBemp : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have : v.1 ∈ B.image Subtype.val := Finset.mem_image_of_mem _ hv
      rw [hBimg] at this; simp at this
    have hxB : (⟨x, hxS⟩ : S) ∉ B := by simp [hBemp]
    have hyB : (⟨y, hyS⟩ : S) ∉ B := by simp [hBemp]
    refine ⟨H.connectedComponentMk ⟨⟨x, hxS⟩, hxB⟩,
      Finset.mem_filter.mpr ⟨hxS, hxS, hxB, rfl⟩,
      Finset.mem_filter.mpr ⟨hyS, hyS, hyB, ?_⟩⟩
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (show H.Adj ⟨⟨y, hyS⟩, hyB⟩ ⟨⟨x, hxS⟩, hxB⟩ from
        ⟨hcompat.1.symm, let ⟨u, hu1, hu2⟩ := hcompat.2; ⟨u, hu2, hu1⟩⟩).reachable

/-- **Proposition 14.1 (`\label{L-connected}`):** Relatively open gain on connected
`C = int K ∩ supp μ`. -/
theorem proposition_13_1_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {S : Finset (Fin d → ℝ)}
    (hS : (S : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ)
    (hNoTriple : NoLitTriple K (S : Set (Fin d → ℝ)))
    (hCompat : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y)
    {C : Set (Fin d → ℝ)} (hCsub : C ⊆ interior K) (hCconn : IsConnected C) :
    ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
        interior K ∩ measureSupport μ = C →
        (minLights K (S : Set (Fin d → ℝ)) : ℝ) + ((2 : ℝ) ^ S.card)⁻¹ * (μ W).toReal ≤
          translateEnvelope μ (S : Set (Fin d → ℝ)) := by
  have hS_front : (S : Set (Fin d → ℝ)) ⊆ frontier K :=
    hS.trans (hK.extremePoints_subset_frontier hd)
  have hS_convpos : (S : Set (Fin d → ℝ)) ⊆ (convexHull ℝ (S : Set (Fin d → ℝ))).extremePoints ℝ := by
    intro x hx
    have hx_ext := hS hx
    refine ⟨subset_convexHull ℝ _ hx, fun a ha b hb hab => ?_⟩
    have hsub : convexHull ℝ (S : Set (Fin d → ℝ)) ⊆ K :=
      convexHull_min (hS_front.trans hK.frontier_subset) hK.1
    exact hx_ext.2 (hsub ha) (hsub hb) hab
  have hSne : S.Nonempty := let ⟨x, hx, _⟩ := hCompat; ⟨x, hx⟩
  suffices hfin_goal : ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ C →
        (minLights K (S : Set (Fin d → ℝ)) : ℝ) * (F.card : ℝ) +
          ((2 : ℝ) ^ S.card)⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
          ((F + S).card : ℝ) by
    obtain ⟨W, hWC, hWne, ⟨U, hUo, hW_eq⟩, hfin⟩ := hfin_goal
    refine ⟨W, hWC, hWne, ⟨U, hUo, hW_eq⟩, fun μ hprob hμint hμC => ?_⟩
    obtain ⟨hsupp_cl, hsupp_1⟩ := measure_support_eq_one μ
    have hC_meas : MeasurableSet C := by
      rw [← hμC]; exact isOpen_interior.measurableSet.inter hsupp_cl.measurableSet
    have hW_meas : MeasurableSet W := by
      rw [hW_eq]; exact hC_meas.inter hUo.measurableSet
    have hμC_one : μ C = 1 := by
      rw [← hμC, ← prob_compl_eq_zero_iff (isOpen_interior.measurableSet.inter hsupp_cl.measurableSet)]
      rw [Set.compl_inter]
      have h1 : μ (interior K)ᶜ = 0 := (prob_compl_eq_zero_iff isOpen_interior.measurableSet).mpr hμint
      have h2 : μ (measureSupport μ)ᶜ = 0 := (prob_compl_eq_zero_iff hsupp_cl.measurableSet).mpr hsupp_1
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by rw [h1, h2, add_zero]))
    exact MeasurePass.lemma_L_pass hSne hC_meas hW_meas hWC
      (minLights K (S : Set (Fin d → ℝ)) : ℝ) ((2 : ℝ) ^ S.card)⁻¹
      (fun F hF => by convert hfin F hF) μ hprob hμC_one
  obtain ⟨ι, hfinι, B, comp, hBS, hcomp_sdiff, hcomp_odd, hmin_eq, hdisj_F, hcomp_bound, hB_empty_join⟩ :=
    tutte_berge_decomp_props hd hK hCsub hS_front hNoTriple
  have hcomp_sub : ∀ i : ι, comp i ⊆ S := fun i => (hcomp_sdiff i).trans Finset.sdiff_subset
  by_cases hBne : B.Nonempty
  · -- Case A: `B` nonempty. Separate `v ∈ B` from `S \ {v}`!
    obtain ⟨v, hvB⟩ := hBne
    have hvS : v ∈ S := hBS hvB
    obtain ⟨ℓ, hℓ_max⟩ := exists_strict_max_linear_of_extreme hvS (hS_convpos hvS)
    have hother_ne : (S.erase v).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hCompat
      by_cases hxv : x = v
      · exact ⟨y, Finset.mem_erase.mpr ⟨hxv ▸ hxy.1.symm, hy⟩⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
    let η : ℝ := ℓ v - (S.erase v).sup' hother_ne ℓ
    have hη_pos : 0 < η := by
      obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup' hother_ne ℓ
      dsimp [η]; rw [hyeq]
      linarith [hℓ_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)]
    obtain ⟨hM_ge, hWC, hWne, hWopen⟩ := exists_top_slice hK hCsub hCconn.nonempty ℓ hη_pos
    let M := sSup (ℓ '' C)
    let W := {t ∈ C | M - η < ℓ t}
    refine ⟨W, hWC, hWne, hWopen, fun F hF => ?_⟩
    let FW := F.filter (fun t => t ∈ W)
    have hdisj_W : Disjoint (FW.image (· + v)) (Finset.univ.biUnion (fun i : ι => F + comp i)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨t, htFW, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz2
      obtain ⟨t', ht'F, y, hyi, hteq⟩ := Finset.mem_add.mp hzi
      have hyS : y ∈ S := hcomp_sub i hyi
      have hyv : y ≠ v := fun h => (Finset.mem_sdiff.mp (hcomp_sdiff i hyi)).2 (h ▸ hvB)
      have hy_le : ℓ y ≤ ℓ v - η := by
        dsimp [η]; linarith [Finset.le_sup' ℓ (Finset.mem_erase.mpr ⟨hyv, hyS⟩)]
      have ht_gt : M - η < ℓ t := (Finset.mem_filter.mp htFW).2.2
      have ht'_le : ℓ t' ≤ M := hM_ge t' (hF ht'F)
      have hℓeq : ℓ t' + ℓ y = ℓ t + ℓ v := by rw [← map_add, ← map_add, hteq]
      linarith
    have hunion_sub : FW.image (· + v) ∪ Finset.univ.biUnion (fun i : ι => F + comp i) ⊆ F + S := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨t, htFW, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_add.mpr ⟨t, (Finset.mem_filter.mp htFW).1, v, hvS, rfl⟩
      · obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp h2
        exact Finset.add_subset_add Finset.Subset.rfl (hcomp_sub i) hzi
    have hcard_comb : FW.card + ∑ i : ι, (F + comp i).card ≤ (F + S).card := by
      calc FW.card + ∑ i : ι, (F + comp i).card
          = (FW.image (· + v)).card + (Finset.univ.biUnion (fun i : ι => F + comp i)).card := by
            rw [Finset.card_image_of_injective _ (add_left_injective v),
              Finset.card_biUnion (fun i₁ _ i₂ _ h => hdisj_F F hF (Set.mem_univ i₁) (Set.mem_univ i₂) h)]
        _ = (FW.image (· + v) ∪ Finset.univ.biUnion (fun i : ι => F + comp i)).card :=
            (Finset.card_union_of_disjoint hdisj_W).symm
        _ ≤ (F + S).card := Finset.card_le_card hunion_sub
    have hsum_c : minLights K (S : Set (Fin d → ℝ)) * F.card ≤ ∑ i : ι, (F + comp i).card := by
      have h1 : ∑ i : ι, ((comp i).card + 1) * F.card ≤ 2 * ∑ i : ι, (F + comp i).card := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hcomp_bound F hF i
      rw [← Finset.sum_mul, ← hmin_eq, mul_assoc] at h1
      omega
    have hinv_le : ((2 : ℝ) ^ S.card)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hcard_R : (minLights K (S : Set (Fin d → ℝ)) : ℝ) * (F.card : ℝ) + (FW.card : ℝ) ≤
        ((F + S).card : ℝ) := by
      exact_mod_cast (show minLights K (S : Set (Fin d → ℝ)) * F.card + FW.card ≤ (F + S).card by omega)
    have hFW_eq' : ∀ (inst : DecidablePred (fun t => t ∈ W)),
        ((@Finset.filter _ (fun t => t ∈ W) inst F).card : ℝ) = (FW.card : ℝ) := fun _ =>
      congrArg (fun s : Finset _ => (s.card : ℝ)) (by ext t; simp [FW])
    rw [hFW_eq']
    have hmul_le : ((2 : ℝ) ^ S.card)⁻¹ * (FW.card : ℝ) ≤ (FW.card : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg (α := ℝ) FW.card)
    linarith
  · -- Case B: `B = ∅`. Some component `i₀` has size `2p + 1` with `p ≥ 1`!
    rw [Finset.not_nonempty_iff_eq_empty] at hBne
    obtain ⟨x₀, hx₀S, y₀, hy₀S, hcompat0⟩ := hCompat
    obtain ⟨i₀, hx₀, hy₀⟩ := hB_empty_join hBne x₀ hx₀S y₀ hy₀S hcompat0
    let T := comp i₀
    have hT_sub : T ⊆ S := hcomp_sub i₀
    have hT_front : (T : Set (Fin d → ℝ)) ⊆ frontier K := (Finset.coe_subset.mpr hT_sub).trans hS_front
    have hT_noT : NoLitTriple K (T : Set (Fin d → ℝ)) :=
      fun u a ha b hb c hc => hNoTriple u a (hT_sub ha) b (hT_sub hb) c (hT_sub hc)
    have hT_convpos : (T : Set (Fin d → ℝ)) ⊆ (convexHull ℝ (T : Set (Fin d → ℝ))).extremePoints ℝ := by
      intro x hx
      have hx_ext := hS (hT_sub hx)
      refine ⟨subset_convexHull ℝ _ hx, fun a ha b hb hab => ?_⟩
      have hsub : convexHull ℝ (T : Set (Fin d → ℝ)) ⊆ K :=
        convexHull_min (hT_front.trans hK.frontier_subset) hK.1
      exact hx_ext.2 (hsub ha) (hsub hb) hab
    obtain ⟨p, hT_card⟩ := hcomp_odd i₀
    change T.card = 2 * p + 1 at hT_card
    have hp_pos : 1 ≤ p := by
      have hgt : 1 < T.card := Finset.one_lt_card.mpr ⟨x₀, hx₀, y₀, hy₀, hcompat0.1⟩
      omega
    have h2pow_le : ((2 : ℝ) ^ S.card)⁻¹ ≤ ((2 : ℝ) ^ (p + 1))⁻¹ := by
      have hle : p + 1 ≤ S.card := by have := Finset.card_le_card hT_sub; omega
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
    obtain ⟨W, hWC, hWne, hWopen, hT_fin⟩ :=
      proposition_13_1_odd_gap hK hCsub hCconn hT_front hT_noT hT_convpos hp_pos hT_card
    refine ⟨W, hWC, hWne, hWopen, fun F hF => ?_⟩
    have hsum_card_le : ∑ i : ι, (F + comp i).card ≤ (F + S).card := by
      rw [← Finset.card_biUnion (fun i₁ _ i₂ _ h => hdisj_F F hF (Set.mem_univ i₁) (Set.mem_univ i₂) h)]
      exact Finset.card_le_card (fun z hz => by
        obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
        exact Finset.add_subset_add Finset.Subset.rfl (hcomp_sub i) hzi)
    have hsum_R : (∑ i : ι, ((F + comp i).card : ℝ)) ≤ ((F + S).card : ℝ) := by exact_mod_cast hsum_card_le
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (((comp i).card + 1 : ℕ) : ℝ) / 2 * (F.card : ℝ) ≤
        ∑ i ∈ Finset.univ.erase i₀, ((F + comp i).card : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbR : (((comp i).card + 1 : ℕ) : ℝ) * (F.card : ℝ) ≤ 2 * ((F + comp i).card : ℝ) := by
        exact_mod_cast hcomp_bound F hF i
      linarith
    have hC0_term : (((comp i₀).card + 1 : ℕ) : ℝ) / 2 = ((p + 1 : ℕ) : ℝ) := by
      have : (comp i₀).card + 1 = 2 * (p + 1) := by change T.card + 1 = 2 * (p + 1); omega
      rw [this]; push_cast; ring
    have htot_m : (minLights K (S : Set (Fin d → ℝ)) : ℝ) =
        (((comp i₀).card + 1 : ℕ) : ℝ) / 2 +
          ∑ i ∈ Finset.univ.erase i₀, (((comp i).card + 1 : ℕ) : ℝ) / 2 := by
      have h1 : (2 : ℝ) * (minLights K (S : Set (Fin d → ℝ)) : ℝ) =
          ∑ i : ι, (((comp i).card + 1 : ℕ) : ℝ) := by exact_mod_cast hmin_eq
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h1
      rw [← Finset.sum_div]
      linarith
    have hsplit_sum : ∑ i : ι, ((F + comp i).card : ℝ) =
        ((F + T).card : ℝ) + ∑ i ∈ Finset.univ.erase i₀, ((F + comp i).card : ℝ) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hT_f := hT_fin F hF
    have hmono_W : ((2 : ℝ) ^ S.card)⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
        ((2 : ℝ) ^ (p + 1))⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) :=
      mul_le_mul_of_nonneg_right h2pow_le (Nat.cast_nonneg _)
    calc (minLights K (S : Set (Fin d → ℝ)) : ℝ) * (F.card : ℝ) +
          ((2 : ℝ) ^ S.card)⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ)
        = ((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
            (∑ i ∈ Finset.univ.erase i₀, (((comp i).card + 1 : ℕ) : ℝ) / 2 * (F.card : ℝ)) +
            ((2 : ℝ) ^ S.card)⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ) := by
          rw [htot_m, add_mul, Finset.sum_mul, hC0_term]
      _ ≤ (((p + 1 : ℕ) : ℝ) * (F.card : ℝ) +
            ((2 : ℝ) ^ (p + 1))⁻¹ * ((F.filter (fun t => t ∈ W)).card : ℝ)) +
            ∑ i ∈ Finset.univ.erase i₀, ((F + comp i).card : ℝ) := by
          linarith [hrest, hmono_W]
      _ ≤ ((F + T).card : ℝ) + ∑ i ∈ Finset.univ.erase i₀, ((F + comp i).card : ℝ) :=
          add_le_add hT_f le_rfl
      _ = ∑ i : ι, ((F + comp i).card : ℝ) := hsplit_sum.symm
      _ ≤ ((F + S).card : ℝ) := hsum_R

end ConnectedSupport

end HadwigerNoTriple.FiniteCount

