-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith

/-!
# Combinatorial Core: Lemmas `comb`, `M-cross`, and the Tutte–Berge Formula

Pure finite combinatorics (Sections 3, 4, 5, and 14 of version 2 of the paper):
- `lemma_comb` and `lemma_comb_strict` (Lemma 3.1): uniform average over `2^p` pair choices
  on `2p + 1` labels gives `∑_q Φ(q) ≥ 2^p`, strict if some paired label has undefined `L`.
- `lemma_M_cross` (Lemma 15.1): strict average `∑_q Φ(q) > 2^p` if `D(i) = none` and
  `L(i) = some j` for `i, j` in distinct pairs.
- `exists_tutte_berge_all_odd` (Section 4): for every finite simple graph `G`, there exists
  a vertex deletion set `S` such that every connected component of `G - S` has odd size and
  `2 * (|V| - ν(G)) = |V| - |S| + #(components of G - S)`.
-/

open Finset
open scoped BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.Comb

private theorem sum_le_sum_nat {α : Type*} (s : Finset α) {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := h a (Finset.mem_cons_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_cons.mpr (Or.inr hx)))
    omega

private theorem sum_lt_sum_nat {α : Type*} (s : Finset α) {f g : α → ℕ}
    (hle : ∀ x ∈ s, f x ≤ g x) (hlt : ∃ x ∈ s, f x < g x) :
    ∑ x ∈ s, f x < ∑ x ∈ s, g x := by
  rcases hlt with ⟨a, ha, hfa⟩
  have h1 : ∑ x ∈ s.erase a, f x ≤ ∑ x ∈ s.erase a, g x :=
    sum_le_sum_nat (s.erase a) (fun x hx => hle x (Finset.mem_of_mem_erase hx))
  have hf := Finset.add_sum_erase s f ha
  have hg := Finset.add_sum_erase s g ha
  omega

private theorem sum_le_sum_of_subset_nat {α : Type*} {s t : Finset α} (hst : s ⊆ t)
    (f : α → ℕ) : ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  have hflt : t.filter (fun x => x ∈ s) = s := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hst h, h⟩⟩
  rw [← hflt, Finset.sum_filter]
  refine sum_le_sum_nat t (fun x _ => ?_)
  split_ifs <;> omega

private theorem mul_sum_nat {α : Type*} (c : ℕ) (s : Finset α) (f : α → ℕ) :
    c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Nat.mul_add, ih]

private theorem sum_le_sum_int {α : Type*} (s : Finset α) {f g : α → ℤ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have h1 := h a (Finset.mem_cons_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_cons.mpr (Or.inr hx)))
    omega

private theorem sum_sub_int {α : Type*} (s : Finset α) (f g : α → ℤ) :
    ∑ x ∈ s, (f x - g x) = (∑ x ∈ s, f x) - (∑ x ∈ s, g x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]
    omega

private theorem natCast_sum_int {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Nat.cast_add, ih]

private theorem mul_sum_int {α : Type*} (c : ℤ) (s : Finset α) (f : α → ℤ) :
    c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mul_add, ih]

private theorem sum_mul_int {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℤ) :
    (∑ x ∈ s, f x) * c = ∑ x ∈ s, f x * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_mul, ih]

private theorem sum_ite_one_zero {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

private theorem card_filter_odd_mod_two {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) :
    (s.filter (fun x => Odd (f x))).card % 2 = (∑ x ∈ s, f x) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.sum_insert ha]
    split_ifs with h
    · have ha' : a ∉ s.filter (fun x => Odd (f x)) :=
        fun hm => ha (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem ha']
      rw [Nat.odd_iff] at h
      omega
    · rw [Nat.odd_iff] at h
      omega

private theorem one_le_two_pow (p : ℕ) : 1 ≤ 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.pow_succ]
    omega

private theorem int_mul_natCast_le {a b : ℤ} (c : ℕ) (hab : a ≤ b) :
    a * (c : ℤ) ≤ b * (c : ℤ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add, mul_add, mul_one, mul_one]
    omega

section PairAveraging

/-- Element type for `2p + 1` labels partitioned into `p` pairs `(k, false), (k, true)`
and one singleton `none` (`z`). -/
abbrev PairedLabel (p : ℕ) := Option (Fin p × Bool)

/-- Indicator that label `v` is selected by choice `q : Fin p → Bool`. -/
def inQ {p : ℕ} (q : Fin p → Bool) : PairedLabel p → Bool
  | none => false
  | some (k, b) => b == q k

/-- The selected set `Q(q)` of cardinality `p`. -/
def Qset {p : ℕ} (q : Fin p → Bool) : Finset (PairedLabel p) :=
  Finset.univ.filter (fun v => inQ q v = true)

/-- The unselected set `R(q)` of cardinality `p + 1` (always includes `none`). -/
def Rset {p : ℕ} (q : Fin p → Bool) : Finset (PairedLabel p) :=
  Finset.univ.filter (fun v => inQ q v = false)

/-- The missed set `U(q) = R(q) \ L(Q(q))`. -/
def Uset {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) : Finset (PairedLabel p) :=
  (Rset q).filter (fun v => ∀ u ∈ Qset q, L u ≠ some v)

/-- Number of `D`-arrows with both endpoints in `B`. -/
noncomputable def eCount {p : ℕ} (D : PairedLabel p → Option (PairedLabel p))
    (B : Finset (PairedLabel p)) : ℕ :=
  (B.filter (fun u => match D u with | some w => w ∈ B | none => false)).card

/-- The nonnegative integer surplus `Φ(q) = (#U - 1 - e(Q)) + (#U - e(U))`. -/
noncomputable def Phi {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) : ℕ :=
  ((Uset L q).card - 1 - eCount D (Qset q)) + ((Uset L q).card - eCount D (Uset L q))

/-- Hypotheses on the partial maps `D ⊆ L` on `PairedLabel p`:
no self-loops in `L`, no directed triangles in `D`, and every reciprocal `D`-pair is one
of the `p` pairs `{some (k, false), some (k, true)}`. -/
structure ValidPartialMaps {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p)) : Prop where
  sub : ∀ v w, D v = some w → L v = some w
  irrefl : ∀ v, L v ≠ some v
  no_tri : ∀ u v w, D u = some v → D v = some w → D w ≠ some u
  sep_recip : ∀ u v, D u = some v → D v = some u →
    ∃ (k : Fin p) (b : Bool), u = some (k, b) ∧ v = some (k, !b)

private theorem mem_Qset_iff {p : ℕ} {q : Fin p → Bool} {v : PairedLabel p} :
    v ∈ Qset q ↔ inQ q v = true := by
  simp [Qset]

private theorem mem_Rset_iff {p : ℕ} {q : Fin p → Bool} {v : PairedLabel p} :
    v ∈ Rset q ↔ inQ q v = false := by
  simp [Rset]

private theorem none_mem_Rset {p : ℕ} (q : Fin p → Bool) :
    (none : PairedLabel p) ∈ Rset q := by
  rw [mem_Rset_iff]; rfl

private theorem none_notMem_Qset {p : ℕ} (q : Fin p → Bool) :
    (none : PairedLabel p) ∉ Qset q := by
  rw [mem_Qset_iff]; simp [inQ]

private theorem some_mem_Qset_iff {p : ℕ} (q : Fin p → Bool) (k : Fin p) (b : Bool) :
    (some (k, b) : PairedLabel p) ∈ Qset q ↔ q k = b := by
  rw [mem_Qset_iff]; dsimp [inQ]; rw [beq_iff_eq, eq_comm]

private theorem some_mem_Rset_iff {p : ℕ} (q : Fin p → Bool) (k : Fin p) (b : Bool) :
    (some (k, b) : PairedLabel p) ∈ Rset q ↔ q k = !b := by
  rw [mem_Rset_iff]; dsimp [inQ]; cases b <;> cases q k <;> simp

private theorem disjoint_Qset_Rset {p : ℕ} (q : Fin p → Bool) :
    Disjoint (Qset q) (Rset q) := by
  rw [Finset.disjoint_left]
  intro v hQ hR
  rw [mem_Qset_iff] at hQ
  rw [mem_Rset_iff] at hR
  rw [hQ] at hR
  cases hR

private theorem Qset_union_Rset {p : ℕ} (q : Fin p → Bool) :
    Qset q ∪ Rset q = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_Qset_iff, mem_Rset_iff, Finset.mem_univ, iff_true]
  cases inQ q v <;> simp

private theorem mem_Qset_or_mem_Rset {p : ℕ} (q : Fin p → Bool) (v : PairedLabel p) :
    v ∈ Qset q ∨ v ∈ Rset q := by
  have hv : v ∈ (Finset.univ : Finset (PairedLabel p)) := Finset.mem_univ v
  rw [← Qset_union_Rset q, Finset.mem_union] at hv
  exact hv

theorem card_Qset {p : ℕ} (q : Fin p → Bool) : (Qset q).card = p := by
  have hQ : Qset q = (Finset.univ : Finset (Fin p)).image
      (fun k : Fin p => (some (k, q k) : PairedLabel p)) := by
    ext v
    rw [Finset.mem_image]
    constructor
    · intro hv
      cases v with
      | none => exact False.elim (none_notMem_Qset q hv)
      | some kb =>
        rcases kb with ⟨k, b⟩
        have hb : q k = b := (some_mem_Qset_iff q k b).mp hv
        exact ⟨k, Finset.mem_univ k, by rw [hb]⟩
    · rintro ⟨k, _, rfl⟩
      exact (some_mem_Qset_iff q k (q k)).mpr rfl
  rw [hQ, Finset.card_image_of_injective]
  · exact Finset.card_fin p
  · intro k₁ k₂ h
    injection h with h'
    exact congrArg Prod.fst h'

theorem card_Rset {p : ℕ} (q : Fin p → Bool) : (Rset q).card = p + 1 := by
  have hsum : (Qset q).card + (Rset q).card = Fintype.card (PairedLabel p) := by
    rw [← Finset.card_union_of_disjoint (disjoint_Qset_Rset q), Qset_union_Rset q,
      Finset.card_univ]
  have hcard : Fintype.card (PairedLabel p) = p * 2 + 1 := by
    simp [PairedLabel, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
  have hQ := card_Qset q
  omega

private noncomputable def Bcount {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) (v : PairedLabel p) : ℕ :=
  ((Qset q).filter (fun u => L u = some v)).card

private noncomputable def gFirst {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) (v : PairedLabel p) : ℕ :=
  if v ∈ Rset q then Bcount L q v - 1 else 0

private noncomputable def gSecond {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) (v : PairedLabel p) : ℕ :=
  if v ∈ Uset L q ∧ ¬(match D v with | some w => w ∈ Uset L q | none => False) then 1 else 0

private noncomputable def gVal {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) (v : PairedLabel p) : ℕ :=
  gFirst L q v + gSecond L D q v

private noncomputable def extraVal {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) (u : PairedLabel p) : ℕ :=
  if u ∈ Qset q ∧ (L u = none ∨ (∃ w ∈ Qset q, L u = some w ∧ D u = none)) then 1 else 0

private theorem sum_gSecond_eq {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) :
    (∑ v : PairedLabel p, gSecond L D q v) = (Uset L q).card - eCount D (Uset L q) := by
  let P : PairedLabel p → Prop := fun v =>
    match D v with | some w => w ∈ Uset L q | none => False
  have h1 : (∑ v : PairedLabel p, gSecond L D q v) =
      ((Uset L q).filter (fun v => ¬ P v)).card := by
    rw [show (∑ v : PairedLabel p, gSecond L D q v) =
      ((Finset.univ : Finset (PairedLabel p)).filter
        (fun v => v ∈ Uset L q ∧ ¬ P v)).card from sum_ite_one_zero Finset.univ _]
    congr 1
    ext v
    simp [P]
  have hdisj : Disjoint ((Uset L q).filter P) ((Uset L q).filter (fun v => ¬ P v)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
  have hunion : (Uset L q).filter P ∪ (Uset L q).filter (fun v => ¬ P v) = Uset L q := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hv : P v <;> simp [hv]
  have heq_e : eCount D (Uset L q) = ((Uset L q).filter P).card := by
    unfold eCount
    congr 1
    ext v
    simp only [Finset.mem_filter, P]
    cases D v <;> simp
  have hcard : ((Uset L q).filter P).card + ((Uset L q).filter (fun v => ¬ P v)).card =
      (Uset L q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

private theorem card_Uset_eq {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (q : Fin p → Bool) :
    (Uset L q).card = eCount D (Qset q) + 1 +
      (∑ v : PairedLabel p, gFirst L q v) + (∑ u : PairedLabel p, extraVal L D q u) := by
  have hU_sub : Uset L q ⊆ Rset q := Finset.filter_subset _ _
  have hsdiff_U : (Rset q \ Uset L q).card + (Uset L q).card = p + 1 := by
    rw [Finset.card_sdiff_add_card_eq_card hU_sub, card_Rset]
  have hgFirst_univ : (∑ v : PairedLabel p, gFirst L q v) =
      ∑ v ∈ Rset q, (Bcount L q v - 1) := by
    rw [← Qset_union_Rset q, Finset.sum_union (disjoint_Qset_Rset q)]
    have hQ0 : ∑ v ∈ Qset q, gFirst L q v = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hvnotR : v ∉ Rset q := Finset.disjoint_left.mp (disjoint_Qset_Rset q) hv
      simp [gFirst, hvnotR]
    have hR1 : ∑ v ∈ Rset q, gFirst L q v = ∑ v ∈ Rset q, (Bcount L q v - 1) := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      simp [gFirst, hv]
    omega
  have hsdiff_sum : (Rset q \ Uset L q).card =
      ∑ v ∈ Rset q, (if v ∉ Uset L q then (1 : ℕ) else 0) := by
    rw [sum_ite_one_zero]
    congr 1
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_filter]
  have hgFirst : (∑ v : PairedLabel p, gFirst L q v) + (Rset q \ Uset L q).card =
      ∑ v ∈ Rset q, Bcount L q v := by
    rw [hgFirst_univ, hsdiff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    by_cases hvU : v ∈ Uset L q
    · rw [if_neg (not_not.mpr hvU)]
      have hall : ∀ u ∈ Qset q, L u ≠ some v := (Finset.mem_filter.mp hvU).2
      have hempty : (Qset q).filter (fun u => L u = some v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr hall
      simp [Bcount, hempty]
    · rw [if_pos hvU]
      have hex : ∃ u ∈ Qset q, L u = some v := by
        by_contra hno
        exact hvU (Finset.mem_filter.mpr ⟨hv, fun u hu hLu => hno ⟨u, hu, hLu⟩⟩)
      rcases hex with ⟨u, huQ, hLu⟩
      have hpos : 0 < Bcount L q v :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, hLu⟩⟩
      omega
  have hBsum : ∑ v ∈ Rset q, Bcount L q v =
      ∑ u ∈ Qset q, ∑ v ∈ Rset q, (if L u = some v then (1 : ℕ) else 0) := by
    have hB : ∀ v ∈ Rset q, Bcount L q v =
        ∑ u ∈ Qset q, (if L u = some v then (1 : ℕ) else 0) := by
      intro v _
      exact (sum_ite_one_zero (Qset q) (fun u => L u = some v)).symm
    rw [Finset.sum_congr rfl hB, Finset.sum_comm]
  have hextra_univ : (∑ u : PairedLabel p, extraVal L D q u) =
      ∑ u ∈ Qset q, extraVal L D q u := by
    rw [← Qset_union_Rset q, Finset.sum_union (disjoint_Qset_Rset q)]
    have hR0 : ∑ u ∈ Rset q, extraVal L D q u = 0 := by
      refine Finset.sum_eq_zero (fun u hu => ?_)
      have hunotQ : u ∉ Qset q :=
        fun hQ => Finset.disjoint_left.mp (disjoint_Qset_Rset q) hQ hu
      simp [extraVal, hunotQ]
    omega
  let P_DQ : PairedLabel p → Prop := fun u =>
    match D u with | some w => w ∈ Qset q | none => False
  have heQ_sum : eCount D (Qset q) = ∑ u ∈ Qset q, (if P_DQ u then (1 : ℕ) else 0) := by
    rw [sum_ite_one_zero]
    unfold eCount
    congr 1
    ext u
    simp only [Finset.mem_filter, P_DQ]
    cases D u <;> simp
  have hQ_part : eCount D (Qset q) + (∑ u : PairedLabel p, extraVal L D q u) +
      (∑ v ∈ Rset q, Bcount L q v) = p := by
    rw [heQ_sum, hextra_univ, hBsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ Qset q,
        (if P_DQ u then (1 : ℕ) else 0) + extraVal L D q u +
          (∑ v ∈ Rset q, if L u = some v then (1 : ℕ) else 0) = 1 := by
      intro u hu
      cases hLu : L u with
      | none =>
        have hDu : D u = none := by
          cases hd : D u with
          | none => rfl
          | some w =>
            have hsub := h.sub u w hd
            rw [hLu] at hsub
            cases hsub
        have h1 : (if P_DQ u then (1 : ℕ) else 0) = 0 := by simp [P_DQ, hDu]
        have h2 : extraVal L D q u = 1 := by
          unfold extraVal
          exact if_pos ⟨hu, Or.inl hLu⟩
        have h3 : (∑ v ∈ Rset q, if (none : Option (PairedLabel p)) = some v then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero (fun v _ => by simp)
        omega
      | some w =>
        rcases mem_Qset_or_mem_Rset q w with hwQ | hwR
        · have h3 : (∑ v ∈ Rset q, if some w = some v then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun v hv => ?_)
            have hne : w ≠ v := fun heq =>
              Finset.disjoint_left.mp (disjoint_Qset_Rset q) hwQ (heq ▸ hv)
            simp [hne]
          cases hDu : D u with
          | none =>
            have h1 : (if P_DQ u then (1 : ℕ) else 0) = 0 := by simp [P_DQ, hDu]
            have h2 : extraVal L D q u = 1 := by
              unfold extraVal
              exact if_pos ⟨hu, Or.inr ⟨w, hwQ, hLu, hDu⟩⟩
            omega
          | some w' =>
            have hww' : w = w' := by
              have hsub := h.sub u w' hDu
              rw [hLu] at hsub
              injection hsub
            subst hww'
            have h1 : (if P_DQ u then (1 : ℕ) else 0) = 1 := by simp [P_DQ, hDu, hwQ]
            have h2 : extraVal L D q u = 0 := by
              unfold extraVal
              rw [if_neg]
              rintro ⟨_, hnone | ⟨w'', _, _, hDnone⟩⟩
              · rw [hLu] at hnone; cases hnone
              · rw [hDu] at hDnone; cases hDnone
            omega
        · have h1 : (if P_DQ u then (1 : ℕ) else 0) = 0 := by
            rw [if_neg]
            intro hp
            cases hd : D u with
            | none => simp [P_DQ, hd] at hp
            | some w' =>
              simp only [P_DQ, hd] at hp
              have hsub := h.sub u w' hd
              rw [hLu] at hsub
              injection hsub with hww'
              subst hww'
              exact Finset.disjoint_left.mp (disjoint_Qset_Rset q) hp hwR
          have h2 : extraVal L D q u = 0 := by
            unfold extraVal
            rw [if_neg]
            rintro ⟨_, hnone | ⟨w', hw'Q, hLw', _⟩⟩
            · rw [hLu] at hnone; cases hnone
            · rw [hLu] at hLw'
              injection hLw' with hww'
              subst hww'
              exact Finset.disjoint_left.mp (disjoint_Qset_Rset q) hw'Q hwR
          have h3 : (∑ v ∈ Rset q, if some w = some v then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single w]
            · simp
            · intro v _ hvw
              simp [hvw.symm]
            · intro hnotR
              exact False.elim (hnotR hwR)
          omega
    rw [Finset.sum_congr rfl hpt, ← Finset.card_eq_sum_ones, card_Qset]
  omega

/-- First bracket nonnegativity: `e(Q) + 1 ≤ #U`. -/
theorem first_bracket_nonneg {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (q : Fin p → Bool) :
    eCount D (Qset q) + 1 ≤ (Uset L q).card := by
  have hU := card_Uset_eq h q
  omega

/-- Second bracket nonnegativity: `e(U) ≤ #U`. -/
theorem second_bracket_nonneg {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (q : Fin p → Bool) :
    eCount D (Uset L q) ≤ (Uset L q).card :=
  Finset.card_filter_le _ _

private theorem Phi_eq_decomp {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (q : Fin p → Bool) :
    Phi L D q = (∑ v : PairedLabel p, gVal L D q v) +
      (∑ u : PairedLabel p, extraVal L D q u) := by
  unfold Phi
  have h1 := card_Uset_eq h q
  have h2 := sum_gSecond_eq L D q
  have h3 : (∑ v : PairedLabel p, gVal L D q v) =
      (∑ v : PairedLabel p, gFirst L q v) + (∑ v : PairedLabel p, gSecond L D q v) := by
    unfold gVal
    exact Finset.sum_add_distrib
  omega

/-! ### Minimal nonempty `D`-closed subsets (directed cycles of `D`) -/

private def IsDClosed {p : ℕ} (D : PairedLabel p → Option (PairedLabel p))
    (C : Finset (PairedLabel p)) : Prop :=
  ∀ u ∈ C, ∃ w ∈ C, D u = some w

private def IsDCycle {p : ℕ} (D : PairedLabel p → Option (PairedLabel p))
    (C : Finset (PairedLabel p)) : Prop :=
  C.Nonempty ∧ IsDClosed D C ∧
    ∀ C' : Finset (PairedLabel p), C'.Nonempty → C' ⊆ C → IsDClosed D C' → C' = C

private theorem D_ne_self {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (u : PairedLabel p) : D u ≠ some u := by
  intro hDu
  exact h.irrefl u (h.sub u u hDu)

private theorem exists_isDCycle_subset {p : ℕ} {D : PairedLabel p → Option (PairedLabel p)}
    {B : Finset (PairedLabel p)} (hBne : B.Nonempty) (hB : eCount D B = B.card) :
    ∃ C, C ⊆ B ∧ IsDCycle D C := by
  have hBcl : IsDClosed D B := by
    have hflt : B.filter (fun u => match D u with | some w => w ∈ B | none => false) = B := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      unfold eCount at hB
      omega
    intro u hu
    have hu' : u ∈ B.filter (fun x => match D x with | some w => w ∈ B | none => false) := by
      rw [hflt]
      exact hu
    have hm := (Finset.mem_filter.mp hu').2
    cases hd : D u with
    | none => simp [hd] at hm
    | some w =>
      simp only [hd] at hm
      exact ⟨w, hm, rfl⟩
  let S := B.powerset.filter (fun C => C.Nonempty ∧ IsDClosed D C)
  have hBS : B ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hx => hx), hBne, hBcl⟩
  rcases Finset.exists_min_image S Finset.card ⟨B, hBS⟩ with ⟨C, hCS, hCmin⟩
  rcases Finset.mem_filter.mp hCS with ⟨hCB_pow, hCne, hCcl⟩
  have hCB : C ⊆ B := Finset.mem_powerset.mp hCB_pow
  refine ⟨C, hCB, hCne, hCcl, ?_⟩
  intro C' hC'ne hC'C hC'cl
  have hC'S : C' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hx => hCB (hC'C hx)), hC'ne, hC'cl⟩
  exact Finset.eq_of_subset_of_card_le hC'C (hCmin C' hC'S)

private theorem isDCycle_disjoint {p : ℕ} {D : PairedLabel p → Option (PairedLabel p)}
    {C₁ C₂ : Finset (PairedLabel p)} (h₁ : IsDCycle D C₁) (h₂ : IsDCycle D C₂)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  by_contra hnot
  rw [Finset.disjoint_iff_inter_eq_empty] at hnot
  have hne_inter : (C₁ ∩ C₂).Nonempty := Finset.nonempty_of_ne_empty hnot
  have hcl : IsDClosed D (C₁ ∩ C₂) := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
    rcases h₁.2.1 u hu1 with ⟨w₁, hw1, hDu1⟩
    rcases h₂.2.1 u hu2 with ⟨w₂, hw2, hDu2⟩
    rw [hDu1] at hDu2
    injection hDu2 with hw
    subst hw
    exact ⟨w₁, Finset.mem_inter.mpr ⟨hw1, hw2⟩, hDu1⟩
  have heq1 := h₁.2.2 (C₁ ∩ C₂) hne_inter Finset.inter_subset_left hcl
  have heq2 := h₂.2.2 (C₁ ∩ C₂) hne_inter Finset.inter_subset_right hcl
  exact hne (heq1.symm.trans heq2)

private theorem isDCycle_structure {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) {C : Finset (PairedLabel p)} (hC : IsDCycle D C) :
    (∃ k : Fin p, C = {some (k, false), some (k, true)}) ∨ 4 ≤ C.card := by
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr hC.1
  have hne1 : C.card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
    rcases hC.2.1 u (Finset.mem_singleton_self u) with ⟨w, hw, hDu⟩
    rw [Finset.mem_singleton.mp hw] at hDu
    exact D_ne_self h u hDu
  by_cases h2 : C.card = 2
  · left
    rcases Finset.card_eq_two.mp h2 with ⟨u, v, _, rfl⟩
    rcases hC.2.1 u (Finset.mem_insert_self u {v}) with ⟨w, hw, hDu⟩
    have hwu : w ≠ u := fun heq => D_ne_self h u (heq ▸ hDu)
    have hwv : w = v := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact False.elim (hwu rfl)
      · exact Finset.mem_singleton.mp hw'
    rw [hwv] at hDu
    rcases hC.2.1 v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) with ⟨w', hw', hDv⟩
    have hw'v : w' ≠ v := fun heq => D_ne_self h v (heq ▸ hDv)
    have hw'u : w' = u := by
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · rfl
      · exact False.elim (hw'v (Finset.mem_singleton.mp hw''))
    rw [hw'u] at hDv
    rcases h.sep_recip u v hDu hDv with ⟨k, b, rfl, rfl⟩
    refine ⟨k, ?_⟩
    cases b
    · rfl
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_comm
  · by_cases h3 : C.card = 3
    · exfalso
      rcases Finset.card_eq_three.mp h3 with ⟨u, v, w, huv, huw, hvw, hCeq⟩
      have no_edge : ∀ x y z : PairedLabel p,
          x ≠ y → x ≠ z → y ≠ z → C = {x, y, z} → D x = some y → False := by
        intro x y z hxy hxz hyz hxyz hDx
        have hyC : y ∈ C := by rw [hxyz]; simp
        rcases hC.2.1 y hyC with ⟨t, htC, hDy⟩
        have hty : t ≠ y := fun heq => D_ne_self h y (heq ▸ hDy)
        rw [hxyz] at htC
        rcases Finset.mem_insert.mp htC with htx | ht_yz
        · rw [htx] at hDy
          have hsub : ({x, y} : Finset (PairedLabel p)) ⊆ C := by
            rw [hxyz]
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl <;> simp
          have hcl : IsDClosed D {x, y} := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact ⟨y, by simp, hDx⟩
            · rw [Finset.mem_singleton.mp ha']
              exact ⟨x, by simp, hDy⟩
          have heq := hC.2.2 {x, y} ⟨x, by simp⟩ hsub hcl
          have hzC : z ∈ ({x, y} : Finset (PairedLabel p)) := by rw [heq, hxyz]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
          rcases hzC with rfl | rfl
          · exact hxz rfl
          · exact hyz rfl
        · rcases Finset.mem_insert.mp ht_yz with hty' | ht_z
          · exact hty hty'
          · have htz : t = z := Finset.mem_singleton.mp ht_z
            rw [htz] at hDy
            have hzC : z ∈ C := by rw [hxyz]; simp
            rcases hC.2.1 z hzC with ⟨s, hsC, hDz⟩
            have hsz : s ≠ z := fun heq => D_ne_self h z (heq ▸ hDz)
            rw [hxyz] at hsC
            rcases Finset.mem_insert.mp hsC with hsx | hs_yz
            · rw [hsx] at hDz
              exact h.no_tri x y z hDx hDy hDz
            · rcases Finset.mem_insert.mp hs_yz with hsy | hs_z
              · rw [hsy] at hDz
                have hsub : ({y, z} : Finset (PairedLabel p)) ⊆ C := by
                  rw [hxyz]
                  intro a ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                  rcases ha with rfl | rfl <;> simp
                have hcl : IsDClosed D {y, z} := by
                  intro a ha
                  rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact ⟨z, by simp, hDy⟩
                  · rw [Finset.mem_singleton.mp ha']
                    exact ⟨y, by simp, hDz⟩
                have heq := hC.2.2 {y, z} ⟨y, by simp⟩ hsub hcl
                have hxC : x ∈ ({y, z} : Finset (PairedLabel p)) := by rw [heq, hxyz]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                rcases hxC with rfl | rfl
                · exact hxy rfl
                · exact hxz rfl
              · exact hsz (Finset.mem_singleton.mp hs_z)
      have huC : u ∈ C := by rw [hCeq]; simp
      rcases hC.2.1 u huC with ⟨t, htC, hDu⟩
      have htu : t ≠ u := fun heq => D_ne_self h u (heq ▸ hDu)
      rw [hCeq] at htC
      rcases Finset.mem_insert.mp htC with htu' | ht_vw
      · exact htu htu'
      · rcases Finset.mem_insert.mp ht_vw with htv | ht_w
        · rw [htv] at hDu
          exact no_edge u v w huv huw hvw hCeq hDu
        · rw [Finset.mem_singleton.mp ht_w] at hDu
          have hCeq' : C = {u, w, v} := by
            rw [hCeq]
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
          exact no_edge u w v huw huv hvw.symm hCeq' hDu
    · right
      omega

private theorem exists_acyclic_extension {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (F : Finset (Fin p)) (hF : F.card ≤ 2)
    (q_fix : Fin p → Bool) :
    ∃ q : Fin p → Bool, (∀ j ∈ F, q j = q_fix j) ∧
      1 ≤ (Uset L q).card - eCount D (Uset L q) := by
  let fixedQ : Finset (PairedLabel p) := F.image (fun j => (some (j, q_fix j) : PairedLabel p))
  let BadCycles : Finset (Finset (PairedLabel p)) :=
    (Finset.univ : Finset (PairedLabel p)).powerset.filter
      (fun C => IsDCycle D C ∧ 4 ≤ C.card ∧ Disjoint C fixedQ)
  let availPairs : ↥BadCycles → Finset (Fin p) := fun C =>
    (Finset.univ \ F).filter (fun j =>
      (some (j, false) : PairedLabel p) ∈ C.1 ∨ (some (j, true) : PairedLabel p) ∈ C.1)
  have h_hall : ∀ s : Finset ↥BadCycles, s.card ≤ (s.biUnion availPairs).card := by
    intro s
    by_cases hs : s.Nonempty
    · have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs
      let U_s : Finset (PairedLabel p) := s.biUnion (fun C : ↥BadCycles => C.1)
      have hdisj_s : (s : Set ↥BadCycles).PairwiseDisjoint (fun C : ↥BadCycles => C.1) := by
        intro C₁ _ C₂ _ hne
        have hC₁ : IsDCycle D C₁.1 := (Finset.mem_filter.mp C₁.2).2.1
        have hC₂ : IsDCycle D C₂.1 := (Finset.mem_filter.mp C₂.2).2.1
        exact isDCycle_disjoint hC₁ hC₂ (fun heq => hne (Subtype.ext heq))
      have hU_lower : s.card * 4 ≤ U_s.card := by
        have hbi : U_s.card = ∑ C ∈ s, C.1.card := Finset.card_biUnion hdisj_s
        have h4 : ∑ _C ∈ s, 4 ≤ ∑ C ∈ s, C.1.card :=
          sum_le_sum_nat s (fun C _ => (Finset.mem_filter.mp C.2).2.2.1)
        have hc4 : ∑ _C ∈ s, 4 = s.card * 4 := Finset.sum_const_nat (fun _ _ => rfl)
        omega
      let B_pairs := s.biUnion availPairs
      let F_opp : Finset (PairedLabel p) :=
        F.image (fun j => (some (j, !(q_fix j)) : PairedLabel p))
      let B_verts : Finset (PairedLabel p) :=
        B_pairs.biUnion (fun j => ({some (j, false), some (j, true)} : Finset (PairedLabel p)))
      let Cover : Finset (PairedLabel p) := insert none (F_opp ∪ B_verts)
      have hU_sub : U_s ⊆ Cover := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨C, hCs, hvC⟩
        have hC_disj : Disjoint C.1 fixedQ := (Finset.mem_filter.mp C.2).2.2.2
        have hv_not_fixed : v ∉ fixedQ := Finset.disjoint_left.mp hC_disj hvC
        cases v with
        | none => exact Finset.mem_insert_self _ _
        | some jb =>
          rcases jb with ⟨j, b⟩
          apply Finset.mem_insert_of_mem
          by_cases hjF : j ∈ F
          · apply Finset.mem_union_left
            have hb_ne : b ≠ q_fix j := by
              intro hbeq
              apply hv_not_fixed
              rw [hbeq]
              exact Finset.mem_image_of_mem (fun x => (some (x, q_fix x) : PairedLabel p)) hjF
            have hb_eq : b = !(q_fix j) := by
              cases b <;> cases hq : q_fix j <;> simp_all
            rw [hb_eq]
            exact Finset.mem_image_of_mem (fun x => (some (x, !(q_fix x)) : PairedLabel p)) hjF
          · apply Finset.mem_union_right
            have hj_avail : j ∈ availPairs C := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjF⟩, ?_⟩
              cases b
              · exact Or.inl hvC
              · exact Or.inr hvC
            have hjB : j ∈ B_pairs := Finset.mem_biUnion.mpr ⟨C, hCs, hj_avail⟩
            refine Finset.mem_biUnion.mpr ⟨j, hjB, ?_⟩
            cases b <;> simp
      have hCover_le : Cover.card ≤ 1 + 2 + B_pairs.card * 2 := by
        have h1 : Cover.card ≤ (F_opp ∪ B_verts).card + 1 := Finset.card_insert_le _ _
        have h2 : (F_opp ∪ B_verts).card ≤ F_opp.card + B_verts.card := Finset.card_union_le _ _
        have h3 : F_opp.card ≤ F.card := Finset.card_image_le
        have h4 : B_verts.card ≤ ∑ j ∈ B_pairs,
            ({some (j, false), some (j, true)} : Finset (PairedLabel p)).card :=
          Finset.card_biUnion_le
        have h5 : ∑ j ∈ B_pairs,
            ({some (j, false), some (j, true)} : Finset (PairedLabel p)).card ≤
            ∑ _j ∈ B_pairs, 2 :=
          sum_le_sum_nat B_pairs (fun _ _ => Finset.card_le_two)
        have h6 : ∑ _j ∈ B_pairs, 2 = B_pairs.card * 2 :=
          Finset.sum_const_nat (fun _ _ => rfl)
        omega
      have hU_le : U_s.card ≤ Cover.card := Finset.card_le_card hU_sub
      have hBp : B_pairs.card = (s.biUnion availPairs).card := rfl
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective availPairs).mp h_hall with
    ⟨f, hf_inj, hf_mem⟩
  let q : Fin p → Bool := fun j =>
    if j ∈ F then q_fix j
    else if hex : ∃ C : ↥BadCycles, f C = j then
      if (some (j, true) : PairedLabel p) ∈ hex.choose.1 then true else false
    else false
  have hqF : ∀ j ∈ F, q j = q_fix j := by
    intro j hj
    simp [q, hj]
  refine ⟨q, hqF, ?_⟩
  by_contra h_zero
  have h_le := second_bracket_nonneg (L := L) (D := D) q
  have h_eq : eCount D (Uset L q) = (Uset L q).card := by omega
  have hU_pos : 1 ≤ (Uset L q).card := by
    have hfb := first_bracket_nonneg h q
    omega
  have hU_ne : (Uset L q).Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_isDCycle_subset hU_ne h_eq with ⟨C, hCU, hC⟩
  have hCR : C ⊆ Rset q := fun x hx => (Finset.mem_filter.mp (hCU hx)).1
  have hC_disj_Q : ∀ v ∈ C, v ∉ Qset q := fun v hv hQ =>
    Finset.disjoint_left.mp (disjoint_Qset_Rset q) hQ (hCR hv)
  rcases isDCycle_structure h hC with ⟨k, hC_pair⟩ | hC4
  · have hmemC : (some (k, q k) : PairedLabel p) ∈ C := by
      rw [hC_pair]
      cases q k <;> simp
    exact hC_disj_Q _ hmemC ((some_mem_Qset_iff q k (q k)).mpr rfl)
  · by_cases hdisj : Disjoint C fixedQ
    · have hC_bad : C ∈ BadCycles :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), hC, hC4, hdisj⟩
      let C_sub : ↥BadCycles := ⟨C, hC_bad⟩
      let j := f C_sub
      have hj_avail := hf_mem C_sub
      have hj_notF : j ∉ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj_avail).1).2
      have hj_hit : (some (j, false) : PairedLabel p) ∈ C ∨
          (some (j, true) : PairedLabel p) ∈ C := (Finset.mem_filter.mp hj_avail).2
      have hex : ∃ C' : ↥BadCycles, f C' = j := ⟨C_sub, rfl⟩
      have hchoose : hex.choose = C_sub := hf_inj hex.choose_spec
      have hqj : q j = (if (some (j, true) : PairedLabel p) ∈ C then true else false) := by
        dsimp [q]
        rw [if_neg hj_notF, dif_pos hex, hchoose]
      have hmemC : (some (j, q j) : PairedLabel p) ∈ C := by
        rw [hqj]
        by_cases htrue : (some (j, true) : PairedLabel p) ∈ C
        · rw [if_pos htrue]; exact htrue
        · rw [if_neg htrue]
          rcases hj_hit with hfalse | htrue'
          · exact hfalse
          · exact False.elim (htrue htrue')
      exact hC_disj_Q _ hmemC ((some_mem_Qset_iff q j (q j)).mpr rfl)
    · rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      rcases Finset.nonempty_of_ne_empty hdisj with ⟨v, hv⟩
      rcases Finset.mem_inter.mp hv with ⟨hvC, hvF⟩
      rcases Finset.mem_image.mp hvF with ⟨j, hjF, rfl⟩
      have hvQ : (some (j, q_fix j) : PairedLabel p) ∈ Qset q :=
        (some_mem_Qset_iff q j (q_fix j)).mpr (hqF j hjF)
      exact hC_disj_Q _ hvC hvQ

/-! ### Dyadic coordinate-flip counting on `Fin p → Bool` -/

private def flipAt {p : ℕ} (k : Fin p) (q : Fin p → Bool) : Fin p → Bool :=
  fun j => if j = k then !(q j) else q j

private theorem flipAt_involutive {p : ℕ} (k : Fin p) (q : Fin p → Bool) :
    flipAt k (flipAt k q) = q := by
  funext j
  dsimp [flipAt]
  split_ifs <;> simp

private theorem flipAt_injective {p : ℕ} (k : Fin p) :
    Function.Injective (flipAt k) := by
  intro q₁ q₂ h
  rw [← flipAt_involutive k q₁, ← flipAt_involutive k q₂, h]

private theorem flipAt_self {p : ℕ} (k : Fin p) (q : Fin p → Bool) :
    flipAt k q k = !(q k) := by
  simp [flipAt]

private theorem flipAt_ne {p : ℕ} {k j : Fin p} (h : j ≠ k) (q : Fin p → Bool) :
    flipAt k q j = q j := by
  simp [flipAt, h]

private theorem two_mul_card_filter_eq {p : ℕ} (S : Finset (Fin p → Bool))
    (k : Fin p) (b : Bool) (hS : ∀ q ∈ S, flipAt k q ∈ S) :
    2 * (S.filter (fun q => q k = b)).card = S.card := by
  let S₁ := S.filter (fun q => q k = b)
  let S₂ := S.filter (fun q => ¬(q k = b))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S₁ ∪ S₂ = S := by
    ext q
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    by_cases hq : q k = b <;> simp [hq]
  have himg : S₁.image (flipAt k) = S₂ := by
    ext q
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨q', ⟨hq'S, hq'b⟩, rfl⟩
      refine ⟨hS q' hq'S, ?_⟩
      rw [flipAt_self, hq'b]
      cases b <;> simp
    · rintro ⟨hqS, hqb⟩
      refine ⟨flipAt k q, ⟨hS q hqS, ?_⟩, flipAt_involutive k q⟩
      rw [flipAt_self]
      cases hqk : q k <;> cases b <;> simp_all
  have hcard_eq : S₁.card = S₂.card := by
    rw [← himg, Finset.card_image_of_injective S₁ (flipAt_injective k)]
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  dsimp only [S₁] at hcard_eq hsum
  omega

private theorem card_univ_q (p : ℕ) :
    (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem eight_mul_card_q_one {p : ℕ} (k₁ : Fin p) (b₁ : Bool) :
    8 * ((Finset.univ : Finset (Fin p → Bool)).filter (fun q => q k₁ = b₁)).card =
      4 * 2 ^ p := by
  have h1 := two_mul_card_filter_eq Finset.univ k₁ b₁ (fun _ _ => Finset.mem_univ _)
  have h0 := card_univ_q p
  omega

private theorem eight_mul_card_q_two {p : ℕ} {k₁ k₂ : Fin p} (h12 : k₁ ≠ k₂)
    (b₁ b₂ : Bool) :
    8 * ((Finset.univ : Finset (Fin p → Bool)).filter
      (fun q => q k₁ = b₁ ∧ q k₂ = b₂)).card = 2 * 2 ^ p := by
  let S₁ := (Finset.univ : Finset (Fin p → Bool)).filter (fun q => q k₁ = b₁)
  have hflt : (Finset.univ : Finset (Fin p → Bool)).filter
      (fun q => q k₁ = b₁ ∧ q k₂ = b₂) = S₁.filter (fun q => q k₂ = b₂) := by
    ext q
    simp [S₁]
  have hinv : ∀ q ∈ S₁, flipAt k₂ q ∈ S₁ := by
    intro q hq
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [flipAt_ne h12, hq]
  have h2 := two_mul_card_filter_eq S₁ k₂ b₂ hinv
  have h1 := eight_mul_card_q_one k₁ b₁
  rw [hflt]
  dsimp only [S₁] at h2 ⊢
  omega

private theorem eight_mul_card_q_three {p : ℕ} {k₁ k₂ k₃ : Fin p}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) (b₁ b₂ b₃ : Bool) :
    8 * ((Finset.univ : Finset (Fin p → Bool)).filter
      (fun q => q k₁ = b₁ ∧ q k₂ = b₂ ∧ q k₃ = b₃)).card = 2 ^ p := by
  let S₂ := (Finset.univ : Finset (Fin p → Bool)).filter (fun q => q k₁ = b₁ ∧ q k₂ = b₂)
  have hflt : (Finset.univ : Finset (Fin p → Bool)).filter
      (fun q => q k₁ = b₁ ∧ q k₂ = b₂ ∧ q k₃ = b₃) = S₂.filter (fun q => q k₃ = b₃) := by
    ext q
    simp [S₂, and_assoc]
  have hinv : ∀ q ∈ S₂, flipAt k₃ q ∈ S₂ := by
    intro q hq
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [flipAt_ne h13, flipAt_ne h23]
    exact hq
  have h3 := two_mul_card_filter_eq S₂ k₃ b₃ hinv
  have h2 := eight_mul_card_q_two h12 b₁ b₂
  rw [hflt]
  dsimp only [S₂] at h3 ⊢
  omega

private theorem le_sum_of_filter_imp {α : Type*} (S : Finset α) (f : α → ℕ)
    (P : α → Prop) [DecidablePred P] (h : ∀ x ∈ S, P x → 1 ≤ f x) :
    (S.filter P).card ≤ ∑ x ∈ S, f x := by
  rw [← sum_ite_one_zero S P]
  refine sum_le_sum_nat S (fun x hx => ?_)
  split_ifs with hP
  · exact h x hx hP
  · omega

/-! ### Case 2 (`∃ q₀, Phi L D q₀ = 0`): set-aside pairs and weight accounting -/

private def mate {p : ℕ} : PairedLabel p → PairedLabel p
  | none => none
  | some (k, b) => some (k, !b)

private theorem mate_involutive {p : ℕ} (v : PairedLabel p) : mate (mate v) = v := by
  cases v with
  | none => rfl
  | some kb =>
    rcases kb with ⟨k, b⟩
    simp [mate]

private theorem mate_injective {p : ℕ} : Function.Injective (@mate p) := by
  intro u v h
  rw [← mate_involutive u, ← mate_involutive v, h]

private def isSetAside {p : ℕ} (L : PairedLabel p → Option (PairedLabel p)) (k : Fin p) : Prop :=
  L (some (k, false)) = some (some (k, true)) ∧ L (some (k, true)) = some (some (k, false))

private theorem isSetAside_iff_mate {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (k : Fin p) (b : Bool) :
    isSetAside L k ↔
      L (some (k, b)) = some (some (k, !b)) ∧ L (some (k, !b)) = some (some (k, b)) := by
  cases b <;> simp [isSetAside, and_comm]

private noncomputable def P_pairs {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (Fin p) :=
  Finset.univ.filter (fun k => ¬ isSetAside L k)

private noncomputable def P_verts {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  Finset.univ.filter (fun v => match v with | none => False | some (k, _) => ¬ isSetAside L k)

private noncomputable def SA_verts {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  Finset.univ.filter (fun v => match v with | none => False | some (k, _) => isSetAside L k)

private theorem card_P_verts {p : ℕ} (L : PairedLabel p → Option (PairedLabel p)) :
    (P_verts L).card = 2 * (P_pairs L).card := by
  have hbi_eq : P_verts L = (P_pairs L).biUnion
      (fun k => ({some (k, false), some (k, true)} : Finset (PairedLabel p))) := by
    ext v
    cases v with
    | none => simp [P_verts]
    | some kb =>
      rcases kb with ⟨k, b⟩
      cases b <;> simp [P_verts, P_pairs]
  have hdisj : ((P_pairs L : Set (Fin p))).PairwiseDisjoint
      (fun k => ({some (k, false), some (k, true)} : Finset (PairedLabel p))) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2 <;>
      injection h2 with h2' <;> exact hne (congrArg Prod.fst h2')
  rw [hbi_eq, Finset.card_biUnion hdisj]
  have h2 : ∀ k ∈ P_pairs L,
      ({some (k, false), some (k, true)} : Finset (PairedLabel p)).card = 2 := by
    intro k _
    exact Finset.card_pair (by simp)
  rw [Finset.sum_congr rfl h2, Finset.sum_const_nat (fun _ _ => rfl)]
  omega

private theorem SA_verts_notMem_Uset {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (q : Fin p → Bool) {w : PairedLabel p} (hw : w ∈ SA_verts L) :
    w ∉ Uset L q := by
  intro hwU
  rcases Finset.mem_filter.mp hwU with ⟨hwR, hall⟩
  cases w with
  | none => simp [SA_verts] at hw
  | some kb =>
    rcases kb with ⟨k, b⟩
    have hsa : isSetAside L k := (Finset.mem_filter.mp hw).2
    have hqk : q k = !b := (some_mem_Rset_iff q k b).mp hwR
    have hmateQ : (some (k, !b) : PairedLabel p) ∈ Qset q :=
      (some_mem_Qset_iff q k (!b)).mpr hqk
    have hLmate : L (some (k, !b)) = some (some (k, b)) :=
      ((isSetAside_iff_mate L k b).mp hsa).2
    exact hall (some (k, !b)) hmateQ hLmate

private noncomputable def predsP {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : Finset (PairedLabel p) :=
  (P_verts L).filter (fun u => L u = some v)

private noncomputable def dP {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : ℕ :=
  (predsP L v).card

private noncomputable def aP {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : ℕ :=
  if L (mate v) = some v then 1 else 0

private noncomputable def bP {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : ℕ :=
  if L v = some (mate v) then 1 else 0

private noncomputable def H_set {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (fun u => ∃ w ∈ SA_verts L, L u = some w)

private noncomputable def J_set {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (fun u => L u = none)

private noncomputable def Cross_set {p : ℕ}
    (L D : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (fun u => D u = none ∧ ∃ v ∈ P_verts L, v ≠ mate u ∧ L u = some v)

private def isBorrowVert {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : Prop :=
  v ∈ P_verts L ∧ dP L v = 1 ∧ aP L v = 0 ∧ ∃ u ∈ predsP L v, D v = some u

private def isZLossVert {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : Prop :=
  v ∈ P_verts L ∧ dP L none = 1 ∧ D v = some none

private def isExcVert {p : ℕ} (L : PairedLabel p → Option (PairedLabel p))
    (v : PairedLabel p) : Prop :=
  v ∈ P_verts L ∧ dP L v = 2 ∧ aP L v = 0 ∧ bP L v = 1 ∧
    ∃ k' ∈ P_pairs L, L (some (k', false)) = some v ∧ L (some (k', true)) = some v

private noncomputable def Borrow_verts {p : ℕ}
    (L D : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (isBorrowVert L D)

private noncomputable def ZLoss_verts {p : ℕ}
    (L D : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (isZLossVert L D)

private noncomputable def Exc_verts {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) : Finset (PairedLabel p) :=
  (P_verts L).filter (isExcVert L)

private theorem mem_Uset_of_predsP_subset_Rset {p : ℕ}
    (L : PairedLabel p → Option (PairedLabel p)) (q : Fin p → Bool)
    {v : PairedLabel p} (hvR : v ∈ Rset q) (hv_notSA : v ∉ SA_verts L)
    (hpreds : ∀ u ∈ predsP L v, u ∈ Rset q) :
    v ∈ Uset L q := by
  refine Finset.mem_filter.mpr ⟨hvR, ?_⟩
  intro u huQ hLu
  cases u with
  | none => exact none_notMem_Qset q huQ
  | some kb =>
    rcases kb with ⟨k, b⟩
    by_cases hsa : isSetAside L k
    · have hLmate : L (some (k, b)) = some (some (k, !b)) :=
        ((isSetAside_iff_mate L k b).mp hsa).1
      rw [hLmate] at hLu
      injection hLu with hv_eq
      subst hv_eq
      exact hv_notSA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩)
    · have huP : (some (k, b) : PairedLabel p) ∈ P_verts L :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩
      have hu_pred : (some (k, b) : PairedLabel p) ∈ predsP L v :=
        Finset.mem_filter.mpr ⟨huP, hLu⟩
      exact Finset.disjoint_left.mp (disjoint_Qset_Rset q) huQ (hpreds _ hu_pred)

private theorem arrow_count_P_verts {p : ℕ} (L : PairedLabel p → Option (PairedLabel p)) :
    (∑ v ∈ P_verts L, dP L v) + dP L none + (H_set L).card + (J_set L).card =
      2 * (P_pairs L).card := by
  have hd_sum : ∑ v ∈ P_verts L, dP L v =
      ∑ u ∈ P_verts L, ∑ v ∈ P_verts L, (if L u = some v then (1 : ℕ) else 0) := by
    have hd : ∀ v ∈ P_verts L, dP L v =
        ∑ u ∈ P_verts L, (if L u = some v then (1 : ℕ) else 0) := by
      intro v _
      exact (sum_ite_one_zero (P_verts L) (fun u => L u = some v)).symm
    rw [Finset.sum_congr rfl hd, Finset.sum_comm]
  have hdz : dP L none = ∑ u ∈ P_verts L, (if L u = some none then (1 : ℕ) else 0) :=
    (sum_ite_one_zero (P_verts L) (fun u => L u = some none)).symm
  have hH : (H_set L).card =
      ∑ u ∈ P_verts L, (if ∃ w ∈ SA_verts L, L u = some w then (1 : ℕ) else 0) :=
    (sum_ite_one_zero (P_verts L) (fun u => ∃ w ∈ SA_verts L, L u = some w)).symm
  have hJ : (J_set L).card = ∑ u ∈ P_verts L, (if L u = none then (1 : ℕ) else 0) :=
    (sum_ite_one_zero (P_verts L) (fun u => L u = none)).symm
  rw [hd_sum, hdz, hH, hJ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hpt : ∀ u ∈ P_verts L,
      (∑ v ∈ P_verts L, if L u = some v then (1 : ℕ) else 0) +
        (if L u = some none then 1 else 0) +
        (if ∃ w ∈ SA_verts L, L u = some w then 1 else 0) +
        (if L u = none then 1 else 0) = 1 := by
    intro u _
    cases hLu : L u with
    | none =>
      have h1 : (∑ v ∈ P_verts L, if (none : Option (PairedLabel p)) = some v then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by simp)
      have h3 : (if ∃ w ∈ SA_verts L, (none : Option (PairedLabel p)) = some w then (1 : ℕ) else 0) = 0 := by
        simp
      rw [h1, h3]; simp
    | some target =>
      cases target with
      | none =>
        have h1 : (∑ v ∈ P_verts L, if some (none : PairedLabel p) = some v then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hne : (none : PairedLabel p) ≠ v := by
            intro heq; subst heq; simp [P_verts] at hv
          simp [hne]
        have h3 : (if ∃ w ∈ SA_verts L, some (none : PairedLabel p) = some w then (1 : ℕ) else 0) = 0 := by
          rw [if_neg]
          rintro ⟨w, hw, heq⟩
          injection heq with hw'
          subst hw'
          simp [SA_verts] at hw
        rw [h1, h3]; simp
      | some kb =>
        rcases kb with ⟨k, b⟩
        by_cases hsa : isSetAside L k
        · have hwSA : (some (k, b) : PairedLabel p) ∈ SA_verts L :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩
          have h1 : (∑ v ∈ P_verts L, if some (some (k, b)) = some v then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun v hv => ?_)
            have hne : (some (k, b) : PairedLabel p) ≠ v := by
              intro heq; subst heq
              exact (Finset.mem_filter.mp hv).2 hsa
            simp [hne]
          have h3 : (if ∃ w ∈ SA_verts L, some (some (k, b)) = some w then (1 : ℕ) else 0) = 1 :=
            if_pos ⟨some (k, b), hwSA, rfl⟩
          rw [h1, h3]; simp
        · have hwP : (some (k, b) : PairedLabel p) ∈ P_verts L :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩
          have h1 : (∑ v ∈ P_verts L, if some (some (k, b)) = some v then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single (some (k, b))]
            · simp
            · intro v _ hvw
              simp [hvw.symm]
            · intro hnotP
              exact False.elim (hnotP hwP)
          have h3 : (if ∃ w ∈ SA_verts L, some (some (k, b)) = some w then (1 : ℕ) else 0) = 0 := by
            rw [if_neg]
            rintro ⟨w, hw, heq⟩
            injection heq with hw'
            subst hw'
            exact hsa (Finset.mem_filter.mp hw).2
          rw [h1, h3]; simp
  rw [Finset.sum_congr rfl hpt, ← Finset.card_eq_sum_ones, card_P_verts]

private theorem sum_aP_eq_sum_bP {p : ℕ} (L : PairedLabel p → Option (PairedLabel p)) :
    ∑ v ∈ P_verts L, aP L v = ∑ v ∈ P_verts L, bP L v := by
  have himg : (P_verts L).image mate = P_verts L := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      cases u with
      | none => simp [P_verts] at hu
      | some kb =>
        rcases kb with ⟨k, b⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro hv
      refine ⟨mate v, ?_, mate_involutive v⟩
      cases v with
      | none => simp [P_verts] at hv
      | some kb =>
        rcases kb with ⟨k, b⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  conv_lhs => rw [← himg]
  rw [Finset.sum_image (fun x _ y _ h => mate_injective h)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  dsimp [aP, bP]
  rw [mate_involutive]

private theorem pointwise_P_vert_bound {p : ℕ}
    {L D : PairedLabel p → Option (PairedLabel p)} (h : ValidPartialMaps L D)
    {v : PairedLabel p} (hvP : v ∈ P_verts L) :
    ((2 - (dP L v : ℤ) - (aP L v : ℤ) + (bP L v : ℤ))
      - (if isBorrowVert L D v then 1 else 0)
      - (if isZLossVert L D v then 2 else 0)
      - (if isExcVert L v then 1 else 0)) * ((2 ^ p : ℕ) : ℤ)
    ≤ (8 : ℤ) * ((∑ q : Fin p → Bool, gVal L D q v : ℕ) : ℤ) := by
  let S_v : ℕ := ∑ q : Fin p → Bool, gVal L D q v
  let coeff : ℤ := (2 - (dP L v : ℤ) - (aP L v : ℤ) + (bP L v : ℤ))
      - (if isBorrowVert L D v then 1 else 0)
      - (if isZLossVert L D v then 2 else 0)
      - (if isExcVert L v then 1 else 0)
  have finish_le : ∀ (c : ℕ), coeff ≤ (c : ℤ) → c * 2 ^ p ≤ 8 * S_v →
      coeff * ((2 ^ p : ℕ) : ℤ) ≤ (8 : ℤ) * (S_v : ℤ) := by
    intro c hc hnat
    have h1 : coeff * ((2 ^ p : ℕ) : ℤ) ≤ (c : ℤ) * ((2 ^ p : ℕ) : ℤ) :=
      int_mul_natCast_le (2 ^ p) hc
    have h2 : ((c * 2 ^ p : ℕ) : ℤ) ≤ ((8 * S_v : ℕ) : ℤ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_mul] at h2
    exact le_trans h1 h2
  cases hv_eq : v with
  | none =>
    rw [hv_eq] at hvP
    simp [P_verts] at hvP
  | some kb =>
    rcases kb with ⟨k_v, b_v⟩
    rw [← hv_eq]
    have hv_notSA_pair : ¬ isSetAside L k_v := by
      rw [hv_eq] at hvP
      exact (Finset.mem_filter.mp hvP).2
    have hv_notSA : v ∉ SA_verts L := by
      rw [hv_eq]
      intro hmem
      exact hv_notSA_pair (Finset.mem_filter.mp hmem).2
    have hab_le : aP L v + bP L v ≤ 1 := by
      dsimp [aP, bP]
      split_ifs with ha hb
      · exfalso
        rw [hv_eq] at ha hb
        dsimp [mate] at ha hb
        exact hv_notSA_pair ((isSetAside_iff_mate L k_v b_v).mpr ⟨hb, ha⟩)
      · omega
      · omega
      · omega
    have hbP_le : bP L v ≤ 1 := by dsimp [bP]; split_ifs <;> omega
    by_cases ha1 : aP L v = 1
    · have hLmate : L (mate v) = some v := by
        dsimp [aP] at ha1
        split_ifs at ha1 with hm
        exact hm
      have hmateP : mate v ∈ P_verts L := by
        rw [hv_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notSA_pair⟩
      have hd1 : 1 ≤ dP L v :=
        Finset.card_pos.mpr ⟨mate v, Finset.mem_filter.mpr ⟨hmateP, hLmate⟩⟩
      refine finish_le 0 ?_ (by simp)
      dsimp [coeff]
      split_ifs <;> omega
    · have ha0 : aP L v = 0 := by
        dsimp [aP] at ha1 ⊢; split_ifs at ha1 ⊢
        · exact False.elim (ha1 rfl)
        · rfl
      have hLmate_ne : L (mate v) ≠ some v := by
        dsimp [aP] at ha0
        intro hm
        rw [if_pos hm] at ha0
        cases ha0
      by_cases hd3 : 3 ≤ dP L v
      · refine finish_le 0 ?_ (by simp)
        dsimp [coeff]
        split_ifs <;> omega
      · by_cases hd2 : dP L v = 2
        · by_cases hb0 : bP L v = 0
          · refine finish_le 0 ?_ (by simp)
            dsimp [coeff]
            split_ifs <;> omega
          · have hb1 : bP L v = 1 := by omega
            rcases Finset.card_eq_two.mp hd2 with ⟨u₁, u₂, hu12, hpreds_eq⟩
            have hu1_mem : u₁ ∈ predsP L v := by rw [hpreds_eq]; simp
            have hu2_mem : u₂ ∈ predsP L v := by rw [hpreds_eq]; simp
            rcases Finset.mem_filter.mp hu1_mem with ⟨hu1P, hLu1⟩
            rcases Finset.mem_filter.mp hu2_mem with ⟨hu2P, hLu2⟩
            cases hu1_eq : u₁ with
            | none => rw [hu1_eq] at hu1P; simp [P_verts] at hu1P
            | some kb1 =>
              rcases kb1 with ⟨k₁, b₁⟩
              cases hu2_eq : u₂ with
              | none => rw [hu2_eq] at hu2P; simp [P_verts] at hu2P
              | some kb2 =>
                rcases kb2 with ⟨k₂, b₂⟩
                have hk1v : k₁ ≠ k_v := by
                  intro heq; subst heq
                  by_cases hbb : b₁ = b_v
                  · subst hbb
                    rw [hu1_eq, ← hv_eq] at hLu1
                    exact h.irrefl _ hLu1
                  · have hb1_eq : b₁ = !b_v := by cases b₁ <;> cases b_v <;> simp_all
                    subst hb1_eq
                    rw [hu1_eq, hv_eq] at hLu1
                    rw [hv_eq] at hLmate_ne
                    exact hLmate_ne hLu1
                have hk2v : k₂ ≠ k_v := by
                  intro heq; subst heq
                  by_cases hbb : b₂ = b_v
                  · subst hbb
                    rw [hu2_eq, ← hv_eq] at hLu2
                    exact h.irrefl _ hLu2
                  · have hb2_eq : b₂ = !b_v := by cases b₂ <;> cases b_v <;> simp_all
                    subst hb2_eq
                    rw [hu2_eq, hv_eq] at hLu2
                    rw [hv_eq] at hLmate_ne
                    exact hLmate_ne hLu2
                by_cases hk12 : k₁ = k₂
                · subst hk12
                  have hbb_ne : b₁ ≠ b₂ := by
                    intro hbb; subst hbb
                    rw [hu1_eq, hu2_eq] at hu12
                    exact hu12 rfl
                  have h_exc : isExcVert L v := by
                    refine ⟨hvP, hd2, ha0, hb1, k₁, ?_, ?_⟩
                    · rw [hu1_eq] at hu1P
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu1P).2⟩
                    · rw [hu1_eq] at hLu1
                      rw [hu2_eq] at hLu2
                      cases b₁ <;> cases b₂ <;> simp_all
                  refine finish_le 0 ?_ (by simp)
                  dsimp [coeff]
                  rw [if_pos h_exc]
                  split_ifs <;> omega
                · refine finish_le 1 ?_ ?_
                  · dsimp [coeff]; split_ifs <;> omega
                  · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                      (fun q => gVal L D q v)
                      (fun q => q k₁ = b₁ ∧ q k₂ = b₂ ∧ q k_v = !b_v)
                      (fun q _ ⟨hq1, hq2, hqv⟩ => by
                        have hvR : v ∈ Rset q := by
                          rw [hv_eq]; exact (some_mem_Rset_iff q k_v b_v).mpr hqv
                        have hu1Q : u₁ ∈ (Qset q).filter (fun u => L u = some v) := by
                          refine Finset.mem_filter.mpr ⟨?_, hLu1⟩
                          rw [hu1_eq]; exact (some_mem_Qset_iff q k₁ b₁).mpr hq1
                        have hu2Q : u₂ ∈ (Qset q).filter (fun u => L u = some v) := by
                          refine Finset.mem_filter.mpr ⟨?_, hLu2⟩
                          rw [hu2_eq]; exact (some_mem_Qset_iff q k₂ b₂).mpr hq2
                        have hsub : ({u₁, u₂} : Finset (PairedLabel p)) ⊆
                            (Qset q).filter (fun u => L u = some v) := by
                          intro x hx
                          rcases Finset.mem_insert.mp hx with rfl | hx'
                          · exact hu1Q
                          · rw [Finset.mem_singleton.mp hx']; exact hu2Q
                        have hB2 : 2 ≤ Bcount L q v := by
                          have hc := Finset.card_le_card hsub
                          rw [Finset.card_pair hu12] at hc
                          exact hc
                        have hg1 : 1 ≤ gFirst L q v := by
                          dsimp [gFirst]; rw [if_pos hvR]; omega
                        dsimp [gVal]; omega)
                    have h8 := eight_mul_card_q_three hk12 hk1v hk2v b₁ b₂ (!b_v)
                    omega
        · by_cases hd1 : dP L v = 1
          · rcases Finset.card_eq_one.mp hd1 with ⟨u, hpreds_eq⟩
            have hu_mem : u ∈ predsP L v := by rw [hpreds_eq]; simp
            rcases Finset.mem_filter.mp hu_mem with ⟨huP, hLu⟩
            cases hu_eq : u with
            | none => rw [hu_eq] at huP; simp [P_verts] at huP
            | some kbu =>
              rcases kbu with ⟨k_u, b_u⟩
              have hkuv : k_u ≠ k_v := by
                intro heq; subst heq
                by_cases hbb : b_u = b_v
                · subst hbb
                  rw [hu_eq, ← hv_eq] at hLu
                  exact h.irrefl _ hLu
                · have hbu_eq : b_u = !b_v := by cases b_u <;> cases b_v <;> simp_all
                  subst hbu_eq
                  rw [hu_eq, hv_eq] at hLu
                  rw [hv_eq] at hLmate_ne
                  exact hLmate_ne hLu
              have hvU_of : ∀ q : Fin p → Bool, q k_u = !b_u → q k_v = !b_v →
                  v ∈ Uset L q := by
                intro q hqu hqv
                have hvR : v ∈ Rset q := by
                  rw [hv_eq]; exact (some_mem_Rset_iff q k_v b_v).mpr hqv
                refine mem_Uset_of_predsP_subset_Rset L q hvR hv_notSA (fun x hx => ?_)
                rw [hpreds_eq, Finset.mem_singleton] at hx
                rw [hx, hu_eq]
                exact (some_mem_Rset_iff q k_u b_u).mpr hqu
              cases hDv : D v with
              | none =>
                refine finish_le 2 ?_ ?_
                · dsimp [coeff]; split_ifs <;> omega
                · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                    (fun q => gVal L D q v)
                    (fun q => q k_u = !b_u ∧ q k_v = !b_v)
                    (fun q _ ⟨hqu, hqv⟩ => by
                      have hvU := hvU_of q hqu hqv
                      have hg2 : gSecond L D q v = 1 := by simp [gSecond, hvU, hDv]
                      dsimp [gVal]; omega)
                  have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                  omega
              | some target =>
                have hLv : L v = some target := h.sub v target hDv
                cases target with
                | none =>
                  have hb0 : bP L v = 0 := by
                    dsimp [bP]
                    rw [hLv, if_neg]
                    rw [hv_eq]
                    simp [mate]
                  have hv_pred_none : v ∈ predsP L none :=
                    Finset.mem_filter.mpr ⟨hvP, hLv⟩
                  have hdz_pos : 1 ≤ dP L none :=
                    Finset.card_pos.mpr ⟨v, hv_pred_none⟩
                  by_cases hdz1 : dP L none = 1
                  · have hzl : isZLossVert L D v := ⟨hvP, hdz1, hDv⟩
                    refine finish_le 0 ?_ (by simp)
                    dsimp [coeff]
                    rw [if_pos hzl]
                    split_ifs <;> omega
                  · have herase_pos : 0 < ((predsP L none).erase v).card := by
                      rw [Finset.card_erase_of_mem hv_pred_none]
                      dsimp [dP] at hdz_pos hdz1
                      omega
                    rcases Finset.card_pos.mp herase_pos with ⟨w, hw_er⟩
                    have hw_ne_v : w ≠ v := Finset.ne_of_mem_erase hw_er
                    have hw_pred : w ∈ predsP L none := Finset.mem_of_mem_erase hw_er
                    rcases Finset.mem_filter.mp hw_pred with ⟨hwP, hLw⟩
                    have hw_ne_u : w ≠ u := by
                      intro heq; subst heq
                      rw [hLu] at hLw
                      injection hLw with hvn
                      rw [hv_eq] at hvn
                      cases hvn
                    cases hw_eq : w with
                    | none => rw [hw_eq] at hwP; simp [P_verts] at hwP
                    | some kbw =>
                      rcases kbw with ⟨k_w, b_w⟩
                      by_cases hkwv : k_w = k_v
                      · subst hkwv
                        have hbw_eq : b_w = !b_v := by
                          by_cases hbb : b_w = b_v
                          · subst hbb; rw [hw_eq, hv_eq] at hw_ne_v
                            exact False.elim (hw_ne_v rfl)
                          · cases b_w <;> cases b_v <;> simp_all
                        subst hbw_eq
                        refine finish_le 1 ?_ ?_
                        · dsimp [coeff]; split_ifs <;> omega
                        · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                            (fun q => gVal L D q v)
                            (fun q => q k_u = !b_u ∧ q k_w = !b_v)
                            (fun q _ ⟨hqu, hqv⟩ => by
                              have hvU := hvU_of q hqu hqv
                              have hwQ : w ∈ Qset q := by
                                rw [hw_eq]; exact (some_mem_Qset_iff q k_w (!b_v)).mpr hqv
                              have hnone_notU : (none : PairedLabel p) ∉ Uset L q :=
                                fun hnU => (Finset.mem_filter.mp hnU).2 w hwQ hLw
                              have hg2 : gSecond L D q v = 1 := by
                                simp [gSecond, hvU, hDv, hnone_notU]
                              dsimp [gVal]; omega)
                          have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                          omega
                      · by_cases hkwu : k_w = k_u
                        · subst hkwu
                          have hbw_eq : b_w = !b_u := by
                            by_cases hbb : b_w = b_u
                            · subst hbb; rw [hw_eq, hu_eq] at hw_ne_u
                              exact False.elim (hw_ne_u rfl)
                            · cases b_w <;> cases b_u <;> simp_all
                          subst hbw_eq
                          refine finish_le 1 ?_ ?_
                          · dsimp [coeff]; split_ifs <;> omega
                          · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                              (fun q => gVal L D q v)
                              (fun q => q k_w = !b_u ∧ q k_v = !b_v)
                              (fun q _ ⟨hqu, hqv⟩ => by
                                have hvU := hvU_of q hqu hqv
                                have hwQ : w ∈ Qset q := by
                                  rw [hw_eq]; exact (some_mem_Qset_iff q k_w (!b_u)).mpr hqu
                                have hnone_notU : (none : PairedLabel p) ∉ Uset L q :=
                                  fun hnU => (Finset.mem_filter.mp hnU).2 w hwQ hLw
                                have hg2 : gSecond L D q v = 1 := by
                                  simp [gSecond, hvU, hDv, hnone_notU]
                                dsimp [gVal]; omega)
                            have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                            omega
                        · refine finish_le 1 ?_ ?_
                          · dsimp [coeff]; split_ifs <;> omega
                          · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                              (fun q => gVal L D q v)
                              (fun q => q k_u = !b_u ∧ q k_v = !b_v ∧ q k_w = b_w)
                              (fun q _ ⟨hqu, hqv, hqw⟩ => by
                                have hvU := hvU_of q hqu hqv
                                have hwQ : w ∈ Qset q := by
                                  rw [hw_eq]; exact (some_mem_Qset_iff q k_w b_w).mpr hqw
                                have hnone_notU : (none : PairedLabel p) ∉ Uset L q :=
                                  fun hnU => (Finset.mem_filter.mp hnU).2 w hwQ hLw
                                have hg2 : gSecond L D q v = 1 := by
                                  simp [gSecond, hvU, hDv, hnone_notU]
                                dsimp [gVal]; omega)
                            have h8 := eight_mul_card_q_three hkuv (Ne.symm hkwu) (Ne.symm hkwv)
                              (!b_u) (!b_v) b_w
                            omega
                | some kbw =>
                  rcases kbw with ⟨k_w, b_w⟩
                  by_cases hsa_w : isSetAside L k_w
                  · have hwSA : (some (k_w, b_w) : PairedLabel p) ∈ SA_verts L :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_w⟩
                    refine finish_le 2 ?_ ?_
                    · dsimp [coeff]; split_ifs <;> omega
                    · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                        (fun q => gVal L D q v)
                        (fun q => q k_u = !b_u ∧ q k_v = !b_v)
                        (fun q _ ⟨hqu, hqv⟩ => by
                          have hvU := hvU_of q hqu hqv
                          have hw_notU := SA_verts_notMem_Uset L q hwSA
                          have hg2 : gSecond L D q v = 1 := by
                            simp [gSecond, hvU, hDv, hw_notU]
                          dsimp [gVal]; omega)
                      have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                      omega
                  · by_cases hkwv : k_w = k_v
                    · subst hkwv
                      have hbw_eq : b_w = !b_v := by
                        by_cases hbb : b_w = b_v
                        · subst hbb
                          rw [hv_eq] at hDv
                          exact False.elim (D_ne_self h _ hDv)
                        · cases b_w <;> cases b_v <;> simp_all
                      subst hbw_eq
                      refine finish_le 2 ?_ ?_
                      · dsimp [coeff]; split_ifs <;> omega
                      · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                          (fun q => gVal L D q v)
                          (fun q => q k_u = !b_u ∧ q k_w = !b_v)
                          (fun q _ ⟨hqu, hqv⟩ => by
                            have hvU := hvU_of q hqu hqv
                            have hwQ : (some (k_w, !b_v) : PairedLabel p) ∈ Qset q :=
                              (some_mem_Qset_iff q k_w (!b_v)).mpr hqv
                            have hw_notU : (some (k_w, !b_v) : PairedLabel p) ∉ Uset L q :=
                              fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                                hwQ (Finset.mem_filter.mp hwU).1
                            have hg2 : gSecond L D q v = 1 := by
                              simp [gSecond, hvU, hDv, hw_notU]
                            dsimp [gVal]; omega)
                        have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                        omega
                    · have hb0 : bP L v = 0 := by
                        dsimp [bP]
                        rw [hLv, if_neg]
                        rw [hv_eq]
                        intro heq
                        dsimp [mate] at heq
                        injection heq with h1
                        injection h1 with h2
                        exact hkwv (congrArg Prod.fst h2)
                      by_cases hkwu : k_w = k_u
                      · subst hkwu
                        by_cases hbw_u : b_w = b_u
                        · subst hbw_u
                          have hbor : isBorrowVert L D v :=
                            ⟨hvP, hd1, ha0, u, hu_mem, by rw [hu_eq]; exact hDv⟩
                          refine finish_le 0 ?_ (by simp)
                          dsimp [coeff]
                          rw [if_pos hbor]
                          split_ifs <;> omega
                        · have hbw_eq : b_w = !b_u := by
                            cases b_w <;> cases b_u <;> simp_all
                          subst hbw_eq
                          refine finish_le 1 ?_ ?_
                          · dsimp [coeff]; split_ifs <;> omega
                          · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                              (fun q => gVal L D q v)
                              (fun q => q k_w = !b_u ∧ q k_v = !b_v)
                              (fun q _ ⟨hqu, hqv⟩ => by
                                have hvU := hvU_of q hqu hqv
                                have hwQ : (some (k_w, !b_u) : PairedLabel p) ∈ Qset q :=
                                  (some_mem_Qset_iff q k_w (!b_u)).mpr hqu
                                have hw_notU : (some (k_w, !b_u) : PairedLabel p) ∉ Uset L q :=
                                  fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                                    hwQ (Finset.mem_filter.mp hwU).1
                                have hg2 : gSecond L D q v = 1 := by
                                  simp [gSecond, hvU, hDv, hw_notU]
                                dsimp [gVal]; omega)
                            have h8 := eight_mul_card_q_two hkuv (!b_u) (!b_v)
                            omega
                      · refine finish_le 1 ?_ ?_
                        · dsimp [coeff]; split_ifs <;> omega
                        · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                            (fun q => gVal L D q v)
                            (fun q => q k_u = !b_u ∧ q k_v = !b_v ∧ q k_w = b_w)
                            (fun q _ ⟨hqu, hqv, hqw⟩ => by
                              have hvU := hvU_of q hqu hqv
                              have hwQ : (some (k_w, b_w) : PairedLabel p) ∈ Qset q :=
                                (some_mem_Qset_iff q k_w b_w).mpr hqw
                              have hw_notU : (some (k_w, b_w) : PairedLabel p) ∉ Uset L q :=
                                fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                                  hwQ (Finset.mem_filter.mp hwU).1
                              have hg2 : gSecond L D q v = 1 := by
                                simp [gSecond, hvU, hDv, hw_notU]
                              dsimp [gVal]; omega)
                          have h8 := eight_mul_card_q_three hkuv (Ne.symm hkwu) (Ne.symm hkwv)
                            (!b_u) (!b_v) b_w
                          omega
          · have hd0 : dP L v = 0 := by omega
            have hpreds_empty : predsP L v = ∅ := Finset.card_eq_zero.mp hd0
            have hvU_of : ∀ q : Fin p → Bool, q k_v = !b_v → v ∈ Uset L q := by
              intro q hqv
              have hvR : v ∈ Rset q := by
                rw [hv_eq]; exact (some_mem_Rset_iff q k_v b_v).mpr hqv
              refine mem_Uset_of_predsP_subset_Rset L q hvR hv_notSA (fun x hx => ?_)
              rw [hpreds_empty] at hx
              cases hx
            cases hDv : D v with
            | none =>
              refine finish_le 3 ?_ ?_
              · dsimp [coeff]; split_ifs <;> omega
              · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                  (fun q => gVal L D q v)
                  (fun q => q k_v = !b_v)
                  (fun q _ hqv => by
                    have hvU := hvU_of q hqv
                    have hg2 : gSecond L D q v = 1 := by simp [gSecond, hvU, hDv]
                    dsimp [gVal]; omega)
                have h8 := eight_mul_card_q_one k_v (!b_v)
                omega
            | some target =>
              have hLv : L v = some target := h.sub v target hDv
              cases target with
              | none =>
                have hb0 : bP L v = 0 := by
                  dsimp [bP]
                  rw [hLv, if_neg]
                  rw [hv_eq]; simp [mate]
                have hv_pred_none : v ∈ predsP L none :=
                  Finset.mem_filter.mpr ⟨hvP, hLv⟩
                have hdz_pos : 1 ≤ dP L none :=
                  Finset.card_pos.mpr ⟨v, hv_pred_none⟩
                by_cases hdz1 : dP L none = 1
                · have hzl : isZLossVert L D v := ⟨hvP, hdz1, hDv⟩
                  refine finish_le 0 ?_ (by simp)
                  dsimp [coeff]
                  rw [if_pos hzl]
                  split_ifs <;> omega
                · have herase_pos : 0 < ((predsP L none).erase v).card := by
                    rw [Finset.card_erase_of_mem hv_pred_none]
                    dsimp [dP] at hdz_pos hdz1
                    omega
                  rcases Finset.card_pos.mp herase_pos with ⟨w, hw_er⟩
                  have hw_ne_v : w ≠ v := Finset.ne_of_mem_erase hw_er
                  have hw_pred : w ∈ predsP L none := Finset.mem_of_mem_erase hw_er
                  rcases Finset.mem_filter.mp hw_pred with ⟨hwP, hLw⟩
                  cases hw_eq : w with
                  | none => rw [hw_eq] at hwP; simp [P_verts] at hwP
                  | some kbw =>
                    rcases kbw with ⟨k_w, b_w⟩
                    by_cases hkwv : k_w = k_v
                    · subst hkwv
                      have hbw_eq : b_w = !b_v := by
                        by_cases hbb : b_w = b_v
                        · subst hbb; rw [hw_eq, hv_eq] at hw_ne_v
                          exact False.elim (hw_ne_v rfl)
                        · cases b_w <;> cases b_v <;> simp_all
                      subst hbw_eq
                      refine finish_le 2 ?_ ?_
                      · dsimp [coeff]; split_ifs <;> omega
                      · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                          (fun q => gVal L D q v)
                          (fun q => q k_w = !b_v)
                          (fun q _ hqv => by
                            have hvU := hvU_of q hqv
                            have hwQ : w ∈ Qset q := by
                              rw [hw_eq]; exact (some_mem_Qset_iff q k_w (!b_v)).mpr hqv
                            have hnone_notU : (none : PairedLabel p) ∉ Uset L q :=
                              fun hnU => (Finset.mem_filter.mp hnU).2 w hwQ hLw
                            have hg2 : gSecond L D q v = 1 := by
                              simp [gSecond, hvU, hDv, hnone_notU]
                            dsimp [gVal]; omega)
                        have h8 := eight_mul_card_q_one k_w (!b_v)
                        omega
                    · refine finish_le 2 ?_ ?_
                      · dsimp [coeff]; split_ifs <;> omega
                      · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                          (fun q => gVal L D q v)
                          (fun q => q k_v = !b_v ∧ q k_w = b_w)
                          (fun q _ ⟨hqv, hqw⟩ => by
                            have hvU := hvU_of q hqv
                            have hwQ : w ∈ Qset q := by
                              rw [hw_eq]; exact (some_mem_Qset_iff q k_w b_w).mpr hqw
                            have hnone_notU : (none : PairedLabel p) ∉ Uset L q :=
                              fun hnU => (Finset.mem_filter.mp hnU).2 w hwQ hLw
                            have hg2 : gSecond L D q v = 1 := by
                              simp [gSecond, hvU, hDv, hnone_notU]
                            dsimp [gVal]; omega)
                        have h8 := eight_mul_card_q_two (Ne.symm hkwv) (!b_v) b_w
                        omega
              | some kbw =>
                rcases kbw with ⟨k_w, b_w⟩
                by_cases hsa_w : isSetAside L k_w
                · have hwSA : (some (k_w, b_w) : PairedLabel p) ∈ SA_verts L :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_w⟩
                  refine finish_le 3 ?_ ?_
                  · dsimp [coeff]; split_ifs <;> omega
                  · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                      (fun q => gVal L D q v)
                      (fun q => q k_v = !b_v)
                      (fun q _ hqv => by
                        have hvU := hvU_of q hqv
                        have hw_notU := SA_verts_notMem_Uset L q hwSA
                        have hg2 : gSecond L D q v = 1 := by
                          simp [gSecond, hvU, hDv, hw_notU]
                        dsimp [gVal]; omega)
                    have h8 := eight_mul_card_q_one k_v (!b_v)
                    omega
                · by_cases hkwv : k_w = k_v
                  · subst hkwv
                    have hbw_eq : b_w = !b_v := by
                      by_cases hbb : b_w = b_v
                      · subst hbb; rw [hv_eq] at hDv
                        exact False.elim (D_ne_self h _ hDv)
                      · cases b_w <;> cases b_v <;> simp_all
                    subst hbw_eq
                    refine finish_le 3 ?_ ?_
                    · dsimp [coeff]; split_ifs <;> omega
                    · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                        (fun q => gVal L D q v)
                        (fun q => q k_w = !b_v)
                        (fun q _ hqv => by
                          have hvU := hvU_of q hqv
                          have hwQ : (some (k_w, !b_v) : PairedLabel p) ∈ Qset q :=
                            (some_mem_Qset_iff q k_w (!b_v)).mpr hqv
                          have hw_notU : (some (k_w, !b_v) : PairedLabel p) ∉ Uset L q :=
                            fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                              hwQ (Finset.mem_filter.mp hwU).1
                          have hg2 : gSecond L D q v = 1 := by
                            simp [gSecond, hvU, hDv, hw_notU]
                          dsimp [gVal]; omega)
                      have h8 := eight_mul_card_q_one k_w (!b_v)
                      omega
                  · have hb0 : bP L v = 0 := by
                      dsimp [bP]
                      rw [hLv, if_neg]
                      rw [hv_eq]
                      intro heq
                      dsimp [mate] at heq
                      injection heq with h1
                      injection h1 with h2
                      exact hkwv (congrArg Prod.fst h2)
                    refine finish_le 2 ?_ ?_
                    · dsimp [coeff]; split_ifs <;> omega
                    · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                        (fun q => gVal L D q v)
                        (fun q => q k_v = !b_v ∧ q k_w = b_w)
                        (fun q _ ⟨hqv, hqw⟩ => by
                          have hvU := hvU_of q hqv
                          have hwQ : (some (k_w, b_w) : PairedLabel p) ∈ Qset q :=
                            (some_mem_Qset_iff q k_w b_w).mpr hqw
                          have hw_notU : (some (k_w, b_w) : PairedLabel p) ∉ Uset L q :=
                            fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                              hwQ (Finset.mem_filter.mp hwU).1
                          have hg2 : gSecond L D q v = 1 := by
                            simp [gSecond, hvU, hDv, hw_notU]
                          dsimp [gVal]; omega)
                      have h8 := eight_mul_card_q_two (Ne.symm hkwv) (!b_v) b_w
                      omega

private theorem z_loss_covered {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) :
    2 * (ZLoss_verts L D).card * 2 ^ p ≤
      dP L none * 2 ^ p + 8 * (∑ q : Fin p → Bool, gVal L D q none) := by
  by_cases hne : (ZLoss_verts L D).Nonempty
  · rcases hne with ⟨v₀, hv₀⟩
    rcases (Finset.mem_filter.mp hv₀).2 with ⟨hv₀P, hdz1, hDv₀⟩
    have hLv₀ : L v₀ = some none := h.sub v₀ none hDv₀
    have hv₀_pred : v₀ ∈ predsP L none := Finset.mem_filter.mpr ⟨hv₀P, hLv₀⟩
    have hpreds_eq : predsP L none = {v₀} :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by rw [Finset.mem_singleton] at hx; subst hx; exact hv₀_pred)
        (by rw [Finset.card_singleton]; dsimp [dP] at hdz1; omega)).symm
    have hZL_sub : ZLoss_verts L D ⊆ {v₀} := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hvP, _, hDv⟩
      have hv_pred : v ∈ predsP L none := Finset.mem_filter.mpr ⟨hvP, h.sub v none hDv⟩
      rw [hpreds_eq] at hv_pred
      exact hv_pred
    have hZL_le : (ZLoss_verts L D).card ≤ 1 := by
      have hc := Finset.card_le_card hZL_sub
      rw [Finset.card_singleton] at hc
      exact hc
    cases hv₀_eq : v₀ with
    | none => rw [hv₀_eq] at hv₀P; simp [P_verts] at hv₀P
    | some kb0 =>
      rcases kb0 with ⟨k₀, b₀⟩
      have hnoneU : ∀ q : Fin p → Bool, q k₀ = !b₀ → (none : PairedLabel p) ∈ Uset L q := by
        intro q hq0
        refine mem_Uset_of_predsP_subset_Rset L q (none_mem_Rset q) (by simp [SA_verts])
          (fun x hx => ?_)
        rw [hpreds_eq, Finset.mem_singleton] at hx
        rw [hx, hv₀_eq]
        exact (some_mem_Rset_iff q k₀ b₀).mpr hq0
      have hgnone : 2 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, gVal L D q none) := by
        cases hDn : D none with
        | none =>
          have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
            (fun q => gVal L D q none) (fun q => q k₀ = !b₀)
            (fun q _ hq0 => by
              have hnU := hnoneU q hq0
              have hg2 : gSecond L D q none = 1 := by simp [gSecond, hnU, hDn]
              dsimp [gVal]; omega)
          have h8 := eight_mul_card_q_one k₀ (!b₀)
          omega
        | some target =>
          cases target with
          | none => exact False.elim (D_ne_self h none hDn)
          | some kbw =>
            rcases kbw with ⟨k_w, b_w⟩
            by_cases hsa_w : isSetAside L k_w
            · have hwSA : (some (k_w, b_w) : PairedLabel p) ∈ SA_verts L :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_w⟩
              have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                (fun q => gVal L D q none) (fun q => q k₀ = !b₀)
                (fun q _ hq0 => by
                  have hnU := hnoneU q hq0
                  have hw_notU := SA_verts_notMem_Uset L q hwSA
                  have hg2 : gSecond L D q none = 1 := by simp [gSecond, hnU, hDn, hw_notU]
                  dsimp [gVal]; omega)
              have h8 := eight_mul_card_q_one k₀ (!b₀)
              omega
            · by_cases hkw0 : k_w = k₀
              · subst hkw0
                have hbw_eq : b_w = !b₀ := by
                  by_cases hbb : b_w = b₀
                  · subst hbb
                    rw [hv₀_eq] at hDv₀
                    rcases h.sep_recip (some (k_w, b_w)) none hDv₀ hDn with ⟨_, _, _, hnone_eq⟩
                    cases hnone_eq
                  · cases b_w <;> cases b₀ <;> simp_all
                subst hbw_eq
                have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                  (fun q => gVal L D q none) (fun q => q k_w = !b₀)
                  (fun q _ hq0 => by
                    have hnU := hnoneU q hq0
                    have hwQ : (some (k_w, !b₀) : PairedLabel p) ∈ Qset q :=
                      (some_mem_Qset_iff q k_w (!b₀)).mpr hq0
                    have hw_notU : (some (k_w, !b₀) : PairedLabel p) ∉ Uset L q :=
                      fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                        hwQ (Finset.mem_filter.mp hwU).1
                    have hg2 : gSecond L D q none = 1 := by simp [gSecond, hnU, hDn, hw_notU]
                    dsimp [gVal]; omega)
                have h8 := eight_mul_card_q_one k_w (!b₀)
                omega
              · have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
                  (fun q => gVal L D q none) (fun q => q k₀ = !b₀ ∧ q k_w = b_w)
                  (fun q _ ⟨hq0, hqw⟩ => by
                    have hnU := hnoneU q hq0
                    have hwQ : (some (k_w, b_w) : PairedLabel p) ∈ Qset q :=
                      (some_mem_Qset_iff q k_w b_w).mpr hqw
                    have hw_notU : (some (k_w, b_w) : PairedLabel p) ∉ Uset L q :=
                      fun hwU => Finset.disjoint_left.mp (disjoint_Qset_Rset q)
                        hwQ (Finset.mem_filter.mp hwU).1
                    have hg2 : gSecond L D q none = 1 := by simp [gSecond, hnU, hDn, hw_notU]
                    dsimp [gVal]; omega)
                have h8 := eight_mul_card_q_two (Ne.symm hkw0) (!b₀) b_w
                omega
      rw [hdz1]
      have hmul : 2 * (ZLoss_verts L D).card * 2 ^ p ≤ 2 * 1 * 2 ^ p :=
        Nat.mul_le_mul_right (2 ^ p) (by omega)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

private theorem sa_arrows_bound {p : ℕ} (L D : PairedLabel p → Option (PairedLabel p)) :
    2 * (H_set L).card * 2 ^ p ≤
      8 * (∑ w ∈ SA_verts L, ∑ q : Fin p → Bool, gVal L D q w) := by
  have hpt_q : ∀ q : Fin p → Bool,
      ∑ u ∈ H_set L, ∑ w ∈ SA_verts L,
        (if L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0) ≤
      ∑ w ∈ SA_verts L, gVal L D q w := by
    intro q
    have hsub := sum_le_sum_of_subset_nat
      (Finset.filter_subset _ (P_verts L) : H_set L ⊆ P_verts L)
      (fun u => ∑ w ∈ SA_verts L,
        if L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0)
    refine le_trans hsub ?_
    rw [Finset.sum_comm]
    refine sum_le_sum_nat (SA_verts L) (fun w hwSA => ?_)
    rw [sum_ite_one_zero]
    by_cases hwR : w ∈ Rset q
    · cases w with
      | none => simp [SA_verts] at hwSA
      | some kbw =>
        rcases kbw with ⟨k, b⟩
        have hsa : isSetAside L k := (Finset.mem_filter.mp hwSA).2
        have hqk : q k = !b := (some_mem_Rset_iff q k b).mp hwR
        have hmateQ : (some (k, !b) : PairedLabel p) ∈ Qset q :=
          (some_mem_Qset_iff q k (!b)).mpr hqk
        have hLmate : L (some (k, !b)) = some (some (k, b)) :=
          ((isSetAside_iff_mate L k b).mp hsa).2
        let F_w := (P_verts L).filter
          (fun u => L u = some (some (k, b)) ∧ u ∈ Qset q ∧ (some (k, b) : PairedLabel p) ∈ Rset q)
        have hmate_notF : (some (k, !b) : PairedLabel p) ∉ F_w := by
          intro hm
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2 hsa
        have hins_sub : insert (some (k, !b) : PairedLabel p) F_w ⊆
            (Qset q).filter (fun u => L u = some (some (k, b))) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · exact Finset.mem_filter.mpr ⟨hmateQ, hLmate⟩
          · rcases (Finset.mem_filter.mp hxF).2 with ⟨hLx, hxQ, _⟩
            exact Finset.mem_filter.mpr ⟨hxQ, hLx⟩
        have hB : F_w.card + 1 ≤ Bcount L q (some (k, b)) := by
          have hc := Finset.card_le_card hins_sub
          rw [Finset.card_insert_of_notMem hmate_notF] at hc
          exact hc
        have hg1 : F_w.card ≤ gFirst L q (some (k, b)) := by
          dsimp [gFirst]; rw [if_pos hwR]; omega
        change F_w.card ≤ gVal L D q (some (k, b))
        dsimp [gVal]; omega
    · have hempty : (P_verts L).filter
          (fun u => L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun _ _ h => hwR h.2.2)
      rw [hempty]
      simp
  have hsum_q : ∑ q : Fin p → Bool, ∑ u ∈ H_set L, ∑ w ∈ SA_verts L,
        (if L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0) ≤
      ∑ q : Fin p → Bool, ∑ w ∈ SA_verts L, gVal L D q w :=
    sum_le_sum_nat Finset.univ (fun q _ => hpt_q q)
  rw [Finset.sum_comm (s := SA_verts L)]
  have h8_rhs : 8 * (∑ q : Fin p → Bool, ∑ u ∈ H_set L, ∑ w ∈ SA_verts L,
        (if L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0)) ≤
      8 * (∑ q : Fin p → Bool, ∑ w ∈ SA_verts L, gVal L D q w) :=
    Nat.mul_le_mul_left 8 hsum_q
  refine le_trans ?_ h8_rhs
  rw [Finset.sum_comm (t := H_set L), mul_sum_nat]
  have h_each : ∀ u ∈ H_set L, 2 * 2 ^ p ≤
      8 * (∑ q : Fin p → Bool, ∑ w ∈ SA_verts L,
        if L u = some w ∧ u ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0) := by
    intro u huH
    rcases Finset.mem_filter.mp huH with ⟨huP, w₀, hw₀SA, hLu⟩
    cases u with
    | none => simp [P_verts] at huP
    | some kbu =>
      rcases kbu with ⟨k₁, b₁⟩
      cases w₀ with
      | none => simp [SA_verts] at hw₀SA
      | some kbw =>
        rcases kbw with ⟨k₂, b₂⟩
        have hk12 : k₁ ≠ k₂ := by
          intro heq; subst heq
          exact (Finset.mem_filter.mp huP).2 (Finset.mem_filter.mp hw₀SA).2
        have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
          (fun q => ∑ w ∈ SA_verts L,
            if L (some (k₁, b₁)) = some w ∧ (some (k₁, b₁) : PairedLabel p) ∈ Qset q ∧
              w ∈ Rset q then (1 : ℕ) else 0)
          (fun q => q k₁ = b₁ ∧ q k₂ = !b₂)
          (fun q _ ⟨hq1, hq2⟩ => by
            have hsub := sum_le_sum_of_subset_nat
              (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hw₀SA :
                ({(some (k₂, b₂) : PairedLabel p)} : Finset (PairedLabel p)) ⊆ SA_verts L)
              (fun w => if L (some (k₁, b₁)) = some w ∧
                (some (k₁, b₁) : PairedLabel p) ∈ Qset q ∧ w ∈ Rset q then (1 : ℕ) else 0)
            rw [Finset.sum_singleton] at hsub
            have huQ : (some (k₁, b₁) : PairedLabel p) ∈ Qset q :=
              (some_mem_Qset_iff q k₁ b₁).mpr hq1
            have hwR : (some (k₂, b₂) : PairedLabel p) ∈ Rset q :=
              (some_mem_Rset_iff q k₂ b₂).mpr hq2
            rw [if_pos ⟨hLu, huQ, hwR⟩] at hsub
            exact hsub)
        have h8 := eight_mul_card_q_two hk12 b₁ (!b₂)
        omega
  have hsum_u := sum_le_sum_nat (H_set L) h_each
  have hc : ∑ _u ∈ H_set L, 2 * 2 ^ p = (H_set L).card * (2 * 2 ^ p) :=
    Finset.sum_const_nat (fun _ _ => rfl)
  rw [hc] at hsum_u
  have hcomm : 2 * (H_set L).card * 2 ^ p = (H_set L).card * (2 * 2 ^ p) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm 2 (H_set L).card (2 ^ p)]
  rw [hcomm]
  exact hsum_u

private theorem extra_sets_bound {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) :
    (Borrow_verts L D).card ≤ (Cross_set L D).card ∧
      (4 * (J_set L).card + 2 * (Cross_set L D).card) * 2 ^ p ≤
        8 * (∑ u : PairedLabel p, ∑ q : Fin p → Bool, extraVal L D q u) := by
  let targetOf : PairedLabel p → PairedLabel p := fun u =>
    match L u with | some v => v | none => none
  have hBor_sub : Borrow_verts L D ⊆ (Cross_set L D).image targetOf := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvP, _, ha0, u, hu_pred, hDv⟩
    rcases Finset.mem_filter.mp hu_pred with ⟨huP, hLu⟩
    have hvmate : v ≠ mate u := by
      intro heq
      have hmv : mate v = u := by rw [heq, mate_involutive]
      have ha1 : aP L v = 1 := by dsimp [aP]; rw [hmv, if_pos hLu]
      omega
    have hDu : D u = none := by
      cases hd : D u with
      | none => rfl
      | some w =>
        have hsub := h.sub u w hd
        rw [hLu] at hsub
        injection hsub with hvw
        subst hvw
        rcases h.sep_recip u v hd hDv with ⟨k, b, rfl, rfl⟩
        exact False.elim (hvmate rfl)
    have huCr : u ∈ Cross_set L D :=
      Finset.mem_filter.mpr ⟨huP, hDu, v, hvP, hvmate, hLu⟩
    refine Finset.mem_image.mpr ⟨u, huCr, ?_⟩
    dsimp [targetOf]
    rw [hLu]
  have hBor_le : (Borrow_verts L D).card ≤ (Cross_set L D).card :=
    le_trans (Finset.card_le_card hBor_sub) Finset.card_image_le
  refine ⟨hBor_le, ?_⟩
  have hdisj_JC : Disjoint (J_set L) (Cross_set L D) := by
    rw [Finset.disjoint_left]
    intro u huJ huC
    have hLn : L u = none := (Finset.mem_filter.mp huJ).2
    rcases (Finset.mem_filter.mp huC).2.2 with ⟨v, _, _, hLv⟩
    rw [hLn] at hLv
    cases hLv
  have hJ_bound : 4 * (J_set L).card * 2 ^ p ≤
      8 * (∑ u ∈ J_set L, ∑ q : Fin p → Bool, extraVal L D q u) := by
    rw [mul_sum_nat]
    have h_each : ∀ u ∈ J_set L,
        4 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, extraVal L D q u) := by
      intro u huJ
      rcases Finset.mem_filter.mp huJ with ⟨huP, hLu⟩
      cases u with
      | none => simp [P_verts] at huP
      | some kb =>
        rcases kb with ⟨k, b⟩
        have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
          (fun q => extraVal L D q (some (k, b))) (fun q => q k = b)
          (fun q _ hqk => by
            have huQ : (some (k, b) : PairedLabel p) ∈ Qset q :=
              (some_mem_Qset_iff q k b).mpr hqk
            unfold extraVal
            rw [if_pos ⟨huQ, Or.inl hLu⟩])
        have h8 := eight_mul_card_q_one k b
        omega
    have hs := sum_le_sum_nat (J_set L) h_each
    rw [Finset.sum_const_nat (fun _ _ => rfl)] at hs
    have hcomm : 4 * (J_set L).card * 2 ^ p = (J_set L).card * (4 * 2 ^ p) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm 4 (J_set L).card (2 ^ p)]
    rw [hcomm]
    exact hs
  have hC_bound : 2 * (Cross_set L D).card * 2 ^ p ≤
      8 * (∑ u ∈ Cross_set L D, ∑ q : Fin p → Bool, extraVal L D q u) := by
    rw [mul_sum_nat]
    have h_each : ∀ u ∈ Cross_set L D,
        2 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, extraVal L D q u) := by
      intro u huC
      rcases Finset.mem_filter.mp huC with ⟨huP, hDu, v, hvP, hvmate, hLu⟩
      cases u with
      | none => simp [P_verts] at huP
      | some kbu =>
        rcases kbu with ⟨k₁, b₁⟩
        cases v with
        | none => simp [P_verts] at hvP
        | some kbv =>
          rcases kbv with ⟨k₂, b₂⟩
          have hk12 : k₁ ≠ k₂ := by
            intro heq; subst heq
            by_cases hbb : b₂ = b₁
            · subst hbb; exact h.irrefl _ hLu
            · have hb2_eq : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
              subst hb2_eq
              exact hvmate rfl
          have hle := le_sum_of_filter_imp (Finset.univ : Finset (Fin p → Bool))
            (fun q => extraVal L D q (some (k₁, b₁)))
            (fun q => q k₁ = b₁ ∧ q k₂ = b₂)
            (fun q _ ⟨hq1, hq2⟩ => by
              have huQ : (some (k₁, b₁) : PairedLabel p) ∈ Qset q :=
                (some_mem_Qset_iff q k₁ b₁).mpr hq1
              have hvQ : (some (k₂, b₂) : PairedLabel p) ∈ Qset q :=
                (some_mem_Qset_iff q k₂ b₂).mpr hq2
              unfold extraVal
              rw [if_pos ⟨huQ, Or.inr ⟨some (k₂, b₂), hvQ, hLu, hDu⟩⟩])
          have h8 := eight_mul_card_q_two hk12 b₁ b₂
          omega
    have hs := sum_le_sum_nat (Cross_set L D) h_each
    rw [Finset.sum_const_nat (fun _ _ => rfl)] at hs
    have hcomm : 2 * (Cross_set L D).card * 2 ^ p = (Cross_set L D).card * (2 * 2 ^ p) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm 2 (Cross_set L D).card (2 ^ p)]
    rw [hcomm]
    exact hs
  have hunion_le := sum_le_sum_of_subset_nat
    (Finset.subset_univ (J_set L ∪ Cross_set L D))
    (fun u => ∑ q : Fin p → Bool, extraVal L D q u)
  rw [Finset.sum_union hdisj_JC] at hunion_le
  have h8_union := Nat.mul_le_mul_left 8 hunion_le
  rw [Nat.add_mul]
  omega

private theorem case2_zero_props {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) {q₀ : Fin p → Bool} (hPhi₀ : Phi L D q₀ = 0) :
    3 ≤ (P_pairs L).card ∧
      2 * (Exc_verts L).card + 3 ≤ (P_pairs L).card ∧
      ((P_pairs L).card = 3 → 1 ≤ (H_set L).card) := by
  have hfb := first_bracket_nonneg h q₀
  have hsb := second_bracket_nonneg (L := L) (D := D) q₀
  unfold Phi at hPhi₀
  have hU₀_card : (Uset L q₀).card = eCount D (Qset q₀) + 1 := by omega
  have heU₀ : eCount D (Uset L q₀) = (Uset L q₀).card := by omega
  have hU₀_ne : (Uset L q₀).Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_isDCycle_subset hU₀_ne heU₀ with ⟨C, hCU₀, hC⟩
  have hCR₀ : C ⊆ Rset q₀ := fun x hx => (Finset.mem_filter.mp (hCU₀ hx)).1
  have hC4 : 4 ≤ C.card := by
    rcases isDCycle_structure h hC with ⟨k, hC_pair⟩ | h4
    · exfalso
      have hm : (some (k, q₀ k) : PairedLabel p) ∈ C := by
        rw [hC_pair]; cases q₀ k <;> simp
      exact Finset.disjoint_left.mp (disjoint_Qset_Rset q₀)
        ((some_mem_Qset_iff q₀ k (q₀ k)).mpr rfl) (hCR₀ hm)
    · exact h4
  let C_pairs : Finset (Fin p) := (P_pairs L).filter
    (fun k => (some (k, false) : PairedLabel p) ∈ C ∨ (some (k, true) : PairedLabel p) ∈ C)
  have hC_sub_img : C ⊆ insert none
      (C_pairs.image (fun k => (some (k, !(q₀ k)) : PairedLabel p))) := by
    intro v hvC
    cases v with
    | none => exact Finset.mem_insert_self _ _
    | some kb =>
      rcases kb with ⟨k, b⟩
      apply Finset.mem_insert_of_mem
      have hvU₀ : (some (k, b) : PairedLabel p) ∈ Uset L q₀ := hCU₀ hvC
      have hk_notSA : ¬ isSetAside L k := fun hsa =>
        SA_verts_notMem_Uset L q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩) hvU₀
      have hqk : q₀ k = !b := (some_mem_Rset_iff q₀ k b).mp (hCR₀ hvC)
      have hb_eq : b = !(q₀ k) := by rw [hqk]; simp
      subst hb_eq
      have hkC : k ∈ C_pairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_notSA⟩, ?_⟩
        cases hq : q₀ k
        · rw [hq] at hvC; exact Or.inr hvC
        · rw [hq] at hvC; exact Or.inl hvC
      exact Finset.mem_image_of_mem (fun x => (some (x, !(q₀ x)) : PairedLabel p)) hkC
  have hC_pairs_3 : 3 ≤ C_pairs.card := by
    have hc1 := Finset.card_le_card hC_sub_img
    have hc2 := Finset.card_insert_le (none : PairedLabel p)
      (C_pairs.image (fun k => (some (k, !(q₀ k)) : PairedLabel p)))
    have hc3 : (C_pairs.image (fun k => (some (k, !(q₀ k)) : PairedLabel p))).card ≤
        C_pairs.card := Finset.card_image_le
    omega
  have hP3 : 3 ≤ (P_pairs L).card :=
    le_trans hC_pairs_3 (Finset.card_le_card (Finset.filter_subset _ _))
  have hexc_notU₀ : ∀ v ∈ Exc_verts L, v ∉ Uset L q₀ := by
    intro v hv hvU₀
    rcases (Finset.mem_filter.mp hv).2 with ⟨_, _, _, _, k', _, hLf, hLt⟩
    have hq0_mem : (some (k', q₀ k') : PairedLabel p) ∈ Qset q₀ :=
      (some_mem_Qset_iff q₀ k' (q₀ k')).mpr rfl
    have hLq0 : L (some (k', q₀ k')) = some v := by
      cases q₀ k'
      · exact hLf
      · exact hLt
    exact (Finset.mem_filter.mp hvU₀).2 _ hq0_mem hLq0
  let OwnExc : Finset (Fin p) := (P_pairs L).filter
    (fun k => (some (k, false) : PairedLabel p) ∈ Exc_verts L ∨
      (some (k, true) : PairedLabel p) ∈ Exc_verts L)
  let DoublePred : Finset (Fin p) := (P_pairs L).filter
    (fun k' => ∃ v ∈ Exc_verts L,
      L (some (k', false)) = some v ∧ L (some (k', true)) = some v)
  have hOwn_card : (Exc_verts L).card ≤ OwnExc.card := by
    have hnot_both : ∀ k ∈ P_pairs L,
        ¬ ((some (k, false) : PairedLabel p) ∈ Exc_verts L ∧
           (some (k, true) : PairedLabel p) ∈ Exc_verts L) := by
      rintro k hkP ⟨hf, ht⟩
      have hbf : bP L (some (k, false)) = 1 := (Finset.mem_filter.mp hf).2.2.2.2.1
      have hbt : bP L (some (k, true)) = 1 := (Finset.mem_filter.mp ht).2.2.2.2.1
      have hLf : L (some (k, false)) = some (some (k, true)) := by
        simpa [bP, mate] using hbf
      have hLt : L (some (k, true)) = some (some (k, false)) := by
        simpa [bP, mate] using hbt
      exact (Finset.mem_filter.mp hkP).2 ⟨hLf, hLt⟩
    let pickExc : Fin p → PairedLabel p := fun k =>
      if (some (k, false) : PairedLabel p) ∈ Exc_verts L then some (k, false)
      else some (k, true)
    have hsub : Exc_verts L ⊆ OwnExc.image pickExc := by
      intro v hv
      have hvP : v ∈ P_verts L := (Finset.mem_filter.mp hv).1
      cases v with
      | none => simp [P_verts] at hvP
      | some kb =>
        rcases kb with ⟨k, b⟩
        have hkP : k ∈ P_pairs L :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvP).2⟩
        cases b
        · have hkO : k ∈ OwnExc := Finset.mem_filter.mpr ⟨hkP, Or.inl hv⟩
          refine Finset.mem_image.mpr ⟨k, hkO, ?_⟩
          dsimp [pickExc]; rw [if_pos hv]
        · have hkO : k ∈ OwnExc := Finset.mem_filter.mpr ⟨hkP, Or.inr hv⟩
          have hnf : (some (k, false) : PairedLabel p) ∉ Exc_verts L :=
            fun hf => hnot_both k hkP ⟨hf, hv⟩
          refine Finset.mem_image.mpr ⟨k, hkO, ?_⟩
          dsimp [pickExc]; rw [if_neg hnf]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hDP_card : (Exc_verts L).card ≤ DoublePred.card := by
    let targetF : Fin p → PairedLabel p := fun k' =>
      match L (some (k', false)) with | some v => v | none => none
    have hsub : Exc_verts L ⊆ DoublePred.image targetF := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨_, _, _, _, k', hk'P, hLf, hLt⟩
      have hk'D : k' ∈ DoublePred := Finset.mem_filter.mpr ⟨hk'P, v, hv, hLf, hLt⟩
      refine Finset.mem_image.mpr ⟨k', hk'D, ?_⟩
      dsimp [targetF]; rw [hLf]
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hdisj_OD : Disjoint OwnExc DoublePred := by
    rw [Finset.disjoint_left]
    intro k hkO hkD
    rcases (Finset.mem_filter.mp hkD).2 with ⟨v₁, _, hLf1, hLt1⟩
    rcases (Finset.mem_filter.mp hkO).2 with hf2 | ht2
    · have hb2 : bP L (some (k, false)) = 1 := (Finset.mem_filter.mp hf2).2.2.2.2.1
      have hLf2 : L (some (k, false)) = some (some (k, true)) := by
        simpa [bP, mate] using hb2
      rw [hLf1] at hLf2
      injection hLf2 with hv1
      subst hv1
      exact h.irrefl _ hLt1
    · have hb2 : bP L (some (k, true)) = 1 := (Finset.mem_filter.mp ht2).2.2.2.2.1
      have hLt2 : L (some (k, true)) = some (some (k, false)) := by
        simpa [bP, mate] using hb2
      rw [hLt1] at hLt2
      injection hLt2 with hv1
      subst hv1
      exact h.irrefl _ hLf1
  have hdisj_OC : Disjoint OwnExc C_pairs := by
    rw [Finset.disjoint_left]
    intro k hkO hkC
    have check_b : ∀ b : Bool, (some (k, b) : PairedLabel p) ∈ Exc_verts L →
        (some (k, false) : PairedLabel p) ∉ C ∧ (some (k, true) : PairedLabel p) ∉ C := by
      intro b hvb
      have hv_notU : (some (k, b) : PairedLabel p) ∉ Uset L q₀ := hexc_notU₀ _ hvb
      have hb1 : bP L (some (k, b)) = 1 := (Finset.mem_filter.mp hvb).2.2.2.2.1
      have hLvb : L (some (k, b)) = some (some (k, !b)) := by
        by_contra hne; simp [bP, mate, hne] at hb1
      have hmate_notU : (some (k, !b) : PairedLabel p) ∉ Uset L q₀ := by
        intro hmU
        by_cases hqk : q₀ k = b
        · have hvQ : (some (k, b) : PairedLabel p) ∈ Qset q₀ :=
            (some_mem_Qset_iff q₀ k b).mpr hqk
          exact (Finset.mem_filter.mp hmU).2 _ hvQ hLvb
        · have hqk' : q₀ k = !b := by cases hq : q₀ k <;> cases b <;> simp_all
          have hmQ : (some (k, !b) : PairedLabel p) ∈ Qset q₀ :=
            (some_mem_Qset_iff q₀ k (!b)).mpr hqk'
          exact Finset.disjoint_left.mp (disjoint_Qset_Rset q₀)
            hmQ (Finset.mem_filter.mp hmU).1
      cases b
      · exact ⟨fun hc => hv_notU (hCU₀ hc), fun hc => hmate_notU (hCU₀ hc)⟩
      · exact ⟨fun hc => hmate_notU (hCU₀ hc), fun hc => hv_notU (hCU₀ hc)⟩
    rcases (Finset.mem_filter.mp hkO).2 with hf | ht
    · rcases check_b false hf with ⟨hnf, hnt⟩
      rcases (Finset.mem_filter.mp hkC).2 with hcf | hct
      · exact hnf hcf
      · exact hnt hct
    · rcases check_b true ht with ⟨hnf, hnt⟩
      rcases (Finset.mem_filter.mp hkC).2 with hcf | hct
      · exact hnf hcf
      · exact hnt hct
  have hdisj_DC : Disjoint DoublePred C_pairs := by
    rw [Finset.disjoint_left]
    intro k' hkD hkC
    rcases (Finset.mem_filter.mp hkD).2 with ⟨v, hvExc, hLf, hLt⟩
    have hv_notU : v ∉ Uset L q₀ := hexc_notU₀ v hvExc
    rcases (Finset.mem_filter.mp hkC).2 with hcf | hct
    · rcases hC.2.1 _ hcf with ⟨y, hyC, hDy⟩
      have hLy := h.sub _ y hDy
      rw [hLf] at hLy
      injection hLy with hvy
      subst hvy
      exact hv_notU (hCU₀ hyC)
    · rcases hC.2.1 _ hct with ⟨y, hyC, hDy⟩
      have hLy := h.sub _ y hDy
      rw [hLt] at hLy
      injection hLy with hvy
      subst hvy
      exact hv_notU (hCU₀ hyC)
  have h2N3 : 2 * (Exc_verts L).card + 3 ≤ (P_pairs L).card := by
    have hdisj_OD_C : Disjoint (OwnExc ∪ DoublePred) C_pairs := by
      rw [Finset.disjoint_left]
      intro k hk hkC
      rcases Finset.mem_union.mp hk with hkO | hkD
      · exact Finset.disjoint_left.mp hdisj_OC hkO hkC
      · exact Finset.disjoint_left.mp hdisj_DC hkD hkC
    have hsubP : (OwnExc ∪ DoublePred) ∪ C_pairs ⊆ P_pairs L := by
      intro k hk
      rcases Finset.mem_union.mp hk with hOD | hkC
      · rcases Finset.mem_union.mp hOD with hkO | hkD
        · exact (Finset.mem_filter.mp hkO).1
        · exact (Finset.mem_filter.mp hkD).1
      · exact (Finset.mem_filter.mp hkC).1
    have hc := Finset.card_le_card hsubP
    rw [Finset.card_union_of_disjoint hdisj_OD_C, Finset.card_union_of_disjoint hdisj_OD] at hc
    omega
  refine ⟨hP3, h2N3, ?_⟩
  intro hP_eq3
  have hU₀_sub : Uset L q₀ ⊆ insert none
      ((P_pairs L).image (fun k => (some (k, !(q₀ k)) : PairedLabel p))) := by
    intro v hvU
    cases v with
    | none => exact Finset.mem_insert_self _ _
    | some kb =>
      rcases kb with ⟨k, b⟩
      apply Finset.mem_insert_of_mem
      have hk_notSA : ¬ isSetAside L k := fun hsa =>
        SA_verts_notMem_Uset L q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩) hvU
      have hqk : q₀ k = !b := (some_mem_Rset_iff q₀ k b).mp (Finset.mem_filter.mp hvU).1
      have hb_eq : b = !(q₀ k) := by rw [hqk]; simp
      subst hb_eq
      have hkP : k ∈ P_pairs L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_notSA⟩
      exact Finset.mem_image_of_mem (fun x => (some (x, !(q₀ x)) : PairedLabel p)) hkP
  have hU₀_le4 : (Uset L q₀).card ≤ 4 := by
    have hc1 := Finset.card_le_card hU₀_sub
    have hc2 := Finset.card_insert_le (none : PairedLabel p)
      ((P_pairs L).image (fun k => (some (k, !(q₀ k)) : PairedLabel p)))
    have hc3 : ((P_pairs L).image (fun k => (some (k, !(q₀ k)) : PairedLabel p))).card ≤
        (P_pairs L).card := Finset.card_image_le
    omega
  have hC_le_U₀ : C.card ≤ (Uset L q₀).card := Finset.card_le_card hCU₀
  have heQ₀ : eCount D (Qset q₀) = 3 := by omega
  let Q₀_P : Finset (PairedLabel p) :=
    (P_pairs L).image (fun k => (some (k, q₀ k) : PairedLabel p))
  have hQ₀_P_card : Q₀_P.card = 3 := by
    rw [Finset.card_image_of_injective (P_pairs L) (fun k₁ k₂ h => by
      injection h with h'; exact congrArg Prod.fst h'), hP_eq3]
  let E_Q₀ := (Qset q₀).filter
    (fun u => match D u with | some w => w ∈ Qset q₀ | none => false)
  have hE_sub_QP : E_Q₀ ⊆ Q₀_P := by
    intro u huE
    rcases Finset.mem_filter.mp huE with ⟨huQ, hm⟩
    cases u with
    | none => exact False.elim (none_notMem_Qset q₀ huQ)
    | some kb =>
      rcases kb with ⟨k, b⟩
      have hqk : q₀ k = b := (some_mem_Qset_iff q₀ k b).mp huQ
      subst hqk
      by_cases hsa : isSetAside L k
      · exfalso
        cases hd : D (some (k, q₀ k)) with
        | none => simp [hd] at hm
        | some w =>
          simp only [hd] at hm
          have hLw := h.sub _ w hd
          have hLsa := ((isSetAside_iff_mate L k (q₀ k)).mp hsa).1
          rw [hLsa] at hLw
          injection hLw with hw_eq
          subst hw_eq
          have hwR : (some (k, !(q₀ k)) : PairedLabel p) ∈ Rset q₀ :=
            (some_mem_Rset_iff q₀ k (!(q₀ k))).mpr (by simp)
          exact Finset.disjoint_left.mp (disjoint_Qset_Rset q₀) hm hwR
      · exact Finset.mem_image_of_mem (fun x => (some (x, q₀ x) : PairedLabel p))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩)
  have hE_eq_QP : E_Q₀ = Q₀_P := by
    refine Finset.eq_of_subset_of_card_le hE_sub_QP ?_
    have hc : E_Q₀.card = eCount D (Qset q₀) := rfl
    omega
  by_contra hH0
  have hH_empty : H_set L = ∅ := Finset.card_eq_zero.mp (by omega)
  have hQP_closed : IsDClosed D Q₀_P := by
    intro u huQP
    have huE : u ∈ E_Q₀ := by rw [hE_eq_QP]; exact huQP
    rcases Finset.mem_filter.mp huE with ⟨_, hm⟩
    rcases Finset.mem_image.mp huQP with ⟨k, hkP, rfl⟩
    cases hd : D (some (k, q₀ k)) with
    | none => simp [hd] at hm
    | some w =>
      simp only [hd] at hm
      have hLu : L (some (k, q₀ k)) = some w := h.sub _ w hd
      cases w with
      | none => exact False.elim (none_notMem_Qset q₀ hm)
      | some kbw =>
        rcases kbw with ⟨k_w, b_w⟩
        have hqkw : q₀ k_w = b_w := (some_mem_Qset_iff q₀ k_w b_w).mp hm
        subst hqkw
        by_cases hsa_w : isSetAside L k_w
        · exfalso
          have huP : (some (k, q₀ k) : PairedLabel p) ∈ P_verts L :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkP).2⟩
          have hwSA : (some (k_w, q₀ k_w) : PairedLabel p) ∈ SA_verts L :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_w⟩
          have huH : (some (k, q₀ k) : PairedLabel p) ∈ H_set L :=
            Finset.mem_filter.mpr ⟨huP, _, hwSA, hLu⟩
          rw [hH_empty] at huH
          cases huH
        · exact ⟨_, Finset.mem_image_of_mem (fun x => (some (x, q₀ x) : PairedLabel p))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa_w⟩), rfl⟩
  have hQP_ne : Q₀_P.Nonempty := Finset.card_pos.mp (by omega)
  let S_cl := Q₀_P.powerset.filter (fun C' => C'.Nonempty ∧ IsDClosed D C')
  have hQP_in : Q₀_P ∈ S_cl :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hx => hx), hQP_ne, hQP_closed⟩
  rcases Finset.exists_min_image S_cl Finset.card ⟨Q₀_P, hQP_in⟩ with ⟨C', hC'S, hC'min⟩
  rcases Finset.mem_filter.mp hC'S with ⟨hC'sub_pow, hC'ne, hC'cl⟩
  have hC'sub : C' ⊆ Q₀_P := Finset.mem_powerset.mp hC'sub_pow
  have hC'_cyc : IsDCycle D C' := by
    refine ⟨hC'ne, hC'cl, fun C'' hC''ne hC''sub hC''cl => ?_⟩
    have hC''S : C'' ∈ S_cl :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun _ hx => hC'sub (hC''sub hx)), hC''ne, hC''cl⟩
    exact Finset.eq_of_subset_of_card_le hC''sub (hC'min C'' hC''S)
  have hC'_le3 : C'.card ≤ 3 := by
    have hc := Finset.card_le_card hC'sub
    omega
  rcases isDCycle_structure h hC'_cyc with ⟨k, hC'_pair⟩ | hC'4
  · have hnotQ : (some (k, !(q₀ k)) : PairedLabel p) ∉ Qset q₀ := by
      intro hQ
      have hR : (some (k, !(q₀ k)) : PairedLabel p) ∈ Rset q₀ :=
        (some_mem_Rset_iff q₀ k (!(q₀ k))).mpr (by simp)
      exact Finset.disjoint_left.mp (disjoint_Qset_Rset q₀) hQ hR
    have hinC' : (some (k, !(q₀ k)) : PairedLabel p) ∈ C' := by
      rw [hC'_pair]; cases q₀ k <;> simp
    rcases Finset.mem_image.mp (hC'sub hinC') with ⟨k', _, heq⟩
    have hinQ : (some (k', q₀ k') : PairedLabel p) ∈ Qset q₀ :=
      (some_mem_Qset_iff q₀ k' (q₀ k')).mpr rfl
    rw [heq] at hinQ
    exact hnotQ hinQ
  · omega

private theorem case2_master_bound {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) {q₀ : Fin p → Bool} (hPhi₀ : Phi L D q₀ = 0) :
    3 ≤ (P_pairs L).card ∧
      2 * (Exc_verts L).card + 3 ≤ (P_pairs L).card ∧
      ((P_pairs L).card = 3 → 1 ≤ (H_set L).card) ∧
      (2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card +
        (Cross_set L D).card - (Exc_verts L).card) * 2 ^ p ≤
        8 * (∑ q : Fin p → Bool, Phi L D q) := by
  rcases case2_zero_props h hPhi₀ with ⟨hP3, h2N3, hP3H⟩
  refine ⟨hP3, h2N3, hP3H, ?_⟩
  let T : ℤ := ((2 ^ p : ℕ) : ℤ)
  have hsum_P := sum_le_sum_int (P_verts L) (fun v hv => pointwise_P_vert_bound h hv)
  rw [← sum_mul_int, ← mul_sum_int] at hsum_P
  have h_arrow := arrow_count_P_verts L
  have h_ab := sum_aP_eq_sum_bP L
  have h_cardP := card_P_verts L
  have h_bor_sum : ∑ v ∈ P_verts L, (if isBorrowVert L D v then (1 : ℤ) else 0) =
      ((Borrow_verts L D).card : ℤ) := by
    unfold Borrow_verts
    rw [← sum_ite_one_zero (P_verts L) (isBorrowVert L D), natCast_sum_int]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  have h_zl_sum : ∑ v ∈ P_verts L, (if isZLossVert L D v then (2 : ℤ) else 0) =
      2 * ((ZLoss_verts L D).card : ℤ) := by
    unfold ZLoss_verts
    rw [← sum_ite_one_zero (P_verts L) (isZLossVert L D), natCast_sum_int, mul_sum_int]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  have h_exc_sum : ∑ v ∈ P_verts L, (if isExcVert L v then (1 : ℤ) else 0) =
      ((Exc_verts L).card : ℤ) := by
    unfold Exc_verts
    rw [← sum_ite_one_zero (P_verts L) (isExcVert L), natCast_sum_int]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  have h_lhs_P : (∑ v ∈ P_verts L,
      ((2 - (dP L v : ℤ) - (aP L v : ℤ) + (bP L v : ℤ))
        - (if isBorrowVert L D v then 1 else 0)
        - (if isZLossVert L D v then 2 else 0)
        - (if isExcVert L v then 1 else 0))) =
      ((2 * (P_pairs L).card + dP L none + (H_set L).card + (J_set L).card : ℕ) : ℤ)
        - ((Borrow_verts L D).card : ℤ) - 2 * ((ZLoss_verts L D).card : ℤ)
        - ((Exc_verts L).card : ℤ) := by
    rw [sum_sub_int, sum_sub_int, sum_sub_int, h_bor_sum, h_zl_sum, h_exc_sum]
    have hmain : ∑ v ∈ P_verts L, (2 - (dP L v : ℤ) - (aP L v : ℤ) + (bP L v : ℤ)) =
        ((2 * (P_pairs L).card + dP L none + (H_set L).card + (J_set L).card : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, sum_sub_int, sum_sub_int]
      have h2c : ∑ _v ∈ P_verts L, (2 : ℤ) = 2 * ((P_verts L).card : ℤ) := by
        have hc : ∑ _v ∈ P_verts L, (2 : ℕ) = (P_verts L).card * 2 :=
          Finset.sum_const_nat (fun _ _ => rfl)
        have hci : ((∑ _v ∈ P_verts L, (2 : ℕ) : ℕ) : ℤ) = (((P_verts L).card * 2 : ℕ) : ℤ) :=
          congrArg Nat.cast hc
        rw [natCast_sum_int] at hci
        simpa [Nat.cast_mul, mul_comm] using hci
      rw [h2c, ← natCast_sum_int, ← natCast_sum_int, ← natCast_sum_int, h_ab]
      omega
    rw [hmain]
  rw [h_lhs_P] at hsum_P
  have h_z := Nat.cast_le (α := ℤ).mpr (z_loss_covered h)
  have h_sa := Nat.cast_le (α := ℤ).mpr (sa_arrows_bound L D)
  rcases extra_sets_bound h with ⟨hBor_le, h_ex_nat⟩
  have h_ex := Nat.cast_le (α := ℤ).mpr h_ex_nat
  have hPhi_sum : (∑ q : Fin p → Bool, Phi L D q) =
      (∑ q : Fin p → Bool, gVal L D q none) +
        (∑ v ∈ P_verts L, ∑ q : Fin p → Bool, gVal L D q v) +
        (∑ w ∈ SA_verts L, ∑ q : Fin p → Bool, gVal L D q w) +
        (∑ u : PairedLabel p, ∑ q : Fin p → Bool, extraVal L D q u) := by
    have huniv_part : (Finset.univ : Finset (PairedLabel p)) =
        insert none (P_verts L ∪ SA_verts L) := by
      ext v
      cases v with
      | none => simp
      | some kb =>
        rcases kb with ⟨k, b⟩
        by_cases hsa : isSetAside L k <;> simp [P_verts, SA_verts, hsa]
    have hnone_not : (none : PairedLabel p) ∉ P_verts L ∪ SA_verts L := by
      simp [P_verts, SA_verts]
    have hdisj_PSA : Disjoint (P_verts L) (SA_verts L) := by
      rw [Finset.disjoint_left]
      intro v hvP hvSA
      cases v with
      | none => simp [P_verts] at hvP
      | some kb => exact (Finset.mem_filter.mp hvP).2 (Finset.mem_filter.mp hvSA).2
    have hdecomp_q : ∀ q ∈ (Finset.univ : Finset (Fin p → Bool)),
        Phi L D q = (gVal L D q none + (∑ v ∈ P_verts L, gVal L D q v) +
          (∑ w ∈ SA_verts L, gVal L D q w)) + (∑ u : PairedLabel p, extraVal L D q u) := by
      intro q _
      rw [Phi_eq_decomp h q]
      have hg : (∑ v : PairedLabel p, gVal L D q v) =
          gVal L D q none + (∑ v ∈ P_verts L, gVal L D q v) +
            (∑ w ∈ SA_verts L, gVal L D q w) := by
        change ∑ v ∈ (Finset.univ : Finset (PairedLabel p)), gVal L D q v = _
        rw [huniv_part, Finset.sum_insert hnone_not, Finset.sum_union hdisj_PSA]
        omega
      rw [hg]
    rw [Finset.sum_congr rfl hdecomp_q, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_comm (t := P_verts L),
      Finset.sum_comm (t := SA_verts L),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin p → Bool)))]
  have hBor_mul : ((Borrow_verts L D).card : ℤ) * T ≤ ((Cross_set L D).card : ℤ) * T :=
    int_mul_natCast_le (2 ^ p) (Nat.cast_le.mpr hBor_le)
  rw [← natCast_sum_int] at hsum_P
  push_cast [T] at h_z h_sa h_ex hsum_P hBor_mul ⊢
  refine Nat.cast_le (α := ℤ).mp ?_
  have hPhi_int : ((8 * ∑ q : Fin p → Bool, Phi L D q : ℕ) : ℤ) =
      (8 : ℤ) * ((∑ q : Fin p → Bool, gVal L D q none : ℕ) : ℤ) +
        (8 : ℤ) * ((∑ v ∈ P_verts L, ∑ q : Fin p → Bool, gVal L D q v : ℕ) : ℤ) +
        (8 : ℤ) * ((∑ w ∈ SA_verts L, ∑ q : Fin p → Bool, gVal L D q w : ℕ) : ℤ) +
        (8 : ℤ) * ((∑ u : PairedLabel p, ∑ q : Fin p → Bool, extraVal L D q u : ℕ) : ℤ) := by
    rw [hPhi_sum]
    push_cast
    linarith
  have hN_le : (Exc_verts L).card ≤
      2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card + (Cross_set L D).card := by
    omega
  have hlhs_int : (((2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card +
      (Cross_set L D).card - (Exc_verts L).card) * 2 ^ p : ℕ) : ℤ) =
      (2 * ((P_pairs L).card : ℤ) + 3 * ((H_set L).card : ℤ) +
        5 * ((J_set L).card : ℤ) + ((Cross_set L D).card : ℤ) -
        ((Exc_verts L).card : ℤ)) * (2 ^ p : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hN_le]
    push_cast
    linarith
  rw [hlhs_int, hPhi_int]
  linarith

/-- **Lemma 3.1 (`\label{comb}`), weak form:** `∑_q Φ(q) ≥ 2^p`. -/
theorem lemma_comb {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) :
    2 ^ p ≤ ∑ q : Fin p → Bool, Phi L D q := by
  by_cases hzero : ∃ q₀ : Fin p → Bool, Phi L D q₀ = 0
  · rcases hzero with ⟨q₀, hPhi₀⟩
    rcases case2_master_bound h hPhi₀ with ⟨hP3, h2N3, hP3H, hmaster⟩
    have hcoeff : 8 ≤ 2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card +
        (Cross_set L D).card - (Exc_verts L).card := by
      by_cases hP_eq : (P_pairs L).card = 3
      · have hH1 := hP3H hP_eq
        omega
      · omega
    have h8 : 8 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, Phi L D q) :=
      le_trans (Nat.mul_le_mul_right (2 ^ p) hcoeff) hmaster
    omega
  · have hpos : ∀ q : Fin p → Bool, 1 ≤ Phi L D q := by
      intro q
      by_contra hlt
      exact hzero ⟨q, by omega⟩
    have hle := sum_le_sum_nat (Finset.univ : Finset (Fin p → Bool)) (fun q _ => hpos q)
    rw [← Finset.card_eq_sum_ones, card_univ_q] at hle
    exact hle

/-- **Lemma 3.1 (`\label{comb}`), strict form:** if `L(i)` is undefined for some paired index `i`,
then `∑_q Φ(q) > 2^p`. -/
theorem lemma_comb_strict {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) (k : Fin p) (b : Bool) (hL : L (some (k, b)) = none) :
    2 ^ p < ∑ q : Fin p → Bool, Phi L D q := by
  by_cases hzero : ∃ q₀ : Fin p → Bool, Phi L D q₀ = 0
  · rcases hzero with ⟨q₀, hPhi₀⟩
    rcases case2_master_bound h hPhi₀ with ⟨hP3, h2N3, _, hmaster⟩
    have hnotSA : ¬ isSetAside L k := by
      intro hsa
      have hLb := ((isSetAside_iff_mate L k b).mp hsa).1
      rw [hL] at hLb
      cases hLb
    have hiJ : (some (k, b) : PairedLabel p) ∈ J_set L :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotSA⟩, hL⟩
    have hJ1 : 1 ≤ (J_set L).card := Finset.card_pos.mpr ⟨_, hiJ⟩
    have hcoeff : 9 ≤ 2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card +
        (Cross_set L D).card - (Exc_verts L).card := by
      omega
    have h9 : 9 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, Phi L D q) :=
      le_trans (Nat.mul_le_mul_right (2 ^ p) hcoeff) hmaster
    have hpow := one_le_two_pow p
    omega
  · have hpos : ∀ q : Fin p → Bool, 1 ≤ Phi L D q := by
      intro q
      by_contra hlt
      exact hzero ⟨q, by omega⟩
    have hF_le : ({k} : Finset (Fin p)).card ≤ 2 := by rw [Finset.card_singleton]; omega
    rcases exists_acyclic_extension h {k} hF_le (fun _ => b) with ⟨q₁, hq₁F, hq₁U⟩
    have hq₁k : q₁ k = b := hq₁F k (Finset.mem_singleton_self k)
    have hiQ : (some (k, b) : PairedLabel p) ∈ Qset q₁ :=
      (some_mem_Qset_iff q₁ k b).mpr hq₁k
    have hex1 : 1 ≤ ∑ u : PairedLabel p, extraVal L D q₁ u := by
      have hsub := sum_le_sum_of_subset_nat
        (Finset.subset_univ ({(some (k, b) : PairedLabel p)} : Finset (PairedLabel p)))
        (extraVal L D q₁)
      rw [Finset.sum_singleton] at hsub
      have hev : extraVal L D q₁ (some (k, b)) = 1 := by
        unfold extraVal
        exact if_pos ⟨hiQ, Or.inl hL⟩
      omega
    have hg1 : 1 ≤ ∑ v : PairedLabel p, gVal L D q₁ v := by
      have h2 := sum_gSecond_eq L D q₁
      have hle : ∑ v : PairedLabel p, gSecond L D q₁ v ≤
          ∑ v : PairedLabel p, gVal L D q₁ v :=
        sum_le_sum_nat Finset.univ (fun v _ => by dsimp [gVal]; omega)
      omega
    have hPhi2 : 2 ≤ Phi L D q₁ := by
      rw [Phi_eq_decomp h q₁]
      omega
    have hlt := sum_lt_sum_nat (Finset.univ : Finset (Fin p → Bool))
      (fun q _ => hpos q) ⟨q₁, Finset.mem_univ q₁, by omega⟩
    rw [← Finset.card_eq_sum_ones, card_univ_q] at hlt
    exact hlt

/-- **Lemma 15.1 (`\label{M-cross}`):** if `i, j` belong to distinct pairs, `D(i)` is undefined,
and `L(i) = some j`, then `∑_q Φ(q) > 2^p`. -/
theorem lemma_M_cross {p : ℕ} {L D : PairedLabel p → Option (PairedLabel p)}
    (h : ValidPartialMaps L D) {k₁ k₂ : Fin p} (hk : k₁ ≠ k₂) (b₁ b₂ : Bool)
    (hD : D (some (k₁, b₁)) = none) (hL : L (some (k₁, b₁)) = some (some (k₂, b₂))) :
    2 ^ p < ∑ q : Fin p → Bool, Phi L D q := by
  by_cases hzero : ∃ q₀ : Fin p → Bool, Phi L D q₀ = 0
  · rcases hzero with ⟨q₀, hPhi₀⟩
    rcases case2_master_bound h hPhi₀ with ⟨hP3, h2N3, hP3H, hmaster⟩
    have hnotSA1 : ¬ isSetAside L k₁ := by
      intro hsa1
      have hL1 := ((isSetAside_iff_mate L k₁ b₁).mp hsa1).1
      rw [hL] at hL1
      injection hL1 with h1
      injection h1 with h2
      exact hk (congrArg Prod.fst h2).symm
    have hiP : (some (k₁, b₁) : PairedLabel p) ∈ P_verts L :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotSA1⟩
    have hH_or_Cr : 1 ≤ (H_set L).card + (Cross_set L D).card := by
      by_cases hsa2 : isSetAside L k₂
      · have hjSA : (some (k₂, b₂) : PairedLabel p) ∈ SA_verts L :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa2⟩
        have hiH : (some (k₁, b₁) : PairedLabel p) ∈ H_set L :=
          Finset.mem_filter.mpr ⟨hiP, _, hjSA, hL⟩
        have h1 : 1 ≤ (H_set L).card := Finset.card_pos.mpr ⟨_, hiH⟩
        omega
      · have hjP : (some (k₂, b₂) : PairedLabel p) ∈ P_verts L :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa2⟩
        have hne_mate : (some (k₂, b₂) : PairedLabel p) ≠ mate (some (k₁, b₁)) := by
          dsimp [mate]
          intro heq
          injection heq with heq'
          exact hk (congrArg Prod.fst heq').symm
        have hiCr : (some (k₁, b₁) : PairedLabel p) ∈ Cross_set L D :=
          Finset.mem_filter.mpr ⟨hiP, hD, _, hjP, hne_mate, hL⟩
        have h1 : 1 ≤ (Cross_set L D).card := Finset.card_pos.mpr ⟨_, hiCr⟩
        omega
    have hcoeff : 9 ≤ 2 * (P_pairs L).card + 3 * (H_set L).card + 5 * (J_set L).card +
        (Cross_set L D).card - (Exc_verts L).card := by
      by_cases hP_eq : (P_pairs L).card = 3
      · have hH1 := hP3H hP_eq
        omega
      · omega
    have h9 : 9 * 2 ^ p ≤ 8 * (∑ q : Fin p → Bool, Phi L D q) :=
      le_trans (Nat.mul_le_mul_right (2 ^ p) hcoeff) hmaster
    have hpow := one_le_two_pow p
    omega
  · have hpos : ∀ q : Fin p → Bool, 1 ≤ Phi L D q := by
      intro q
      by_contra hlt
      exact hzero ⟨q, by omega⟩
    let q_fix : Fin p → Bool := fun j => if j = k₁ then b₁ else b₂
    rcases exists_acyclic_extension h {k₁, k₂} Finset.card_le_two q_fix with ⟨q₁, hq₁F, hq₁U⟩
    have hq₁1 : q₁ k₁ = b₁ := by
      have hm := hq₁F k₁ (by simp)
      simp [q_fix] at hm
      exact hm
    have hq₁2 : q₁ k₂ = b₂ := by
      have hm := hq₁F k₂ (by simp)
      simp [q_fix, hk.symm] at hm
      exact hm
    have hiQ : (some (k₁, b₁) : PairedLabel p) ∈ Qset q₁ :=
      (some_mem_Qset_iff q₁ k₁ b₁).mpr hq₁1
    have hjQ : (some (k₂, b₂) : PairedLabel p) ∈ Qset q₁ :=
      (some_mem_Qset_iff q₁ k₂ b₂).mpr hq₁2
    have hex1 : 1 ≤ ∑ u : PairedLabel p, extraVal L D q₁ u := by
      have hsub := sum_le_sum_of_subset_nat
        (Finset.subset_univ ({(some (k₁, b₁) : PairedLabel p)} : Finset (PairedLabel p)))
        (extraVal L D q₁)
      rw [Finset.sum_singleton] at hsub
      have hev : extraVal L D q₁ (some (k₁, b₁)) = 1 := by
        unfold extraVal
        exact if_pos ⟨hiQ, Or.inr ⟨some (k₂, b₂), hjQ, hL, hD⟩⟩
      omega
    have hg1 : 1 ≤ ∑ v : PairedLabel p, gVal L D q₁ v := by
      have h2 := sum_gSecond_eq L D q₁
      have hle : ∑ v : PairedLabel p, gSecond L D q₁ v ≤
          ∑ v : PairedLabel p, gVal L D q₁ v :=
        sum_le_sum_nat Finset.univ (fun v _ => by dsimp [gVal]; omega)
      omega
    have hPhi2 : 2 ≤ Phi L D q₁ := by
      rw [Phi_eq_decomp h q₁]
      omega
    have hlt := sum_lt_sum_nat (Finset.univ : Finset (Fin p → Bool))
      (fun q _ => hpos q) ⟨q₁, Finset.mem_univ q₁, by omega⟩
    rw [← Finset.card_eq_sum_ones, card_univ_q] at hlt
    exact hlt

end PairAveraging

section TutteBerge

/-- A matching in a simple graph `G` as a finset of pairwise disjoint edges `Sym2 V`. -/
def IsGraphMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂)

/-- Maximum matching cardinality `ν(G)` in a finite simple graph `G`. -/
noncomputable def maxMatchingCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = k}

private theorem card_covered_of_isGraphMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsGraphMatching G M) :
    (M.biUnion Sym2.toFinset).card = 2 * M.card := by
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Sym2.mem_toFinset] at hv1 hv2
    exact hM.2 e₁ he₁ e₂ he₂ hne v hv1 hv2
  rw [Finset.card_biUnion hdisj]
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
  rw [Finset.sum_congr rfl h2, Finset.sum_const_nat (fun _ _ => rfl)]
  omega

private theorem two_mul_card_le_of_isGraphMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsGraphMatching G M) :
    2 * M.card ≤ Fintype.card V := by
  rw [← card_covered_of_isGraphMatching hM, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

private theorem matching_cards_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  have h2 := two_mul_card_le_of_isGraphMatching hM
  omega

/-- Every matching has size bounded by `maxMatchingCard G`, and some matching attains it. -/
theorem exists_maxMatching {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = maxMatchingCard G := by
  have hne : ({k : ℕ | ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = k}).Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, Finset.card_empty⟩
  exact Nat.sSup_mem hne (matching_cards_bddAbove G)

theorem card_le_maxMatchingCard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsGraphMatching G M) :
    M.card ≤ maxMatchingCard G :=
  le_csSup (matching_cards_bddAbove G) ⟨M, hM, rfl⟩

/-! ### Connected components of `G - S` as `Finset V` -/

private noncomputable def compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce {v : V | v ∉ S}).ConnectedComponent) : Finset V :=
  Finset.univ.filter (fun v => ∃ hv : v ∉ S, (⟨v, hv⟩ : {u : V | u ∉ S}) ∈ C.supp)

private noncomputable def vertComp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∉ S) : Finset V :=
  compVerts G S ((G.induce {u : V | u ∉ S}).connectedComponentMk ⟨v, hv⟩)

private noncomputable def comps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (Finset.univ \ S).attach.image
    (fun x => vertComp G S x.1 (Finset.mem_sdiff.mp x.2).2)

private noncomputable def oddComps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (comps G S).filter (fun B => Odd B.card)

private theorem mem_compVerts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V}
    {C : (G.induce {v : V | v ∉ S}).ConnectedComponent} {v : V} :
    v ∈ compVerts G S C ↔ ∃ hv : v ∉ S, (⟨v, hv⟩ : {u : V | u ∉ S}) ∈ C.supp := by
  simp [compVerts]

private theorem mem_vertComp_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∉ S) {v : V} :
    v ∈ vertComp G S u hu ↔
      ∃ hv : v ∉ S, (G.induce {w : V | w ∉ S}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [vertComp, mem_compVerts_iff]
  constructor
  · rintro ⟨hv, hmem⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hmem
    exact ⟨hv, hmem.symm⟩
  · rintro ⟨hv, hreach⟩
    refine ⟨hv, ?_⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact hreach.symm

private theorem mem_comps_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B : Finset V} :
    B ∈ comps G S ↔
      ∃ C : (G.induce {v : V | v ∉ S}).ConnectedComponent, compVerts G S C = B := by
  simp only [comps, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(G.induce {u : V | u ∉ S}).connectedComponentMk ⟨v, (Finset.mem_sdiff.mp hv).2⟩, rfl⟩
  · rintro ⟨C, rfl⟩
    refine C.ind (fun x => ?_)
    exact ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩, rfl⟩

private theorem compVerts_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce {v : V | v ∉ S}).ConnectedComponent) :
    (compVerts G S C).Nonempty := by
  rcases C.nonempty_supp with ⟨x, hx⟩
  exact ⟨x.1, mem_compVerts_iff.mpr ⟨x.2, hx⟩⟩

private theorem compVerts_injective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    Function.Injective (compVerts G S) := by
  intro C₁ C₂ h_eq
  rcases C₁.nonempty_supp with ⟨x, hx1⟩
  have hx_mem : x.1 ∈ compVerts G S C₂ := by
    rw [← h_eq]
    exact mem_compVerts_iff.mpr ⟨x.2, hx1⟩
  rcases mem_compVerts_iff.mp hx_mem with ⟨_, hx2⟩
  exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hx1 hx2

private theorem natCard_supp_eq_card_compVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (C : (G.induce {v : V | v ∉ S}).ConnectedComponent) :
    Nat.card C.supp = (compVerts G S C).card := by
  let e : C.supp ≃ ↥(compVerts G S C) :=
    { toFun := fun x => ⟨x.1.1, mem_compVerts_iff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, (mem_compVerts_iff.mp y.2).choose⟩, (mem_compVerts_iff.mp y.2).choose_spec⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem natCard_connectedComponent_eq_card_comps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    Nat.card (G.induce {v : V | v ∉ S}).ConnectedComponent = (comps G S).card := by
  let e : (G.induce {v : V | v ∉ S}).ConnectedComponent ≃ ↥(comps G S) :=
    { toFun := fun C => ⟨compVerts G S C, mem_comps_iff.mpr ⟨C, rfl⟩⟩
      invFun := fun B => (mem_comps_iff.mp B.2).choose
      left_inv := fun C =>
        compVerts_injective G S (mem_comps_iff.mp (⟨compVerts G S C, mem_comps_iff.mpr ⟨C, rfl⟩⟩ : ↥(comps G S)).2).choose_spec
      right_inv := fun B => Subtype.ext (mem_comps_iff.mp B.2).choose_spec }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem comp_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B : Finset V} (hB : B ∈ comps G S) :
    B.Nonempty := by
  rcases mem_comps_iff.mp hB with ⟨C, rfl⟩
  exact compVerts_nonempty G S C

private theorem comp_notMem_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B : Finset V} (hB : B ∈ comps G S)
    {v : V} (hv : v ∈ B) : v ∉ S := by
  rcases mem_comps_iff.mp hB with ⟨C, rfl⟩
  exact (mem_compVerts_iff.mp hv).choose

private theorem comp_eq_vertComp_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B : Finset V} (hB : B ∈ comps G S)
    {v : V} (hv : v ∈ B) :
    B = vertComp G S v (comp_notMem_S hB hv) := by
  rcases mem_comps_iff.mp hB with ⟨C, rfl⟩
  rcases mem_compVerts_iff.mp hv with ⟨hvS, hsupp⟩
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hsupp
  dsimp [vertComp]
  rw [hsupp]

private theorem comp_closed_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B : Finset V} (hB : B ∈ comps G S)
    {x y : V} (hx : x ∈ B) (hyS : y ∉ S) (hadj : G.Adj x y) : y ∈ B := by
  rw [comp_eq_vertComp_of_mem hB hx]
  refine (mem_vertComp_iff (comp_notMem_S hB hx)).mpr ⟨hyS, ?_⟩
  exact SimpleGraph.Adj.reachable hadj

private theorem comps_eq_of_common_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {B₁ B₂ : Finset V}
    (h1 : B₁ ∈ comps G S) (h2 : B₂ ∈ comps G S) {v : V} (hv1 : v ∈ B₁) (hv2 : v ∈ B₂) :
    B₁ = B₂ := by
  rw [comp_eq_vertComp_of_mem h1 hv1, comp_eq_vertComp_of_mem h2 hv2]

private theorem comps_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ((comps G S : Set (Finset V))).PairwiseDisjoint id := by
  intro B₁ h1 B₂ h2 hne
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hne (comps_eq_of_common_vertex h1 h2 hv1 hv2)

private theorem comps_biUnion_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (comps G S).biUnion id = Finset.univ \ S := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, hB, hvB⟩
    exact comp_notMem_S hB hvB
  · intro hvS
    refine ⟨vertComp G S v hvS, ?_, (mem_vertComp_iff hvS).mpr ⟨hvS, SimpleGraph.Reachable.refl _⟩⟩
    exact mem_comps_iff.mpr ⟨(G.induce {u : V | u ∉ S}).connectedComponentMk ⟨v, hvS⟩, rfl⟩

private theorem sum_card_comps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ∑ B ∈ comps G S, B.card = Fintype.card V - S.card := by
  have hbi := Finset.card_biUnion (comps_pairwiseDisjoint G S)
  rw [comps_biUnion_eq_compl] at hbi
  simp only [id_eq] at hbi
  rw [← hbi]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ] at hsdiff
  omega

private theorem reflTransGen_transfer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S₁ S₂ B : Finset V)
    (hB_sub2 : ∀ x ∈ B, x ∉ S₂)
    (hB_cl1 : ∀ x ∈ B, ∀ y, y ∉ S₁ → G.Adj x y → y ∈ B)
    {u : V} (huB : u ∈ B) (hu1 : u ∉ S₁) (hu2 : u ∉ S₂)
    {z : {w : V | w ∉ S₁}}
    (hreach : Relation.ReflTransGen (G.induce {w : V | w ∉ S₁}).Adj ⟨u, hu1⟩ z) :
    z.1 ∈ B ∧ ∃ hz2 : z.1 ∉ S₂,
      Relation.ReflTransGen (G.induce {w : V | w ∉ S₂}).Adj ⟨u, hu2⟩ ⟨z.1, hz2⟩ := by
  induction hreach with
  | refl => exact ⟨huB, hu2, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hbB, hb2, hr2⟩
    have hcB : c.1 ∈ B := hB_cl1 b.1 hbB c.1 c.2 hbc
    have hc2 : c.1 ∉ S₂ := hB_sub2 c.1 hcB
    exact ⟨hcB, hc2, Relation.ReflTransGen.tail hr2 hbc⟩

private theorem mem_comps_of_clopen {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S S' : Finset V} {B : Finset V} (hB : B ∈ comps G S)
    (h_disj : ∀ x ∈ B, x ∉ S')
    (h_cl : ∀ x ∈ B, ∀ y, y ∉ S' → G.Adj x y → y ∈ B) :
    B ∈ comps G S' := by
  rcases comp_nonempty hB with ⟨u, huB⟩
  have huS : u ∉ S := comp_notMem_S hB huB
  have huS' : u ∉ S' := h_disj u huB
  have heq : B = vertComp G S' u huS' := by
    ext w
    constructor
    · intro hwB
      have hw1 : w ∈ vertComp G S u huS := by
        rw [← comp_eq_vertComp_of_mem hB huB]; exact hwB
      rcases (mem_vertComp_iff huS).mp hw1 with ⟨hwS, hreach⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      rcases reflTransGen_transfer G S S' B h_disj
        (fun x hx y hy hadj => comp_closed_adj hB hx hy hadj) huB huS huS' hreach with
        ⟨_, hwS', hr'⟩
      exact (mem_vertComp_iff huS').mpr ⟨hwS', (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hr'⟩
    · intro hw'
      rcases (mem_vertComp_iff huS').mp hw' with ⟨hwS', hreach'⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach'
      rcases reflTransGen_transfer G S' S B (fun x hx => comp_notMem_S hB hx)
        h_cl huB huS' huS hreach' with ⟨hwB, _, _⟩
      exact hwB
  rw [heq]
  exact mem_comps_iff.mpr ⟨(G.induce {x : V | x ∉ S'}).connectedComponentMk ⟨u, huS'⟩, rfl⟩

private theorem comp_sub_or_disjoint_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S S' : Finset V} (hSS' : S ⊆ S')
    {B₀ : Finset V} (hB₀ : B₀ ∈ comps G S)
    {B' : Finset V} (hB' : B' ∈ comps G S') :
    B' ⊆ B₀ ∨ Disjoint B' B₀ := by
  by_cases hdisj : Disjoint B' B₀
  · exact Or.inr hdisj
  · left
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rcases Finset.nonempty_of_ne_empty hdisj with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huB', huB₀⟩
    have huS' : u ∉ S' := comp_notMem_S hB' huB'
    have huS : u ∉ S := comp_notMem_S hB₀ huB₀
    intro w hwB'
    have hw1 : w ∈ vertComp G S' u huS' := by
      rw [← comp_eq_vertComp_of_mem hB' huB']; exact hwB'
    rcases (mem_vertComp_iff huS').mp hw1 with ⟨hwS', hreach'⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach'
    rcases reflTransGen_transfer G S' S B₀ (fun x hx => comp_notMem_S hB₀ hx)
      (fun x hx y hyS' hadj => comp_closed_adj hB₀ hx (fun hyS => hyS' (hSS' hyS)) hadj)
      huB₀ huS' huS hreach' with ⟨hwB₀, _, _⟩
    exact hwB₀

/-! ### Tutte–Berge upper bound and matching combination helpers -/

private theorem matching_tutte_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V) {M : Finset (Sym2 V)} (hM : IsGraphMatching G M) :
    2 * M.card + (oddComps G S).card ≤ Fintype.card V + S.card := by
  let U_cov : Finset V := M.biUnion Sym2.toFinset
  have hU_card : U_cov.card = 2 * M.card := card_covered_of_isGraphMatching hM
  have h2M : 2 * M.card ≤ Fintype.card V := two_mul_card_le_of_isGraphMatching hM
  let O_unm := (oddComps G S).filter (fun B => ¬(B ⊆ U_cov))
  let O_cov := (oddComps G S).filter (fun B => B ⊆ U_cov)
  have hO_split : (oddComps G S).card = O_unm.card + O_cov.card := by
    have hdisj : Disjoint O_unm O_cov := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : O_unm ∪ O_cov = oddComps G S := by
      ext B
      simp only [O_unm, O_cov, Finset.mem_union, Finset.mem_filter]
      by_cases hsub : B ⊆ U_cov <;> simp [hsub]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hO_unm_le : O_unm.card ≤ Fintype.card V - 2 * M.card := by
    have hdisj_u : (O_unm : Set (Finset V)).PairwiseDisjoint (fun B => B \ U_cov) := by
      intro B₁ h1 B₂ h2 hne
      have hB1 : B₁ ∈ comps G S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have hB2 : B₂ ∈ comps G S := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      have hd := comps_pairwiseDisjoint G S hB1 hB2 hne
      dsimp only [Function.onFun, id] at hd ⊢
      rw [Finset.disjoint_left] at hd ⊢
      intro v hv1 hv2
      exact hd (Finset.mem_sdiff.mp hv1).1 (Finset.mem_sdiff.mp hv2).1
    have h1_le : ∑ _B ∈ O_unm, 1 ≤ ∑ B ∈ O_unm, (B \ U_cov).card := by
      refine sum_le_sum_nat O_unm (fun B hB => ?_)
      have hnsub : ¬(B ⊆ U_cov) := (Finset.mem_filter.mp hB).2
      have hne : (B \ U_cov).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hnsub
        intro x hx
        by_contra hxU
        have hmem : x ∈ B \ U_cov := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
        rw [hemp] at hmem
        cases hmem
      exact Finset.card_pos.mpr hne
    rw [← Finset.card_eq_sum_ones, ← Finset.card_biUnion hdisj_u] at h1_le
    have hsub_compl : O_unm.biUnion (fun B => B \ U_cov) ⊆ Finset.univ \ U_cov := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨B, _, hvB⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hvB).2⟩
    have hc_compl : (Finset.univ \ U_cov).card = Fintype.card V - 2 * M.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U_cov)
      rw [Finset.card_univ, hU_card] at hs
      omega
    exact le_trans h1_le (hc_compl ▸ Finset.card_le_card hsub_compl)
  let M_cross := M.filter (fun e => ¬ Disjoint e.toFinset S)
  have hdisj_M : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Sym2.mem_toFinset] at hv1 hv2
    exact hM.2 e₁ he₁ e₂ he₂ hne v hv1 hv2
  have hO_cov_le : O_cov.card ≤ S.card := by
    have hB_hit : ∀ B ∈ O_cov, 1 ≤ ∑ e ∈ M_cross, (e.toFinset ∩ B).card := by
      intro B hB_oc
      rcases Finset.mem_filter.mp hB_oc with ⟨hB_odd_mem, hB_subU⟩
      rcases Finset.mem_filter.mp hB_odd_mem with ⟨hB_comp, hB_odd⟩
      have hB_bi : B = M.biUnion (fun e => e.toFinset ∩ B) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hvB
          rcases Finset.mem_biUnion.mp (hB_subU hvB) with ⟨e, heM, hve⟩
          exact ⟨e, heM, hve, hvB⟩
        · rintro ⟨_, _, _, hvB⟩
          exact hvB
      have hdisj_eB : (M : Set (Sym2 V)).PairwiseDisjoint (fun e => e.toFinset ∩ B) := by
        intro e₁ he₁ e₂ he₂ hne
        have hd := hdisj_M he₁ he₂ hne
        dsimp only [Function.onFun] at hd ⊢
        rw [Finset.disjoint_left] at hd ⊢
        intro v hv1 hv2
        exact hd (Finset.mem_inter.mp hv1).1 (Finset.mem_inter.mp hv2).1
      have hB_sum : B.card = ∑ e ∈ M, (e.toFinset ∩ B).card := by
        conv_lhs => rw [hB_bi]
        exact Finset.card_biUnion hdisj_eB
      have hmod := card_filter_odd_mod_two M (fun e => (e.toFinset ∩ B).card)
      rw [← hB_sum, Nat.odd_iff.mp hB_odd] at hmod
      have hflt_ne : (M.filter (fun e => Odd (e.toFinset ∩ B).card)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hflt_ne with ⟨e₀, he₀_flt⟩
      rcases Finset.mem_filter.mp he₀_flt with ⟨he₀M, he₀_odd⟩
      have he₀_card2 : e₀.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag e₀ (G.not_isDiag_of_mem_edgeSet (hM.1 e₀ he₀M))
      have he₀_le2 : (e₀.toFinset ∩ B).card ≤ 2 :=
        he₀_card2 ▸ Finset.card_le_card Finset.inter_subset_left
      have he₀_eq1 : (e₀.toFinset ∩ B).card = 1 := by
        rw [Nat.odd_iff] at he₀_odd
        omega
      have he₀_cross : e₀ ∈ M_cross := by
        refine Finset.mem_filter.mpr ⟨he₀M, ?_⟩
        intro hdisj_eS
        have hedge := hM.1 e₀ he₀M
        revert hedge he₀_eq1 hdisj_eS
        refine Sym2.ind (fun u w => ?_) e₀
        intro heq1 hdisj_eS hedge
        have hadj : G.Adj u w := (G.mem_edgeSet).mp hedge
        have huS : u ∉ S :=
          Finset.disjoint_left.mp hdisj_eS (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl)))
        have hwS : w ∉ S :=
          Finset.disjoint_left.mp hdisj_eS (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
        rcases Finset.card_eq_one.mp heq1 with ⟨z, hz_eq⟩
        have hz_mem : z ∈ s(u, w).toFinset ∩ B := by rw [hz_eq]; simp
        rcases Finset.mem_inter.mp hz_mem with ⟨hze, hzB⟩
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hze
        rcases hze with rfl | rfl
        · have hwB : w ∈ B := comp_closed_adj hB_comp hzB hwS hadj
          have hw_in : w ∈ ({z} : Finset V) := by
            rw [← hz_eq]
            exact Finset.mem_inter.mpr
              ⟨Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)), hwB⟩
          exact hadj.ne (Finset.mem_singleton.mp hw_in).symm
        · have huB : u ∈ B := comp_closed_adj hB_comp hzB huS hadj.symm
          have hu_in : u ∈ ({z} : Finset V) := by
            rw [← hz_eq]
            exact Finset.mem_inter.mpr
              ⟨Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl)), huB⟩
          exact hadj.ne (Finset.mem_singleton.mp hu_in)
      have hsub := sum_le_sum_of_subset_nat
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact he₀_cross :
          ({e₀} : Finset (Sym2 V)) ⊆ M_cross)
        (fun e => (e.toFinset ∩ B).card)
      rw [Finset.sum_singleton, he₀_eq1] at hsub
      exact hsub
    have h1 := sum_le_sum_nat O_cov hB_hit
    rw [← Finset.card_eq_sum_ones, Finset.sum_comm] at h1
    have h2 : ∑ e ∈ M_cross, ∑ B ∈ O_cov, (e.toFinset ∩ B).card ≤
        ∑ e ∈ M_cross, (e.toFinset ∩ S).card := by
      refine sum_le_sum_nat M_cross (fun e he_cr => ?_)
      rcases Finset.mem_filter.mp he_cr with ⟨heM, hnot_disj⟩
      have hdisj_B : (O_cov : Set (Finset V)).PairwiseDisjoint (fun B => e.toFinset ∩ B) := by
        intro B₁ h1' B₂ h2' hne
        have hB1 : B₁ ∈ comps G S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
        have hB2 : B₂ ∈ comps G S := (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1
        have hd := comps_pairwiseDisjoint G S hB1 hB2 hne
        dsimp only [Function.onFun, id] at hd ⊢
        rw [Finset.disjoint_left] at hd ⊢
        intro v hv1 hv2
        exact hd (Finset.mem_inter.mp hv1).2 (Finset.mem_inter.mp hv2).2
      rw [← Finset.card_biUnion hdisj_B]
      have hsub_sdiff : O_cov.biUnion (fun B => e.toFinset ∩ B) ⊆ e.toFinset \ S := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨B, hB_oc, hv_int⟩
        rcases Finset.mem_inter.mp hv_int with ⟨hve, hvB⟩
        have hB_comp : B ∈ comps G S := (Finset.mem_filter.mp (Finset.mem_filter.mp hB_oc).1).1
        exact Finset.mem_sdiff.mpr ⟨hve, comp_notMem_S hB_comp hvB⟩
      have hc_le : (O_cov.biUnion (fun B => e.toFinset ∩ B)).card ≤ (e.toFinset \ S).card :=
        Finset.card_le_card hsub_sdiff
      have he_card2 : e.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e heM))
      have hsplit := Finset.card_sdiff_add_card_inter e.toFinset S
      rw [Finset.disjoint_iff_inter_eq_empty] at hnot_disj
      have hint_pos : 1 ≤ (e.toFinset ∩ S).card :=
        Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hnot_disj)
      omega
    have hdisj_eS : (M_cross : Set (Sym2 V)).PairwiseDisjoint (fun e => e.toFinset ∩ S) := by
      intro e₁ he₁ e₂ he₂ hne
      have hd := hdisj_M (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 hne
      dsimp only [Function.onFun] at hd ⊢
      rw [Finset.disjoint_left] at hd ⊢
      intro v hv1 hv2
      exact hd (Finset.mem_inter.mp hv1).1 (Finset.mem_inter.mp hv2).1
    have h3 : ∑ e ∈ M_cross, (e.toFinset ∩ S).card ≤ S.card := by
      rw [← Finset.card_biUnion hdisj_eS]
      refine Finset.card_le_card (fun v hv => ?_)
      rcases Finset.mem_biUnion.mp hv with ⟨_, _, hv_int⟩
      exact (Finset.mem_inter.mp hv_int).2
    omega
  omega

private theorem isGraphMatching_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsGraphMatching G M₁) (h2 : IsGraphMatching G M₂)
    (hdisj_v : ∀ e₁ ∈ M₁, ∀ e₂ ∈ M₂, ∀ v, v ∈ e₁ → v ∉ e₂) :
    IsGraphMatching G (M₁ ∪ M₂) ∧ (M₁ ∪ M₂).card = M₁.card + M₂.card := by
  have hdisj_M : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    refine Sym2.ind (fun u w => ?_) e he1 he2
    intro he1' he2'
    have hu : u ∈ s(u, w) := Sym2.mem_iff.mpr (Or.inl rfl)
    exact hdisj_v s(u, w) he1' s(u, w) he2' u hu hu
  refine ⟨⟨?_, ?_⟩, Finset.card_union_of_disjoint hdisj_M⟩
  · intro e he
    rcases Finset.mem_union.mp he with he1 | he2
    · exact h1.1 e he1
    · exact h2.1 e he2
  · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
    rcases Finset.mem_union.mp he₁ with h1a | h2a <;>
      rcases Finset.mem_union.mp he₂ with h1b | h2b
    · exact h1.2 e₁ h1a e₂ h1b hne v hv1 hv2
    · exact hdisj_v e₁ h1a e₂ h2b v hv1 hv2
    · exact hdisj_v e₂ h1b e₁ h2a v hv2 hv1
    · exact h2.2 e₁ h2a e₂ h2b hne v hv1 hv2

private theorem isGraphMatching_biUnion {ι V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (I : Finset ι) (F : ι → Finset (Sym2 V))
    (hF : ∀ i ∈ I, IsGraphMatching G (F i))
    (hdisj_v : ∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → ∀ e₁ ∈ F i₁, ∀ e₂ ∈ F i₂, ∀ v, v ∈ e₁ → v ∉ e₂) :
    IsGraphMatching G (I.biUnion F) ∧ (I.biUnion F).card = ∑ i ∈ I, (F i).card := by
  have hdisj_F : (I : Set ι).PairwiseDisjoint F := by
    intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    refine Sym2.ind (fun u w => ?_) e he1 he2
    intro he1' he2'
    have hu : u ∈ s(u, w) := Sym2.mem_iff.mpr (Or.inl rfl)
    exact hdisj_v i₁ hi₁ i₂ hi₂ hne s(u, w) he1' s(u, w) he2' u hu hu
  refine ⟨⟨?_, ?_⟩, Finset.card_biUnion hdisj_F⟩
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, hi, hei⟩
    exact (hF i hi).1 e hei
  · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
    rcases Finset.mem_biUnion.mp he₁ with ⟨i₁, hi₁, he1i⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨i₂, hi₂, he2i⟩
    by_cases hij : i₁ = i₂
    · subst hij
      exact (hF i₁ hi₁).2 e₁ he1i e₂ he2i hne v hv1 hv2
    · exact hdisj_v i₁ hi₁ i₂ hi₂ hij e₁ he1i e₂ he2i v hv1 hv2

/-! ### Strong induction proof of the Tutte–Berge all-odd deletion theorem -/

private theorem tutte_berge_ind.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∃ (S : Finset V) (M : Finset (Sym2 V)),
        IsGraphMatching G M ∧
        (∀ B ∈ comps G S, Odd B.card) ∧
        2 * M.card + (comps G S).card = Fintype.card V + S.card := by
  refine @Nat.strong_induction_on
    (fun n => ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∃ (S : Finset V) (M : Finset (Sym2 V)),
        IsGraphMatching G M ∧
        (∀ B ∈ comps G S, Odd B.card) ∧
        2 * M.card + (comps G S).card = Fintype.card V + S.card)
    n (fun n ih => ?_)
  intro V _ _ G hn
  let K : ℤ := (Fintype.card V : ℤ) + 1
  let deficit : Finset V → ℤ := fun T => ((oddComps G T).card : ℤ) - (T.card : ℤ)
  let score : Finset V → ℤ := fun T => K * deficit T + (T.card : ℤ)
  let allSets : Finset (Finset V) := (Finset.univ : Finset V).powerset
  have hall_ne : allSets.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hmem_all : ∀ T : Finset V, T ∈ allSets :=
    fun T => Finset.mem_powerset.mpr (Finset.subset_univ T)
  rcases Finset.exists_max_image allSets score hall_ne with ⟨S, _, hS_max⟩
  have hS_def_max : ∀ T : Finset V, deficit T ≤ deficit S := by
    intro T
    have hsc := hS_max T (hmem_all T)
    have hTc : T.card ≤ Fintype.card V :=
      Finset.card_univ (α := V) ▸ Finset.card_le_card (Finset.subset_univ T)
    have hSc : S.card ≤ Fintype.card V :=
      Finset.card_univ (α := V) ▸ Finset.card_le_card (Finset.subset_univ S)
    by_contra hgt
    have hge1 : deficit S + 1 ≤ deficit T := by omega
    have hKle : K * 1 ≤ K * (deficit T - deficit S) := by
      have hdiff : (1 : ℤ) ≤ deficit T - deficit S := by omega
      have hmul := int_mul_natCast_le (Fintype.card V + 1) hdiff
      push_cast at hmul
      linarith
    dsimp [score, K] at hsc hKle
    linarith
  have hS_card_max : ∀ T : Finset V, S.card < T.card → deficit T < deficit S := by
    intro T hlt
    have hsc := hS_max T (hmem_all T)
    have hle := hS_def_max T
    by_contra hnot_lt
    have heq : deficit T = deficit S := by omega
    dsimp [score] at hsc
    rw [heq] at hsc
    omega
  -- Claim 1: Every component of `G - S` has odd cardinality.
  have h_all_odd : ∀ B ∈ comps G S, Odd B.card := by
    intro B₀ hB₀
    by_contra hnot_odd
    rcases comp_nonempty hB₀ with ⟨v, hvB₀⟩
    have hvS : v ∉ S := comp_notMem_S hB₀ hvB₀
    let S' := insert v S
    have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hvS
    have hSS' : S ⊆ S' := Finset.subset_insert v S
    have h_keep : oddComps G S ⊆ oddComps G S' := by
      intro B hB_odd_mem
      rcases Finset.mem_filter.mp hB_odd_mem with ⟨hB_comp, hB_odd⟩
      have hB_ne : B ≠ B₀ := fun heq => hnot_odd (heq ▸ hB_odd)
      have hdisj_BB₀ : Disjoint B B₀ := comps_pairwiseDisjoint G S hB_comp hB₀ hB_ne
      have hv_notB : v ∉ B := fun hvB => Finset.disjoint_left.mp hdisj_BB₀ hvB hvB₀
      have hB_in_S' : B ∈ comps G S' := by
        refine mem_comps_of_clopen hB_comp ?_ ?_
        · intro x hxB hxS'
          rcases Finset.mem_insert.mp hxS' with rfl | hxS
          · exact hv_notB hxB
          · exact comp_notMem_S hB_comp hxB hxS
        · intro x hxB y hyS' hadj
          have hyS : y ∉ S := fun hy => hyS' (Finset.mem_insert_of_mem hy)
          exact comp_closed_adj hB_comp hxB hyS hadj
      exact Finset.mem_filter.mpr ⟨hB_in_S', hB_odd⟩
    let SubB₀ := (comps G S').filter (fun B' => B' ⊆ B₀)
    have hSub_disj : (SubB₀ : Set (Finset V)).PairwiseDisjoint id := by
      intro B₁ h1 B₂ h2 hne
      exact comps_pairwiseDisjoint G S' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
    have hSub_bi : SubB₀.biUnion id = B₀.erase v := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase]
      constructor
      · rintro ⟨B', hB'Sub, hxB'⟩
        rcases Finset.mem_filter.mp hB'Sub with ⟨hB'c, hB'sub⟩
        have hxS' : x ∉ S' := comp_notMem_S hB'c hxB'
        exact ⟨fun hxv => hxS' (hxv ▸ Finset.mem_insert_self v S), hB'sub hxB'⟩
      · rintro ⟨hxv, hxB₀⟩
        have hxS' : x ∉ S' := by
          intro hx_in
          rcases Finset.mem_insert.mp hx_in with rfl | hxS
          · exact hxv rfl
          · exact comp_notMem_S hB₀ hxB₀ hxS
        let B' := vertComp G S' x hxS'
        have hB'c : B' ∈ comps G S' :=
          mem_comps_iff.mpr ⟨(G.induce {u : V | u ∉ S'}).connectedComponentMk ⟨x, hxS'⟩, rfl⟩
        have hxB' : x ∈ B' :=
          (mem_vertComp_iff hxS').mpr ⟨hxS', SimpleGraph.Reachable.refl _⟩
        rcases comp_sub_or_disjoint_of_subset hSS' hB₀ hB'c with hsub | hdisj
        · exact ⟨B', Finset.mem_filter.mpr ⟨hB'c, hsub⟩, hxB'⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hxB' hxB₀)
    have hSub_sum : ∑ B' ∈ SubB₀, B'.card = B₀.card - 1 := by
      have hbi := Finset.card_biUnion hSub_disj
      rw [hSub_bi] at hbi
      simp only [id_eq] at hbi
      rw [← hbi, Finset.card_erase_of_mem hvB₀]
    have hB₀_pos : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨v, hvB₀⟩
    have hmod := card_filter_odd_mod_two SubB₀ Finset.card
    rw [hSub_sum] at hmod
    rw [Nat.odd_iff] at hnot_odd
    have hSub_odd_ne : (SubB₀.filter (fun B' => Odd B'.card)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hSub_odd_ne with ⟨B₁, hB₁_flt⟩
    rcases Finset.mem_filter.mp hB₁_flt with ⟨hB₁_Sub, hB₁_odd⟩
    rcases Finset.mem_filter.mp hB₁_Sub with ⟨hB₁_c', hB₁_sub⟩
    have hB₁_in_odd' : B₁ ∈ oddComps G S' := Finset.mem_filter.mpr ⟨hB₁_c', hB₁_odd⟩
    have hB₁_not_old : B₁ ∉ oddComps G S := by
      intro hold
      have hB₁_c : B₁ ∈ comps G S := (Finset.mem_filter.mp hold).1
      rcases comp_nonempty hB₁_c' with ⟨u, huB₁⟩
      have heq := comps_eq_of_common_vertex hB₁_c hB₀ huB₁ (hB₁_sub huB₁)
      subst heq
      exact comp_notMem_S hB₁_c' hvB₀ (Finset.mem_insert_self v S)
    have hins_sub : insert B₁ (oddComps G S) ⊆ oddComps G S' := by
      intro B hB_ins
      rcases Finset.mem_insert.mp hB_ins with rfl | hBold
      · exact hB₁_in_odd'
      · exact h_keep hBold
    have hcard_odd' : (oddComps G S).card + 1 ≤ (oddComps G S').card := by
      have hc := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hB₁_not_old] at hc
      exact hc
    have hlt_def := hS_card_max S' (by omega)
    dsimp [deficit] at hlt_def
    omega
  have hoddComps_eq : oddComps G S = comps G S := by
    ext B
    simp only [oddComps, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, h_all_odd B h⟩⟩
  -- Claim 2: Every `B₀ ∈ comps G S` and `b ∈ B₀` admits a matching covering `B₀.erase b`.
  have h_factor_crit : ∀ (B₀ : Finset V), B₀ ∈ comps G S → ∀ b ∈ B₀,
      ∃ M_B : Finset (Sym2 V), IsGraphMatching G M_B ∧
        M_B.card = (B₀.card - 1) / 2 ∧
        ∀ e ∈ M_B, ∀ v ∈ e, v ∈ B₀.erase b := by
    intro B₀ hB₀ b hbB₀
    have hB₀_odd : Odd B₀.card := h_all_odd B₀ hB₀
    have hB₀_le_n : B₀.card ≤ n := by
      rw [← hn, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ B₀)
    let B_rem : Finset V := B₀.erase b
    have hB_rem_card : B_rem.card = B₀.card - 1 := Finset.card_erase_of_mem hbB₀
    have hB₀_pos : 1 ≤ B₀.card := Finset.card_pos.mpr ⟨b, hbB₀⟩
    have hlt_n : B_rem.card < n := by omega
    let H₁ : SimpleGraph (↑B_rem : Set V) := G.induce (↑B_rem : Set V)
    have hH₁_card : Fintype.card (↑B_rem : Set V) = B_rem.card := Fintype.card_coe B_rem
    rcases ih B_rem.card hlt_n H₁ hH₁_card with ⟨T₁, M₁, hM₁_match, hT₁_odd, hM₁_eq⟩
    let T : Finset V := T₁.image Subtype.val
    have hT_card : T.card = T₁.card := Finset.card_image_of_injective T₁ Subtype.coe_injective
    have hT_sub_rem : T ⊆ B_rem := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hb_notT : b ∉ T := fun hbT => (Finset.mem_erase.mp (hT_sub_rem hbT)).1 rfl
    let A : Finset V := insert b T
    have hA_sub : A ⊆ B₀ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hbB₀
      · exact Finset.mem_of_mem_erase (hT_sub_rem hxT)
    have hA_card : A.card = T.card + 1 := Finset.card_insert_of_notMem hb_notT
    have hdisj_SA : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro x hxS hxA
      exact comp_notMem_S hB₀ (hA_sub hxA) hxS
    let S' : Finset V := S ∪ A
    have hS'_card : S'.card = S.card + T.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_SA, hA_card]
      omega
    have hSS' : S ⊆ S' := Finset.subset_union_left
    -- Relate components of `H₁ - T₁` to components of `G - S'` inside `B₀`.
    have hmem_rem_iff : ∀ v : V, (v ∈ B₀ ∧ v ∉ S') ↔
        ∃ hv : v ∈ B_rem, (⟨v, hv⟩ : (↑B_rem : Set V)) ∉ T₁ := by
      intro v
      constructor
      · rintro ⟨hvB₀, hvS'⟩
        have hvb : v ≠ b := fun heq =>
          hvS' (Finset.mem_union_right S (heq ▸ Finset.mem_insert_self b T))
        have hv_rem : v ∈ B_rem := Finset.mem_erase.mpr ⟨hvb, hvB₀⟩
        refine ⟨hv_rem, fun hvT₁ => hvS' (Finset.mem_union_right S (Finset.mem_insert_of_mem ?_))⟩
        exact Finset.mem_image_of_mem Subtype.val hvT₁
      · rintro ⟨hv_rem, hv_notT₁⟩
        have hvB₀ : v ∈ B₀ := Finset.mem_of_mem_erase hv_rem
        have hvb : v ≠ b := (Finset.mem_erase.mp hv_rem).1
        refine ⟨hvB₀, fun hvS' => ?_⟩
        rcases Finset.mem_union.mp hvS' with hvS | hvA
        · exact comp_notMem_S hB₀ hvB₀ hvS
        · rcases Finset.mem_insert.mp hvA with rfl | hvT
          · exact hvb rfl
          · rcases Finset.mem_image.mp hvT with ⟨y, hyT₁, hy_eq⟩
            have hy_v : y = ⟨v, hv_rem⟩ := Subtype.ext hy_eq
            exact hv_notT₁ (hy_v ▸ hyT₁)
    have hvertComp_map : ∀ (u : (↑B_rem : Set V)) (huT₁ : u ∉ T₁),
        ∃ huS' : u.1 ∉ S', (vertComp H₁ T₁ u huT₁).image Subtype.val =
          vertComp G S' u.1 huS' := by
      intro u huT₁
      have huS' : u.1 ∉ S' := ((hmem_rem_iff u.1).mpr ⟨u.2, huT₁⟩).2
      refine ⟨huS', ?_⟩
      ext w
      constructor
      · intro hw_img
        rcases Finset.mem_image.mp hw_img with ⟨z, hz_vc, rfl⟩
        rcases (mem_vertComp_iff huT₁).mp hz_vc with ⟨hzT₁, hreach1⟩
        rw [SimpleGraph.reachable_iff_reflTransGen] at hreach1
        have hlift : ∀ {q : {x : (↑B_rem : Set V) | x ∉ T₁}},
            Relation.ReflTransGen (H₁.induce {x : (↑B_rem : Set V) | x ∉ T₁}).Adj
              ⟨u, huT₁⟩ q →
            ∃ hqS' : q.1.1 ∉ S',
              Relation.ReflTransGen (G.induce {y : V | y ∉ S'}).Adj
                ⟨u.1, huS'⟩ ⟨q.1.1, hqS'⟩ := by
          intro q hr
          induction hr with
          | refl => exact ⟨huS', Relation.ReflTransGen.refl⟩
          | @tail b c _ hbc ih_r =>
            rcases ih_r with ⟨hbS', hrb⟩
            have hcS' : c.1.1 ∉ S' := ((hmem_rem_iff c.1.1).mpr ⟨c.1.2, c.2⟩).2
            exact ⟨hcS', Relation.ReflTransGen.tail hrb hbc⟩
        rcases hlift hreach1 with ⟨hzS', hrG⟩
        exact (mem_vertComp_iff huS').mpr
          ⟨hzS', (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hrG⟩
      · intro hw_vc
        rcases (mem_vertComp_iff huS').mp hw_vc with ⟨hwS', hreachG⟩
        rw [SimpleGraph.reachable_iff_reflTransGen] at hreachG
        have hdown : ∀ {q : {y : V | y ∉ S'}},
            Relation.ReflTransGen (G.induce {y : V | y ∉ S'}).Adj ⟨u.1, huS'⟩ q →
            q.1 ∈ B₀ ∧ ∃ (hq_rem : q.1 ∈ B_rem) (hqT₁ : (⟨q.1, hq_rem⟩ : (↑B_rem : Set V)) ∉ T₁),
              Relation.ReflTransGen (H₁.induce {x : (↑B_rem : Set V) | x ∉ T₁}).Adj
                ⟨u, huT₁⟩ ⟨⟨q.1, hq_rem⟩, hqT₁⟩ := by
          intro q hr
          induction hr with
          | refl => exact ⟨Finset.mem_of_mem_erase u.2, u.2, huT₁, Relation.ReflTransGen.refl⟩
          | @tail b c _ hbc ih_r =>
            rcases ih_r with ⟨hbB₀, hb_rem, hbT₁, hrb⟩
            have hcS : c.1 ∉ S := fun hc_in => c.2 (hSS' hc_in)
            have hcB₀ : c.1 ∈ B₀ := comp_closed_adj hB₀ hbB₀ hcS hbc
            rcases (hmem_rem_iff c.1).mp ⟨hcB₀, c.2⟩ with ⟨hc_rem, hcT₁⟩
            exact ⟨hcB₀, hc_rem, hcT₁, Relation.ReflTransGen.tail hrb hbc⟩
        rcases hdown hreachG with ⟨_, hw_rem, hwT₁, hr1⟩
        refine Finset.mem_image.mpr ⟨⟨w, hw_rem⟩, ?_, rfl⟩
        exact (mem_vertComp_iff huT₁).mpr
          ⟨hwT₁, (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hr1⟩
    let SubB₀ := (comps G S').filter (fun B' => B' ⊆ B₀)
    have hSub_img : (comps H₁ T₁).image (fun C₁ => C₁.image Subtype.val) = SubB₀ := by
      ext B'
      simp only [SubB₀, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨C₁, hC₁, rfl⟩
        rcases comp_nonempty hC₁ with ⟨u, huC₁⟩
        have huT₁ : u ∉ T₁ := comp_notMem_S hC₁ huC₁
        rw [comp_eq_vertComp_of_mem hC₁ huC₁]
        rcases hvertComp_map u huT₁ with ⟨huS', hmap_eq⟩
        rw [hmap_eq]
        have hvc_mem : vertComp G S' u.1 huS' ∈ comps G S' :=
          mem_comps_iff.mpr ⟨(G.induce {y : V | y ∉ S'}).connectedComponentMk ⟨u.1, huS'⟩, rfl⟩
        refine ⟨hvc_mem, ?_⟩
        rw [← hmap_eq]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
        exact Finset.mem_of_mem_erase z.2
      · rintro ⟨hB'c, hB'sub⟩
        rcases comp_nonempty hB'c with ⟨v, hvB'⟩
        have hvS' : v ∉ S' := comp_notMem_S hB'c hvB'
        have hvB₀ : v ∈ B₀ := hB'sub hvB'
        rcases (hmem_rem_iff v).mp ⟨hvB₀, hvS'⟩ with ⟨hv_rem, hvT₁⟩
        let u : (↑B_rem : Set V) := ⟨v, hv_rem⟩
        let C₁ := vertComp H₁ T₁ u hvT₁
        have hC₁_mem : C₁ ∈ comps H₁ T₁ :=
          mem_comps_iff.mpr
            ⟨(H₁.induce {x : (↑B_rem : Set V) | x ∉ T₁}).connectedComponentMk ⟨u, hvT₁⟩, rfl⟩
        rcases hvertComp_map u hvT₁ with ⟨huS', hmap_eq⟩
        refine ⟨C₁, hC₁_mem, ?_⟩
        rw [hmap_eq, comp_eq_vertComp_of_mem hB'c hvB']
    have himg_inj : Function.Injective
        (fun C₁ : Finset (↑B_rem : Set V) => C₁.image Subtype.val) := by
      intro C₁ C₂ h_eq
      ext x
      constructor <;> intro hx
      · have hx' : x.1 ∈ C₂.image Subtype.val := by
          dsimp only at h_eq; rw [← h_eq]; exact Finset.mem_image_of_mem Subtype.val hx
        rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
      · have hx' : x.1 ∈ C₁.image Subtype.val := by
          dsimp only at h_eq; rw [h_eq]; exact Finset.mem_image_of_mem Subtype.val hx
        rcases Finset.mem_image.mp hx' with ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
    have hSub_card : SubB₀.card = (comps H₁ T₁).card := by
      rw [← hSub_img, Finset.card_image_of_injective _ himg_inj]
    have hSub_all_odd : ∀ B' ∈ SubB₀, Odd B'.card := by
      intro B' hB'
      rw [← hSub_img] at hB'
      rcases Finset.mem_image.mp hB' with ⟨C₁, hC₁, rfl⟩
      rw [Finset.card_image_of_injective C₁ Subtype.coe_injective]
      exact hT₁_odd C₁ hC₁
    let OtherComps := (comps G S).erase B₀
    have hOther_sub_odd' : OtherComps ⊆ oddComps G S' := by
      intro B hB_er
      have hB_ne : B ≠ B₀ := Finset.ne_of_mem_erase hB_er
      have hB_c : B ∈ comps G S := Finset.mem_of_mem_erase hB_er
      have hdisj_BB₀ : Disjoint B B₀ := comps_pairwiseDisjoint G S hB_c hB₀ hB_ne
      have hB_c' : B ∈ comps G S' := by
        refine mem_comps_of_clopen hB_c ?_ ?_
        · intro x hxB hxS'
          rcases Finset.mem_union.mp hxS' with hxS | hxA
          · exact comp_notMem_S hB_c hxB hxS
          · exact Finset.disjoint_left.mp hdisj_BB₀ hxB (hA_sub hxA)
        · intro x hxB y hyS' hadj
          exact comp_closed_adj hB_c hxB (fun hyS => hyS' (hSS' hyS)) hadj
      exact Finset.mem_filter.mpr ⟨hB_c', h_all_odd B hB_c⟩
    have hSub_sub_odd' : SubB₀ ⊆ oddComps G S' := by
      intro B' hB'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB').1, hSub_all_odd B' hB'⟩
    have hdisj_OS : Disjoint OtherComps SubB₀ := by
      rw [Finset.disjoint_left]
      intro B hB_er hB_sub
      have hB_ne : B ≠ B₀ := Finset.ne_of_mem_erase hB_er
      have hB_c : B ∈ comps G S := Finset.mem_of_mem_erase hB_er
      rcases comp_nonempty hB_c with ⟨u, huB⟩
      exact hB_ne (comps_eq_of_common_vertex hB_c hB₀ huB ((Finset.mem_filter.mp hB_sub).2 huB))
    have hodd'_lower : ((comps G S).card - 1) + (comps H₁ T₁).card ≤ (oddComps G S').card := by
      have hunion_sub : OtherComps ∪ SubB₀ ⊆ oddComps G S' := by
        intro B hB
        rcases Finset.mem_union.mp hB with hO | hSub
        · exact hOther_sub_odd' hO
        · exact hSub_sub_odd' hSub
      have hc := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_OS, Finset.card_erase_of_mem hB₀, hSub_card] at hc
      exact hc
    have hcomps_pos : 1 ≤ (comps G S).card := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    have hdef_lt := hS_card_max S' (by omega)
    dsimp [deficit] at hdef_lt
    rw [hoddComps_eq] at hdef_lt
    have hT₁_bound : (comps H₁ T₁).card ≤ T₁.card + 1 := by omega
    have h2M₁_le : 2 * M₁.card ≤ Fintype.card (↑B_rem : Set V) :=
      two_mul_card_le_of_isGraphMatching hM₁_match
    rw [hH₁_card] at hM₁_eq h2M₁_le
    have hB₀_odd_mod := Nat.odd_iff.mp hB₀_odd
    have hM₁_card_eq : M₁.card = (B₀.card - 1) / 2 := by omega
    let M_B : Finset (Sym2 V) := M₁.image (Sym2.map Subtype.val)
    have hmap_inj : Function.Injective (Sym2.map (Subtype.val : (↑B_rem : Set V) → V)) :=
      Sym2.map.injective Subtype.coe_injective
    refine ⟨M_B, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₁, he₁, rfl⟩
      have hedge1 := hM₁_match.1 e₁ he₁
      revert hedge1
      refine Sym2.ind (fun u w => ?_) e₁
      intro hedge1
      exact (G.mem_edgeSet).mpr ((H₁.mem_edgeSet).mp hedge1)
    · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
      rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
      rcases Sym2.mem_map.mp hv1 with ⟨u₁, hu₁, rfl⟩
      rcases Sym2.mem_map.mp hv2 with ⟨u₂, hu₂, hu_eq⟩
      have hu12 : u₁ = u₂ := Subtype.ext hu_eq.symm
      subst hu12
      exact hM₁_match.2 e₁' he₁' e₂' he₂' (fun heq => hne (congrArg _ heq)) u₁ hu₁ hu₂
    · rw [Finset.card_image_of_injective M₁ hmap_inj, hM₁_card_eq]
    · intro e he v hve
      rcases Finset.mem_image.mp he with ⟨e₁, _, rfl⟩
      rcases Sym2.mem_map.mp hve with ⟨u, _, rfl⟩
      exact u.2
  -- Claim 3: Hall's condition from `↥S` to `comps G S`.
  let adjComps : ↥S → Finset (Finset V) := fun s =>
    (comps G S).filter (fun B => ∃ b ∈ B, G.Adj s.1 b)
  have h_hall : ∀ W' : Finset ↥S, W'.card ≤ (W'.biUnion adjComps).card := by
    intro W'
    let W : Finset V := W'.image Subtype.val
    have hW_card : W.card = W'.card := Finset.card_image_of_injective W' Subtype.coe_injective
    have hW_sub : W ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.2
    let N_W := W'.biUnion adjComps
    have hN_W_sub : N_W ⊆ comps G S := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨s, _, hBs⟩
      exact (Finset.mem_filter.mp hBs).1
    let S' := S \ W
    have hS'_card : S'.card = S.card - W.card := by
      have hs := Finset.card_sdiff_add_card_eq_card hW_sub
      dsimp only [S']
      omega
    have hW_le_S : W.card ≤ S.card := Finset.card_le_card hW_sub
    have h_survive : comps G S \ N_W ⊆ oddComps G S' := by
      intro B hB_sd
      rcases Finset.mem_sdiff.mp hB_sd with ⟨hB_c, hB_notN⟩
      have hB_c' : B ∈ comps G S' := by
        refine mem_comps_of_clopen hB_c ?_ ?_
        · intro x hxB hxS'
          exact comp_notMem_S hB_c hxB (Finset.mem_sdiff.mp hxS').1
        · intro x hxB y hyS' hadj
          by_cases hyS : y ∈ S
          · exfalso
            have hyW : y ∈ W := by
              by_contra hy_notW
              exact hyS' (Finset.mem_sdiff.mpr ⟨hyS, hy_notW⟩)
            rcases Finset.mem_image.mp hyW with ⟨s, hsW', rfl⟩
            apply hB_notN
            refine Finset.mem_biUnion.mpr ⟨s, hsW', Finset.mem_filter.mpr ⟨hB_c, ?_⟩⟩
            exact ⟨x, hxB, hadj.symm⟩
          · exact comp_closed_adj hB_c hxB hyS hadj
      exact Finset.mem_filter.mpr ⟨hB_c', h_all_odd B hB_c⟩
    have hodd'_ge : (comps G S).card - N_W.card ≤ (oddComps G S').card := by
      have hc := Finset.card_le_card h_survive
      have hs := Finset.card_sdiff_add_card_eq_card hN_W_sub
      omega
    have hdef_le := hS_def_max S'
    dsimp [deficit] at hdef_le
    rw [hoddComps_eq] at hdef_le
    have hNW_eq : N_W.card = (W'.biUnion adjComps).card := rfl
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective adjComps).mp h_hall with
    ⟨f, hf_inj, hf_mem⟩
  let bOf : ↥S → V := fun s => (Finset.mem_filter.mp (hf_mem s)).2.choose
  have hbOf_mem : ∀ s : ↥S, bOf s ∈ f s :=
    fun s => (Finset.mem_filter.mp (hf_mem s)).2.choose_spec.1
  have hbOf_adj : ∀ s : ↥S, G.Adj s.1 (bOf s) :=
    fun s => (Finset.mem_filter.mp (hf_mem s)).2.choose_spec.2
  have hf_comp : ∀ s : ↥S, f s ∈ comps G S :=
    fun s => (Finset.mem_filter.mp (hf_mem s)).1
  let rootOf : ↥(comps G S) → V := fun B =>
    if hex : ∃ s : ↥S, f s = B.1 then bOf hex.choose
    else (comp_nonempty B.2).choose
  have hroot_mem : ∀ B : ↥(comps G S), rootOf B ∈ B.1 := by
    intro B
    dsimp [rootOf]
    split_ifs with hex
    · have hmem := hbOf_mem hex.choose
      rwa [hex.choose_spec] at hmem
    · exact (comp_nonempty B.2).choose_spec
  let M_sub : ↥(comps G S) → Finset (Sym2 V) :=
    fun B => (h_factor_crit B.1 B.2 (rootOf B) (hroot_mem B)).choose
  have hM_sub_spec : ∀ B : ↥(comps G S),
      IsGraphMatching G (M_sub B) ∧
        (M_sub B).card = (B.1.card - 1) / 2 ∧
        ∀ e ∈ M_sub B, ∀ v ∈ e, v ∈ B.1.erase (rootOf B) :=
    fun B => (h_factor_crit B.1 B.2 (rootOf B) (hroot_mem B)).choose_spec
  rcases isGraphMatching_biUnion (comps G S).attach M_sub
    (fun B _ => (hM_sub_spec B).1)
    (fun B₁ _ B₂ _ hne e₁ he₁ e₂ he₂ v hv1 hv2 => by
      have hvB₁ : v ∈ B₁.1 := Finset.mem_of_mem_erase ((hM_sub_spec B₁).2.2 e₁ he₁ v hv1)
      have hvB₂ : v ∈ B₂.1 := Finset.mem_of_mem_erase ((hM_sub_spec B₂).2.2 e₂ he₂ v hv2)
      exact hne (Subtype.ext (comps_eq_of_common_vertex B₁.2 B₂.2 hvB₁ hvB₂))) with
    ⟨hM_int_match, hM_int_card⟩
  let M_cross_S : Finset (Sym2 V) := S.attach.image (fun s => s(s.1, bOf s))
  have hcross_disj_s : ∀ s₁ s₂ : ↥S, s₁ ≠ s₂ → ∀ v, v ∈ s(s₁.1, bOf s₁) → v ∉ s(s₂.1, bOf s₂) := by
    intro s₁ s₂ hne v hv1 hv2
    rw [Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with heq | heq
    · exact hne (Subtype.ext heq)
    · exact comp_notMem_S (hf_comp s₂) (hbOf_mem s₂) (heq ▸ s₁.2)
    · exact comp_notMem_S (hf_comp s₁) (hbOf_mem s₁) (heq.symm ▸ s₂.2)
    · have hf_eq := comps_eq_of_common_vertex (hf_comp s₁) (hf_comp s₂)
        (hbOf_mem s₁) (heq ▸ hbOf_mem s₂)
      exact hne (hf_inj hf_eq)
  have hcross_inj : Function.Injective (fun s : ↥S => s(s.1, bOf s)) := by
    intro s₁ s₂ h_eq
    by_contra hne
    have hv1 : s₁.1 ∈ s(s₁.1, bOf s₁) := Sym2.mem_iff.mpr (Or.inl rfl)
    have hv2 : s₁.1 ∈ s(s₂.1, bOf s₂) := by dsimp only at h_eq; rw [← h_eq]; exact hv1
    exact hcross_disj_s s₁ s₂ hne s₁.1 hv1 hv2
  have hM_cross_card : M_cross_S.card = S.card := by
    rw [Finset.card_image_of_injective S.attach hcross_inj, Finset.card_attach]
  have hM_cross_match : IsGraphMatching G M_cross_S := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
      exact (G.mem_edgeSet).mpr (hbOf_adj s)
    · intro e₁ he₁ e₂ he₂ hne v hv1 hv2
      rcases Finset.mem_image.mp he₁ with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨s₂, _, rfl⟩
      exact hcross_disj_s s₁ s₂ (fun heq => hne (congrArg (fun s : ↥S => s(s.1, bOf s)) heq)) v hv1 hv2
  rcases isGraphMatching_union hM_cross_match hM_int_match
    (fun e₁ he₁ e₂ he₂ v hv1 hv2 => by
      rcases Finset.mem_image.mp he₁ with ⟨s, _, rfl⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨B, _, he₂B⟩
      have hv_er := (hM_sub_spec B).2.2 e₂ he₂B v hv2
      rcases Finset.mem_erase.mp hv_er with ⟨hv_ne_root, hvB⟩
      rw [Sym2.mem_iff] at hv1
      rcases hv1 with rfl | rfl
      · exact comp_notMem_S B.2 hvB s.2
      · have hf_eq : f s = B.1 :=
          comps_eq_of_common_vertex (hf_comp s) B.2 (hbOf_mem s) hvB
        have hex : ∃ s' : ↥S, f s' = B.1 := ⟨s, hf_eq⟩
        have hchoose : hex.choose = s := hf_inj (hex.choose_spec.trans hf_eq.symm)
        have hroot_eq : rootOf B = bOf s := by
          dsimp [rootOf]
          rw [dif_pos hex, hchoose]
        exact hv_ne_root hroot_eq.symm) with
    ⟨hM_full_match, hM_full_card⟩
  refine ⟨S, M_cross_S ∪ (comps G S).attach.biUnion M_sub, hM_full_match, h_all_odd, ?_⟩
  rw [hM_full_card, hM_cross_card, hM_int_card]
  have hsum_sub : ∑ B ∈ (comps G S).attach, (M_sub B).card =
      ∑ B ∈ comps G S, (B.card - 1) / 2 := by
    have hcongr : ∑ B ∈ (comps G S).attach, (M_sub B).card =
        ∑ B ∈ (comps G S).attach, (B.1.card - 1) / 2 :=
      Finset.sum_congr rfl (fun B _ => (hM_sub_spec B).2.1)
    rw [hcongr]
    exact Finset.sum_attach (comps G S) (fun B => (B.card - 1) / 2)
  rw [hsum_sub]
  have h2_sum : 2 * (∑ B ∈ comps G S, (B.card - 1) / 2) + (comps G S).card =
      ∑ B ∈ comps G S, B.card := by
    rw [mul_sum_nat, Finset.card_eq_sum_ones (comps G S), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun B hB => ?_)
    have hodd_mod := Nat.odd_iff.mp (h_all_odd B hB)
    omega
  have hsum_comps := sum_card_comps G S
  have hS_le_V : S.card ≤ Fintype.card V :=
    Finset.card_univ (α := V) ▸ Finset.card_le_card (Finset.subset_univ S)
  omega

/-- **Tutte–Berge formula with all-odd deletion set (Section 4):**
For every finite simple graph `G`, there exists a vertex set `S` such that every connected
component of `G - S` has odd cardinality, and
`2 * (|V| - ν(G)) = |V| - |S| + #(components of G - S)`. -/
theorem exists_tutte_berge_all_odd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      (∀ C : (G.induce {v : V | v ∉ S}).ConnectedComponent, Odd (Nat.card C.supp)) ∧
      2 * (Fintype.card V - maxMatchingCard G) =
        Fintype.card V - S.card + Nat.card (G.induce {v : V | v ∉ S}).ConnectedComponent := by
  rcases tutte_berge_ind (Fintype.card V) G rfl with ⟨S, M, hM_match, h_all_odd, h_eq⟩
  refine ⟨S, ?_, ?_⟩
  · intro C
    rw [natCard_supp_eq_card_compVerts G S C]
    exact h_all_odd (compVerts G S C) (mem_comps_iff.mpr ⟨C, rfl⟩)
  · rw [natCard_connectedComponent_eq_card_comps G S]
    have hoddComps_eq : oddComps G S = comps G S := by
      ext B
      simp only [oddComps, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, h_all_odd B h⟩⟩
    rcases exists_maxMatching G with ⟨M_max, hM_max_match, hM_max_card⟩
    have hub := matching_tutte_bound S hM_max_match
    rw [hoddComps_eq, hM_max_card] at hub
    have hlb := card_le_maxMatchingCard hM_match
    have hmax_eq : maxMatchingCard G = M.card := by omega
    have h2M_le : 2 * M.card ≤ Fintype.card V := two_mul_card_le_of_isGraphMatching hM_match
    have hS_le : S.card ≤ Fintype.card V :=
      Finset.card_univ (α := V) ▸ Finset.card_le_card (Finset.subset_univ S)
    rw [hmax_eq]
    omega

end TutteBerge

end HadwigerNoTriple.Comb
