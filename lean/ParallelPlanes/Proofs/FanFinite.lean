-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Proofs.HardAngles

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

variable {B R S : Set Plane} {x y : Plane} {p q : ℝ}

theorem order_faces {a : ℝ} (ha : a < p) (hp : p < q) (hq : q < a+180)
    (hx : x ∈ sideAt B p) (hy : y ∈ sideAt B q) :
    leftForm a x ≤ leftForm a y := by
  have hpos := fan_pos hp (by linarith)
  have hneg := fan_neg hp (by linarith)
  let s := (leftForm p y - leftForm p x) / leftForm p (unitVecDeg q)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (hx.2 _ hy.1)) hpos.le
  have he : leftForm p (x + s • unitVecDeg q) = leftForm p y := by
    rw [map_add,map_smul,smul_eq_mul]
    dsimp only [s]
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  obtain ⟨t,ht⟩ := fan_line he
  have hw := hy.2 _ hx.1
  rw [ht,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fan_zero] at hw
  have ht' := le_of_not_gt (fun hlt : t < 0 => by linarith [mul_pos_of_neg_of_neg hlt hneg])
  rw [ht,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hs (fan_pos (ha.trans hp) hq).le))
    (le_add_of_nonneg_right (mul_nonneg ht' (fan_pos ha (hp.trans hq)).le))

private abbrev Frame := ℝ × Plane × Plane

private def sideGraph (B : Set Plane) (f : Frame → Plane) : Set Frame :=
  {z | ∀ y ∈ B, leftForm z.1 (f z) ≤ leftForm z.1 y}

private theorem closed_sideGraph (f : Frame → Plane) (hf : Continuous f) :
    IsClosed (sideGraph B f) := by
  have he : sideGraph B f = ⋂ y ∈ B, {z : Frame | leftForm z.1 (f z) ≤ leftForm z.1 y} := by
    ext; simp [sideGraph]
  rw [he]
  apply isClosed_biInter
  intro y _
  apply isClosed_le <;> simp only [leftForm,LinearMap.coe_mk,AddHom.coe_mk,unitVecDeg,degToRad] <;>
    fun_prop

private def crossing (B R S : Set Plane) : Set Frame :=
  {z | z.1 ∈ Icc (0 : ℝ) 360 ∧ z.2.1 ∈ R ∧ z.2.2 ∈ S ∧
    z.2.1 ∈ sideAt B z.1 ∧ z.2.2 ∈ sideAt B z.1}

private theorem crossing_compact (h : HardPair B R S) : IsCompact (crossing B R S) := by
  have he : crossing B R S =
      (Icc 0 360 ×ˢ R ×ˢ S) ∩ (sideGraph B (fun z => z.2.1) ∩ sideGraph B (fun z => z.2.2)) := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1,hz.2.1,hz.2.2.1⟩,hz.2.2.2.1.2,hz.2.2.2.2.2⟩,
      fun hz => ⟨hz.1.1,hz.1.2.1,hz.1.2.2,⟨h.first.2.1 hz.1.2.1,hz.2.1⟩,
        h.second.2.1 hz.1.2.2,hz.2.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod (h.first.1.prod h.second.1)).inter_right
    ((closed_sideGraph _ (by fun_prop)).inter (closed_sideGraph _ (by fun_prop)))

private theorem cross_patch (h : HardPair B R S) (z : Frame) (hz : z ∈ crossing B R S) :
    ∃ U : Set Frame, IsOpen U ∧ z ∈ U ∧ ∀ w ∈ crossing B R S, w ∈ U → w.1 = z.1 := by
  let a := z.1-90
  have hl : a < z.1 := by dsimp [a]; linarith
  have hr : z.1 < a+180 := by dsimp [a]; linarith
  have he : leftForm a z.2.1 ≠ leftForm a z.2.2 := by
    intro hh
    have heq := axis_unique hl hr hh (side_eq hz.2.2.2.1 hz.2.2.2.2)
    exact Set.disjoint_left.mp h.apart (heq ▸ hz.2.1) hz.2.2.1
  let U := {w : Frame | w.1 ∈ Ioo a (a+180)} ∩
    ({w | leftForm a w.2.1 < leftForm a z.2.2} ∪ {w | leftForm a w.2.2 < leftForm a z.2.1}) ∩
    ({w | leftForm a z.2.1 < leftForm a w.2.2} ∪ {w | leftForm a z.2.2 < leftForm a w.2.1})
  have hf := (leftForm a).continuous_of_finiteDimensional
  refine ⟨U,((isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (hf.comp (continuous_fst.comp continuous_snd)) continuous_const).union
      (isOpen_lt (hf.comp (continuous_snd.comp continuous_snd)) continuous_const))).inter
      ((isOpen_lt continuous_const (hf.comp (continuous_snd.comp continuous_snd))).union
      (isOpen_lt continuous_const (hf.comp (continuous_fst.comp continuous_snd)))),
    ⟨⟨⟨hl,hr⟩,lt_or_gt_of_ne he⟩,lt_or_gt_of_ne he⟩,?_⟩
  rintro w hw ⟨⟨hw1,hw2⟩,hw3⟩
  rcases lt_trichotomy w.1 z.1 with he'|he'|he'
  · rcases hw3 with hh|hh
    · exact (not_lt_of_ge (order_faces hw1.1 he' hr hw.2.2.2.2 hz.2.2.2.1) hh).elim
    exact (not_lt_of_ge (order_faces hw1.1 he' hr hw.2.2.2.1 hz.2.2.2.2) hh).elim
  · exact he'
  rcases hw2 with hh|hh
  · exact (not_lt_of_ge (order_faces hl he' hw1.2 hz.2.2.2.2 hw.2.2.2.1) hh).elim
  exact (not_lt_of_ge (order_faces hl he' hw1.2 hz.2.2.2.1 hw.2.2.2.2) hh).elim

theorem HardPair.finite (h : HardPair B R S) : (edgeAngles B ∩ Ico 0 360).Finite := by
  let C := crossing B R S
  choose U ho hu hp using fun z : C => cross_patch h z z.2
  obtain ⟨T,hT⟩ := (crossing_compact h).elim_finite_subcover U ho
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hu _⟩)
  apply (T.finite_toSet.image (fun z : C => z.val.1)).subset
  rintro p ⟨he,hp'⟩
  obtain ⟨x,hx,hx'⟩ := h.meets he
  obtain ⟨y,hy,hy'⟩ := h.flip.meets he
  have hz : (p,x,y) ∈ C := ⟨⟨hp'.1,hp'.2.le⟩,hx,hy,hx',hy'⟩
  obtain ⟨z,hz',hw⟩ := mem_iUnion₂.mp (hT hz)
  exact ⟨z,hz',(hp z _ hz hw).symm⟩

end ParallelPlanes
