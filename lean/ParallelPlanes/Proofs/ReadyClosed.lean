-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ParallelPlanes.Five
public import ParallelPlanes.Proofs.ReadyTie
public import ParallelPlanes.Proofs.ReadyLocal
public import ParallelPlanes.Proofs.Perturb

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

open Filter Topology

private lemma continuous_dual_eval {n : ℕ} (v : Space n) :
    Continuous (fun a : Flag n => a.2 v) := by
  have hcont : Continuous (fun f : Dual n => f v) := by
    rw [Metric.continuous_iff]
    intro f ε hε
    have hpos : (0 : ℝ) < ‖v‖ + 1 := by linarith [norm_nonneg v]
    refine ⟨ε / (‖v‖ + 1), div_pos hε hpos, fun g hg => ?_⟩
    rw [dist_eq_norm] at hg ⊢
    calc
      ‖g v - f v‖ = ‖(g - f) v‖ := by simp
      _ ≤ ‖g - f‖ * ‖v‖ := (g - f).le_opNorm v
      _ ≤ ‖g - f‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg (g - f))
      _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hg hpos
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  exact hcont.comp continuous_snd

private lemma eval_dir_nonpos_of_reaches {n : ℕ} {K : Set (Space n)} {p : Euc n} {w d : Z}
    {f : Dual n} (hreach : Reaches (slice K p) w d) (hf : UnitSupport K (p, w) f) :
    f (0, d) ≤ 0 := by
  rcases hreach with ⟨r, hr, hmem⟩
  have hle : f (p, w + r • d) ≤ f (p, w) := hf.2.2 (p, w + r • d) hmem
  have heq : (p, w + r • d) = (p, w) + r • ((0 : Euc n), d) := by
    refine Prod.ext ?_ (by simp)
    simp
  rw [heq, map_add, map_smul, smul_eq_mul] at hle
  have hmul : r * f (0, d) ≤ 0 := by linarith
  by_contra hgt
  have hpos : 0 < f (0, d) := not_le.mp hgt
  linarith [mul_pos hr hpos]

theorem ready_local_test {n : ℕ} {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hc : Crossed H K) (hs : H ⊆ B)
    (hsat : ∃ p ∈ H, slice K p = square)
    {p : Euc n} {z d : Z} {u : Euc n} (hl : Illuminates (convexHull ℝ H) u p)
    (hr : Ready (slice K p) z d) :
    ∀ᶠ w in 𝓝 z, w ∈ slice K p → ∀ f : Dual n, UnitSupport K (p,w) f →
      f (0,d) ≤ 0 ∧ (f (0,d) = 0 → f (u,0) < 0) := by
  have hslice_conv : Convex ℝ (slice K p) := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hmem : a • (p, w₁) + b • (p, w₂) ∈ K := h.2.1.convex hw₁ hw₂ ha hb hab
    have heq : a • (p, w₁) + b • (p, w₂) = (p, a • w₁ + b • w₂) := by
      refine Prod.ext ?_ (by simp)
      calc
        (a • (p, w₁) + b • (p, w₂)).1 = a • p + b • p := by simp
        _ = (a + b) • p := (add_smul a b p).symm
        _ = p := by rw [hab, one_smul]
    rw [heq] at hmem
    exact hmem
  let S : Set (Flag n) := {a : Flag n | UnitSupport K a.1 a.2}
  let C₁ : Set (Flag n) := {a : Flag n | (0 : ℝ) ≤ a.2 ((0 : Euc n), d)}
  let C₂ : Set (Flag n) := {a : Flag n | (0 : ℝ) ≤ a.2 (u, (0 : Z))}
  let C₃ : Set (Flag n) := {a : Flag n | a.1.1 = p}
  let Bad : Set (Flag n) := ((S ∩ C₁) ∩ C₂) ∩ C₃
  have hS : IsCompact S := compact_support h.2.1.isCompact
  have hC₁ : IsClosed C₁ := isClosed_le continuous_const (continuous_dual_eval ((0 : Euc n), d))
  have hC₂ : IsClosed C₂ := isClosed_le continuous_const (continuous_dual_eval (u, (0 : Z)))
  have hC₃ : IsClosed C₃ := isClosed_eq (continuous_fst.comp continuous_fst) continuous_const
  have hBad_comp : IsCompact Bad := ((hS.inter_right hC₁).inter_right hC₂).inter_right hC₃
  let B_fiber : Set Z := (fun a : Flag n => a.1.2) '' Bad
  have hBf_closed : IsClosed B_fiber :=
    (hBad_comp.image (continuous_snd.comp continuous_fst)).isClosed
  have hz_not_mem : z ∉ B_fiber := by
    rintro ⟨⟨⟨q, w⟩, f⟩, ⟨⟨⟨hf, hfd⟩, hfu⟩, hq⟩, hw⟩
    change UnitSupport K (q, w) f at hf
    change (0 : ℝ) ≤ f (0, d) at hfd
    change (0 : ℝ) ≤ f (u, 0) at hfu
    change q = p at hq
    change w = z at hw
    subst hq
    subst hw
    have hle : f (0, d) ≤ 0 := eval_dir_nonpos_of_reaches hr.2.1 hf
    have heq : f (0, d) = 0 := le_antisymm hle hfd
    have hlt : f (u, 0) < 0 := ready_tie h hc hs hsat hl hr.2.2 hf heq
    linarith
  have hgood : ∀ᶠ w in 𝓝 z, w ∉ B_fiber :=
    hBf_closed.isOpen_compl.mem_nhds hz_not_mem
  have hloc : ∀ᶠ w in 𝓝 z, w ∈ slice K p → Reaches (slice K p) w d :=
    reaches_local hslice_conv hr.1 hr.2.1
  filter_upwards [hloc, hgood] with w hw_reach hw_good
  intro hw_mem f hf
  have hle : f (0, d) ≤ 0 := eval_dir_nonpos_of_reaches (hw_reach hw_mem) hf
  refine ⟨hle, fun hzero => ?_⟩
  by_contra hnot
  have hge : (0 : ℝ) ≤ f (u, 0) := not_lt.mp hnot
  exact hw_good ⟨((p, w), f), ⟨⟨⟨hf, le_of_eq hzero.symm⟩, hge⟩, rfl⟩, rfl⟩

end ParallelPlanes
