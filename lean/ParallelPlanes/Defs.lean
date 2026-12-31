-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Core.Basic

@[expose] public section
noncomputable section

open Set HadwigerChromatic
open scoped Classical

namespace ParallelPlanes

abbrev Plane := Euc 2
abbrev Family (t : ℕ) := Fin t → Set Plane

def Bodies {t : ℕ} (C : Family t) : Prop := ∀ i, IsConvexBody (C i)

def Serves {t : ℕ} (C : Family t) (U : Finset Plane) : Prop :=
  ∀ i, IlluminatesSet (C i) U (frontier (C i))

def simultaneous {t : ℕ} (C : Family t) : ℕ :=
  sInf {m | ∃ U : Finset Plane, U.card ≤ m ∧ Serves C U}

/-- The extremal count, defined by its universal upper bound. -/
def planarNumber (t : ℕ) : ℕ :=
  sInf {m | ∀ C : Family t, Bodies C → simultaneous C ≤ m}

def planarValue (t : ℕ) : ℕ :=
  if t = 1 then 4 else if t = 2 then 6 else if t = 3 then 7 else if t = 4 then 9 else 2*t

def threshold (t : ℕ) : ℕ :=
  if t ≤ 4 then t+2 else if t ≤ 10 then t+1 else t

def AttainsAngle (t m : ℕ) (φ : ℝ) : Prop :=
  ∃ C : Family t, Bodies C ∧ (∀ i, HasMinLightAngle (C i) φ) ∧ simultaneous C = m

/-- The same body can contribute several points. Scaling a common light to
unit length preserves illumination, so disjointness can test all directions. -/
def IsPacking {t : ℕ} (C : Family t) (P : Finset (Fin t × Plane)) : Prop :=
  (∀ a ∈ P, a.2 ∈ frontier (C a.1)) ∧
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ ∃ u, Illuminates (C a.1) u a.2 ∧ Illuminates (C b.1) u b.2

def packing {t : ℕ} (C : Family t) : ℕ :=
  sSup {m | ∃ P, IsPacking C P ∧ P.card = m}

def Occurs (t s m : ℕ) : Prop :=
  ∃ C : Family t, Bodies C ∧ packing C = s ∧ simultaneous C = m

def Spectrum (t s m : ℕ) : Prop :=
  (3 ≤ s ∧ s ≤ planarValue t ∧ m = s) ∨ (2 ≤ s ∧ s < threshold t ∧ m = s+1)

section Projection

variable {n : ℕ}
abbrev Project (n : ℕ) := Euc (n+2) →ₗ[ℝ] Euc n

def locations (P : Project n) (K : Set (Euc (n+2))) := P '' K.extremePoints ℝ

def sites (P : Project n) (K : Set (Euc (n+2))) (d : ℕ) :=
  {p ∈ locations P K | fiberDim (r := 2) P K p = d}

def cost (P : Project n) (K : Set (Euc (n+2))) (p : Euc n) :=
  minLights K (fiber (r := 2) P K p)

def FiniteProjection (P : Project n) (K : Set (Euc (n+2))) (B : Set (Euc n)) : Prop :=
  Function.Surjective P ∧ IsConvexBody K ∧ P '' K = B ∧ (locations P K).Finite

def HadwigerBound {d : ℕ} (K : Set (Euc d)) : Prop :=
  illuminationNumber K ≤ 2^d ∧ (illuminationNumber K = 2^d ↔ IsParallelotope K)

def antipodes {d : ℕ} (K : Set (Euc d)) (X : Finset (Euc d)) : Prop :=
  (X : Set (Euc d)) ⊆ K ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ AreCompatible K x y

def groupCount (P : Project n) (K : Set (Euc (n+2))) (B : Set (Euc n)) :=
  minLights B (sites P K 2)

def budget (P : Project n) (K : Set (Euc (n+2))) (B : Set (Euc n)) :=
  2 * (sites P K 2).ncard + 2 * (sites P K 1).ncard + (sites P K 0).ncard +
    2 * groupCount P K B

def Grouping {m : ℕ} (B X : Set (Euc n)) (G : Fin m → Finset (Euc n)) : Prop :=
  (∀ i, (G i).Nonempty ∧ ∃ u, ∀ x ∈ G i, Illuminates B u x) ∧
  Pairwise (fun i j => Disjoint (G i) (G j)) ∧ (⋃ i, (G i : Set (Euc n))) = X

def Assigned (B X : Set (Euc n)) : Prop :=
  ∃ A : Euc n → Finset (Euc n),
    (∀ p ∈ X \ vertSet B, (A p : Set (Euc n)) ⊆ vertSet B ∧
      ((∃ v w, v ≠ w ∧ A p = {v, w} ∧ p ∈ openSegment ℝ v w) ∨
        ((A p).card = 3 ∧ (A p : Set (Euc n)) ⊆ minExposedFace B p))) ∧
    (X \ vertSet B).Pairwise (fun p q => Disjoint (A p) (A q))

end Projection

abbrev Z := ℝ × ℝ
abbrev Space (n : ℕ) := Euc n × Z
def square : Set Z := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
def corners : Set Z := ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)

def FourSides (F : Set Z) : Prop :=
  (∃ a, (0,a) ∈ F) ∧ (∃ a, (1,a) ∈ F) ∧ (∃ a, (a,0) ∈ F) ∧ (∃ a, (a,1) ∈ F)

def Horizontal (F : Set Z) : Prop :=
  ∃ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, (x,a) ∈ F

def Vertical (F : Set Z) : Prop :=
  ∃ b ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (b,y) ∈ F

def FullSide (F : Set Z) : Prop :=
  ∃ a ∈ ({0, 1} : Set ℝ), (∀ x ∈ Icc (0 : ℝ) 1, (x,a) ∈ F) ∨
    (∀ y ∈ Icc (0 : ℝ) 1, (a,y) ∈ F)

/-- For convex fibers a second point on an incident side gives the full interval. -/
def Incident (F : Set Z) (c : Z) : Prop :=
  c ∈ F → ∃ z ∈ F, z ≠ c ∧ (z.1 = c.1 ∨ z.2 = c.2)

def Edge (B L : Set Plane) : Prop :=
  IsExposedFace B L ∧ ∃ x y : Plane, x ≠ y ∧ L = segment ℝ x y

def Paired (B : Set Plane) (k : ℕ) : Prop :=
  IsPolytope B ∧ {L | Edge B L}.ncard = 2*k ∧
    ∀ L, Edge B L → ∃ M, Edge B M ∧ M ≠ L ∧ vectorSpan ℝ L = vectorSpan ℝ M

def BoxImage (K : Set (Space 2)) : Prop :=
  ∃ e : Euc 4 ≃ᵃ[ℝ] Space 2, e '' unitCube 4 = K

variable {n : ℕ}

def slice (K : Set (Space n)) (p : Euc n) : Set Z := {z | (p,z) ∈ K}

def Over (B : Set (Euc n)) (K : Set (Space n)) : Prop :=
  IsConvexBody B ∧ IsConvexBody K ∧ Prod.fst '' K = B

def InSquare (B : Set (Euc n)) (K : Set (Space n)) : Prop :=
  Over B K ∧ K ⊆ B ×ˢ square

def HitsSides (B : Set (Euc n)) (K : Set (Space n)) : Prop :=
  ∀ p ∈ B.extremePoints ℝ, FourSides (slice K p)

def Mixed (B : Set (Euc n)) (K : Set (Space n)) : Prop :=
  ∀ p ∈ B.extremePoints ℝ, Horizontal (slice K p) ∨ Vertical (slice K p)

def locus (K : Set (Space n)) (c : Z) : Set (Euc n) := {p | (p,c) ∈ K}

def outsideCost (B : Set (Euc n)) (H : Set (Euc n)) : ℕ :=
  sSup {m | ∃ R ⊆ B \ H, IsCompact R ∧ minLights B R = m}

def diagonalBudget (B : Set (Euc n)) (K : Set (Space n)) (c d : Z) : ℕ :=
  2 * illuminationNumber B + minLights B (locus K c) + minLights B (locus K d) +
    2 * min (outsideCost B (locus K c)) (outsideCost B (locus K d))

def Crosses (K : Set (Space n)) (f : Z → ℝ) : Prop :=
  (∃ x ∈ K, f x.2 < 0) ∧ ∃ x ∈ K, 0 < f x.2

def Crossed (H : Set (Euc n)) (K : Set (Space n)) : Prop :=
  ∀ p ∈ H, slice K p ⊆ square ∧ Horizontal (slice K p) ∧ Vertical (slice K p)

def Inward (F G : Set (Euc n)) : Prop := ∃ h, ∀ p ∈ G, Illuminates F h p

def aboveSet (K : Set (Space n)) (H : Set (Euc n)) := K ∩ Prod.fst ⁻¹' H

def MissOpposite (B H : Set Plane) (K : Set (Space 2)) : Prop :=
  ∃ (f : Plane →ₗ[ℝ] ℝ) (c : Z), f ≠ 0 ∧ c ∈ corners ∧
    ∀ p ∈ H, ((∀ q ∈ B, f q ≤ f p) ∨ (∀ q ∈ B, f p ≤ f q)) → c ∉ slice K p

end ParallelPlanes
