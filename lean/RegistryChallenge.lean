-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

section
open Set Finset MeasureTheory
open scoped RealInnerProductSpace Classical

namespace HadwigerChromatic

/-- Standard Euclidean space `ℝ^d` equipped with its Euclidean inner product and norm. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section ConvexBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `u` illuminates `x` in `K` if `x + s • u ∈ interior K` for some `s > 0`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A finite set of directions `U` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

/-- Minimum number of directions illuminating `X` in `K`. -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {m : ℕ | ∃ U : Finset E, U.card ≤ m ∧ IlluminatesSet K U X}

/-- The illumination number `I(K)` of a convex body `K`: least number of nonzero directions
illuminating `∂K = frontier K`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

/-- Two points `x, y` are compatible in `K` if a single direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  ∃ u : E, Illuminates K u x ∧ Illuminates K u y

/-- A convex polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- The vertex set (extreme points) of `B`. -/
def vertSet (B : Set E) : Set E :=
  B.extremePoints ℝ

/-- An exposed face of `B` is the maximizer set of a linear functional on `B`. -/
def IsExposedFace (B F : Set E) : Prop :=
  F ⊆ B ∧ ∃ f : E →ₗ[ℝ] ℝ, F = {x ∈ B | ∀ y ∈ B, f y ≤ f x}

/-- A set `K` is centrally symmetric (about some center `c`). -/
def IsCentrallySymmetric (K : Set E) : Prop :=
  ∃ c : E, ∀ x, x ∈ K ↔ (2 : ℝ) • c - x ∈ K

end ConvexBasics

/-- The standard unit cube `[0, 1]^d` in Euclidean `ℝ^d`. -/
def unitCube (d : ℕ) : Set (Euc d) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A parallelotope in `ℝ^d` is an invertible affine image of `[0, 1]^d`. -/
def IsParallelotope {d : ℕ} (K : Set (Euc d)) : Prop :=
  ∃ e : Euc d ≃ᵃ[ℝ] Euc d, e '' unitCube d = K

section Projections

variable {n r : ℕ}

/-- The fiber of `K ⊆ ℝ^{n+r}` over `x ∈ ℝ^n` under linear map `π : ℝ^{n+r} → ℝ^n`. -/
def fiber (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (x : Euc n) :
    Set (Euc (n + r)) :=
  K ∩ π ⁻¹' {x}

/-- The affine dimension of the fiber of `K` over `x`. -/
noncomputable def fiberDim (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (x : Euc n) :
    ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (fiber π K x))

end Projections

/-- Convert degrees to radians. -/
noncomputable def degToRad (θ : ℝ) : ℝ :=
  θ * (Real.pi / 180)

/-- The unit vector on `S^1 ⊂ ℝ^2` at angle `θ` degrees. -/
noncomputable def unitVecDeg (θ : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos (degToRad θ), Real.sin (degToRad θ)]

/-- Open circular arc `(a, a + L)` on `S^1` in degrees. -/
def openArcDeg (a L : ℝ) : Set (Euc 2) :=
  {v : Euc 2 | ∃ θ ∈ Set.Ioo a (a + L), v = unitVecDeg θ}

/-- A planar convex body `C ⊆ ℝ^2` has minimum light angle at least `φ` (degrees) if at every
boundary point `z ∈ ∂C`, the unit illuminating directions contain an open arc of length `φ`. -/
def HasMinLightAngle (C : Set (Euc 2)) (φ : ℝ) : Prop :=
  ∀ z ∈ frontier C, ∃ a : ℝ, openArcDeg a φ ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z}

/-- The minimal exposed face of `B` containing `x`. -/
def minExposedFace {n : ℕ} (B : Set (Euc n)) (x : Euc n) : Set (Euc n) :=
  ⋂₀ {F : Set (Euc n) | IsExposedFace B F ∧ x ∈ F}

end HadwigerChromatic

end

section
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

/-- Theorem 1.1. Exact planar simultaneous illumination number `b(t, 2)` for every `t ≥ 1`,
sharp inclusive minimum light-angle thresholds `45°` (`t = 3`, count `7`) and `30°` (`t = 4`,
count `9`) for `0 < φ ≤ 90`, and the `2t` bound whenever `t ≥ 2` and some body in the family
is a parallelogram. -/
theorem planar_b :
    (∀ t : ℕ, 1 ≤ t → planarNumber t = planarValue t) ∧
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      (AttainsAngle 3 7 φ ↔ φ ≤ 45) ∧ (AttainsAngle 4 9 φ ↔ φ ≤ 30)) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ C : Family t, Bodies C → (∃ i, IsParallelotope (C i)) →
       simultaneous C ≤ 2*t) := by sorry

/-- Theorem 1.2. For a convex body `K ⊆ ℝ^3` and a surjective linear map `P : ℝ^3 → ℝ` with
finitely many projected extreme-point locations, at most three locations yield `I(K) ≤ 8` with
equality iff `K` is a parallelepiped, and at most four locations yield `I(K) ≤ 9`. -/
theorem three_planes {K : Set (Euc 3)} (hK : IsConvexBody K)
    (P : Project 1) (hp : Function.Surjective P) (hf : (locations P K).Finite) :
    ((locations P K).ncard ≤ 3 → HadwigerBound K) ∧
    ((locations P K).ncard ≤ 4 → illuminationNumber K ≤ 9) := by sorry

/-- Theorem 1.4(a). For `n ≥ 2` and a full-dimensional convex polytope `B ⊆ ℝ^n` that is not a
parallelotope and has at most `2^n + 2` vertices, `I(B) ≤ 2^n - 1`. -/
theorem polytope_few_vertices {n : ℕ} (hn : 2 ≤ n) {B : Set (Euc n)}
    (hB : IsConvexBody B) (hp : IsPolytope B) (hnp : ¬ IsParallelotope B)
    (hc : (vertSet B).ncard ≤ 2^n + 2) : illuminationNumber B ≤ 2^n - 1 := by sorry

/-- Theorem 1.4(b). For `n ≥ 2`, a surjective linear projection `P : ℝ^{n+2} → ℝ^n` of a convex
body `K` onto `B = P(K)` with finitely many projected extreme-point locations and at most
`2^n + 1` locations, `K` satisfies Hadwiger's bound and equality characterization, and
`I(K) ≤ 4 · 2^n - 1` whenever `B` is not a parallelotope. -/
theorem one_extra {n : ℕ} {P : Project n} {K : Set (Euc (n+2))} {B : Set (Euc n)}
    (hn : 2 ≤ n) (h : FiniteProjection P K B)
    (hc : (locations P K).ncard ≤ 2^n+1) :
    HadwigerBound K ∧ (¬ IsParallelotope B → illuminationNumber K ≤ 4*2^n-1) := by sorry

/-- Theorem 1.5 (upper bound). For a compact convex body `K ⊆ B × [0, 1]^2` projecting onto a
planar convex body `B ⊆ ℝ^2` whose extreme-base fibers hit all four sides of `[0, 1]^2` and each
contain a horizontal or vertical unit chord, `I(K) ≤ 16`. -/
theorem mixed_bound {B : Set Plane} {K : Set (Space 2)}
    (h : InSquare B K) (hs : HitsSides B K) (hm : Mixed B K) :
    illuminationNumber K ≤ 16 := by sorry

/-- Theorem 1.5 and Theorem 1.9 (parallelotope sufficiency). Every invertible affine image of the
four-dimensional unit cube `[0, 1]^4` in `ℝ^2 × ℝ^2` has illumination number `16`. -/
theorem box_image_number {K : Set (Space 2)} (h : BoxImage K) :
    illuminationNumber K = 16 := by sorry

/-- Theorem 1.6. For `n ≥ 1` and a convex body `K ⊆ B × [0, 1]^2` projecting onto a convex body
`B ⊆ ℝ^n` whose extreme-base fibers hit all four sides of `[0, 1]^2`, both diagonal crossing and
incident-corner hypotheses imply the corresponding corner-localized diagonal bound. -/
theorem diagonal {n : ℕ} {B : Set (Euc n)} {K : Set (Space n)} (hn : 1 ≤ n)
    (h : InSquare B K) (hs : HitsSides B K) :
    (Crosses K (fun z => z.1 + z.2 - 1) →
     (∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,0) ∧ Incident (slice K p) (1,1)) →
       illuminationNumber K ≤ diagonalBudget B K (0,1) (1,0)) ∧
    (Crosses K (fun z => z.1 - z.2) →
     (∀ p ∈ B.extremePoints ℝ, Incident (slice K p) (0,1) ∧ Incident (slice K p) (1,0)) →
       illuminationNumber K ≤ diagonalBudget B K (0,0) (1,1)) := by sorry

/-- Theorem 1.7. For a convex body `K ⊆ B × [0, 1]^2` projecting onto a planar convex body
`B ⊆ ℝ^2` whose extreme-base fibers hit all four sides of `[0, 1]^2` and satisfy the incident
non-isolation condition at every occurring corner, `I(K) ≤ 16`. -/
theorem nonisolated {B : Set Plane} {K : Set (Space 2)}
    (h : InSquare B K) (hs : HitsSides B K)
    (hi : ∀ p ∈ B.extremePoints ℝ, ∀ c ∈ corners, Incident (slice K p) c) :
    illuminationNumber K ≤ 16 := by sorry

/-- Theorem 1.8. For `k ≥ 4`, a paired convex `2k`-gon `B ⊆ ℝ^2`, and a convex body
`K ⊆ B × [0, 1]^2` projecting onto `B` in which every corner of `[0, 1]^2` occurs over every
closed edge of `B`: (a) four-side contacts and mixed unit chords at extreme base points give
`I(K) ≤ 14`, and (b) `k ≥ 8` gives `I(K) ≤ 12` unconditionally. -/
theorem inner_polygon {k : ℕ} (hk : 4 ≤ k) {B : Set Plane} {K : Set (Space 2)}
    (h : InSquare B K) (hp : Paired B k)
    (ho : ∀ L, Edge B L → ∀ c ∈ corners, ∃ p ∈ L, c ∈ slice K p) :
    (HitsSides B K → Mixed B K → illuminationNumber K ≤ 14) ∧
    (8 ≤ k → illuminationNumber K ≤ 12) := by sorry

/-- Theorem 3.1. For every `t ≥ 1`, every family of `t` planar convex bodies satisfies
`packing ≤ simultaneous ≤ packing + 1`, the attained pairs `(s, m)` are exactly `Spectrum t s m`,
and for every `k > 0`, `simultaneous > k → packing > k` holds for all families iff `k = 1` or
`k ≥ threshold t`. -/
theorem spectrum {t : ℕ} (ht : 1 ≤ t) :
    (∀ C : Family t, Bodies C → packing C ≤ simultaneous C ∧ simultaneous C ≤ packing C + 1) ∧
    (∀ s m, Occurs t s m ↔ Spectrum t s m) ∧
    ∀ k : ℕ, 0 < k → ((∀ C : Family t, Bodies C → k < simultaneous C → k < packing C) ↔
      k = 1 ∨ threshold t ≤ k) := by sorry

/-- Theorem 3.2. For `n ≥ 1` and a surjective linear projection `P : ℝ^{n+2} → ℝ^n` of a convex
body `K` onto `B = P(K)` with finitely many projected extreme-point locations: valid-grouping
upper bound, minimum-group budget bound, `I(K) ≤ budget`, equality iff `K` has `budget` pairwise
incompatible extreme points equal to all extreme points of `K`, and both numerical criteria for
Hadwiger's bound and parallelotope rigidity. -/
theorem finite_projection {n : ℕ} (hn : 1 ≤ n) {P : Project n} {K : Set (Euc (n+2))}
    {B : Set (Euc n)} (h : FiniteProjection P K B) :
    (∀ m : ℕ, ∀ G : Fin m → Finset (Euc n), Grouping B (sites P K 2) G →
      illuminationNumber K ≤ 2*(sites P K 1).ncard + (sites P K 0).ncard +
        ∑ i, planarNumber (G i).card) ∧
    (∀ G : Fin (groupCount P K B) → Finset (Euc n), Grouping B (sites P K 2) G →
      2*(sites P K 1).ncard + (sites P K 0).ncard +
        (∑ i, planarNumber (G i).card) ≤ budget P K B) ∧
    illuminationNumber K ≤ budget P K B ∧
    (illuminationNumber K = budget P K B ↔ ∃ X, antipodes K X ∧
      X.card = budget P K B ∧ (X : Set (Euc (n+2))) = K.extremePoints ℝ) ∧
    ((budget P K B ≤ 2^(n+2) ∨ (locations P K).ncard + illuminationNumber B ≤ 2^(n+1)) →
      HadwigerBound K) := by sorry

/-- Theorem 3.3. For `n ≥ 1`, a surjective linear projection `P : ℝ^{n+2} → ℝ^n` of a convex body
`K` onto a convex polytope `B = P(K)` with finitely many projected extreme-point locations and a
disjoint two-vertex or three-vertex assignment `Assigned B (locations P K)`: `I(K) ≤ 4 |vert B|`,
equality produces `4 |vert B|` pairwise incompatible points of `K`, and `|vert B| ≤ 2^n` implies
Hadwiger's bound and parallelotope rigidity. -/
theorem assignment {n : ℕ} (hn : 1 ≤ n) {P : Project n} {K : Set (Euc (n+2))}
    {B : Set (Euc n)} (h : FiniteProjection P K B) (hp : IsPolytope B)
    (ha : Assigned B (locations P K)) :
    illuminationNumber K ≤ 4*(vertSet B).ncard ∧
    (illuminationNumber K = 4*(vertSet B).ncard →
      ∃ X, antipodes K X ∧ X.card = 4*(vertSet B).ncard) ∧
    ((vertSet B).ncard ≤ 2^n → HadwigerBound K) := by sorry

/-- Theorem 3.4(a)–(c). For `n ≥ 1`, a convex body `K ⊆ ℝ^n × ℝ^2` projecting onto a convex body
`B ⊆ ℝ^n`, and a compact subset `H ⊆ B` whose convex hull has nonempty interior and over which all
fibers lie in `[0, 1]^2` with both a horizontal and a vertical unit chord: (a) six ambient lights
suffice over any compact jointly inward subset `G ⊆ H`; (b) `6 I(conv H)` lights suffice over `H`
and `I(K) ≤ 6 I(B)` when `H` contains all projected extreme points; (c) five lights suffice for any
three jointly inward points of `H` when some fiber over `H` equals `[0, 1]^2` and every fiber over
`H` contains a full side of `[0, 1]^2`. -/
theorem universal {n : ℕ} (hn : 1 ≤ n) {B H : Set (Euc n)} {K : Set (Space n)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K) :
    (∀ G ⊆ H, IsCompact G → Inward (convexHull ℝ H) G → minLights K (aboveSet K G) ≤ 6) ∧
    minLights K (aboveSet K H) ≤ 6 * illuminationNumber (convexHull ℝ H) ∧
    (Prod.fst '' K.extremePoints ℝ ⊆ H →
       convexHull ℝ H = B ∧ illuminationNumber K ≤ 6 * illuminationNumber B) ∧
    ((∃ p ∈ H, slice K p = square) → (∀ p ∈ H, FullSide (slice K p)) →
      ∀ G : Finset (Euc n), (G : Set (Euc n)) ⊆ H → G.card = 3 →
      Inward (convexHull ℝ H) G → minLights K (aboveSet K G) ≤ 5) := by sorry

/-- Theorem 3.4(d). In dimension `n = 2`, under the crossed-chord hypotheses of Theorem 3.4 on a
compact subset `H ⊆ B` containing all projected extreme points of `K`, if `B` is not a
parallelogram, every fiber over `H` contains a full side of `[0, 1]^2`, and some corner of
`[0, 1]^2` is missed over both opposite supporting lines of `B` for some nonzero linear functional
(`MissOpposite B H K`), then `I(K) ≤ 15`. -/
theorem universal_planar {B H : Set Plane} {K : Set (Space 2)}
    (h : Over B K) (hH : IsCompact H) (hs : H ⊆ B)
    (hd : (interior (convexHull ℝ H)).Nonempty) (hc : Crossed H K)
    (hnp : ¬ IsParallelotope B) (he : Prod.fst '' K.extremePoints ℝ ⊆ H)
    (hfull : ∀ p ∈ H, FullSide (slice K p)) (hm : MissOpposite B H K) :
    illuminationNumber K ≤ 15 := by sorry

end ParallelPlanes
end
