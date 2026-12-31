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

/-! ## Section 1: Convex bodies, illumination, polytopes, and parallelotopes -/

section ConvexBasics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body is a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `u` illuminates `x` in `K` if `x + s • u ∈ interior K` for some `s > 0`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A nonzero vector `u` relatively illuminates `x` in `K` inside its affine hull
if `x + s • u ∈ intrinsicInterior ℝ K` for some `s > 0`. -/
def RelIlluminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ intrinsicInterior ℝ K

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

/-- Two points `x, y ∈ K` are antipodal (incompatible) in `K` if some linear functional
attains its minimum on `K` at `x` and its strictly larger maximum on `K` at `y`. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ f : E →ₗ[ℝ] ℝ, f x < f y ∧ ∀ z ∈ K, f x ≤ f z ∧ f z ≤ f y

/-- A convex polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- The vertex set (extreme points) of `B`. -/
def vertSet (B : Set E) : Set E :=
  B.extremePoints ℝ

/-- An exposed face of `B` is the maximizer set of a linear functional on `B`. -/
def IsExposedFace (B F : Set E) : Prop :=
  F ⊆ B ∧ ∃ f : E →ₗ[ℝ] ℝ, F = {x ∈ B | ∀ y ∈ B, f y ≤ f x}

/-- The 1-skeleton (vertex-edge graph) of a polytope `B`: two distinct vertices `p, q` are
adjacent iff the closed segment `[p, q]` is an exposed face of `B`. -/
def polytopeGraph (B : Set E) : SimpleGraph (vertSet B) where
  Adj p q := p.1 ≠ q.1 ∧ ∃ f : E →ₗ[ℝ] ℝ, {x ∈ B | ∀ y ∈ B, f y ≤ f x} = segment ℝ p.1 q.1
  symm := ⟨fun p q h => ⟨h.1.symm, let ⟨f, hf⟩ := h.2; ⟨f, hf.trans (segment_symm ℝ p.1 q.1)⟩⟩⟩
  loopless := ⟨fun _p h => h.1 rfl⟩

/-- Explicit compatible matching predicate: `(p, q)` gives `m` pairwise disjoint unordered pairs
of distinct compatible vertices of `B`. -/
def IsCompatibleMatching (B : Set E) {m : ℕ} (p q : Fin m → E) : Prop :=
  (∀ i, p i ∈ vertSet B ∧ q i ∈ vertSet B ∧ AreCompatible B (p i) (q i)) ∧
  Function.Injective (Sum.elim p q)

/-- The vertices of `B` not covered by the compatible matching `(p, q)`. -/
def unmatchedVerts (B : Set E) {m : ℕ} (p q : Fin m → E) : Set E :=
  vertSet B \ (Set.range p ∪ Set.range q)

/-- `B` admits a compatible matching of size `m`: `m` pairwise disjoint unordered pairs of
distinct vertices of `B`, each pair compatible in `B`. -/
def HasCompatibleMatching (B : Set E) (m : ℕ) : Prop :=
  ∃ (p q : Fin m → E), IsCompatibleMatching B p q

/-- A nonzero outward supporting linear functional of `K` at `z ∈ K`. -/
def IsOutwardNormal (K : Set E) (z : E) (f : E →ₗ[ℝ] ℝ) : Prop :=
  z ∈ K ∧ f ≠ 0 ∧ ∀ y ∈ K, f y ≤ f z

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

/-- `K ⊆ ℝ^{n+r}` is affinely a product of `B ⊆ ℝ^n` and `F ⊆ ℝ^r`. -/
def IsAffineProduct {n r : ℕ} (K : Set (Euc (n + r))) (B : Set (Euc n)) (F : Set (Euc r)) :
    Prop :=
  ∃ e : Euc (n + r) ≃ᵃ[ℝ] Euc n × Euc r, e '' K = B ×ˢ F

/-- `K ⊆ ℝ^{n+r}` is affinely a product of `B ⊆ ℝ^n` and an `r`-dimensional parallelotope (box). -/
def IsAffineProductWithBox {n r : ℕ} (K : Set (Euc (n + r))) (B : Set (Euc n)) : Prop :=
  ∃ F : Set (Euc r), IsParallelotope F ∧ IsAffineProduct K B F

/-- An `n`-polytope `B ⊆ ℝ^n` is simplicial if every proper exposed face of `B` is a simplex
(its extreme points are affinely independent). -/
def IsSimplicialPolytope {n : ℕ} (B : Set (Euc n)) : Prop :=
  IsConvexBody B ∧ IsPolytope B ∧
    ∀ F : Set (Euc n), IsExposedFace B F → F ≠ B →
      AffineIndependent ℝ (Subtype.val : vertSet F → Euc n)

/-! ## Section 2: Projections, fibers, restricted normals, and cap radii -/

section Projections

variable {n r : ℕ}

/-- The fiber of `K ⊆ ℝ^{n+r}` over `x ∈ ℝ^n` under linear map `π : ℝ^{n+r} → ℝ^n`. -/
def fiber (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (x : Euc n) :
    Set (Euc (n + r)) :=
  K ∩ π ⁻¹' {x}

/-- The fiber translated to the kernel `ker π` using a basepoint `z₀`. -/
def fiberInKer (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (z₀ : Euc (n + r)) :
    Set (LinearMap.ker π) :=
  {v : LinearMap.ker π | z₀ + (v : Euc (n + r)) ∈ K}

/-- The affine dimension of the fiber of `K` over `x`. -/
noncomputable def fiberDim (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (x : Euc n) :
    ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (fiber π K x))

/-- A fiber over `x` is full-dimensional in `ker π` if it contains a point `z₀` whose
translated fiber in `ker π` is a convex body (nonempty interior in `ker π`). -/
def HasFullFiber (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r))) (x : Euc n) : Prop :=
  ∃ z₀ ∈ fiber π K x, IsConvexBody (fiberInKer π K z₀)

/-- Normalized nonzero restrictions of outward supporting functionals of `K` at `z` to
`E = ker π`, represented as unit vectors in `E` via the inherited Euclidean inner product. -/
def restrictedNormals (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r)))
    (z : Euc (n + r)) : Set (LinearMap.ker π) :=
  {u : LinearMap.ker π | ‖u‖ = 1 ∧
    ∃ N : Euc (n + r) →ₗ[ℝ] ℝ, IsOutwardNormal K z N ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v : LinearMap.ker π, N (v : Euc (n + r)) = c * inner ℝ u v}

/-- `restrictedNormals π K z` lies inside a closed spherical cap of angular radius `β ≥ 0`
(radians), measured via geodesic angular distance `Real.arccos (inner ℝ u c) ≤ β`.
Equivalent to `Real.cos β ≤ inner ℝ u c` on `[0, π]`, without cosine wrap-around outside `[0, π]`.
Automatically holds when `restrictedNormals π K z = ∅` (whenever `r ≥ 1`, since `S^{r-1} ≠ ∅`). -/
def HasCapRadiusBound (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r)))
    (z : Euc (n + r)) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∃ c : LinearMap.ker π, ‖c‖ = 1 ∧
    ∀ u ∈ restrictedNormals π K z, Real.arccos (inner ℝ u c) ≤ β

/-- The cap radius `β(z) ∈ [0, π]` (in radians) of `restrictedNormals π K z`, with `0` when
`restrictedNormals π K z = ∅`. -/
noncomputable def capRadius (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r)))
    (z : Euc (n + r)) : ℝ :=
  if (restrictedNormals π K z).Nonempty then
    sInf {β : ℝ | 0 ≤ β ∧ β ≤ Real.pi ∧ HasCapRadiusBound π K z β}
  else 0

end Projections

/-! ## Section 3: Graph parameters -/

section Graphs

/-- A simple graph has at least one edge. -/
def HasEdge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.Adj u v

/-- A simple graph is bipartite iff it is 2-colorable. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Colorable 2

/-- A finite simple graph is `d`-degenerate if its vertices have an ordering in which every
vertex has at most `d` earlier neighbors. -/
def IsDegenerate {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ V),
    ∀ i : Fin m,
      (Finset.univ.filter fun j : Fin m => j < i ∧ G.Adj (e j) (e i)).card ≤ d

/-- The circumference parameter `ℓ` of a finite simple graph: the length of a longest simple
cycle in `G`, with `ℓ = 2` if `G` is a forest (has no cycles). -/
noncomputable def longestCycleParam {V : Type*} (G : SimpleGraph V) : ℕ :=
  max 2 (sSup {k : ℕ | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k})

/-- The finite chromatic number as a natural number (returns `0` if not finitely colorable). -/
noncomputable def finChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {q : ℕ | G.Colorable q}

/-- Complete `q`-partite graph with `k` vertices in each part (`Fin q × Fin k`). -/
def completeMultipartiteGraph (q k : ℕ) : SimpleGraph (Fin q × Fin k) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

end Graphs

/-! ## Section 4: Planar degree geometry, orthant transversals, and Part I invariants -/

/-- Convert degrees to radians. -/
noncomputable def degToRad (θ : ℝ) : ℝ :=
  θ * (Real.pi / 180)

/-- The unit vector on `S^1 ⊂ ℝ^2` at angle `θ` degrees. -/
noncomputable def unitVecDeg (θ : ℝ) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos (degToRad θ), Real.sin (degToRad θ)]

/-- Open circular arc `(a, a + L)` on `S^1` in degrees. -/
def openArcDeg (a L : ℝ) : Set (Euc 2) :=
  {v : Euc 2 | ∃ θ ∈ Set.Ioo a (a + L), v = unitVecDeg θ}

/-- Closed circular arc `[a, a + L]` on `S^1` in degrees. -/
def closedArcDeg (a L : ℝ) : Set (Euc 2) :=
  {v : Euc 2 | ∃ θ ∈ Set.Icc a (a + L), v = unitVecDeg θ}

/-- Restricted normal-arc bound `α` (in degrees, `0 ≤ α < 180`) for planar kernels `r = 2`:
`restrictedNormals π K z` lies in a closed circular arc of length `α` (cap radius `α/2` deg). -/
def HasRestrictedNormalArcBound {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (K : Set (Euc (n + 2))) (z : Euc (n + 2)) (α : ℝ) : Prop :=
  HasCapRadiusBound π K z (degToRad (α / 2))

/-- Largest open circular gap (in degrees, `∈ [0, 360]`) of a finite set of vectors on `S^1`. -/
noncomputable def circularGapDeg (L : Finset (Euc 2)) : ℝ :=
  sSup {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧ ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)}

/-- A planar convex body `C ⊆ ℝ^2` has minimum light angle at least `φ` (degrees) if at every
boundary point `z ∈ ∂C`, the unit illuminating directions contain an open arc of length `φ`. -/
def HasMinLightAngle (C : Set (Euc 2)) (φ : ℝ) : Prop :=
  ∀ z ∈ frontier C, ∃ a : ℝ, openArcDeg a φ ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z}

/-- A vertex fiber of `K ⊆ ℝ^{n+2}` over `x` is full and has minimum light angle at least `φ`
(degrees) under some (equivalently any) linear isometry `ℝ^2 ≃ₗᵢ ker π`. -/
def HasFiberMinLightAngle {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n) (K : Set (Euc (n + 2)))
    (x : Euc n) (φ : ℝ) : Prop :=
  ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (z₀ : Euc (n + 2)),
    z₀ ∈ fiber π K x ∧
    IsConvexBody (ι ⁻¹' fiberInKer π K z₀) ∧
    HasMinLightAngle (ι ⁻¹' fiberInKer π K z₀) φ

/-- Sign `+1` for `true`, `-1` for `false`. -/
def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The open orthant in `ℝ^r` cut out by `r` linear forms `f` with sign pattern `σ`. -/
def openOrthant {r : ℕ} (f : Fin r → (Euc r →ₗ[ℝ] ℝ)) (σ : Fin r → Bool) : Set (Euc r) :=
  {v : Euc r | ∀ i : Fin r, 0 < signVal (σ i) * f i v}

/-- The closed orthant in `ℝ^r` cut out by `r` linear forms `f` with sign pattern `σ`. -/
def closedOrthant {r : ℕ} (f : Fin r → (Euc r →ₗ[ℝ] ℝ)) (σ : Fin r → Bool) : Set (Euc r) :=
  {v : Euc r | ∀ i : Fin r, 0 ≤ signVal (σ i) * f i v}

/-- A choice of `2^r` unit vectors, one in each open orthant of `f`. -/
def IsOrthantTransversal {r : ℕ} (f : Fin r → (Euc r →ₗ[ℝ] ℝ))
    (L : (Fin r → Bool) → Euc r) : Prop :=
  ∀ σ : Fin r → Bool, ‖L σ‖ = 1 ∧ L σ ∈ openOrthant f σ

/-- A choice of `2^r` unit vectors, one in each closed orthant of `f`. -/
def IsClosedOrthantTransversal {r : ℕ} (f : Fin r → (Euc r →ₗ[ℝ] ℝ))
    (L : (Fin r → Bool) → Euc r) : Prop :=
  ∀ σ : Fin r → Bool, ‖L σ‖ = 1 ∧ L σ ∈ closedOrthant f σ

/-- An orthant transversal is antipodally paired if opposite orthants receive opposite vectors. -/
def IsAntipodalList {r : ℕ} (L : (Fin r → Bool) → Euc r) : Prop :=
  ∀ σ : Fin r → Bool, L (fun i => !(σ i)) = -L σ

/-- The finite list of `2^r` vectors from a transversal `L`. -/
noncomputable def transversalSet {r : ℕ} (L : (Fin r → Bool) → Euc r) : Finset (Euc r) :=
  Finset.univ.image L

/-- A full-dimensional convex body `C ⊆ ℝ^r` is orthant-transversal for a basis of `r`
linearly independent forms `f` if every open-orthant transversal of `f` illuminates `∂C`. -/
def IsOrthantTransversalBody {r : ℕ} (f : Fin r → (Euc r →ₗ[ℝ] ℝ)) (C : Set (Euc r)) : Prop :=
  LinearIndependent ℝ f ∧ IsConvexBody C ∧
    ∀ L : (Fin r → Bool) → Euc r, IsOrthantTransversal f L →
      IlluminatesSet C (transversalSet L) (frontier C)

/-- A pair of linearly independent forms on `ℝ^2` whose four open orthants all have angular
width at least `φ` degrees. -/
def HasOrthantWidth (f : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)) (φ : ℝ) : Prop :=
  LinearIndependent ℝ f ∧ ∀ σ : Fin 2 → Bool, ∃ a : ℝ, openArcDeg a φ ⊆ openOrthant f σ

/-- A vertex fiber of `K ⊆ ℝ^{n+r}` over `x` is full-dimensional and orthant-transversal for
the prescribed linear isometry `ι : ℝ^r ≃ₗᵢ ker π` and basis of `r` linear forms `f`. -/
def HasFiberOrthantTransversalWith {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r)))
    (x : Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π) (f : Fin r → (Euc r →ₗ[ℝ] ℝ)) : Prop :=
  ∃ z₀ ∈ fiber π K x, IsOrthantTransversalBody f (ι ⁻¹' fiberInKer π K z₀)

/-- A vertex fiber of `K ⊆ ℝ^{n+r}` over `x` is full-dimensional and orthant-transversal for
some basis of `r` independent linear forms on `ker π` (identified via `ι : ℝ^r ≃ₗᵢ ker π`). -/
def HasFiberOrthantTransversal {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n) (K : Set (Euc (n + r)))
    (x : Euc n) : Prop :=
  ∃ (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π) (f : Fin r → (Euc r →ₗ[ℝ] ℝ)),
    HasFiberOrthantTransversalWith π K x ι f

/-- A vertex fiber of `K ⊆ ℝ^{n+2}` over `x` is full and orthant-transversal for a basis of
open orthants of sector width at least `φ` degrees. -/
def HasFiberOrthantWidth {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n) (K : Set (Euc (n + 2)))
    (x : Euc n) (φ : ℝ) : Prop :=
  ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (f : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)),
    HasOrthantWidth f φ ∧ HasFiberOrthantTransversalWith π K x ι f

/-- Maximum joint circular gap (in degrees) across all edges of `G`. -/
noncomputable def maxEdgeGap {V : Type*} (G : SimpleGraph V) (L : V → Finset (Euc 2)) : ℝ :=
  sSup {g : ℝ | ∃ u v : V, G.Adj u v ∧ g = circularGapDeg (L u ∪ L v)}

/-- Minimax worst-case joint edge gap `g(G)` for planar open-orthant transversals. -/
noncomputable def orthantGap {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ f : V → Fin 2 → (Euc 2 →ₗ[ℝ] ℝ),
    (∀ u, LinearIndependent ℝ (f u)) ∧
    t = sInf {m : ℝ | ∃ L : V → (Fin 2 → Bool) → Euc 2,
      (∀ u, IsOrthantTransversal (f u) (L u)) ∧
      m = maxEdgeGap G (fun u => transversalSet (L u))}}

/-- Antipodally-paired variant of `orthantGap G`. -/
noncomputable def orthantGapAntipodal {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ f : V → Fin 2 → (Euc 2 →ₗ[ℝ] ℝ),
    (∀ u, LinearIndependent ℝ (f u)) ∧
    t = sInf {m : ℝ | ∃ L : V → (Fin 2 → Bool) → Euc 2,
      (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
      m = maxEdgeGap G (fun u => transversalSet (L u))}}

/-- Minimax worst-case joint edge gap `g_φ(G)` for planar orthants of sector width `≥ φ`. -/
noncomputable def orthantGapWidth {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ f : V → Fin 2 → (Euc 2 →ₗ[ℝ] ℝ),
    (∀ u, HasOrthantWidth (f u) φ) ∧
    t = sInf {m : ℝ | ∃ L : V → (Fin 2 → Bool) → Euc 2,
      (∀ u, IsOrthantTransversal (f u) (L u)) ∧
      m = maxEdgeGap G (fun u => transversalSet (L u))}}

/-- Antipodally-paired variant of `orthantGapWidth φ G`. -/
noncomputable def orthantGapWidthAntipodal {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ f : V → Fin 2 → (Euc 2 →ₗ[ℝ] ℝ),
    (∀ u, HasOrthantWidth (f u) φ) ∧
    t = sInf {m : ℝ | ∃ L : V → (Fin 2 → Bool) → Euc 2,
      (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
      m = maxEdgeGap G (fun u => transversalSet (L u))}}

/-- Guaranteed gain `Δ(G) = 90 - g(G)`. -/
noncomputable def deltaOrth {V : Type*} (G : SimpleGraph V) : ℝ :=
  90 - orthantGap G

/-- Guaranteed gain `Δ_φ(G) = 90 - g_φ(G)`. -/
noncomputable def deltaOrthWidth {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  90 - orthantGapWidth φ G

/-- Antipodally-paired variant `Δ_φ^{\mathrm{ant}}(G) = 90 - g_φ^{\mathrm{ant}}(G)`. -/
noncomputable def deltaOrthWidthAntipodal {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  90 - orthantGapWidthAntipodal φ G

/-- A list of at most four unit vectors in `ℝ^2` illuminating a planar convex body `C`
(representing any choice of four unit rays, allowing repeated directions). -/
def IsFourUnitIllum (C : Set (Euc 2)) (L : Finset (Euc 2)) : Prop :=
  L.card ≤ 4 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ IlluminatesSet C L (frontier C)

/-- An antipodally paired list of four distinct unit vectors in `ℝ^2` illuminating `C`. -/
def IsFourUnitIllumAntipodal (C : Set (Euc 2)) (L : Finset (Euc 2)) : Prop :=
  L.card = 4 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ IlluminatesSet C L (frontier C) ∧ ∀ u ∈ L, -u ∈ L

/-- Minimax worst-case joint edge gap `g_body(G)` for arbitrary full planar convex bodies. -/
noncomputable def bodyGap {V : Type*} (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u)) ∧
    t = sInf {m : ℝ | ∃ L : V → Finset (Euc 2),
      (∀ u, IsFourUnitIllum (C u) (L u)) ∧
      m = maxEdgeGap G L}}

/-- Minimax worst-case joint edge gap `g(φ, G)` for planar bodies of minimum light angle `≥ φ`. -/
noncomputable def bodyGapAngle {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
    t = sInf {m : ℝ | ∃ L : V → Finset (Euc 2),
      (∀ u, IsFourUnitIllum (C u) (L u)) ∧
      m = maxEdgeGap G L}}

/-- Guaranteed gain `Δ(φ, G) = 90 - g(φ, G)`. -/
noncomputable def deltaBodyAngle {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  90 - bodyGapAngle φ G

/-- Antipodally-paired variant of `bodyGapAngle φ G`. Meaningful for `60 < φ ≤ 90` (where every
admissible body admits an orthogonal cross; for `φ ≤ 60`, equilateral triangles have no
antipodal 4-ray illuminating list). -/
noncomputable def bodyGapAngleAntipodal {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
    t = sInf {m : ℝ | ∃ L : V → Finset (Euc 2),
      (∀ u, IsFourUnitIllumAntipodal (C u) (L u)) ∧
      m = maxEdgeGap G L}}

/-- Antipodally-paired variant `Δ^{\mathrm{ant}}(φ, G) = 90 - g^{\mathrm{ant}}(φ, G)`
(meaningful for `60 < φ ≤ 90`). -/
noncomputable def deltaBodyAngleAntipodal {V : Type*} (φ : ℝ) (G : SimpleGraph V) : ℝ :=
  90 - bodyGapAngleAntipodal φ G

/-- The `q`-chromatic infimal gain `Δ_q(φ) = inf_{χ(G) = q} Δ(φ, G)` over all finite simple
graphs on `Fin m` with an edge and chromatic number `q`. -/
noncomputable def deltaChromatic (q : ℕ) (φ : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    HasEdge G ∧ finChromaticNumber G = q ∧ t = deltaBodyAngle φ G}

/-- `k_orth(φ) = ⌈90 / φ⌉`. -/
noncomputable def kOrth (φ : ℝ) : ℕ :=
  Nat.ceil (90 / φ)

/-- `k_body(φ)`: the least positive integer congruent to `1 (mod 3)` with `k ≥ 30 / (φ - 60)`. -/
noncomputable def kBody (φ : ℝ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k % 3 = 1 ∧ 30 / (φ - 60) ≤ (k : ℝ)}

/-- Critical angle `t_q` from Theorem 1.1: `0, 45, 360/7, 54, 60`. -/
noncomputable def criticalAngle (q : ℕ) : ℝ :=
  if q = 2 then 0
  else if q = 3 then 45
  else if q = 4 then 360 / 7
  else if q = 5 then 54
  else 60

/-- `s` (in degrees) is a missed start at length `90` of `L` if `(s, s + 90)` contains no ray of `L`. -/
def IsMissedStart90 (L : Finset (Euc 2)) (s : ℝ) : Prop :=
  Disjoint (L : Set (Euc 2)) (openArcDeg s 90)

/-- `s` (in degrees) is a missed start at gain `η` of `L` if some open arc of length strictly
greater than `90 - η` starting at `s` contains no ray of `L`. -/
def IsMissedStartGain (L : Finset (Euc 2)) (η s : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Disjoint (L : Set (Euc 2)) (openArcDeg s (90 - η + δ))

/-- A `360`-periodic open subset `U ⊆ ℝ` (representing an open subset of the `360`-circle `S^1`). -/
def IsOpenCircleSet (U : Set ℝ) : Prop :=
  IsOpen U ∧ ∀ θ : ℝ, θ + 360 ∈ U ↔ θ ∈ U

/-- Lebesgue measure (in degrees) of a `360`-periodic subset of `ℝ`. -/
noncomputable def circleMeasureDeg (U : Set ℝ) : ℝ :=
  (MeasureTheory.volume (U ∩ Set.Ico (0 : ℝ) 360)).toReal

/-- `U` is a working set for `φ` if `U` is a `360`-periodic open set such that every planar
convex body of minimum light angle `≥ φ` admits four illuminating unit rays whose missed starts
at length `90` all lie in `U`. -/
def IsWorkingSet (φ : ℝ) (U : Set ℝ) : Prop :=
  IsOpenCircleSet U ∧
    ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
      ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ ∀ s : ℝ, IsMissedStart90 L s → s ∈ U

/-- `U` is a working set at uniform gain `η ∈ (0, 90)` for `φ`. -/
def IsWorkingSetGain (φ η : ℝ) (U : Set ℝ) : Prop :=
  0 < η ∧ η < 90 ∧ IsOpenCircleSet U ∧
    ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
      ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ ∀ s : ℝ, IsMissedStartGain L η s → s ∈ U

/-- Infimal Lebesgue measure `M(φ)` (in degrees) of all working sets for `φ`. -/
noncomputable def universalStartMeasure (φ : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ U : Set ℝ, IsWorkingSet φ U ∧ t = circleMeasureDeg U}

/-- Infimal Lebesgue measure (in degrees) of all working sets at gain `η` for `φ`. -/
noncomputable def universalStartMeasureGain (φ η : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ U : Set ℝ, IsWorkingSetGain φ η U ∧ t = circleMeasureDeg U}

/-! ## Section 5: Three-dimensional and higher-dimensional kernel definitions (Part II) -/

/-- The critical bipyramid inradius constant `R = √(3/7)`. -/
noncomputable def R_const : ℝ :=
  Real.sqrt (3 / 7)

/-- Support function `h_L(y) = max_{u ∈ L} ⟪y, u⟫` of a finite set `L ⊆ ℝ^r`. -/
noncomputable def supportFunc {r : ℕ} (L : Finset (Euc r)) (y : Euc r) : ℝ :=
  if h : L.Nonempty then L.sup' h (fun u => inner ℝ y u) else 0

/-- Centered inradius `r(L) = min_{y ∈ S^{r-1}} h_L(y)` of a finite set `L ⊆ ℝ^r`. -/
noncomputable def centeredInradius {r : ℕ} (L : Finset (Euc r)) : ℝ :=
  sInf {t : ℝ | ∃ y : Euc r, ‖y‖ = 1 ∧ t = supportFunc L y}

/-- The unit regular hexagonal bipyramid in `ℝ^3`: two antipodal poles `±e_3` and six regular
equatorial hexagon vertices `(cos(kπ/3), sin(kπ/3), 0)`. -/
noncomputable def regHexBipyramid : Finset (Euc 3) :=
  let polePos : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  let poleNeg : Euc 3 := WithLp.toLp 2 ![0, 0, -1]
  let eqVert (k : Fin 6) : Euc 3 :=
    WithLp.toLp 2 ![Real.cos ((k : ℝ) * Real.pi / 3), Real.sin ((k : ℝ) * Real.pi / 3), 0]
  {polePos, poleNeg} ∪ Finset.univ.image eqVert

/-- The twelve unit outward facet normals of `regHexBipyramid`. -/
noncomputable def regHexBipyramidNormals : Finset (Euc 3) :=
  let normal (p : Fin 6 × Bool) : Euc 3 :=
    let θ := ((p.1 : ℝ) + 1 / 2) * Real.pi / 3
    WithLp.toLp 2 ![2 * Real.cos θ / Real.sqrt 7,
                    2 * Real.sin θ / Real.sqrt 7,
                    signVal p.2 * Real.sqrt 3 / Real.sqrt 7]
  Finset.univ.image normal

/-- Minimum centered inradius of edge unions `L_x ∪ L_y` over edges `{x, y}` of `G`. -/
noncomputable def minEdgeInradius {V : Type*} (G : SimpleGraph V) (L : V → Finset (Euc 3)) : ℝ :=
  sInf {t : ℝ | ∃ x y : V, G.Adj x y ∧ t = centeredInradius (L x ∪ L y)}

/-- Existence of valid open-orthant transversals on `G` whose edge unions all have centered
inradius strictly greater than `ρ`. -/
def HasStrictEdgeInradiusGain {V : Type*} (G : SimpleGraph V)
    (f : V → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) (ρ : ℝ) : Prop :=
  ∃ L : V → (Fin 3 → Bool) → Euc 3,
    (∀ x, IsOrthantTransversal (f x) (L x)) ∧
    ∀ x y : V, G.Adj x y → ρ < centeredInradius (transversalSet (L x) ∪ transversalSet (L y))

/-- Extremal pairwise orthant-transversal inradius `Γ(G)` in `ℝ^3`. -/
noncomputable def gammaGraph {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ f : V → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ),
    (∀ x, LinearIndependent ℝ (f x)) ∧
    t = sSup {m : ℝ | ∃ L : V → (Fin 3 → Bool) → Euc 3,
      (∀ x, IsOrthantTransversal (f x) (L x)) ∧
      m = minEdgeInradius G (fun x => transversalSet (L x))}}

/-- A Vandermonde basis of three linear forms `x ↦ x_0 + s_i x_1 + s_i^2 x_2` for three
distinct real numbers `s_0, s_1, s_2`. -/
def IsVandermondeBasis (f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)) : Prop :=
  ∃ s : Fin 3 → ℝ, Function.Injective s ∧
    ∀ (i : Fin 3) (x : Euc 3), f i x = x 0 + s i * x 1 + (s i) ^ 2 * x 2

/-- Constant-Vandermonde variant of `Γ(G)` from Theorem 10.3(b). -/
noncomputable def gammaGraphVandermonde {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ),
    IsVandermondeBasis f ∧
    t = sSup {m : ℝ | ∃ L : V → (Fin 3 → Bool) → Euc 3,
      (∀ x, IsOrthantTransversal f (L x)) ∧
      m = minEdgeInradius G (fun x => transversalSet (L x))}}

/-- An `n`-polytope `B` admits a two-list base cover with `b` extras. -/
def HasTwoListBaseCover {n : ℕ} (B : Set (Euc n)) (b : ℕ) : Prop :=
  ∃ (vColor : vertSet B → Bool) (vDir : vertSet B → Euc n)
    (eColor : Fin b → Bool) (eDir : Fin b → Euc n),
    (∀ p : vertSet B, Illuminates B (vDir p) p.1) ∧
    (∀ x ∈ B \ vertSet B, ∀ c : Bool,
      (∃ p : vertSet B, vColor p = c ∧ Illuminates B (vDir p) x) ∨
      (∃ j : Fin b, eColor j = c ∧ Illuminates B (eDir j) x))

/-- Two polytopes `A, A' ⊆ ℝ^r` have the same normal fan: for every linear functional `f`,
its maximizer sets on `A` and `A'` correspond to the same equivalence classes of functionals
(i.e. `f₁` and `f₂` share the same maximizer face on `A` iff they do on `A'`). -/
def HasSameNormalFan {r : ℕ} (A A' : Set (Euc r)) : Prop :=
  ∀ f₁ f₂ : Euc r →ₗ[ℝ] ℝ,
    ({x ∈ A | ∀ y ∈ A, f₁ y ≤ f₁ x} = {x ∈ A | ∀ y ∈ A, f₂ y ≤ f₂ x}) ↔
    ({x ∈ A' | ∀ y ∈ A', f₁ y ≤ f₁ x} = {x ∈ A' | ∀ y ∈ A', f₂ y ≤ f₂ x})

/-- `Q ⊆ ℝ^{n₁ + n₂}` is a normal-fan composition of polytopes `B' ⊆ ℝ^{n₁}` and `A ⊆ ℝ^{n₂}`. -/
def IsNormalFanComposition {n₁ n₂ : ℕ} (Q : Set (Euc (n₁ + n₂)))
    (B' : Set (Euc n₁)) (A : Set (Euc n₂)) : Prop :=
  IsConvexBody Q ∧ IsPolytope Q ∧ IsConvexBody B' ∧ IsPolytope B' ∧
    IsConvexBody A ∧ IsPolytope A ∧
    ∃ (π : Euc (n₁ + n₂) →ₗ[ℝ] Euc n₁) (ι : Euc n₂ ≃ₗᵢ[ℝ] LinearMap.ker π),
      Function.Surjective π ∧
      π '' Q = B' ∧
      (∀ z ∈ vertSet Q, π z ∈ vertSet B') ∧
      (∀ p ∈ vertSet B', ∃ z₀ ∈ fiber π Q p,
        IsConvexBody (ι ⁻¹' fiberInKer π Q z₀) ∧
        HasSameNormalFan (ι ⁻¹' fiberInKer π Q z₀) A)

/-- An `n`-polytope `B ⊆ ℝ^n` is an affine copy of a binary `n`-polytope (`vert(B') ⊆ {0, 1}^n`). -/
def IsAffineBinaryPolytope {n : ℕ} (B : Set (Euc n)) : Prop :=
  IsConvexBody B ∧ IsPolytope B ∧
    ∃ (e : Euc n ≃ᵃ[ℝ] Euc n) (B' : Set (Euc n)),
      e '' B' = B ∧
      (∀ x ∈ vertSet B', ∀ i : Fin n, x i = 0 ∨ x i = 1)

/-- An `n`-polytope `B ⊆ ℝ^n` is a realization of a combinatorial `n`-cube: its face lattice
(ordered by inclusion of exposed faces) is isomorphic to that of `[0, 1]^n`. -/
def IsCombinatorialCube {n : ℕ} (B : Set (Euc n)) : Prop :=
  IsConvexBody B ∧ IsPolytope B ∧
    Nonempty ({F : Set (Euc n) // IsExposedFace B F} ≃o
      {F : Set (Euc n) // IsExposedFace (unitCube n) F})

/-- Polytopes built from positive-dimensional affine binary polytopes and realizations of
combinatorial cubes by iterated normal-fan composition (and affine equivalence). -/
inductive IsBinaryCubeTower : ∀ {n : ℕ}, Set (Euc n) → Prop
  | binary {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)} (h : IsAffineBinaryPolytope B) :
      IsBinaryCubeTower B
  | cube {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)} (h : IsCombinatorialCube B) :
      IsBinaryCubeTower B
  | affine {n : ℕ} {B B' : Set (Euc n)} (e : Euc n ≃ᵃ[ℝ] Euc n)
      (h : IsBinaryCubeTower B) (he : e '' B = B') : IsBinaryCubeTower B'
  | comp {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {Q : Set (Euc (n₁ + n₂))}
      {B' : Set (Euc n₁)} {A : Set (Euc n₂)}
      (hB : IsBinaryCubeTower B') (hA : IsBinaryCubeTower A)
      (hcomp : IsNormalFanComposition Q B' A) : IsBinaryCubeTower Q

/-- Minimum number `N_r(β)` of unit vectors in `ℝ^r` with centered inradius strictly greater
than `sin β`. -/
noncomputable def capCoveringNumber (r : ℕ) (β : ℝ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ ∃ L : Finset (Euc r),
    L.card = N ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ Real.sin β < centeredInradius L}

/-- A planar triangle is the convex hull of three points in `ℝ^2`. -/
def IsTriangle (T : Set (Euc 2)) : Prop :=
  ∃ a b c : Euc 2, T = convexHull ℝ ({a, b, c} : Set (Euc 2))

/-- Exact clique gain value `Δ_φ(K_q)` from Theorem 3.2(a), omitting `φ / (q - 2)` when `q = 2`. -/
noncomputable def orthantCliqueVal (q : ℕ) (φ : ℝ) : ℝ :=
  if Odd q then
    min (90 / (q : ℝ)) (φ / ((q : ℝ) - 1))
  else if q = 2 then
    min (90 / 2) ((90 + φ) / 3)
  else
    min (90 / (q : ℝ)) (min (φ / ((q : ℝ) - 2)) ((90 + φ) / (2 * (q : ℝ) - 1)))

/-- Orientation-preserving linear isometry (rotation) of `ℝ^3`. -/
def IsRotation3 (U : Euc 3 ≃ₗᵢ[ℝ] Euc 3) : Prop :=
  LinearMap.det U.toLinearMap = 1

/-- The minimal exposed face of `B` containing `x`. -/
def minExposedFace {n : ℕ} (B : Set (Euc n)) (x : Euc n) : Set (Euc n) :=
  ⋂₀ {F : Set (Euc n) | IsExposedFace B F ∧ x ∈ F}

/-- Independence number of the subgraph of `G` induced on a subset `S` (`0` if `S = ∅`). -/
noncomputable def indepNumberOn {V : Type*} (G : SimpleGraph V) (S : Set V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, (I : Set V) ⊆ S ∧
    (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = k}

/-- A vertex fiber over `p` is an `r`-dimensional box (parallelotope) inside `ker π`. -/
def IsBoxFiber {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    (K : Set (Euc (n + r))) (p : Euc n) : Prop :=
  ∃ z₀ ∈ fiber π K p, IsParallelotope (ι ⁻¹' fiberInKer π K z₀)

/-- Coordinate linear forms `f` defining a box fiber of `K` over `p` (each opposite facet pair
is cut out by `a_i ≤ f_i(v) ≤ b_i`). -/
def IsBoxOrthantForms {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π) (K : Set (Euc (n + r))) (p : Euc n)
    (f : Fin r → (Euc r →ₗ[ℝ] ℝ)) : Prop :=
  LinearIndependent ℝ f ∧
    ∃ z₀ ∈ fiber π K p, ∃ a b : Fin r → ℝ,
      (∀ i, a i < b i) ∧ ι ⁻¹' fiberInKer π K z₀ = {v : Euc r | ∀ i, f i v ∈ Set.Icc (a i) (b i)}

/-- `L` is a set of `2^r` unit vectors in `ℝ^r` whose image under `ι` relatively illuminates the
entire fiber `K_p = fiber π K p`. -/
def HasRelUnitIllum {n r : ℕ} (π : Euc (n + r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π) (K : Set (Euc (n + r))) (p : Euc n)
    (L : Finset (Euc r)) : Prop :=
  L.card = 2 ^ r ∧ (∀ u ∈ L, ‖u‖ = 1) ∧
    ∀ z ∈ fiber π K p, ∃ u ∈ L, RelIlluminates (fiber π K p) (ι u) z

end HadwigerChromatic

end

open HadwigerChromatic
namespace Projection

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n r d : ℕ}

def Sharp (K : Set (Euc d)) : Prop :=
  illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K)

def width (P : Euc (n+1) →ₗ[ℝ] Euc n) (K : Set (Euc (n+1))) (p : Euc n) : ℝ :=
  Metric.diam (fiber P K p)

def short (P : Euc (n+1) →ₗ[ℝ] Euc n) (K : Set (Euc (n+1))) (p : Euc n) : Prop :=
  ∃ q ∈ P '' K, width P K p < width P K q

def intermediate (P : Euc (n+1) →ₗ[ℝ] Euc n) (K : Set (Euc (n+1))) : Set (Euc n) :=
  {p ∈ vertSet (P '' K) | 0 < width P K p ∧ short P K p}

def shortCount (P : Euc (n+1) →ₗ[ℝ] Euc n) (K : Set (Euc (n+1))) : ℕ :=
  (intermediate P K).ncard

def Hits (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r))) (S : Finset (Euc n)) : Prop :=
  ∀ x ∈ closure (P '' {z ∈ K.extremePoints ℝ | P z ∉ vertSet (P '' K)}),
    x ∉ vertSet (P '' K) → ∃ p ∈ S, p ∈ minExposedFace (P '' K) x

def relCount (F : Set (Euc d)) : ℕ :=
  if Module.finrank ℝ (vectorSpan ℝ F) = 0 then 1 else
  sInf {k | ∃ D : Finset (Euc d), D.card ≤ k ∧ ∀ z ∈ F, ∃ u ∈ D, RelIlluminates F u z}

def charge (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r))) (p : Euc n) : ℕ :=
  relCount (fiber P K p) + if fiberDim P K p = r then 0 else r - fiberDim P K p + 1

def VertexList (P : Euc (n+r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P)
    (K : Set (Euc (n+r))) (p : Euc n) (D : Finset (Euc r)) : Prop :=
  D.Nonempty ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
  D.card + (if fiberDim P K p = 0 then 1 else 0) ≤ charge P K p ∧
  (0 < fiberDim P K p → ∀ z ∈ fiber P K p, ∃ u ∈ D, RelIlluminates (fiber P K p) (ι u) z)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n r : ℕ}

def OneRay (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r))) : Prop :=
  ∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → (restrictedNormals P K z).Subsingleton
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n r : ℕ}

def FiberSharp (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) (K : Set (Euc (n+r))) : Prop :=
  ∀ p ∈ vertSet (P '' K), 0 < fiberDim P K p →
    relCount (fiber P K p) ≤ 2 ^ fiberDim P K p ∧
    (fiberDim P K p = r → relCount (fiber P K p) = 2^r → IsBoxFiber P ι K p)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n r : ℕ}

def FrameCap (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (K : Set (Euc (n+r))) (z : Euc (n+r)) (β : ℝ) : Prop :=
  ∃ c : Euc r, ‖c‖ = 1 ∧ ∀ u ∈ restrictedNormals P K z,
    ∃ a : Euc r, ‖a‖ = 1 ∧ Real.cos β ≤ inner ℝ a c ∧
      ∃ l : ℝ, 0 < l ∧ ∀ d, inner ℝ u (T d) = l * inner ℝ a d

def FramedTolerance (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (T : Euc r ≃ₗ[ℝ] LinearMap.ker P) (K : Set (Euc (n+r))) (β : ℝ) : Prop :=
  0 ≤ β ∧ β < Real.pi/2 ∧
  (∀ z ∈ K.extremePoints ℝ, P z ∉ vertSet (P '' K) → FrameCap P T K z β) ∧
  ∀ p ∈ vertSet (P '' K), ∃ D : Finset (Euc r),
    D.Nonempty ∧ (∀ d ∈ D, ‖d‖ = 1) ∧ Real.sin β < centeredInradius D ∧
    D.card + (if fiberDim P K p = 0 then 1 else 0) ≤ charge P K p ∧
    (0 < fiberDim P K p → ∀ z ∈ fiber P K p, ∃ d ∈ D, RelIlluminates (fiber P K p) (T d) z)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

abbrev Corner (n : ℕ) := Finset (Fin n)

variable {n : ℕ} {V : Finset (Corner n)}

def bits (A : Corner n) : Euc n :=
  WithLp.toLp 2 (fun i => if i ∈ A then (1 : ℝ) else 0)

def parity (A : Corner n) : Bool := decide (A.card % 2 = 0)

def Downward (V : Finset (Corner n)) : Prop :=
  ∀ A ∈ V, ∀ B, B ⊆ A → B ∈ V

def missing (V : Finset (Corner n)) : Finset (Corner n) := Finset.univ \ V

def minimalMissing (V : Finset (Corner n)) : Finset (Corner n) :=
  (missing V).filter fun A => ∀ B, B ⊂ A → B ∈ V
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n : ℕ} {V : Finset (Corner n)} {A B w t : Corner n}

def toggle (w : Corner n) (i : Fin n) := if i ∈ w then w.erase i else insert i w

def MissingDegree (V : Finset (Corner n)) (Δ : ℕ) : Prop :=
  ∀ w ∈ missing V, (Finset.univ.filter fun i => toggle w i ∈ missing V).card ≤ Δ
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n : ℕ} {V : Finset (Corner n)} {A B w t : Corner n}

def IndependentMissing (V : Finset (Corner n)) : Prop :=
  ∀ w ∈ missing V, ∀ i : Fin n, toggle w i ∈ V
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {d n : ℕ}

def restrictBits (f : Fin d ↪ Fin n) (A : Corner n) : Corner d :=
  Finset.univ.filter fun i => f i ∈ A

def projectsProperly (V : Finset (Corner n)) (I : Corner n) : Prop :=
  ∃ w : Corner n, ∀ u ∈ V, ∃ i ∈ I, ¬ (i ∈ u ↔ i ∈ w)

def finalCoordinates (V : Finset (Corner n)) (I : Corner n) : Prop :=
  projectsProperly V I ∧ ∀ i ∈ I, ¬ projectsProperly V (I.erase i)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

def slack {n : ℕ} (B : Set (Euc n)) (b : ℕ) : ℤ :=
  2 * (2 : ℤ) ^ n - 2 * (vertSet B).ncard - b
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

inductive Tower : ∀ {n : ℕ}, Set (Euc n) → ℕ → Prop → Prop
  | lists {n b : ℕ} {B : Set (Euc n)}
      (hl : HasTwoListBaseCover B b) (h : 0 ≤ slack B b) :
      Tower B b (0 < slack B b)
  | graph {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
      (hc : IsConvexBody B) (hp : IsPolytope B)
      (T : Finset (vertSet B)) (color : vertSet B → Bool)
      (h : ∀ p q, p ∉ T → q ∉ T → (polytopeGraph B).Adj p q → color p ≠ color q)
      (hb : 2 * (vertSet B).ncard + T.card ≤ 2 * 2^n) : Tower B T.card (0 < slack B T.card)
  | compose {n r a b : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
      {Q : Set (Euc (n+r))} {B : Set (Euc n)} {A : Set (Euc r)} {x y : Prop}
      (hf : IsNormalFanComposition Q B A) (hb : Tower B b x) (ha : Tower A a y) :
      Tower Q ((vertSet A).ncard * b + (vertSet B).ncard * a) (x ∨ y)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n : ℕ}

structure IntervalHull (P : Euc (n+1) →ₗ[ℝ] Euc n) (Q : Set (Euc (n+1)))
    (B : Set (Euc n)) : Prop where
  onto : Function.Surjective P
  source : IsConvexBody Q
  target : IsConvexBody B
  poly : IsPolytope Q
  basePoly : IsPolytope B
  image : P '' Q = B
  vertices : ∀ z ∈ vertSet Q, P z ∈ vertSet B

variable {P : Euc (n+1) →ₗ[ℝ] Euc n} {Q : Set (Euc (n+1))} {B : Set (Euc n)}

def IntervalHull.base (H : IntervalHull P Q B) (p : vertSet Q) : vertSet B :=
  ⟨P p.1, H.vertices _ p.2⟩

def IntervalHull.singles (H : IntervalHull P Q B) : Finset (vertSet B) :=
  letI : Fintype (vertSet B) := (show (vertSet B).Finite by
    obtain ⟨S,hS⟩ := H.basePoly
    rw [hS]
    exact S.finite_toSet.subset extremePoints_convexHull_subset).fintype
  Finset.univ.filter fun p : vertSet B => ¬ 0 < width P Q p.1

def half {m : ℕ} (x y : Euc m) := (1/2 : ℝ) • (x+y)

def ProperOnSingles (H : IntervalHull P Q B) (T : Finset (vertSet B)) (χ : vertSet B → Bool) :=
  T ⊆ H.singles ∧ ∀ u ∈ H.singles, ∀ v ∈ H.singles,
    u ∉ T → v ∉ T → (polytopeGraph B).Adj u v → χ u ≠ χ v

def marks {V : Type} (Z T : Finset V) (χ : V → Bool) :=
  Z.image (fun x => (x,χ x)) ∪ T.image (fun x => (x,!χ x))

def groups {V : Type} (Z T : Finset V) (χ color : V → Bool) :=
  (marks Z T χ).image (fun xp => (xp.2,color xp.1))
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n : ℕ}

def differences (x y : Corner n) : Corner n :=
  Finset.univ.filter fun i => ¬ (i ∈ x ↔ i ∈ y)

def hamming (x y : Corner n) := (differences x y).card

def SeparatedHoles (V : Finset (Corner n)) (paint : Corner n → Bool) : Prop :=
  ∀ x ∈ missing V, ∀ y ∈ missing V,
    hamming x y ≠ 2 ∧ (hamming x y = 4 → paint x ≠ paint y)
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

open HadwigerChromatic

variable {n b : ℕ}

def ParityOffers (V : Finset (Corner n)) (φ : Euc n ≃ᵃ[ℝ] Euc n) (B : Set (Euc n))
    (ec : Fin b → Bool) (ed : Fin b → Euc n) :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → parity x = parity y →
    (∃ r ∈ V, ∃ t ∈ V, parity r ≠ parity x ∧ parity t ≠ parity x ∧
      bits r + bits t = bits x + bits y) ∨
    ∃ i, ec i ≠ parity x ∧ Illuminates B (ed i) (half (φ (bits x)) (φ (bits y)))

structure BinaryModel (V : Finset (Corner n)) (φ : Euc n ≃ᵃ[ℝ] Euc n) (B : Set (Euc n))
    (code : vertSet B → Corner n) : Prop where
  mem : ∀ x, code x ∈ V
  value : ∀ x, φ (bits (code x)) = x.val
  onto : ∀ x ∈ V, ∃ p, code p = x

variable {V : Finset (Corner n)} {φ : Euc n ≃ᵃ[ℝ] Euc n} {B : Set (Euc n)}
    {code : vertSet B → Corner n}
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {n : ℕ} {P : Euc (n+1) →ₗ[ℝ] Euc n} {K : Set (Euc (n+1))}

def SparseZeros (P : Euc (n+1) →ₗ[ℝ] Euc n) (K : Set (Euc (n+1))) :=
  (∀ p ∈ vertSet (P '' K), 0 < width P K p) ∨
  ∃ C : Finset (vertSet (P '' K)), 2*C.card <
    {p ∈ vertSet (P '' K) | ¬ 0 < width P K p}.ncard ∧
    ∀ p q : vertSet (P '' K), (polytopeGraph (P '' K)).Adj p q →
       0 < width P K p.1 ∨ 0 < width P K q.1 ∨ p ∈ C ∨ q ∈ C
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

open Metric

variable {d : ℕ} {K L Q : Set (Euc d)}

def Sandwich (K Q : Set (Euc d)) (t : ℝ)
    (A : Euc d →L[ℝ] Euc d) (a b : Euc d) : Prop :=
  1 ≤ t ∧ Function.Bijective A ∧ K ⊆ (fun x => A x + a) '' Q ∧
    ∀ x ∈ Q, ∃ y ∈ K, A x + a = t • y + b

def factors (K Q : Set (Euc d)) := {t : ℝ | ∃ A a b, Sandwich K Q t A a b}

def bm (K Q : Set (Euc d)) := sInf (factors K Q)
end

section
open Set Filter MeasureTheory HadwigerChromatic

open scoped Topology RealInnerProductSpace BigOperators Classical

open Metric

variable {d : ℕ} {K L : Set (Euc d)}

def LocalCube (d : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ B : Set (Euc d), IsConvexBody B →
    bm B (unitCube d) ≠ 1 → bm B (unitCube d) ≤ 1+η →
    illuminationNumber B ≤ 2^d - 1
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

abbrev Eucl (r : ℕ) := EuclideanSpace ℝ (Fin r)

abbrev Forms (r : ℕ) := Eucl r ≃ₗ[ℝ] (Fin r → ℝ)

abbrev Sign (r : ℕ) := Fin r → Bool

variable {r : ℕ}

def opposite (s : Sign r) : Sign r := fun i => !(s i)

def InCell (A : Forms r) (s : Sign r) (u : Eucl r) : Prop :=
  ‖u‖ = 1 ∧ ∀ i, if s i then 0 < A u i else A u i < 0

def Transversal (symm : Bool) (A : Forms r) (v : Sign r → Eucl r) : Prop :=
  (∀ s, InCell A s (v s)) ∧ (symm = true → ∀ s, v (opposite s) = -v s)

def Supports (U : Set (Eucl r)) (ρ : ℝ) : Prop :=
  ∀ y : Eucl r, ‖y‖ = 1 → ∃ u ∈ U, ρ ≤ ⟪y, u⟫

def Extras (symm : Bool) (m : ℕ) (S : Finset (Eucl r)) : Prop :=
  S.card ≤ m ∧ (∀ u ∈ S, ‖u‖ = 1) ∧ (symm = true → ∀ u ∈ S, -u ∈ S)

def Achievable {p : ℕ} (symm : Bool) (A : Fin p → Forms r) (m : ℕ) (ρ : ℝ) : Prop :=
  ∃ (v : Fin p → Sign r → Eucl r) (S : Finset (Eucl r)),
    (∀ i, Transversal symm (A i) (v i)) ∧ Extras symm m S ∧
    Supports ((⋃ i, range (v i)) ∪ (S : Set (Eucl r))) ρ

def radius (symm : Bool) (r p m : ℕ) : ℝ :=
  sInf (range fun A : Fin p → Forms r => sSup {ρ | Achievable symm A m ρ})

def single (symm : Bool) (r : ℕ) := radius symm r 1 0
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def nextBlock (h d : ℕ) : ℕ :=
  if h < 2 then 1 else if d = 2 then 2 else
    let k := min (h/2) d
    if k+1 = d then k-1 else k

def blockPrice (h k : ℕ) : ℝ :=
  if k = 2 then (cos (Real.pi / 2^h) ^ 2)⁻¹ else min (k:ℝ) 4
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def blockTotal (h d : ℕ) : ℝ :=
  let k := nextBlock h d
  if 0 < k ∧ k ≤ d then blockPrice h k + blockTotal (h+k) (d-k) else 0
termination_by d
decreasing_by omega
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def Ablock (r : ℕ) := blockTotal 0 r

def Prescribed (r : ℕ) (R : ℝ) : Prop :=
  ∀ (A : Forms r) (ε : ℝ), 0 < ε →
    ∃ (v : Sign r → Eucl r) (L : Finset (Sign r)), Transversal true A v ∧
      L.card ≤ 2^(r-1) ∧ (∀ s ∈ L, opposite s ∈ L) ∧ Supports (v '' (L : Set (Sign r))) (R - ε)
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

variable {r : ℕ}

def harmonicMass (r : ℕ) := ∑ i : Fin r, (i.val+1:ℝ)⁻¹
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

open HadwigerChromatic

def ShortPoly {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) (K : Set (Euc (n+r))) (p : Euc n) (k : ℕ) :=
  ∃ z₀ ∈ fiber P K p, ∃ C : Set (Euc r), C = ι ⁻¹' fiberInKer P K z₀ ∧
    IsConvexBody C ∧ IsPolytope C ∧ (vertSet C).ncard + k ≤ 2^r+2

def MixedFiber {n r : ℕ} (P : Euc (n+r) →ₗ[ℝ] Euc n)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker P) (K : Set (Euc (n+r))) (p : Euc n) (k : ℕ) :=
  HasFiberOrthantTransversal P K p ∨
  relCount (fiber P K p) + k ≤ 2^r ∨ ShortPoly P ι K p k
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def f (z : ℝ) : ℝ := -log (1-z)

def base (b : ℝ) : ℝ := 1 - exp (-2*b)

def budget (c t : ℝ) : ℝ := 2 * (binEntropy t + c) / (1-t)

def curve (c t : ℝ) : ℝ := (1-t) * (1 - exp (-budget c t))

def peak (c : ℝ) : ℝ := sSup (curve c '' Icc 0 (1/2))

def critical (c : ℝ) : ℝ := -log (1 - peak c) / 2

def cost (z : ℝ → ℝ) : ℝ := ∫ x in Icc (0 : ℝ) 1, f (z x)

def Admissible (c b : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc 0 1) ∧ MapsTo z (Icc 0 1) (Ico 0 1) ∧
    (cost z < 2*b ∨ ∃ t ∈ Ioc (0 : ℝ) (1/2),
      (∀ x ∈ Icc 0 t, z x = 0) ∧ cost z < 2*(c + binEntropy t))

def Prob (μ : Measure ℝ) : Prop := IsProbabilityMeasure μ ∧ μ (Icc 0 1) = 1

def reward (μ : Measure ℝ) (z : ℝ → ℝ) : ℝ := ∫ x in Icc (0 : ℝ) 1, z x ∂μ

def testValue (c b : ℝ) (μ : Measure ℝ) : ℝ :=
  sSup {v | ∃ z, Admissible c b z ∧ reward μ z = v}

def value (c b : ℝ) : ℝ :=
  if b = 0 then 0 else sInf {v | ∃ μ, Prob μ ∧ testValue c b μ = v}

def D (u : ℝ) := log (2*u) - 1

def J (U S : ℝ) : ℝ := ∫ u in U..S, (D u)⁻¹

def correction (U S : ℝ) := J U S - log (D S)
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def surplus (W : ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ x in Icc t 1, max (W x - u) 0

def tailLog (W : ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ x in Icc t 1, max (log (W x/u)) 0

def truncate (W : ℝ → ℝ) (q x : ℝ) := W (max x q)

structure BackwardSolution (c T : ℝ) (R s W : ℝ → ℝ) : Prop where
  time : T ∈ Ioo 0 (1/2)
  root : ∀ t ∈ Ioo (0 : ℝ) (1/2), 1 < R t ∧ R t - 1 - log (R t) = 2 * log ((1-t)/t)
  pos : ∀ t ∈ Ioc 0 T, 0 < s t
  cont : ContinuousOn s (Ioc 0 T)
  weight : ContinuousOn W (Ioc 0 1)
  terminal : ∀ x ∈ Icc T 1, W x = 1 / peak c
  factor : ∀ t ∈ Ioc 0 T, W t = R t * s t
  equation : ∀ t ∈ Ioc 0 T, surplus W t (s t) = 1

def threshold (W : ℝ → ℝ) (q : ℝ) :=
  sInf {u : ℝ | 0 < u ∧ surplus (truncate W q) 0 u = 1}

def clipRate (W : ℝ → ℝ) (q : ℝ) :=
  tailLog (truncate W q) 0 (threshold W q) / 2
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def GoodThreshold (W : ℝ → ℝ) (q : ℝ) : Prop :=
  0 < threshold W q ∧ surplus (truncate W q) 0 (threshold W q) = 1 ∧
  ∀ u, 0 < u → surplus (truncate W q) 0 u = 1 → u = threshold W q

variable {c T : ℝ} {R s W : ℝ → ℝ}
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def ValidCut (c T q : ℝ) := q ∈ Icc (0:ℝ) T ∧ (q = 0 → 0 < c)

variable {c T : ℝ} {R s W : ℝ → ℝ}
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

def cutMass (W : ℝ → ℝ) (q : ℝ) := ∫ x in Icc (0:ℝ) 1, truncate W q x

variable {c T : ℝ} {R s W : ℝ → ℝ}
end

section
open Set Filter MeasureTheory Real

open scoped Topology RealInnerProductSpace BigOperators Classical

open HadwigerChromatic

variable {n r : ℕ}

def FaceData (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r)))
    (V : Finset (Euc n)) (F : Finset (Finset (Euc n))) :=
  (V : Set (Euc n)) = vertSet (P '' K) ∧ (∀ f ∈ F, f ⊆ V) ∧
    ∀ x ∈ closure (P '' {z ∈ K.extremePoints ℝ | P z ∉ vertSet (P '' K)}),
      x ∉ vertSet (P '' K) → ∃ f ∈ F, ∀ p ∈ f, p ∈ minExposedFace (P '' K) x

def LimitCaps (P : Euc (n+r) →ₗ[ℝ] Euc n) (K : Set (Euc (n+r))) (β : ℝ) :=
  ∀ z : ℕ → Euc (n+r), ∀ x,
    (∀ j, z j ∈ K.extremePoints ℝ) → (∀ j, P (z j) ∉ vertSet (P '' K)) →
    Tendsto z atTop (𝓝 x) → P x ∉ vertSet (P '' K) →
    ∀ θ : ℝ, β < θ → θ < Real.pi/2 → ∀ᶠ j in atTop, HasCapRadiusBound P K (z j) θ

def LargeFaces {X : Type} (r p : ℕ) (F : Finset (Finset X)) :=
  (∀ f ∈ F, r^3*p+1 ≤ f.card) ∧
  (F.card:ℝ) * (2*(r:ℝ)+1)^r * exp (-(r:ℝ)^3) < 1

def BigConclusion (K : Set (Euc (n+r))) (B : Set (Euc n)) :=
  illuminationNumber K ≤ 2^r * (vertSet B).ncard ∧
  (illuminationNumber K = 2^r * (vertSet B).ncard →
    IsAffineProductWithBox (r := r) K B) ∧
  ((vertSet B).ncard ≤ 2^n → Sharp K)
end

end Projection
