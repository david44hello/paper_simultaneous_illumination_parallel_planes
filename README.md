# Martini and Soltan's (1999) Planar Illumination Problem Is Solved, and Hadwiger's (1957) Conjecture Holds for 4D Convex Hulls of Six Parallel Planar Sets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/GTKWV.XRSDS  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25820833  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773869

## Abstract

Martini and Soltan (1999) asked for the least number b(t,d) of directions that always suffice to illuminate t convex bodies in ℝᵈ at the same time, where the bodies do not hide each other. We solve this problem in the plane: b(t,2) = 4, 6, 7, 9 for t = 1, 2, 3, 4, and b(t,2) = 2t for all t ≥ 5. For t ≥ 5 this improves the upper bound 2t + 1 of Soltan. We also compare the number of directions that t planar bodies need with the largest number of pairwise disjoint intervals of illuminating directions at their boundary points, and we determine all pairs of values that occur. Then we use planar bodies as the fibers of bodies in higher dimensions. Hadwiger's illumination conjecture says that every convex body in ℝᵈ can be illuminated by at most 2ᵈ directions, and that only parallelotopes need all 2ᵈ. In the finite-plane setting, we prove the conjecture with the case of equality for all convex bodies in ℝ⁴ whose extreme points lie in at most six parallel two-dimensional planes, that is, for all convex hulls of six parallel planar sets, and for all convex bodies in ℝ^(n+2), n ≥ 2, whose extreme points lie in at most 2ⁿ + 1 such planes (with arbitrary planar sections); in ℝ³, we prove that a convex body whose extreme points lie in at most three parallel planes needs eight directions only if it is a parallelepiped. Beyond finite families of parallel planes, we treat compact convex bodies K ⊆ B × [0,1]² ⊂ ℝ^(n+2) projecting onto an arbitrary compact convex body B ⊂ ℝⁿ whose extreme-base fibers meet all four sides of [0,1]², with no polygonality, finiteness, smoothness, symmetry, or fiber-continuity hypotheses. For every planar convex body B ⊂ ℝ², if every extreme-base fiber contains either a horizontal or a vertical unit chord (with orientation allowed to vary freely across extreme points, subsuming crossed-chord fibers), we prove I(K) ≤ 16, with equality if and only if K is a four-dimensional parallelotope (and I(K) ≤ 15 whenever B is not a parallelogram). Without any unit-chord hypothesis, we establish an all-dimension corner-localized diagonal bound, prove I(K) ≤ 16 in ℝ⁴ whenever every corner of [0,1]² occurring in an extreme-base fiber is non-isolated along an incident side, and for paired convex 2k-gons in which every corner occurs over every closed edge, prove I(K) ≤ 14 (k ≥ 4, mixed unit chords) and I(K) ≤ 12 (k ≥ 8, with no chord or corner-isolation assumption). Finally, for every paired convex 2k-gon B ⊂ ℝ² (k ≥ 2, meaning opposite edges are parallel, with no edge-length symmetry) and any compact convex body K ⊆ B × [0,1]² ⊂ ℝ⁴ projecting onto B whose vertex fibers meet all four sides of [0,1]², we prove I(K) ≤ 16 with no unit-chord, corner non-isolation, or full-edge corner assumption (with equality for parallelogram bases k = 2 if and only if K is a four-dimensional parallelotope). The proofs are elementary. The conjecture remains open in general.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

This is a partial Lean 4 formalization of version 3 of the paper: it proves `14` compared declarations in `RegistryChallenge.lean` (`14` unconditional and `0` conditional, using only Lean's three standard axioms, with no external theorems, computations, custom axioms, or unproved steps of this paper's own proof assumed) covering `9` of the `13` main theorems in full (Theorems 1.1, 1.2, 1.6, 1.7, 1.8, 3.1, 3.2, 3.3, and 3.4) together with Theorems 1.4(a) and 1.4(b) and the upper bound (`16`) and parallelotope sufficiency in Theorem 1.5. Not formalized in Lean: Theorem 1.3 (six parallel two-planes in dimension four, mentioned in the title), Theorems 1.4(c) and 1.4(d), the strict bound (`15`) and converse rigidity in Theorem 1.5, and Theorem 1.9 (seven supporting results are listed separately in `CLAIM_MAP.tsv` and checked in `PrintAxioms.lean`). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, omissions, and verification instructions.

Theorem numbers as in version 3 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_simultaneous_illumination_parallel_planes/

## Contents

- `paper/simultaneous_illumination_parallel_planes_v3.pdf`: the paper (v3, 145 pages).
- `paper/simultaneous_illumination_parallel_planes_v3.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 3 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`lean/NOTICE`](lean/NOTICE) for reused geometry modules.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:45:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:00:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982400** (`2026-12-31 04:39:14 UTC`)
- **`lean_v3`** — [`timestamps/lean_v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/lean_v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/lean_v3/SHA256SUMS.txt) (366 files: lean/) | RFC 3161 (DigiCert): `2026-12-31 20:07:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982512** (`2026-12-31 20:53:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
