# Martini and Soltan's (1999) Planar Illumination Problem Is Solved, and Hadwiger's (1957) Conjecture Holds for 4D Convex Hulls of Six Parallel Planar Sets

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/GTKWV.XRSDS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25798055  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773869

## Abstract

Martini and Soltan (1999) asked for the least number $b(t,d)$ of directions that always suffice to illuminate $t$ convex bodies in $\mathbb{R}^d$ at the same time, where the bodies do not hide each other. We solve this problem in the plane: $b(t,2)=4,6,7,9$ for $t=1,2,3,4$, and $b(t,2)=2t$ for all $t\ge 5$. For $t\ge 5$ this improves the upper bound $2t+1$ of Soltan. We also compare the number of directions that $t$ planar bodies need with the largest number of pairwise disjoint intervals of illuminating directions at their boundary points, and we determine all pairs of values that occur. Then we use planar bodies as the fibers of bodies in higher dimensions. Hadwiger's illumination conjecture says that every convex body in $\mathbb{R}^d$ can be illuminated by at most $2^d$ directions, and that only parallelotopes need all $2^d$. In the finite-plane setting, we prove the conjecture with the case of equality for all convex bodies in $\mathbb{R}^4$ whose extreme points lie in at most six parallel two-dimensional planes, that is, for all convex hulls of six parallel planar sets, and for all convex bodies in $\mathbb{R}^{n+2}$, $n\ge 2$, whose extreme points lie in at most $2^n+1$ such planes (with arbitrary planar sections); in $\mathbb{R}^3$, we prove that a convex body whose extreme points lie in at most three parallel planes needs eight directions only if it is a parallelepiped. Beyond finite families of parallel planes, we treat compact convex bodies $K\subseteq B\times[0,1]^2\subset\mathbb{R}^{n+2}$ projecting onto an arbitrary compact convex body $B\subset\mathbb{R}^n$ whose extreme-base fibers meet all four sides of $[0,1]^2$, with no polygonality, finiteness, smoothness, symmetry, or fiber-continuity hypotheses. For every planar convex body $B\subset\mathbb{R}^2$, if every extreme-base fiber contains either a horizontal or a vertical unit chord (with orientation allowed to vary freely across extreme points, subsuming crossed-chord fibers), we prove $I(K)\le 16$, with equality if and only if $K$ is a four-dimensional parallelotope (and $I(K)\le 15$ whenever $B$ is not a parallelogram). Without any unit-chord hypothesis, we establish an all-dimension corner-localized diagonal bound, prove $I(K)\le 16$ in $\mathbb{R}^4$ whenever every corner of $[0,1]^2$ occurring in an extreme-base fiber is non-isolated along an incident side, and for paired convex $2k$-gons in which every corner occurs over every closed edge, prove $I(K)\le 14$ ($k\ge 4$, mixed unit chords) and $I(K)\le 12$ ($k\ge 8$, with no chord or corner-isolation assumption). The proofs are elementary. The conjecture remains open in general.

## Contents

- `paper/simultaneous_illumination_parallel_planes_v2.pdf`: the paper (v2, 82 pages).
- `paper/simultaneous_illumination_parallel_planes_v2.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:45:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982237** (`2026-12-30 01:50:25 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_simultaneous_illumination_parallel_planes/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:45:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
