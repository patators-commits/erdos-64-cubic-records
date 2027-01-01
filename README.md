# Erdős Problem #64 (Power-of-Two Cycles): Explicit Cubic Witness Graphs for $f(5) \le 378$ and $f(6) \le 8\,980$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25640356.svg)](https://doi.org/10.5281/zenodo.25640356)
[![Palomar PALOMAR-2026-12-21-000018](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000018.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000018&version=1)
[![Palomar PALOMAR-2026-12-21-000019](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000019.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1)

**Author:** Aleksei Voskresenskii (ORCID [`0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))  
**Pure-Kernel Lean 4 (`v4.37.0`) Extremal Formalization:** [`PALOMAR-2026-12-21-000018`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000018&version=1) ([`patators-commits/erdos-64-extremal-records`](https://github.com/patators-commits/erdos-64-extremal-records))  
**Companion Lean 4 (`v4.37.0`) Structural Formalization:** [`PALOMAR-2026-12-21-000019`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019&version=1) ([`patators-commits/erdos-64-structural`](https://github.com/patators-commits/erdos-64-structural))

---

## Summary of Results

Erdős and Gyárfás (1995; Erdős 1997, [Erdős Problem #64](https://www.erdosproblems.com/64)) asked whether every finite simple graph of minimum degree at least $3$ contains a simple cycle of length $2^k$ for some $k \ge 2$. Following Exoo (2013) and Garcia (*arXiv:2609.04686*, September 2026), let $f(m)$ denote the smallest order of a nonempty $3$-regular (cubic) simple graph containing no simple cycle of length $2^k$ for any $2 \le k \le m$.

This repository provides explicit, SHA-256-pinned edge lists and a zero-dependency `< 2s` Python 3 certificate verifier (`verify_certificates.py`) establishing two new upper bounds:

| $m$ | Forbidden $2^k$-cycles | Previous Best Published Bound | **New Certified Bound** | Base Cubic Cage & Mixed Gadget Assignment |
| :-: | :--- | :--- | :--- | :--- |
| **$5$** | $\{4, 8, 16, 32\}$ | $f(5) \le 450$ (Exoo 2013; Garcia 2026) | **$f(5) \le 378$** (`-72` vertices) | Tutte–Coxeter $(3,8)$-cage $\mathrm{TC}_{30}$ ($30$ vertices): $21 \times H_{15} + 9 \times H_7 = 378$ |
| **$6$** | $\{4, 8, 16, 32, 64\}$ | $f(6) \le 32\,640$ (Garcia, *arXiv:2609.04686*, Sept 2026) | **$f(6) \le 8\,980$** (`3.635×` smaller) | Biggs–Hoare sextet $(3,15)$-cage $S(31)$ over $\mathrm{PG}(1, \mathbb{F}_{31^2})$ ($620$ vertices): $580 \times H_{15} + 40 \times H_7 = 8\,980$ |

Notably, $f(6) \le 8\,980$ also strictly beats the $15 \times 812 = 12\,180$ pure-$H_{15}$ target on $\mathrm{AGL}(1, 29)$ left open in Garcia (*arXiv:2609.04686*).

---

## Certified Artifacts

| File | Description | Canonical LF SHA-256 |
| :--- | :--- | :--- |
| `G_378_cubic_no_pow2_up_to_32.edgelist` | Connected $3$-regular simple graph on $378$ vertices ($567$ edges), free of $\{C_4, C_8, C_{16}, C_{32}\}$ (minimum non-internal simple cycle length $= 33$) | `69d5772a8622e486d9cc8dc9c46b6d9cd6cbb75d2306bbb7ae4b9502c2b86690` |
| `tc30_f5_378_certified.json` | $30$-block gadget orientation assignment ($21 \times H_{15} + 9 \times H_7$) on $\mathrm{TC}_{30}$ | — |
| `G_8980_cubic_no_pow2_up_to_64.edgelist` | Connected $3$-regular simple graph on $8\,980$ vertices ($13\,470$ edges), free of $\{C_4, C_8, C_{16}, C_{32}, C_{64}\}$ (minimum non-internal simple cycle length $= 65$) | `1641483b3fe7e3d650f575b7f814653dbf39cb282e0e17716de3d4344d1f0ee5` |
| `s31_f6_8980_joint_certified.json` | $620$-block gadget orientation assignment ($580 \times H_{15} + 40 \times H_7$) on $S(31)$ | — |
| `verify_certificates.py` | Standalone zero-dependency Python 3 verifier (`~1.8s` runtime) | — |

---

## One-Command Independent Verification

Requires only Python 3.10+ (standard library only, zero third-party packages):

```bash
python3 verify_certificates.py
```

`verify_certificates.py` inspects the raw `.edgelist` files directly and checks:
1. **SHA-256 integrity**, graph simplicity (no self-loops or parallel edges), connectivity, and strict $3$-regularity on $378$ and $8\,980$ vertices.
2. **Exact $3$-edge-cut block confinement**: every $7$-vertex ($H_7$) and $15$-vertex ($H_{15}$) induced block has internal cycle spectrum $\{3, 5, 6, 7\} \subseteq \{3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15\}$ (disjoint from $\{2^k : k \ge 2\}$) and **exactly $3$ boundary edges** leaving the block. Hence any simple cycle in $G$ not contained inside a single block can enter and exit each block at most once ($\lfloor 3/2 \rfloor = 1$) and projects to a simple cycle in the contracted base cage ($\mathrm{TC}_{30}$ of girth $8$, or $S(31)$ of girth $15$).
3. **Exact A\*-pruned non-backtracking cycle convolution**: enumerating all simple base cycles whose minimum expanded weight is $\le 72$ proves that every non-internal simple cycle in $G_{378}$ has length **$\ge 33 > 32$**, and every non-internal simple cycle in $G_{8980}$ has length **$\ge 65 > 64$**.
4. **Decomposition-free cross-check on $G_{378}$**: an independent raw-vertex simple-cycle search up to length $32$ audits all $1\,650$ short simple cycles directly on `G_378_cubic_no_pow2_up_to_32.edgelist` and confirms zero cycles of length $4, 8, 16,$ or $32$.

---

## Companion Lean 4 Structural Formalization (`PALOMAR-2026-12-21-000019`)

Alongside these constructive upper bounds, seven structural theorems on Erdős Problem #64 (resolving the open bipartite $2$-edge-connectivity conjecture of Ducoffe & Dumitru, *arXiv:2609.28594*, Section 6; proving the even-order bipartite $2$-vertex-connectivity theorem and the $L_2$-internal matching injection bound; and establishing equivalences and reductions for Garcia's two-attachment gadget conjecture, *arXiv:2609.04686*, Section 6) are machine-verified in Lean `v4.37.0` (`Mathlib v4.37.0`, `0 sorry`, `0 native_decide`) and permanently archived at:

- **Palomar Registry:** https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000019
- **Source Repository:** https://github.com/patators-commits/erdos-64-structural

## License

Apache-2.0 (`LICENSE`). Copyright (c) 2026 Aleksei Voskresenskii.
