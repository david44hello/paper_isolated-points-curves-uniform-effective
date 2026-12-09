# Audit Notes — `IsolatedPoints085`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## 1. Authoritative Paper Snapshot

- **Title (`v1.10`):** *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (Dave Goel, 34 pp.)
- **Frozen `v1.10` TeX MD5:** `0154fb8b` (`Goel_Isolated_Points_On_Curves_Uniform_Effective_v1.10.tex`, `main = 588bbe89d05aed7923171e4ebc81b3f6bf701b3d`, `tag v1.10`)
- **Frozen `v1.10` PDF MD5:** `f50026d2`
- **Public identifiers:** Zenodo Concept DOI `10.5281/zenodo.24997087`, `v1.10` DOI `10.5281/zenodo.25012219`, Hexagon `2612.00905`.

## 2. Scope and Status Accounting

- **Library & Solution (`IsolatedPoints085/` + `RegistrySolution.lean`):** 26 library modules + 1 solution module, zero `sorry`, zero custom Lean axioms, zero `native_decide`, zero bare `import Mathlib`. Every mapped declaration in `CLAIM_MAP.tsv` depends only on `[propext, Classical.choice, Quot.sound]`.
- **Comparator Scaffolding (`RegistryChallenge.lean` + `comparator.json`):** 3 deliberate `sorry` placeholders comparing:
  1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (Lemma 2.2(2)(b) on every chart `U_m`, **PROVED GIVEN `hBrill`**)
  2. `IsolatedPoints085Registry.lem_4_4_spectral_descent` (Lemma 4.4(2) Poincaré–Rosati descent, **PROVED** unconditional)
  3. `IsolatedPoints085Registry.lem_6_1_reid_tai_stabilizer` (Lemma 6.1(1)–(3) fixed space, zero pseudo-reflections, spectrum, exact Reid–Tai age, and determinant, **PROVED** unconditional)
- **Unformalized paper claims:** All curve, Jacobian, symmetric-power Mordell–Lang, height, and higher-dimensional Bombieri–Lang main theorems (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8; Lemmas 2.3, 4.2 rest, 4.3, 4.5, 4.6 height bound, 5.2, 5.3, 6.2) are marked `NOT FORMALIZED` in `CLAIM_MAP.tsv`.

## 3. Cited External Hypotheses (Refereed vs. UNREFEREED)

| Hypothesis | Status | Where used | Source |
|---|---|---|---|
| `hBrill` | **REFEREED** | `lem_2_2_chart_cutout_weight` (Comparator target 1), `ChowChart`, `ChartCutout`, `ChartsAll`, `TricanonicalChart`, `TricanonicalAll`, `InputABridge`, `Step1Cover` | Brill (1893); Gordan (1894, `10.1007/BF01446687`); GKZ (1994, Ch. 4 §2.H Thm 2.12, `10.1007/978-0-8176-4771-1`); Briand (2010, Thm 1, `10.1007/978-3-0346-0201-3_14`). Requires `[IsAlgClosed K] [CharZero K]` so `Set.range chowCoord = Split_d(ℙ^N)(K) ∩ V_0(K)` holds faithfully. |
| `hC` | **REFEREED** | `TricanonicalChart`, `TricanonicalAll`, `InputABridge`, `Step1Cover` (companion library only) | Degree-`≤ 3` cutout of any locus in `ℙ^{5g-6}`; applied in the paper to the tricanonical curve via Hartshorne IV.3.2, Mumford (1970) Thm 6, Mumford (1966) Lect. 14, Saint-Donat (1972). |
| `hLang` (`LangInput`) | **UNREFEREED** | `InputABridge`, `Step1Cover` (companion library only; NOT in Comparator) | Input A(a) of Alpöge and an anonymous collaborator (Dec 2026, **UNREFEREED**). |

## 4. Route Differences and Form Notes

1. **Lemma 4.4 finite-dimensional subspace:** The paper works in the infinite-dimensional space `V_{B^⊥} = B^⊥(K̄) ⊗ ℝ`; Lean states `lem_4_4_spectral_descent` on an arbitrary finite-dimensional real inner product space `V`. In the paper, `End(B^⊥) ⊗ ℝ` has dimension `≤ 4g²`, so the cyclic subspace `W = span_ℝ {α(P_inv) : α ∈ End(B^⊥) ⊗ ℝ} ⊆ V_{B^⊥}` is finite-dimensional, contains `P_inv`, and is preserved by `Ψ` and all `π_i`.
2. **Lemma 2.2(1) Chow injectivity:** Proved via Vandermonde linear-form separation and Vieta (`ChowInjective.lean`) instead of unique factorization in `k[U_0, …, U_N]`.
3. **Lemma 6.1 permutation action:** Modelled as `v ↦ v ∘ τ` (`LinearMap.funLeft` / `permMatrix`), with `τ.partition.parts.card` counting all cycles including 1-cycles.
4. **Remark 6.5(2)(a):** Proved without the hypothesis `∑ z_i^{16} = 0` (stronger: Jacobian rank-2 criterion holds on all of `H \ {0}`).
