# Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic Fourfolds — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.05 (December 10, 2026)  
**Paper:** *Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic Fourfolds* (29 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25084476 (v1.05: https://doi.org/10.5281/zenodo.25084477)  
**Hexagon:** https://hexagonmath.org/2612.01229

## Scope of the Lean 4 Formalization

This branch carries a **100% unconditional** Apache-2.0 Lean 4.35.0 formalization of **29 theorems** across **16 zero-sorry proof modules** (`lean/PeriodLattice.lean`, `14` submodules under `lean/PeriodLattice/`, and `lean/RegistrySolution.lean`; `18` `.lean` files total) from *Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic Fourfolds* (`v1.05`):

- **Eight standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 108 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, `8` deliberate statement-side `sorry` placeholders):**
  1. **Lemma 3.1(1), eqs. (3.1)–(3.2) (`PeriodLattice.orthogonal_bracket`):** Four-term integral commutator identity and strictly ordered-pair coordinate expansion for every symmetric integer Gram matrix `Q`.
  2. **Lemma 3.1(1), eq. (3.3) (`PeriodLattice.small_lie_lattice`):** Indexing-set cardinality `r.choose 2`, alternation, adjoint-matrix Jacobi identity, and entrywise sharp structure-constant bound `|(str Q i j k)| ≤ normQ Q`.
  3. **Lemma 3.1(1), eq. (1.1) (`PeriodLattice.geometric_lattices`):** Symmetry, sharp entry/structure-constant bounds (`2d` and `2`), and exact smallness parameters `max(210, 2d)` and `231` for the rank-21 polarized K3 lattice and rank-22 cubic fourfold lattice.
  4. **Lemma 3.1(4) (`PeriodLattice.discriminant_count`):** Exact order `2^(ω(d)) ≤ d` of the polarized discriminant-form group (solutions `u ∈ [0, 2d)` to `u^2 ≡ 1 (mod 4d)`, including powers of `2` and `d = 1`).
  5. **Proposition 2.6 (`PeriodLattice.fg_degree_transfer`):** Multiplicativity of bounded residual transcendence-basis field degree `fgDegree` in finite towers and polynomial root-adjunction degree bound `p.natDegree * D`.
  6. **Lemma 3.3, eq. (3.8) (`PeriodLattice.orthogonal_discriminant`):** Divisibility `|det Y| ∣ |det A|` and complementary discriminant bound `|det(Uᵀ Q U)| ≤ |det Q| · |det A|` for the full integral orthogonal complement in a primitive block presentation.
  7. **Proof of Theorem 1.3(2c), eqs. (5.4)–(5.5) (`PeriodLattice.bounded_kernel_vector`):** Nonzero integral null vector with Euclidean Hadamard bound `|w_j| ≤ (√n · B)^n` from a nonzero `n × n` minor of an `n × (n+1)` integer matrix.
  8. **Theorem 1.3(2c), eq. (5.5) (`PeriodLattice.integral_multiplier`):** Clearing a nonzero Gram entry `Q i j` of a positive rational similitude gives an integral similitude with positive integer multiplier `m = (Q i j)^2 · lam` bounded by `r^2 · (normQ Q)^2 · G^2`.
- **Twenty-one supporting unconditional theorems (`lean/PeriodLattice/`):** prove integral generator independence and exterior-square isometry action (`generator_independence`, `exterior_square_action`), exact model Gram determinants `-2d` and `3` and independent bases (`geometric_discriminants`, `geometric_bases`), isotropic complex period-line rotation (`period_line_criterion`, `rotation_on_period_line`), full-rank kernel-line extraction, simultaneous intertwiners, and bounded similitudes (`hadamard`, `bounded_kernel_line`, `integral_intertwiner`, `bounded_similitude`), signed defect drop and proper optimal covers (`strict_dimension`, `proper_optimal_cover`), and helper identities (`card_pairs`, `image_index`, `length_mono`, `norm_bound`, `skew_reconstruction`, `skew_transpose`, `twist_formula`, `twist_skew`, `upper_entry`).

All `16` proof modules build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing strictly the `8` deliberate `sorry` placeholders.

**Not formalized in Lean:** Global **Theorems 1.1–1.3** (conditional in the paper on **Theorem 2.1**), **Propositions 2.2–2.5** (automatic reductivity, direct-sum congruence stabilization, weight dictionary, finite-index descent), **Lemma 3.2** (Noether–Lefschetz / Zarhin Hodge-group classification), **Lemma 3.3** compact-factor stripping and endomorphism discriminant bounds, **Lemmas 5.1–5.3** (Segre projective models, horizontal slices, Hecke reconstruction), and geometric Torelli/period-map realizations of K3 surfaces, hyperkähler manifolds, and cubic fourfolds.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`PeriodLattice/`, `14` submodules + `PeriodLattice.lean`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification scripts (`scripts/check.sh`, `scripts/kernel_replay.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
