# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.05`
manuscript (*Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic
Fourfolds*, Dave Goel, December 10, 2026, 29 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `8` declarations in `comparator.json` belong to namespace `PeriodLattice`, are **100%
unconditional** (zero external hypotheses), are checked with exact definition matching
(`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`PeriodLattice.orthogonal_bracket`** (**Lemma 3.1(1), eqs. (3.1)–(3.2)**): for every symmetric
   integer Gram matrix `Q : Mat r`, proves the four-term integral commutator identity and strictly
   ordered-pair coordinate expansion for generators `gen Q a b = skew a b * Q`.
2. **`PeriodLattice.small_lie_lattice`** (**Lemma 3.1(1), eq. (3.3)**): proves `|Pair r| = r.choose 2`,
   alternation, the adjoint-matrix Jacobi identity, and the sharp entrywise structure-constant bound
   `|(str Q i j k)| ≤ normQ Q`.
3. **`PeriodLattice.geometric_lattices`** (**Lemma 3.1(1), eq. (1.1)**): for every `d > 0`, proves
   symmetry, exact entry/structure-constant maxima (`2d` and `2`, both attained), and exact smallness
   parameters `max(210, 2d)` and `231` for the rank-21 polarized K3 lattice and rank-22 cubic
   fourfold lattice.
4. **`PeriodLattice.discriminant_count`** (**Lemma 3.1(4)**): for every `d > 0`, proves that the
   number of `u ∈ [0, 2d)` satisfying `u^2 ≡ 1 (mod 4d)` equals `2^(d.primeFactors.card) ≤ d`.
5. **`PeriodLattice.fg_degree_transfer`** (**Proposition 2.6**): proves multiplicativity of bounded
   residual transcendence-basis field degree `fgDegree` in finite towers and polynomial root
   adjunction (`fgDegree (p.natDegree * D) (K ⊔ adjoin ℚ {x})`).
6. **`PeriodLattice.orthogonal_discriminant`** (**Lemma 3.3, eq. (3.8)**): in a primitive block
   presentation with the full integral orthogonal complement, proves `|det Y| ∣ |det A|` and
   `|det(Uᵀ Q U)| ≤ |det Q| · |det A|`.
7. **`PeriodLattice.bounded_kernel_vector`** (**Proof of Theorem 1.3(2c), eqs. (5.4)–(5.5)**): from
   a nonzero `n × n` minor of an `n × (n+1)` integer matrix with entries bounded by `B`, constructs
   a nonzero integral null vector `w` satisfying `|w_j| ≤ (√n · B)^n`.
8. **`PeriodLattice.integral_multiplier`** (**Theorem 1.3(2c), eq. (5.5)**): given a positive
   rational similitude `gᵀ Q g = lam • Q` and nonzero entry `Q i j`, constructs a positive integer
   multiplier `m = (Q i j)^2 · lam ≤ r^2 · (normQ Q)^2 · G^2` for the integral similitude `Q i j • g`.

## 2. Supporting Unconditional Modules (`PeriodLattice/`, `21` Additional Audited Theorems)

All `16` zero-sorry proof modules (`PeriodLattice.lean`, `14` `PeriodLattice/*` submodules, and
`RegistrySolution.lean`, `18` `.lean` files total, `29/29` public theorems in `PrintAxioms.lean`)
build strictly on `[propext, Classical.choice, Quot.sound]`:
- `Basic.lean`, `Gram.lean`, `Bracket.lean`, `Reconstruction.lean`, `Models.lean`
  (`geometric_discriminants`, `geometric_bases`), `Action.lean` (`generator_independence`,
  `exterior_square_action`), `Plane.lean` (`period_line_criterion`, `rotation_on_period_line`),
  `Discriminant.lean`, `Degree.lean`, `Complement.lean` (`image_index`), `KernelLine.lean`
  (`hadamard`, `bounded_kernel_line`), `Intertwiners.lean` (`integral_intertwiner`),
  `Similitude.lean` (`bounded_similitude`), and `Chains.lean` (`strict_dimension`,
  `proper_optimal_cover`, `length_mono`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`: global **Theorems 1.1–1.3** (conditional in the paper on
**Theorem 2.1**), **Propositions 2.2–2.5**, **Lemma 3.2** (Noether–Lefschetz / Zarhin
classification), **Lemma 3.3** compact-factor stripping and Cramér endomorphism bounds,
**Lemmas 5.1–5.3**, and geometric Torelli/period-map realizations.

## 4. Verification

Run `bash scripts/check.sh` to verify frozen statement hashes, zero forbidden keywords, full build,
and all `29` named axiom reports in `PrintAxioms.lean`. Run `bash scripts/kernel_replay.sh` for
multi-checker kernel export replay, and `lake comparator --config=comparator.json` for standalone
statement comparison of all `8` headline targets.
