# Audit Notes — Orthogonal Period Lattices (`v1.05`)

## Scope and Trust Boundary

- **Unconditional release branch:** All `16` zero-sorry proof modules (`PeriodLattice.lean`, `14` submodules under `PeriodLattice/`, and `RegistrySolution.lean`) are 100% unconditional and depend strictly on Mathlib (`v4.35.0`) and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Frozen standalone challenge:** `RegistryChallenge.lean` (`108` lines) and `comparator.json` (`8` targets, `"definition_names": []`) are pinned by `FROZEN_STATEMENTS_SHA256SUMS`. The `8` `sorry` placeholders in `RegistryChallenge.lean` are deliberate Comparator statement-side placeholders; zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern` appear in any proof module.
- **Axiom coverage:** `PrintAxioms.lean` audits all `29` public declarations (the `8` compared Comparator targets plus `21` supporting unconditional theorems), matching `CLAIM_MAP.tsv` `29/29`.
- **Conditional global theorems excluded:** Global **Theorems 1.1–1.3** (which depend on **Theorem 2.1** in the manuscript), **Propositions 2.2–2.5**, **Lemma 3.2**, **Lemma 3.3** compact-factor stripping and Cramér endomorphism bounds, **Lemmas 5.1–5.3**, and geometric Torelli realizations are outside this unconditional certificate and recorded as `not_formalized` in `CLAIM_MAP.tsv`.

## Verification Commands

1. `bash scripts/check.sh` — verifies `FROZEN_STATEMENTS_SHA256SUMS`, zero forbidden keywords across proof modules, exact `sorry` count `8` in `RegistryChallenge.lean`, full `lake build`, and all `29/29` named axiom reports strictly within `[propext, Classical.choice, Quot.sound]`.
2. `lake comparator --config=comparator.json` — compares all `8` targets between `RegistryChallenge` and `RegistrySolution` with exact definition matching (`"definition_names": []`).
3. `bash scripts/kernel_replay.sh` — runs whole-library `leanchecker` `.olean` replay and multi-checker export replay on `PeriodLattice`.
