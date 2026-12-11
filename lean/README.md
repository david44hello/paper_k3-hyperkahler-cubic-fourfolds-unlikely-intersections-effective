# Orthogonal Period Lattices — Lean 4 Verification Package

Lean 4.35.0 unconditional formalization accompanying *Effective Unlikely Intersections for K3 Surfaces, Hyperkähler Manifolds, and Cubic Fourfolds* (`v1.05`, Dave Goel, December 10, 2026).

## Verification

From `lean/`, run:

```bash
bash scripts/check.sh
lake comparator --config=comparator.json
bash scripts/kernel_replay.sh
```

- `RegistryChallenge.lean` (`108` lines, `8` deliberate `sorry` placeholders) and `comparator.json` (`8` targets, `"definition_names": []`) are frozen by `FROZEN_STATEMENTS_SHA256SUMS`.
- All `16` proof modules (`PeriodLattice.lean`, `14` submodules under `PeriodLattice/`, and `RegistrySolution.lean`) build without `sorry`, custom axioms, or `native_decide`, depending strictly on `[propext, Classical.choice, Quot.sound]`.
- See `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md` for the detailed statement-by-statement mapping against `v1.05`.
