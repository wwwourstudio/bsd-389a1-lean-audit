# `bsd-389a1-lean`

Lean 4 formalization for the Birch and Swinnerton–Dyer conjecture on elliptic curve `389a1`:
$$E : y^2 + y = x^3 + x^2 - 2x$$

Restored cubic descent elements:
- `uP = ⟨1194, -552, -305⟩`
- `uQ = ⟨-125, 58, 32⟩`
- Defining polynomial: `f(k) = k^3 - k^2 - 9k + 11`

## Repository Structure

- `BSD389A1Lean.lean` — Main Lean 4 module separating:
  1. **Finite modular & coprimality checks** (`TorsionAndRank389`, `LocalKummer389`, `Selmer2LocalChecks389`), including polynomial roots at `k = -30` and `k = 210` modulo `389`, the modular residue multiplication theorem `residue_mul_modEq_389`, square-residue closure `isSquareResidueMod389_mul`, mod-`8` witness checks, and the generalized `uP_has_no_square_mod8` proof.
  2. **2-division polynomial & point bridge** (`TwoDivision389`, `Curve389Bridge`) for `P0 = (0, 0)` and `Q1 = (1, 0)`.
  3. **Conditional obligations** (`BSD389Obligations`), explicitly keeping unproved Selmer dimension bounds, Mordell–Weil rank/saturation statements, analytic vanishing, and the BSD leading-term identity as structure obligations rather than unconditional proofs.
- `lakefile.lean` & `lean-toolchain` — Lean 4 (`v4.37.0-rc1`) + Mathlib configuration.
- `.github/workflows/lean-check.yml` — Automated `lake build BSD389A1Lean` workflow.

## Local Build & Verification

```bash
lake update
lake build BSD389A1Lean
```
