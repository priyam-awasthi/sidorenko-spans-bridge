[FOLLOW-UP] Lean `v4.34.1` bridge from `R ≤ 28·d` to OpenAI's `NonDirectPairProfile` count (`1575 → 28`, `20`, `13`)

Follow-up to `#442`. In `#442`, you wrote:

> *"What would change our answer: a public Lean proof that reaches the count itself, for some C below 1641. OpenAI's Lean corpus already has the definitions and a theorem of that form: `nondirectPairProfile_card_bound` in `Spans.lean`, with 1575 before the gain of 66 that makes 1641. A proof that connects `R ≤ C·d` to that count would be enough. We would then write the trusted statement from those definitions. Lean v4.34.1 or v4.36.0 would be best, because we have both."*

## Result

We provide a sorry-free Lean `v4.34.1` proof (Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, the exact `openai/math` pin; `[propext, Classical.choice, Quot.sound]` only) connecting `mvp593/math`'s `placed_residual_constant_28` and offset refinements directly to `OAI.SidorenkoCounterexample.NonDirectPairProfile`:

- **Repo & commit:** `<INSERT REPO URL>@<INSERT COMMIT SHA>`
- **CI build & axiom audit log:** `<INSERT GITHUB ACTIONS RUN URL>`

### Theorems in `Bridge/SpansBridge.lean`

For any finite field `K` with `(2 : K) ≠ 0`, finite-dimensional alternating nondegenerate `(E, ω)` with `2 * D = finrank K E`, and `h : Fin 33 → ℕ` with `∀ e, h e = 0 ∨ h e = 2` supported on the 28 separation-1 pairs (`∀ e, separationCount e = 1 ∨ h e = 0`):

1. **`nondirectPairProfile_card_bound_of_residual_bound`** (parametric in `C : ℕ`, all `D : ℕ`): connects any `R ≤ C * d` directly to `Nat.card (NonDirectPairProfile ω h) ≤ 2^28 * 65^56 * (lagrangianConstant D)^13 * (Nat.card (SymplecticLagrangian ω))^13 * q^(-(D : ℝ) + C)`.
2. **`nondirectPairProfile_card_bound_28`** (all `D : ℕ`): **`-(D : ℝ) + 28`** (56× below `Spans.lean`'s `1575`).
3. **`nondirectPairProfile_card_bound_20_of_ge_28`** (`28 ≤ D`): **`-(D : ℝ) + 20`** (via `placed_nondirect_exponent_transfer_24` and the exact `GL₂` basis normalization `-2*m ≤ -4` from `¬ iSupIndep → m ≥ 2`).
4. **`nondirectPairProfile_card_bound_13_of_ge_29`** (`29 ≤ D`): **`-(D : ℝ) + 13`** (via `placed_nondirect_exponent_transfer_29_17` and `-2*m ≤ -4`).
5. **`residual_gain_bound_supported_{28,20,13}`**: on separation-1 supported profiles `S = ∑ triangular (h e) ≤ 28 * 3 = 84`, so the `Tail.lean` gain `(2/3) * S` is at most `56` (down from `66`), giving **`-D + 84`**, **`-D + 76`**, and **`-D + 69`** — all far below `1641`.
6. **`support_of_separationExcess_zero`**: extracts `∀ i, separationCount i = 1 ∨ h i = 0` directly from `separationExcess h = 0` (already proved in `OAI.SidorenkoCounterexample.uniform_tail_dichotomy`).

## Provenance & Credits

- `OAI/Combinatorics/Sidorenko/*.lean` (16 files, `Basic.lean`–`Spans.lean`): byte-identical from `openai/math` @ `0364b3e06d1c3b91010358658966a9ae79491f15` (Apache-2.0).
- `Sidorenko/*.lean` (7 files): byte-identical from `mvp593/math` (`sidorenko/`) @ `3f309eba52c836952c365f53dd500d0b35ece628` (Copyright (c) 2026 Max Petersen, Apache-2.0), crediting floration (`C=33`), Rohan Arun (`C=189`), and OpenAI's preprint.
- `Bridge/SpansBridge.lean`, `Audit.lean`, `checks/*.py`: Apache-2.0.
