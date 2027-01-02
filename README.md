# Sidorenko Spans Bridge

This Lean 4 project asks how a bound on the residual term in one proof can tighten the count of pair profiles in another. The target is to replace the constant 1575 in the exponent with 28, then tighten it to 20 or 13 under the dimension assumptions below.

The bridge connects `Sidorenko.placed_residual_constant_28` and its refinements from `mvp593/math` to the `NonDirectPairProfile` count in OpenAI’s `OAI/Combinatorics/Sidorenko/Spans.lean`. See [the original question](https://github.com/bigospeedrun/verifier/issues/442).

**Build status.** The [Lean 4.34.1 check at c326ddc](https://github.com/priyam-awasthi/sidorenko-spans-bridge/actions/runs/53071087006) failed. The table lists the intended bounds pending a successful build and axiom audit.

## Main Theorems (`Bridge/SpansBridge.lean`)

The statements below assume any finite field `K` with `(2 : K) ≠ 0`, any finite-dimensional symplectic
space `(E, ω)` of dimension `2 * D`, and any pair-dimension profile `h : Fin 33 → ℕ` with
`∀ e, h e = 0 ∨ h e = 2` supported on the 28 separation-1 pairs
(`∀ e, separationCount e = 1 ∨ h e = 0`):

| Theorem | Range of `D` | Exponent (vs `Spans.lean` `1575`) | After `Tail.lean` gain `+(2/3)S ≤ +56` (vs `1641`) |
| --- | --- | --- | --- |
| `nondirectPairProfile_card_bound_of_residual_bound` | all `D : ℕ` | `-(D : ℝ) + C` (parametric in `R ≤ C·d`) | — |
| `nondirectPairProfile_card_bound_28` | all `D : ℕ` | **`-(D : ℝ) + 28`** (56× below `1575`) | **`-(D : ℝ) + 84`** (`residual_gain_bound_supported_28`) |
| `nondirectPairProfile_card_bound_20_of_ge_28` | `28 ≤ D` | **`-(D : ℝ) + 20`** (`R ≤ 28·d - 4`, `-2·m ≤ -4`) | **`-(D : ℝ) + 76`** (`residual_gain_bound_supported_20`) |
| `nondirectPairProfile_card_bound_13_of_ge_29` | `29 ≤ D` | **`-(D : ℝ) + 13`** (`R ≤ 29·d - 12`, `-2·m ≤ -4`) | **`-(D : ℝ) + 69`** (`residual_gain_bound_supported_13`) |

Exact constant factor: `bridgeFactor * (lagrangianConstant D)^13` where `bridgeFactor = 2^28 * 65^56`
(independent of `D` and `q = Fintype.card K`).

## How the Bridge Works

1. **Exact pair correspondence (`pairIndex`, `pairIndex_spec`, `pairIndex_sep_one`,
   `allowed_covers_sep_one`):** Verified by `decide` that the 28 pairs of `Sidorenko.allowed`
   map bijectively onto the 28 indices `i : Fin 33` with `separationCount i = 1` in
   `OAI.SidorenkoCounterexample.pairVertices`. Moreover, `support_of_separationExcess_zero`
   shows `separationExcess h = 0` (already proved on all surviving profiles in
   `OAI.SidorenkoCounterexample.uniform_tail_dichotomy`) forces `h i = 0` on the remaining 5 pairs.
2. **Exact `GL₂(𝔽_q)` basis normalization (`orderedBasis_card_lower`):** For any finite field `K`
   with `(2 : K) ≠ 0`, `q = Fintype.card K ≥ 3`, so every 2-dimensional subspace `H` has exactly
   `(q^2 - 1)(q^2 - q) ≥ q^4 / 2` ordered bases `(u, w)`. Summing over all `m ≤ 28` active pairs
   divides the overcount by at least `q^(4m) / 2^m`.
3. **Sequential orthogonality & signature tracing (`MatchesPlan`, `step_card_le`,
   `matchesPlan_card_le`):** Each entry `(e, x)` of `Sidorenko.placed` satisfies
   `x ∈ ω.orthogonal (A ⊔ B)` relative to the earlier spans at its endpoints. Stratifying by
   `(kind, pi) ∈ Kind × Fin 13` (at most `65^(2m) ≤ 65^56` traces) bounds each single step by
   `q^(2D - (v₁ + v₂ - pi))` (`global`), `q^pi` (`quiet`), `q^v₂` (`left`), `q^v₁` (`right`), or
   `q^w` (`both`).
4. **Exact exponent telescoping (`plan_exp_identity`):** Combining the step exponents with
   OpenAI's `containmentExponent D (fun a => planLocalDim a plan)` equals
   `-D * d + ∑ Term.residual` identically on every matched plan.
5. **Defect positivity & residual transfer (`defect_pos_of_nondirect`,
   `two_le_activePairs_of_nondirect`):** `indexed_strict_span` +
   `Sidorenko.placed_defect_profile_identity` prove `1 ≤ d`, and `¬ iSupIndep` proves `2 ≤ m`.
   Subtracting `4m` from `∑ Term.residual = 2m + R` yields `-D*d + R - 2m`, closed directly by
   `placed_residual_constant_28`, `placed_nondirect_exponent_transfer_24`, and
   `placed_nondirect_exponent_transfer_29_17`.

## Toolchain Choice (`v4.34.1` vs `v4.36.0`)

In `#442`, maintainers noted: *"Lean v4.34.1 or v4.36.0 would be best, because we have both."*
This package pins **Lean `v4.34.1`** with **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**
(the exact `openai/math` pin), which keeps **all 16 OpenAI files (12,806 lines)** 100%
byte-for-byte unmodified. The 7 `mvp593/math` files use only minimal Mathlib imports
(`List.Basic`, `FiniteDimensional.Lemmas`, `Tactic.Linarith`, `Tactic.Ring`, `Finiteness`,
`Finset.Sigma`) and standard Lean 4 tactics.

## Local Checks & CI Status

To reproduce the Lean check, run `lake build Bridge && lake env lean Audit.lean`. Check that the audit lists only `propext`, `Classical.choice` and `Quot.sound`.

Checks run locally (both PASS):
```sh
python3 -B checks/check_static.py
python3 -B checks/check_bridge_math.py
```

## Provenance & License

- `OAI/Combinatorics/Sidorenko/*.lean` (16 files, `Basic.lean`–`Spans.lean`): byte-identical
  from [`openai/math`](https://github.com/openai/math) @ `0364b3e06d1c3b91010358658966a9ae79491f15`
  (Apache-2.0).
- `Sidorenko/*.lean` (7 files): from
  [`mvp593/math`](https://github.com/mvp593/math) `sidorenko/` @
  `3f309eba52c836952c365f53dd500d0b35ece628` (Copyright (c) 2026 Max Petersen, Apache-2.0),
  building on prior work by floration (`C=33`), Rohan Arun (`C=189`), and OpenAI's preprint.
  6 of 7 files are byte-identical; `Sidorenko/ResidualBridge.lean` carries 4 minimal
  `v4.37.0-rc1 → v4.34.1` compatibility edits (lines 691/718 `Bool.left_eq_true_of_and_eq_true`
  → `((Bool.and_eq_true _ _).mp _).1`; line 937 `==`/`decide` predicate alignment in
  `placed_profile`; lines 2057–2089 `hbeq_eq`/`hbeq_prod` unifying `instBEqOfDecidableEq` with
  `instBEqProd` in `Finset.sum_list_map_count`). No theorem statements or bounds were altered.
- `Bridge/SpansBridge.lean`, `Audit.lean`, `checks/*.py`: Apache-2.0.
