> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oertel-counterexample-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact rational/combinatorial core of `arXiv:2612.36253` (Hongyu Cheng and Phillip Kerger, *"A counterexample to Oertel's conjecture on mixed-integer centerpoints"*, December 22, 2026).

- Zero Mathlib, zero `Std`, zero imports (`0` imports total).
- Zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms.
- Compiles cleanly with `lean -DautoImplicit=false OertelCounterexample.lean` (`0` errors, `0` warnings).
- `29/29` theorems depend strictly on `[propext, Classical.choice, Quot.sound]` or fewer (`9/29` depend on **zero axioms**).

## What Is Proved (`OertelCounterexample.lean`)

| Section | Theorems | Axioms | Summary |
| --- | --- | --- | --- |
| 1. Triangle geometry | `g_sum_zero`, `g_covers_all`, `triangle_incidences`, `triangle_areas_exact`, `triangle_signs_exact`, `g_bound_on_5B` | `3` zero-axiom, `3` std-3 | Exact 3-line skewed cuts `g_j(x) = 3 x_j - 2 x_{j+1} - x_{j+2}` on `Delta = conv(e_1, e_2, e_3)` scaled by `60`: areas `27`, `5`, `8`, `13` of `60`; signs on `T_1`, `U_1`; `|g_j(x)| <= 15 < 20` on `5 B`. |
| 2. Integer bases & `tau` | `sum11_neg`, `sum11_one_sub`, `tau_neg`, `tau_diff_le_one`, `tau_nonzero_on_cube`, `tau_sign_dichotomy`, `tau_small_bases`, `choose_11_4_eq_330`, `choose_8_3_lt_268_le_choose_11_4` | `2` zero-axiom, `7` std-3 | Exact sign dichotomy on nonzero `{0, 1}^{13}` pairs `{v, -v}`, `tau`-images `-e_1, -e_2, -e_3` for weight-4 binary `y`, and `C(11, 4) = 330 >= 268 > 56 = C(8, 3)`. |
| 3. Halfspaces & hull | `halfspace_misses_large`, `halfspace_contains_small`, `scale_ineq_on_fibers`, `convex_hull_origin_bound`, `cube_coord_extremal_pos` | `5` std-3 | `H_j = {(z, x) : 20 * tau_j(z) <= g_j(x)}` strictly misses `5 U_j` and contains `T_j`; weighted scale bound yields `sum x_i <= 3` over the origin; extremal vertex isolation on `{0, 1}^n u {0, -1}^n`. |
| 4. Theorem 1 (`n=13, d=5`) | `table1_exact_values`, `oertel_counterexample_dim18`, `symmetric_cut_impossible` | `1` zero-axiom, `2` std-3 | `25,032 > 25,000` (`+32`), `10,045 * 7,776 < 25,000 * 3,125` (`10,045 < 25,000 * Gamma_5`), `2^13 * 25,000 < 2^13 * 25,000 + 32`, unique `m = 268`, and impossibility of the symmetric cut `2 x_j - x_{j+1} - x_{j+2}`. |
| 5. Theorem 2 (`n>=13, d>=5`) | `table2_row1_exact`, `table2_row2_exact`, `table2_row3_exact`, `weak_bound_threshold`, `radius_strictly_below_oertel`, `weak_bound_refuted_from_gamma_gap` | `3` zero-axiom, `3` std-3 | Exact Table 2 rational power checks (`6 <= d <= 7`, `8 <= d <= 15`, `d >= 16`), `2^13 * 215 = 1,761,280 < 2 * d - 1` for `d >= 10^6`, and strict violation of `2^{-n} / e` from the `e * Gamma_d - 1 < 1 / (2 d - 1)` gap. |

## Honest Scope

- All 18-dimensional polytope combinatorics, exact triangle area ratios (`27, 5, 8, 13` of `60`), `tau` sign dichotomy, convex hull scale linearity, unique `m = 268`, `oertel_counterexample_dim18`, `symmetric_cut_impossible`, and Table 2 integer power inequalities are proved unconditionally in zero-import Lean `4.37.1`.
- `table2_row3_exact` uses the rational upper bound `e < 27183 / 10000` (`79 * 27183 < 215 * 10000`).
- `weak_bound_refuted_from_gamma_gap` takes the analytic bound `e * Gamma_d - 1 < 1 / (2 * d - 1)` (proved in `arXiv:2612.36253` via `log(e * Gamma_d) < 1 / (2 d)`) as an explicit rational hypothesis `num * (2 * d - 1) < den`.

## Verification

```sh
lean --version
# Lean (version 4.37.1, ...)

lean -DautoImplicit=false OertelCounterexample.lean
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`). Licensed under the MIT License.
