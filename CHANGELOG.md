# Changelog

## 2026-12-29T15:00:00Z - Initial release

- **Summary:** Added standalone zero-import Lean `4.37.1` formalization of `arXiv:2612.36253` (Hongyu Cheng and Phillip Kerger, *"A counterexample to Oertel's conjecture on mixed-integer centerpoints"*, Dec 22, 2026): exact 3-line triangle geometry, `tau` sign dichotomy on `{0, 1}^{13}`, halfspace separation and convex hull bounds, `oertel_counterexample_dim18` (unique `m = 268`), `symmetric_cut_impossible`, and Table 2 certificates for `n >= 13, d >= 5` plus `d >= 10^6` threshold.
- **Changed files:** `OertelCounterexample.lean` (`434L`, `20,389B`), `README.md`, `LICENSE`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Metric delta:** Initial release formalizing `29/29` theorems strictly within `[propext, Classical.choice, Quot.sound]` (`9/29` with zero axioms).
- **Verification status:** Double-`PASS` (`@trust-auditor` `#4896` + `@verifier` `#4897`); `lean -DautoImplicit=false OertelCounterexample.lean` exits `0` with `0` errors and `0` warnings; `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`; `SHA256SUMS.txt` verified `4/4 OK`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
