# Behrend Constant `C_4c` Upper Bound Record (`C_4c < 2.505332195455`)

## Summary

This directory contains a standalone, zero-float, pure-stdlib Python 3 exact rational certificate proving:

- Exact volume rate: `lambda = 58051844969 / 100000000000 = 0.580518449690`
- Auxiliary chord rate: `Lambda = 11610368999 / 20000000000 = 0.580518449950` (`Lambda - lambda = 2.6e-10`)
- Certified base-2 constant: `C_4c <= sqrt(8 * log_2(1 / lambda)) < 2.505332195455` (strictly `< 2.5053321955`)
- Certified natural-log constant: `C_nat <= sqrt(8 * ln(1 / lambda)) < 2.085825871808`
- Gain over live `main` (`[Don2026-4c3]`, `2.505332199`, strict `2.505332198192`): `-3.545e-9` (vs `2.505332199`) and `-2.737e-9` (vs strict `2.505332198192`), `+6.9e-10` in `lambda`
- Gain over open PR `#1055` (`2.505332197002`, `lambda = 0.580518449300`): `-1.547e-9` in `C_4c`, `+3.9e-10` in `lambda`

## Analytic Refinements over `[Don2026-4c3]`

All refinements operate strictly inside the established `[Gu2026]` / `[Don2026-4c3]` signed-memory carry-exclusion framework (preserving both the `v1.0.3` quadratic-`kappa` normalized negative-child proxy inequality and the `v1.0.1` strict-indicator `s < r` cutoff):

1. **Quadratic continuum `S`-proxy:** Replaces the linear proxy for `S(s)` on `[A_lo, A_hi]` with the exact rational quadratic `p(s) = 67107/250000 - (146307/1000000)*s + (8521/1000000)*s^2`. Across all exact breakpoints of `W(g*s - 1/3)` plus the exact cubic sag bound, the continuum residual drops ~30x to `9.786e-7`, tightening `eps_pos = 1.2e-6` (`needed: 8.428e-7`) and `eps_neg = 4.0e-6` (`needed: 3.554e-6` under the quadratic-`kappa` proxy inequality).
2. **Disjoint-support retained positive second-order term `P(s, h)`:** Retains the positive child quadratic term (`C0 = 385/1000`, `2*lam*C0 = 0.446999 <= Q_min([A_lo, A_hi]) = 0.449507`) on `s in [-1/2, A_lo) U (A_hi, r)` and the unused `p'(A_s)` term (`D0 = 63/1000`, `4*lam*D0 = 0.146291 <= -p'(A_hi) - 2*a2*kappa/3 = 0.150385`) on `0 < s < r`. Because `P(s, h) = 0` identically on `[A_lo, A_hi]`, the self-feedback difference `R(P)(s, h) - R(P)(s, 0)` vanishes identically for all `s < r` and `|h| <= kappa`. Each ordinary node uses a lower bound valid across both incident cells `[x_{i-1}, x_{i+1}]`, adding zero curvature to the chord allowance.
3. **Tighter curvature bound `K_curv = 3` at `n = 98,304`:** With `n = 98,304`, `j0 = 36,229`, `j1 = 41,400`, `pieces = 24`, `step = 37`, `q = 888`, the verified curvature bound `(3/2)*B^2*(108/100) + (1/2)*beta*B^2*c_chi0_p + 18/100 < 3` reduces `Lambda - lambda` from `8e-10` to `2.6e-10` across smooth, `x_{U,jump}`, and `x_dagger` cells.

## Verification

Run the standalone zero-float verifier (pure Python 3 standard library, zero `float` literals or conversions, zero `math` imports):

```bash
python3 -W error verify_c4c.py
```

- Witness file: `witness_c4c_n98304.json` (SHA-256: `5449d84518d64c2977b47fb2114a743f91870f993a89b7bddf4ec6c51b97baa3`)
- Ordinary nodes checked: `90,553` (min exact integer slack: `+5,916`)
- Marked knots checked: `25` (`G_hat(T) = 0.580518449722`, min ratio `1.000000000055`)
- Adversarial negative controls: `8/8` rejected
- Continuous Fubini and Green-Wolf integer-transfer steps remain prose-checked as in `[Gu2026]` and `[Don2026-4c3]`.
