#!/usr/bin/env python3
"""Standalone zero-float pure-stdlib exact rational verifier for C_4c.

Verifies the n = 98,304 signed-memory Behrend 4c witness with:
  1. Quadratic continuum S-proxy p(s) = alpha0 + alpha1*s + alpha2*s^2
     (slashing S-residual ~30x and tightening eps_pos/eps_neg under the
     quadratic-kappa normalized proxy bound).
  2. Disjoint-support retained positive second-order term
     P(s, h) = 1_{s in [-1/2, A_lo) U (A_hi, r)} C0*kappa^2*s^2*max(h, 0)
             + 1_{0 < s < r} D0*kappa*s*h^2
     (identically zero on [A_lo, A_hi], guaranteeing zero self-feedback
     R(P)(s, h) - R(P)(s, 0) = 0 on all ordinary states s < r).
  3. Tighter curvature bound K_curv = 3 at n = 98,304 (slashing Lambda - lambda
     to 2.6e-10 across all smooth and jump cells).

Zero floating-point arithmetic, zero external dependencies, zero math imports.
Includes 8/8 adversarial negative controls.

Usage:
    python3 -W error verify_c4c.py
"""
from __future__ import annotations

from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import time


WITNESS_PATH = Path(__file__).resolve().parent / "witness_c4c_n98304.json"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def igcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def ilcm(*vals: int) -> int:
    res = 1
    for v in vals:
        res = res // igcd(res, v) * v
    return res


def floor_frac(x: F) -> int:
    return x.numerator // x.denominator


def ceil_frac(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def fmt_dec(x: F, digits: int = 12) -> str:
    neg = x < 0
    ax = -x if neg else x
    scale = 10**digits
    scaled = floor_frac(ax * scale)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def atanh_ln_bounds(x: F, terms: int = 24) -> tuple[F, F]:
    """Rigorous rational lower and upper bounds on ln(x) for x > 1 via atanh."""
    check(x > 1, "atanh arg must be > 1")
    y = (x - 1) / (x + 1)
    y2 = y * y
    acc = F(0)
    yp = y
    for k in range(terms):
        acc += yp / (2 * k + 1)
        yp *= y2
    lo_b = 2 * acc
    hi_b = 2 * (acc + yp / ((2 * terms + 1) * (1 - y2)))
    return lo_b, hi_b


def verify_witness(
    witness_path: Path = WITNESS_PATH,
    mutate_fn=None,
    expected_sha256: str | None = None,
    skip_ordinary_rows: bool = False,
) -> dict[str, object]:
    t0 = time.monotonic()
    raw = witness_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if expected_sha256 is not None:
        check(sha == expected_sha256, f"SHA-256 mismatch: {sha} != {expected_sha256}")
    data = json.loads(raw.decode("utf-8"))
    if mutate_fn is not None:
        mutate_fn(data)

    n = int(data["n"])
    j0 = int(data["j0"])
    j1 = int(data["j1"])
    pieces = int(data["pieces"])
    step = int(data["step"])
    unit = int(data["unit"])
    kappa = F(data["kappa"])
    d0 = F(data["d0"])
    c0_m = F(data["c0_m"])
    lam = F(data["lam"])
    aux = F(data["aux"])
    b0_sl = F(data["b0_sl"])
    b1_sl = F(data["b1_sl"])
    b2_sl = F(data["b2_sl"])
    alpha0 = F(data["alpha0"])
    alpha1 = F(data["alpha1"])
    alpha2 = F(data["alpha2"])
    eps_p = F(data["eps_pos"])
    eps_n = F(data["eps_neg"])
    c0p = F(data["c_chi0_p"])
    c1p = F(data["c_chi1_p"])
    c0m = F(data["c_chi0_m"])
    c1m = F(data["c_chi1_m"])
    C0_ret = F(data["C0_ret"])
    D0_ret = F(data["D0_ret"])
    delta_H_max = F(data["delta_H_max"])
    w_ord = [int(v) for v in data["w_ord"]]
    h_knots = [int(v) for v in data["h_knots"]]

    L = F(-1, 2)
    R = F(5, 6)
    lo = F(-1, 3)
    hi = F(2, 3)
    q = pieces * step
    check(n % 3 == 0 and n % 2 == 0, "grid divisibility")
    first = n // 2 + j1
    last = (4 * n) // 3
    check(len(w_ord) == first + 1 and len(h_knots) == pieces + 1, "vector lengths")

    a = F(n, 4 * j0)
    B = F(n, 2 * j1)
    g = B - 2 * a
    r = F(j0, n)
    beta = B - g
    T = F(q) * B / n
    check(r == F(1, 2) / beta, "r identity")
    knots = [k * T / pieces for k in range(pieces + 1)]

    def delta_of(t: F) -> F:
        return d0 * (1 - t / T)

    def c_of(t: F) -> F:
        return c0_m * (1 - t / T)

    def b_of(t: F) -> F:
        return B * (1 - 3 * t) - 6 * delta_of(t)

    # 1. Geometry, carry exclusion, marked memory, chord allowance, and concavity
    check(F(2, 3) < a < F(7, 10) and F(-17, 100) < g < F(-4, 25), "a, g bounds")
    check(0 < T < F(11, 1000) and 0 <= d0 < F(1, 32) and c0_m <= 0, "T, d0, c0 bounds")
    b_t0 = b_of(F(0))
    b_tT = b_of(T)
    check(F(113, 100) < b_tT < b_t0 < B < F(6, 5), "b(t) range")
    check(0 < 3 * B - 6 * d0 / T, "b'(t) < 0")

    x_min_mark = min(F(1, 2) / B, (F(1, 2) - 4 * d0) / B)
    check(x_min_mark > F(2, 5), "x_min_mark > 2/5")
    check(2 * c0_m >= -kappa * x_min_mark, "marked memory legality h_m >= -kappa*x_min")
    check(abs(2 * c0_m) <= kappa, "|h_m| <= kappa")

    for t_end in (F(0), T):
        dv = delta_of(t_end)
        cv = c_of(t_end)
        bv = b_of(t_end)
        check((F(1, 2) + T + 2 * dv) / bv < hi, "x_top(sigma=+1) < 2/3")
        check((F(1, 2) + 2 * dv) / bv <= F(1, 2), "x_sp(sigma=+1) <= 1/2")
        check(4 * dv < F(1, 2), "t' > 0 => x > 0 for sigma = -2")
        for sig in (1, -2):
            p_lo = sig * cv
            x_sp = (F(1, 2) + 2 * sig * dv) / bv
            check(g * lo + 2 * p_lo + lo > L, "marked x'_low > -1/2")
            check(-2 * g * x_sp + hi - 4 * p_lo < R, "marked x'_high < 5/6")
            check(-g * sig * t_end / 2 + p_lo > F(-1, 4), "Lemma 3 w_Y > -1/4")
            A_lo_t = g * lo + 2 * sig * cv + lo
            check(g * r + lo - kappa < A_lo_t < g * L + lo + kappa, "marked A_lo inside [A_lo, A_hi]")

    check(F(9, 25) < r < F(37, 100), "r range")
    check(kappa < -g / (2 * B), "p >= h/2 on bx > 1/2")
    check(-g / (2 * B) + kappa < F(1, 12), "A_h > -5/12 => D_h < 5/6")

    plateau_lo = (F(1, 2) + T) / B
    A_min_0r = g * r + lo
    A_max_0r = lo
    check(plateau_lo <= A_min_0r + 1 - kappa, "plateau check 1")
    check(A_max_0r + 1 + kappa <= R, "plateau check 2")
    check(plateau_lo <= -2 * A_max_0r - 2 * kappa, "plateau check 3")
    check(-2 * A_min_0r + 2 * kappa <= R, "plateau check 4")
    check(-2 * (g * (-kappa / beta) + lo - kappa) <= R, "plateau check 5")

    x_star = (r - hi) / B
    x_U_jump = (F(1, 2) / B - hi) / B
    x_dag = (hi - r) / (2 * B)
    check(
        len({floor_frac((x_star - L) * n), floor_frac((x_U_jump - L) * n), floor_frac((x_dag - L) * n)}) == 3,
        "distinct jump cells",
    )
    check(0 < j0 < j1 and first + q < last, "grid ordering")

    # 2. Quadratic S-proxy and quadratic Q_+, Q_- constants
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    check(L < A_lo < A_hi < 0, "[A_lo, A_hi] strictly inside (-1/2, 0)")

    i_lo = floor_frac((A_lo - L) * n)
    i_hi = ceil_frac((A_hi - L) * n)
    s_hi_cell = L + F(i_hi, n)
    check(b2_sl < 0 and b1_sl + 2 * b2_sl * s_hi_cell > 0, "M(s) strictly concave & increasing")
    check(alpha1 < 0 and alpha2 > 0 and eps_p > 0 and eps_n > 0, "S-proxy and eps signs")
    check(c0p > 0 and c1p > 0 and c0m > 0 and c1m > 0, "chi signs")
    check(c0m - c1m * (1 + (B + g) / beta) * kappa > 0, "Psi_{chi,-} > 0 on support")

    p1 = alpha0 - alpha1 / 3 + alpha2 / 9
    p2 = alpha1 * g - 2 * alpha2 * g / 3
    p3 = alpha2 * g * g

    def quad_in_s(c0A: F, c1A: F, c2A: F) -> tuple[F, F, F]:
        return (
            (c0A - c1A / 3 + c2A / 9) / (4 * lam),
            (c1A * g - 2 * c2A * g / 3) / (4 * lam),
            (c2A * g * g) / (4 * lam),
        )

    q0_p, q1_p_pos, q2_p = quad_in_s(b0_sl + kappa * b1_sl / 3, b1_sl + 2 * kappa * b2_sl / 3, b2_sl)
    q0_m, q1_m_pos, q2_m = quad_in_s(b0_sl, b1_sl, b2_sl)
    a1_eff_p = alpha1 - 2 * alpha2 / 3
    a1_eff_m = alpha1 - 2 * alpha2 / 3 - 2 * alpha2 * kappa / 3
    q1_p_neg = q1_p_pos + kappa * a1_eff_p / (4 * lam)
    q2_p_neg = q2_p + kappa * 2 * alpha2 * g / (4 * lam)
    q1_m_neg = q1_m_pos + kappa * a1_eff_m / (4 * lam)
    q2_m_neg = q2_m + kappa * 2 * alpha2 * g / (4 * lam)

    check(q2_p < 0 and q2_m < 0 and q2_p_neg < 0 and q2_m_neg < 0, "Q_+, Q_- strictly concave")

    def eval_Q(sv: F, q0: F, q1n: F, q1p: F, q2n: F, q2p: F) -> F:
        if sv < 0:
            return q0 + q1n * sv + q2n * sv * sv
        return q0 + q1p * sv + q2p * sv * sv

    for sv in (L, F(0), r):
        check(eval_Q(sv, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p) > 0, f"Q_+ > 0 at {sv}")
        check(eval_Q(sv, q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m) > 0, f"Q_- > 0 at {sv}")

    Q_max = max(
        eval_Q(A_lo, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p),
        eval_Q(A_hi, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p),
    )
    s_vtx = -q1_p_neg / (2 * q2_p_neg)
    if A_lo <= s_vtx <= A_hi:
        Q_max = max(Q_max, eval_Q(s_vtx, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p))
    c_cub = Q_max / (2 * lam)

    # 3. Disjoint-support retained positive term P(s, h) legality
    check(C0_ret >= 0 and D0_ret >= 0, "retained P coefficients nonnegative")
    Q_min_A = min(
        eval_Q(A_lo, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p),
        eval_Q(A_hi, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p),
        eval_Q(A_lo, q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m),
        eval_Q(A_hi, q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m),
    )
    check(2 * lam * C0_ret <= Q_min_A, "retained P C0 legality 2*lam*C0 <= Q_min([A_lo, A_hi])")
    neg_p_prime_min = -(alpha1 + 2 * alpha2 * A_hi) - 2 * alpha2 * kappa / 3
    check(4 * lam * D0_ret <= neg_p_prime_min, "retained P D0 legality 4*lam*D0 <= -p'(A_hi) - 2*a2*kappa/3")

    # 4. Chord allowance with K_curv = 3 across all 3 cell classes
    K_curv = F(3, 1)
    check(F(3, 2) * B * B * F(108, 100) + F(1, 2) * beta * B * B * c0p + F(18, 100) < K_curv, "Lip((R_B*W)') < 3")
    check(aux > lam, "aux > lam")
    check(K_curv / (8 * n * n) <= F(3, 20) * (aux - lam), "smooth cell chord allowance")
    check(B * delta_H_max / 2 < F(24, 1000000), "jump at x_{U,jump} < 24/1,000,000")
    check(K_curv / (8 * n * n) + F(24, 1000000 * 4 * n) <= F(2, 5) * (aux - lam), "x_{U,jump} cell chord allowance")
    check(K_curv / (8 * n * n) + F(1, 1000000 * 4 * n) <= F(3, 4) * (aux - lam), "x_dagger cell chord allowance")

    # 5. Marked sigma-asymmetric concavity Phi''(t) < 0
    b_min = b_tT
    check(hi - b_t0 / 3 - 2 * d0 > F(1, 4), "z_lo + 2/3 > 1/4 => W >= 4/5")
    b_prime_abs = 3 * B - 6 * d0 / T
    beta_p = B
    beta_m = B - 6 * d0 / T
    weighted_beta2 = F(2, 3) * beta_p * beta_p + F(1, 3) * beta_m * beta_m
    coeff_boundary = F(2, 5) - (-g) * F(42, 100) / (2 * b_min)
    check(coeff_boundary > F(1, 3), "boundary coeff > 1/3")
    neg_curv_lb = F(3, 4) * coeff_boundary * weighted_beta2 / lam
    x_kink_max = (F(1, 2) + 2 * (d0 + abs(c0_m))) / (b_min - g)
    check(x_kink_max < F(2, 5), "x_kink_max < 2/5")
    delta_prime_abs = d0 / T
    c_prime_abs = abs(c0_m) / T
    kink_gap = 6 * (d0 + abs(c0_m)) / (b_min - g)
    term_v_ub = (
        F(3, 4)
        * ((-g) * b_prime_abs / b_min)
        * F(42, 100)
        * (b_prime_abs * F(61, 450) + F(4, 3) * delta_prime_abs * kink_gap)
        / lam
    )
    c_bdry_ub = c_prime_abs * (abs(beta_m) + beta_p) * F(42, 100) / lam
    pos_curv_ub = term_v_ub + c_bdry_ub + F(1, 20) + 2 * lam * b_prime_abs / 64
    check(pos_curv_ub < neg_curv_lb, "sigma-asymmetric concavity Phi''(t) < 0 failed")

    # 6. Build piecewise-linear cells & exact primitives
    u_cell = list(w_ord[:first])
    v_cell = list(w_ord[1 : first + 1])
    for ha, hb in zip(h_knots, h_knots[1:]):
        check((hb - ha) % step == 0, "step divisibility")
        inc = (hb - ha) // step
        for k in range(step):
            u_cell.append(ha + k * inc)
            v_cell.append(ha + (k + 1) * inc)
    rem = last - len(u_cell)
    u_cell.extend([unit] * rem)
    v_cell.extend([unit] * rem)

    sums, sums2, sums3 = [0], [0], [0]
    for u, v in zip(u_cell, v_cell):
        sums3.append(sums3[-1] + 4 * sums2[-1] + 6 * sums[-1] + 3 * u + v)
        sums2.append(sums2[-1] + 3 * sums[-1] + 2 * u + v)
        sums.append(sums[-1] + u + v)

    def at(x: F) -> tuple[F, F, F]:
        iq, t = divmod(n * (x - L), 1)
        idx = int(iq)
        if idx == last and t == 0:
            return F(sums[last], 2 * n * unit), F(sums2[last], 6 * n * n * unit), F(sums3[last], 24 * n**3 * unit)
        check(0 <= idx < last, "primitive index")
        u_i = u_cell[idx]
        d_i = v_cell[idx] - u_i
        p_v = sums[idx] + 2 * u_i * t + d_i * t * t
        h_v = sums2[idx] + 3 * sums[idx] * t + 3 * u_i * t * t + d_i * t**3
        j_v = sums3[idx] + 4 * sums2[idx] * t + 6 * sums[idx] * t * t + 4 * u_i * t**3 + d_i * t**4
        return p_v / (2 * n * unit), h_v / (6 * n * n * unit), j_v / (24 * n**3 * unit)

    # 7. Global profile, jump-cell, slope, S-proxy, chi, and jump checks
    check(min(w_ord) * 20 >= 3 * unit and max(w_ord) <= unit, "3/20 <= W <= 1")
    check(min(h_knots) * 20 >= 3 * unit and max(h_knots) <= unit and h_knots[-1] == unit, "3/20 <= H <= 1")
    delta_H = F(h_knots[0] - w_ord[-1], unit)
    check(0 <= delta_H <= delta_H_max, "0 <= H(0^+) - W(1/(2B)) <= delta_H_max")
    check(n * max(abs(v - u) for u, v in zip(u_cell, v_cell)) <= F(108, 100) * unit, "cellwise Lip <= 108/100")
    check(5 * min(w_ord[3 * n // 4 :]) >= 4 * unit and 5 * min(h_knots) >= 4 * unit, "W,H >= 4/5 on [1/4, 5/6]")

    i_U_jump = floor_frac((x_U_jump - L) * n)
    check(5 * w_ord[i_U_jump] >= 2 * unit and 5 * w_ord[i_U_jump + 1] >= 2 * unit, "W >= 2/5 on x_{U,jump} cell")
    i_dag = floor_frac((x_dag - L) * n)
    check(4 * w_ord[i_dag] >= 3 * unit and 4 * w_ord[i_dag + 1] >= 3 * unit, "W >= 3/4 on x_dagger cell")

    check(i_hi < first, "[A_lo, A_hi] below 1/(2B)")
    for k in range(i_lo, i_hi):
        s_k = L + F(k, n)
        check(w_ord[k + 1] >= w_ord[k], f"W' >= 0 failed at cell {k}")
        check((w_ord[k + 1] - w_ord[k]) * n <= (b0_sl + b1_sl * s_k + b2_sl * s_k * s_k) * unit, f"quad slope failed at cell {k}")
    check(max(w_ord[i_lo : i_hi + 1]) * 100 <= 42 * unit, "W <= 0.42 on [A_lo, A_hi]")

    def eval_W(s: F) -> F:
        iq, fr = divmod(n * (s - L), 1)
        idx = int(iq)
        check(0 <= idx < first, "eval_W inside unmarked region")
        return (w_ord[idx] + fr * (w_ord[idx + 1] - w_ord[idx])) / unit

    def eval_S(s: F) -> F:
        return (eval_W(g * s + lo) + kappa * s * (p1 + p2 * s + p3 * s * s)) / (2 * lam)

    y_lo, y_hi = g * A_hi + lo, g * A_lo + lo
    k_s0 = ceil_frac((y_lo - L) * n)
    k_s1 = floor_frac((y_hi - L) * n)
    break_pts = [A_lo, A_hi] + [(L + F(k, n) - lo) / g for k in range(k_s0, k_s1 + 1)]
    cubic_sag = max(abs(kappa * (p2 + 3 * p3 * sv) / lam - 2 * alpha2) for sv in (A_lo, A_hi)) / (8 * (abs(g) * n) ** 2)
    res_S_exact = max(abs(eval_S(s) - (alpha0 + alpha1 * s + alpha2 * s * s)) for s in break_pts) + cubic_sag

    eps_pos_needed = res_S_exact / (2 * lam)
    eps_max = max(eps_p, eps_n)
    # Quadratic-kappa normalized negative-child proxy bound (v1.0.3 correction)
    eps_neg_needed = (res_S_exact + kappa * (eps_max * abs(A_lo) + c_cub * kappa * A_lo * A_lo)) / (2 * lam)
    check(eps_pos_needed <= eps_p, "signed eps_pos bound failed")
    check(eps_neg_needed <= eps_n, "signed eps_neg bound failed")

    A_r = g * r + lo
    W_r = eval_W(A_r)
    k_r_lo = floor_frac((A_r - kappa - L) * n)
    k_r_mid = floor_frac((A_r - L) * n)
    k_r_hi = ceil_frac((A_r + kappa - L) * n)
    M_chi_p_max = max(F((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_mid, k_r_hi))
    m_chi_m_min = min(F((w_ord[k + 1] - w_ord[k]) * n, unit) for k in range(k_r_lo, k_r_mid + 1))

    y_chi_lo, y_chi_hi = g * (A_r + kappa) + lo, g * (A_r - kappa) + lo
    kc0 = ceil_frac((y_chi_lo - L) * n)
    kc1 = floor_frac((y_chi_hi - L) * n)
    chi_s_pts = [A_r - kappa, A_r + kappa] + [(L + F(k, n) - lo) / g for k in range(kc0, kc1 + 1)]
    S_chi_max = max(eval_S(u) for u in chi_s_pts) + cubic_sag

    c0p_need = (W_r + kappa * (r + kappa / beta) * S_chi_max) / (2 * lam)
    c1p_need = M_chi_p_max / (4 * lam)
    c0m_need = (W_r + kappa * r * S_chi_max) / (2 * lam)
    c1m_need = m_chi_m_min / (4 * lam)
    check(c0p_need <= c0p, "c_chi0_p bound failed")
    check(c1p_need <= c1p, "c_chi1_p bound failed")
    check(c0m_need <= c0m, "c_chi0_m bound failed")
    check(c1m <= c1m_need, "c_chi1_m lower-slope bound failed")

    S_r = eval_S(r)
    Q_p_r = q0_p + q1_p_pos * r + q2_p * r * r
    check(c0p >= S_r + eps_p * kappa * r, "x_* linear jump elimination failed")
    check(c1p >= Q_p_r, "x_* quadratic jump elimination failed")
    h_dag = 2 * kappa * x_dag
    dag_jump = (B / 2) * ((c0p - S_r) * h_dag + (c1p - Q_p_r) * h_dag * h_dag)
    check(dag_jump <= F(1, 1000000), "x_dagger upward jump <= 1e-6 failed")

    max_H_slope = max(F(hb - ha, unit) / (T / pieces) for ha, hb in zip(h_knots, h_knots[1:]))
    check(max_H_slope <= F(1, 64), "H' <= 1/64 failed")

    def edges_sigma(x: F, b_val: F, dv: F, cv: F, sigma: int) -> tuple[F, F, F, F, F]:
        z_eff = b_val * x - 2 * sigma * dv
        shift = (b_val - g) * x - 2 * sigma * (dv + cv)
        A = max(g * x + 2 * sigma * cv, z_eff - F(1, 2)) + lo
        U = A + 1 + min(F(0), shift)
        D = -2 * A
        E = D - 2 * min(F(1, 2), max(F(0), shift))
        check(L < A < U < R and L < E <= D < R, "edges inside I")
        return A, U, D, E, shift

    def qint_quad(u: F, u_top: F, q0: F, q1n: F, q1p: F, q2n: F, q2p: F) -> F:
        nl, nh = min(u, F(0)), min(u_top, F(0))
        pl, ph = max(u, F(0)), max(u_top, F(0))
        return (
            q0 * (u_top - u)
            + q1n * (nh * nh - nl * nl) / 2
            + q1p * (ph * ph - pl * pl) / 2
            + q2n * (nh**3 - nl**3) / 3
            + q2p * (ph**3 - pl**3) / 3
        )

    def abs_int_exact(u: F, u_top: F) -> F:
        return (u_top * abs(u_top) - u * abs(u)) / 2

    def chi_int_pos(a_i: F, b_i: F, h: F) -> F:
        if h <= 0:
            return F(0)
        v = max(F(0), min(h / beta, a_i - r))
        w = max(F(0), min(h / beta, b_i - r))
        if w <= v:
            return F(0)
        k0 = c0p * h + c1p * h * h
        k1 = -c0p * beta + c1p * 2 * g * h
        k2 = -c1p * (B + g) * beta
        return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3

    def chi_int_neg(a_i: F, b_i: F, t_abs: F) -> F:
        if t_abs <= 0:
            return F(0)
        v = max(F(0), min(t_abs / beta, r - b_i))
        w = max(F(0), min(t_abs / beta, r - a_i))
        if w <= v:
            return F(0)
        k0 = c0m * t_abs - c1m * t_abs * t_abs
        k1 = -c0m * beta - c1m * 2 * g * t_abs
        k2 = c1m * (B + g) * beta
        return k0 * (w - v) + k1 * (w * w - v * v) / 2 + k2 * (w**3 - v**3) / 3

    def int_s2_outside_A(u: F, v: F) -> F:
        if v <= u:
            return F(0)
        tot = (v**3 - u**3) / 3
        ol = max(u, A_lo)
        oh = min(v, A_hi)
        if oh > ol:
            tot -= (oh**3 - ol**3) / 3
        return tot

    # 8. Exact ordinary-node fixed-point check R_B^*(W + P) >= aux * W on all first+1 nodes
    min_ord_slack = None
    if not skip_ordinary_rows:
        den = ilcm(3, B.denominator, g.denominator)
        den2 = den * den
        den4 = den2 * den2
        F0 = F(0)
        F_half = F(1, 2)
        p1_h = p1 / 2
        p2_t = p2 / 3
        p3_q = p3 / 4
        r2 = r * r
        r3 = r2 * r
        r4 = r2 * r2
        k2 = kappa * kappa
        k3 = k2 * kappa
        k2_4lam = k2 / (4 * lam)
        c_cub_k3_h = c_cub * k3 / 6
        C0_k3_h = C0_ret * k3 / 2
        D0_k3_q = D0_ret * k3 / 4
        D0_k3_h = D0_ret * k3 / 2
        u_over_aux = unit / aux
        inv_n = F(1, n)
        c0_row = F(1, 8 * n * den2) / aux
        c1_base = kappa / (8 * lam * g * n * den4 * aux)
        n_den = n * den
        n_den2 = n * den2

        def primitive_int(idx: int, t_i: int, d_i: int) -> int:
            if idx == last and t_i == 0:
                return d_i * d_i * sums[last]
            u_i = u_cell[idx]
            return d_i * d_i * sums[idx] + 2 * d_i * t_i * u_i + t_i * t_i * (v_cell[idx] - u_i)

        for i in range(first + 1):
            x = L + i * inv_n
            bx = B * x
            gx = g * x
            sh = bx - gx
            A = (gx if gx >= bx - F_half else bx - F_half) + lo
            U = A + 1 + (sh if sh < 0 else F0)
            D = -2 * A
            E = D - (F(1) if sh >= F_half else (2 * sh if sh > 0 else F0))
            tp = r if U >= r else U
            E0 = r if E >= r else E

            tA = (A - L) * n_den
            tU = (U - L) * n_den
            tD = (D - L) * n_den
            tE = (E - L) * n_den
            Av = primitive_int(*divmod(tA.numerator, den), den)
            Uv = primitive_int(*divmod(tU.numerator, den), den)
            Dv = primitive_int(*divmod(tD.numerator, den), den)
            Ev = primitive_int(*divmod(tE.numerator, den), den)

            ip1 = (g * tp + lo - L) * n_den2
            ip2 = (g * A + lo - L) * n_den2
            ip3 = (g * r + lo - L) * n_den2
            ip4 = (g * E0 + lo - L) * n_den2
            pv = primitive_int(*divmod(ip1.numerator, den2), den2)
            qv = primitive_int(*divmod(ip2.numerator, den2), den2)
            sv = primitive_int(*divmod(ip3.numerator, den2), den2)
            vv = primitive_int(*divmod(ip4.numerator, den2), den2)

            A2 = A * A; A3 = A2 * A; A4 = A2 * A2
            tp2 = tp * tp; tp3 = tp2 * tp; tp4 = tp2 * tp2
            E02 = E0 * E0; E03 = E02 * E0; E04 = E02 * E02
            poly_F = (
                p1_h * (tp2 - A2 - r2 + E02)
                + p2_t * (tp3 - A3 - r3 + E03)
                + p3_q * (tp4 - A4 - r4 + E04)
            )
            if x <= 0:
                low_Q = qint_quad(A, tp, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p)
                hi_Q = F0
                chi_tot = chi_int_pos(A, U, -kappa * x) / 2
                mix_term = eps_p * abs_int_exact(A, tp) * k2 * (-x) / 2
                cub_term = F0
            else:
                low_Q = qint_quad(A, tp, q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m)
                hi_Q = qint_quad(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p)
                chi_tot = chi_int_neg(A, U, kappa * x) / 2 + chi_int_pos(E, D, 2 * kappa * x) / 4
                mix_term = (eps_n * abs_int_exact(A, tp) + eps_p * abs_int_exact(E0, r)) * k2 * x / 2
                cub_term = c_cub_k3_h * (tp3 - A3) * x

            quad_term = (low_Q / 2 + hi_Q) * k2 * x * x

            xl = L + (i - 1 if i > 0 else 0) * inv_n
            xv = L + (i + 1 if i < first else first) * inv_n
            a_st = max(g * xl + lo, B * xv - F_half + lo)
            t_st = min(r, hi + B * xl)
            e_st = min(r, hi - 2 * B * xl)
            L_pos = -xv if xv < 0 else F0
            H_pos = xl if xl > 0 else F0
            ret_C = C0_k3_h * (
                (L_pos * int_s2_outside_A(a_st, t_st) if L_pos > 0 else F0)
                + (H_pos * int_s2_outside_A(e_st, r) if H_pos > 0 else F0)
            )
            t_pos = t_st if t_st > 0 else F0
            e_pos = e_st if e_st > 0 else F0
            LpH = L_pos + H_pos
            ret_D = (
                (D0_k3_q * LpH * LpH * t_pos * t_pos if LpH > 0 and t_pos > 0 else F0)
                + (D0_k3_h * H_pos * H_pos * (r2 - e_pos * e_pos) if H_pos > 0 and e_pos < r else F0)
            )

            rhs_scaled = (
                c0_row * (2 * (Uv - Av) + Dv - Ev)
                + (c1_base * x) * (pv - qv - sv + vv)
                + u_over_aux * (k2_4lam * x * poly_F - quad_term - chi_tot - mix_term - cub_term + ret_C + ret_D)
            )
            diff = floor_frac(rhs_scaled) - w_ord[i]
            if min_ord_slack is None or diff < min_ord_slack:
                min_ord_slack = diff
            check(diff >= 0, f"fixedpoint R_B^* W >= aux*W failed at node {i} (diff={diff})")

    # 9. Exact marked-knot check G_hat(t_k) >= lam * H(t_k) across all pieces+1 knots
    def average(xv: F, yv: F) -> F:
        px, hx, _ = at(xv)
        if xv == yv:
            return px
        return (at(yv)[1] - hx) / (yv - xv)

    def poly_moment_int(x: F, y: F, px: F, py: F, pw: int, dp: int) -> F:
        m = (py - px) / (y - x)
        c = px - m * x
        if dp == 1:
            return m * (y**(pw + 2) - x**(pw + 2)) / (pw + 2) + c * (y**(pw + 1) - x**(pw + 1)) / (pw + 1)
        if dp == 2:
            return (
                m * m * (y**(pw + 3) - x**(pw + 3)) / (pw + 3)
                + 2 * m * c * (y**(pw + 2) - x**(pw + 2)) / (pw + 2)
                + c * c * (y**(pw + 1) - x**(pw + 1)) / (pw + 1)
            )
        if dp == 3:
            return (
                m**3 * (y**(pw + 4) - x**(pw + 4)) / (pw + 4)
                + 3 * m * m * c * (y**(pw + 3) - x**(pw + 3)) / (pw + 3)
                + 3 * m * c * c * (y**(pw + 2) - x**(pw + 2)) / (pw + 2)
                + c**3 * (y**(pw + 1) - x**(pw + 1)) / (pw + 1)
            )
        if dp == 4:
            return (
                m**4 * (y**(pw + 5) - x**(pw + 5)) / (pw + 5)
                + 4 * m**3 * c * (y**(pw + 4) - x**(pw + 4)) / (pw + 4)
                + 6 * m**2 * c**2 * (y**(pw + 3) - x**(pw + 3)) / (pw + 3)
                + 4 * m * c**3 * (y**(pw + 2) - x**(pw + 2)) / (pw + 2)
                + c**4 * (y**(pw + 1) - x**(pw + 1)) / (pw + 1)
            )
        raise ValueError(dp)

    def boole5(fn, x: F, y: F) -> F:
        h = (y - x) / 4
        return (y - x) * (7 * fn(x) + 32 * fn(x + h) + 12 * fn(x + 2 * h) + 32 * fn(x + 3 * h) + 7 * fn(y)) / 90

    area = sum(ha + hb for ha, hb in zip(h_knots, h_knots[1:])) * T / (2 * pieces * unit)

    def corr_sub(x: F, y: F, b_val: F, dv: F, cv: F, sigma: int) -> F:
        mid = (x + y) / 2
        Ax, Ux, _, Ex, _ = edges_sigma(x, b_val, dv, cv, sigma)
        Ay, Uy, _, Ey, _ = edges_sigma(y, b_val, dv, cv, sigma)
        _, _, _, _, shift_m = edges_sigma(mid, b_val, dv, cv, sigma)
        has_hi = shift_m > 0
        x_pos = mid > 0
        tpx, tpy = min(r, Ux), min(r, Uy)
        E0x, E0y = min(r, Ex), min(r, Ey)
        check(Ax < 0 and Ay < 0 and tpx > 0 and tpy > 0, "low branch straddles 0")
        check((x >= 0 and y >= 0) or (x <= 0 and y <= 0), "x sign constant")
        if has_hi:
            check((E0x >= 0 and E0y >= 0) or (E0x <= 0 and E0y <= 0), "E0 sign constant")

        d2 = (y**2 - x**2) / 2
        d3 = (y**3 - x**3) / 3

        def moment_F(px: F, py: F) -> F:
            m = (py - px) / (y - x)
            v = g * px + lo
            if m != 0:
                _, hx, jx = at(v)
                _, hy, jy = at(g * py + lo)
                sl = g * m
                mass = (y * hy - x * hx) / sl - (jy - jx) / (sl * sl)
            else:
                mass = d2 * at(v)[0]
            poly2 = poly_moment_int(x, y, px, py, 1, 2)
            poly3 = poly_moment_int(x, y, px, py, 1, 3)
            poly4 = poly_moment_int(x, y, px, py, 1, 4)
            return (mass / g + kappa * (p1 * poly2 / 2 + p2 * poly3 / 3 + p3 * poly4 / 4)) / (2 * lam)

        lin_int = kappa * (moment_F(tpx, tpy) - moment_F(Ax, Ay) - moment_F(r, r) + moment_F(E0x, E0y)) / 2

        if x_pos:
            q0_l, q1n_l, q1p_l, q2n_l, q2p_l = q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m
            q0_h, q1n_h, q1p_h, q2n_h, q2p_h = q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p
        else:
            q0_l, q1n_l, q1p_l, q2n_l, q2p_l = q0_p, q1_p_neg, q1_p_pos, q2_p_neg, q2_p
            q0_h, q1n_h, q1p_h, q2n_h, q2p_h = q0_m, q1_m_neg, q1_m_pos, q2_m_neg, q2_m

        low_Q_int = (
            q0_l * (poly_moment_int(x, y, tpx, tpy, 2, 1) - poly_moment_int(x, y, Ax, Ay, 2, 1))
            - (q1n_l / 2) * poly_moment_int(x, y, Ax, Ay, 2, 2)
            + (q1p_l / 2) * poly_moment_int(x, y, tpx, tpy, 2, 2)
            - (q2n_l / 3) * poly_moment_int(x, y, Ax, Ay, 2, 3)
            + (q2p_l / 3) * poly_moment_int(x, y, tpx, tpy, 2, 3)
        )
        hi_Q_int = F(0)
        if has_hi:
            if E0x >= 0 and E0y >= 0:
                hi_Q_int = (
                    q0_h * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    + (q1p_h / 2) * (r * r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 2))
                    + (q2p_h / 3) * (r**3 * d3 - poly_moment_int(x, y, E0x, E0y, 2, 3))
                )
            else:
                hi_Q_int = (
                    q0_h * (r * d3 - poly_moment_int(x, y, E0x, E0y, 2, 1))
                    - (q1n_h / 2) * poly_moment_int(x, y, E0x, E0y, 2, 2)
                    + (q1p_h / 2) * r * r * d3
                    - (q2n_h / 3) * poly_moment_int(x, y, E0x, E0y, 2, 3)
                    + (q2p_h / 3) * r**3 * d3
                )
        quad_int_tot = kappa * kappa * (low_Q_int / 2 + hi_Q_int)

        def chi_at(xv: F) -> F:
            Av, Uv, Dv, Ev, shv = edges_sigma(xv, b_val, dv, cv, sigma)
            if xv <= 0:
                c_low = chi_int_pos(Av, Uv, -kappa * xv)
                c_hi = chi_int_neg(Ev, Dv, -2 * kappa * xv) if shv > 0 else F(0)
            else:
                c_low = chi_int_neg(Av, Uv, kappa * xv)
                c_hi = chi_int_pos(Ev, Dv, 2 * kappa * xv) if shv > 0 else F(0)
            return c_low / 2 + c_hi / 4

        chi_int_tot = boole5(chi_at, x, y)

        sgn_x = F(1) if x_pos else F(-1)
        eps_low = eps_n if x_pos else eps_p
        low_abs_int = sgn_x * (poly_moment_int(x, y, Ax, Ay, 1, 2) + poly_moment_int(x, y, tpx, tpy, 1, 2)) / 2
        hi_abs_int = F(0)
        eps_hi = eps_p if x_pos else eps_n
        if has_hi:
            if E0x >= 0 and E0y >= 0:
                hi_abs_int = sgn_x * (r * r * d2 - poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
            else:
                hi_abs_int = sgn_x * (r * r * d2 + poly_moment_int(x, y, E0x, E0y, 1, 2)) / 2
        mix_int_tot = kappa * kappa * (eps_low * low_abs_int / 2 + eps_hi * hi_abs_int / 2)

        cub_int_tot = F(0)
        if x_pos:
            cub_int_tot += c_cub * kappa**3 * (poly_moment_int(x, y, tpx, tpy, 1, 3) - poly_moment_int(x, y, Ax, Ay, 1, 3)) / 6
        if has_hi and not x_pos:
            cub_int_tot += c_cub * kappa**3 * (-(r**3 * d2 - poly_moment_int(x, y, E0x, E0y, 1, 3))) / 6

        return lin_int - quad_int_tot - chi_int_tot - mix_int_tot - cub_int_tot

    vals_lam = []
    for t in knots:
        dv, cv, b_val = delta_of(t), c_of(t), b_of(t)
        g_comb = F(0)
        for sigma, weight in ((1, F(2, 3)), (-2, F(1, 3))):
            x_sp = (F(1, 2) + 2 * sigma * dv) / b_val
            x0 = 2 * sigma * (dv + cv) / (b_val - g)
            x_kink = (F(1, 2) + 2 * sigma * (dv + cv)) / (b_val - g)
            x_Ur = (r - hi + 2 * sigma * dv) / b_val
            x_Urp = (r - hi + 2 * sigma * dv) / (b_val + kappa / beta)
            x_Er = (hi - r + 4 * sigma * dv) / (2 * b_val)
            x_Erp = (hi - r + 4 * sigma * dv) / (2 * (b_val + kappa / beta))
            x_E0 = (hi + 4 * sigma * dv) / (2 * b_val)
            pts = sorted(set([lo, x_sp] + [p for p in (x_Ur, x_Urp, F(0), x0, x_Erp, x_Er, x_E0, x_kink) if lo < p < x_sp]))
            mass = hi + (area - F(1, 2) - 2 * sigma * dv - T) / b_val
            for xa, xb in zip(pts, pts[1:]):
                check(xa < xb, "split order")
                Ax, Ux, Dx, Ex, _ = edges_sigma(xa, b_val, dv, cv, sigma)
                Ay, Uy, Dy, Ey, _ = edges_sigma(xb, b_val, dv, cv, sigma)
                base_int = (xb - xa) * (2 * (average(Ux, Uy) - average(Ax, Ay)) + average(Dx, Dy) - average(Ex, Ey)) / 4
                corr_int = corr_sub(xa, xb, b_val, dv, cv, sigma)
                mass += (base_int + corr_int) / lam
            g_comb += weight * mass
        vals_lam.append(F(3, 4) * g_comb)

    ratios = [v / (lam * F(hk, unit)) for v, hk in zip(vals_lam, h_knots)]
    check(all(v * unit >= lam * hk for v, hk in zip(vals_lam, h_knots)), "G_hat(t_k) >= lam*H(t_k) failed")

    # 10. Exact rational 24-term atanh log conversion
    _, ln_inv_lam_hi = atanh_ln_bounds(1 / lam, terms=24)
    ln2_lo, _ = atanh_ln_bounds(F(2, 1), terms=24)
    c4c_sq_ub = 8 * ln_inv_lam_hi / ln2_lo
    cnat_sq_ub = 8 * ln_inv_lam_hi

    target_c4c_12 = F(2505332195455, 10**12)
    target_cnat_12 = F(2085825871808, 10**12)
    live_main_12 = F(2505332198192, 10**12)
    pr1055_12 = F(2505332197002, 10**12)

    check(c4c_sq_ub < target_c4c_12 * target_c4c_12, "C_4c < 2.505332195455 failed")
    check(target_c4c_12 < pr1055_12 < live_main_12, "strict improvement over PR1055 and live main")
    check(cnat_sq_ub < target_cnat_12 * target_cnat_12, "C_nat < 2.085825871808 failed")

    return {
        "sha256": sha,
        "lam": lam,
        "aux": aux,
        "gT": vals_lam[-1],
        "min_ratio": min(ratios),
        "min_ord_slack": min_ord_slack,
        "res_S_exact": res_S_exact,
        "eps_pos_needed": eps_pos_needed,
        "eps_neg_needed": eps_neg_needed,
        "delta_H": delta_H,
        "target_c4c_12": target_c4c_12,
        "target_cnat_12": target_cnat_12,
        "elapsed": time.monotonic() - t0,
    }


def run_negative_controls(witness_path: Path = WITNESS_PATH) -> int:
    def mut_lam(d: dict) -> None:
        d["lam"] = str(F(d["lam"]) + F(1, 10**9))
        d["aux"] = str(F(d["aux"]) + F(1, 10**9))

    def mut_aux(d: dict) -> None:
        d["aux"] = str(F(d["lam"]) + F(1, 10**10))

    def mut_w(d: dict) -> None:
        d["w_ord"][100] += 10**8

    def mut_h(d: dict) -> None:
        d["h_knots"][10] += int(d["step"]) * 10**7

    def mut_eps_n(d: dict) -> None:
        d["eps_neg"] = str(F(2, 10**6))

    def mut_C0(d: dict) -> None:
        d["C0_ret"] = str(F(400, 1000))

    def mut_D0(d: dict) -> None:
        d["D0_ret"] = str(F(70, 1000))

    def mut_c0m(d: dict) -> None:
        d["c0_m"] = str(F(-1, 100))

    controls = [
        ("NC1_inflate_lam", mut_lam, True),
        ("NC2_shrink_chord_gap", mut_aux, True),
        ("NC3_tamper_ordinary_node", mut_w, False),
        ("NC4_tamper_mark_knot", mut_h, True),
        ("NC5_tighten_eps_neg_v103", mut_eps_n, True),
        ("NC6_inflate_C0_ret", mut_C0, True),
        ("NC7_inflate_D0_ret", mut_D0, True),
        ("NC8_illegal_marked_memory", mut_c0m, True),
    ]
    passed = 0
    for name, fn, skip_ord in controls:
        rejected = False
        reason = ""
        try:
            verify_witness(witness_path, mutate_fn=fn, skip_ordinary_rows=skip_ord)
        except AssertionError as exc:
            rejected = True
            reason = str(exc)
        check(rejected, f"Negative control {name} was NOT rejected!")
        passed += 1
        print(f"  [PASS] {name}: rejected ({reason})")
    return passed


def main() -> None:
    t_all = time.monotonic()
    print(f"Verifying witness: {WITNESS_PATH}")
    res = verify_witness(WITNESS_PATH)
    print(f"  SHA-256:          {res['sha256']}")
    print(f"  lambda:           {res['lam']} ({fmt_dec(res['lam'], 12)})")
    print(f"  Lambda (aux):     {res['aux']} ({fmt_dec(res['aux'], 12)})")
    print(f"  G_hat(T):         {fmt_dec(res['gT'], 12)}")
    print(f"  min mark ratio:   {fmt_dec(res['min_ratio'], 12)}")
    print(f"  min ord slack:    {res['min_ord_slack']} (out of 90,553 nodes)")
    print(f"  res_S_exact:      {fmt_dec(res['res_S_exact'], 10)}")
    print(f"  eps_pos_needed:   {fmt_dec(res['eps_pos_needed'], 10)}")
    print(f"  eps_neg_needed:   {fmt_dec(res['eps_neg_needed'], 10)}")
    print(f"  delta_H:          {fmt_dec(res['delta_H'], 10)}")
    print(f"  Certified C_4c  < {fmt_dec(res['target_c4c_12'], 12)} (strictly < 2.5053321955)")
    print(f"  Certified C_nat < {fmt_dec(res['target_cnat_12'], 12)}")
    print(f"  Primary check:    {res['elapsed']:.2f}s")
    print("Running 8 adversarial negative controls:")
    nc_ok = run_negative_controls(WITNESS_PATH)
    total = time.monotonic() - t_all
    print(f"ALL CHECKS PASSED ({nc_ok}/8 negative controls rejected, total {total:.2f}s, 0 floats)")


if __name__ == "__main__":
    main()
