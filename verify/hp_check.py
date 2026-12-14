"""60-digit high-precision mpmath verification for Daurat-Gardner Problem 1.46."""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 60


def main() -> None:
    # 1. Verify exact 8+8 integer pair separation and L_8 / d-dimensional margins
    eps = mp.mpf(1) / 8
    a_l8 = 2 * mp.power(17, 8)
    b_l8 = mp.power(19, 8) + mp.power(8, 8)
    c4 = mp.mpf("15000000000")
    assert a_l8 < c4 < b_l8

    a_eps = 2 * mp.power(17 + eps, 8)
    b_eps = mp.power(19 - eps, 8) + mp.power(8 - eps, 8)
    assert a_eps < c4 - mp.mpf("2e8")
    assert b_eps > c4 + mp.mpf("1e9")

    # 2. Verify continuous angular continuum phi in (0, arctan(1/2)) for V_4 (t = 2)
    t2 = mp.mpf(2)
    phi_max = mp.atan(mp.mpf(1) / 2)
    phi_opt = phi_max / 2
    rho_opt = mp.sqrt(mp.mpf(5)) / 2
    assert abs(mp.cos(2 * phi_opt) + mp.sin(2 * phi_opt) / 2 - rho_opt) < mp.mpf("1e-50")

    for k in range(1, 50):
        phi = phi_max * k / 50
        s = mp.cot(phi) - t2
        assert s > 0
        rho_alg = 1 + 2 * s / (t2 * ((s + t2) ** 2 + 1))
        rho_trig = mp.cos(2 * phi) + mp.sin(2 * phi) / t2
        assert abs(rho_alg - rho_trig) < mp.mpf("1e-50")
        assert rho_alg > 1
        assert rho_alg <= rho_opt + mp.mpf("1e-50")

    # 3. Verify two-sided L^1 bounds at chi = 5: lower = 161 - 72*sqrt(5), upper = 1 - 2/sqrt(5)
    tau5 = mp.sqrt(5) - 2
    rel_lo = mp.power(tau5, 4)
    rel_lo_exact = 161 - 72 * mp.sqrt(5)
    rel_hi = tau5 / (tau5 + 2)
    rel_hi_exact = 1 - 2 / mp.sqrt(5)
    assert abs(rel_lo - rel_lo_exact) < mp.mpf("1e-50")
    assert abs(rel_hi - rel_hi_exact) < mp.mpf("1e-50")
    assert mp.mpf(1) / 324 < rel_lo < rel_hi

    # 4. Verify universal (k1, k2) family across chi in {2, 3, 4, 5, 6, 7, 10, 17, 26}
    for k1, k2 in [(1, 1), (1, 2), (1, 3), (2, 2), (1, 4), (1, 5), (2, 3), (3, 3), (4, 4), (5, 5)]:
        chi = mp.mpf(1 + k1 * k2)
        t = mp.sqrt(mp.mpf(k1 * k2))
        s_star = mp.sqrt(chi)
        rho_star = mp.sqrt(chi / (chi - 1))
        rho_check = 1 + 2 * s_star / (t * ((s_star + t) ** 2 + 1))
        assert abs(rho_star - rho_check) < mp.mpf("1e-50")
        assert rho_star - 1 < mp.mpf(1) / (2 * k1 * k2)
        assert mp.mpf(1) / (2 * k1 * k2) < min(mp.mpf(1) / k1, mp.mpf(1) / k2)
        tau = mp.sqrt(chi) - mp.sqrt(chi - 1)
        l1_lo = mp.power((rho_star - 1) / (rho_star + 1), 2)
        l1_hi = tau / (tau + 2)
        assert abs(l1_lo - mp.power(tau, 4)) < mp.mpf("1e-50")
        assert l1_lo < l1_hi
        delta = mp.mpf(0) if (k1 % 2 == 1 or k2 % 2 == 1) else mp.mpf(1) / max(k1, k2)
        r_min = int(mp.floor(mp.log(2) / mp.log(chi / (chi - 1)))) + 1
        assert mp.power(rho_star, 2 * r_min) + mp.power(delta, 2 * r_min) > 2

    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
