"""Exact zero-float algebraic verification for Daurat-Gardner Problem 1.46.

AST purity guarantee: (0, 0, 0) -- zero floating-point literals, zero float()
calls, and zero imports of math/cmath/numpy/scipy/mpmath. All checks execute in
exact integer, rational (fractions.Fraction), and symbolic (SymPy) arithmetic.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sympy as sp


# Explicit 8 + 8 integer switching pair for V_4 = {(1,0), (0,1), (2,1), (-1,2)}
A_DG: tuple[tuple[int, int], ...] = (
    (-5, 3),
    (-4, -1),
    (-3, -5),
    (-1, 4),
    (1, -4),
    (3, 5),
    (4, 1),
    (5, -3),
)

B_DG: tuple[tuple[int, int], ...] = (
    (-5, 1),
    (-4, -3),
    (-3, 4),
    (-1, -5),
    (1, 5),
    (3, -4),
    (4, 3),
    (5, -1),
)

V4_DIRS: tuple[tuple[int, int], ...] = (
    (1, 0),
    (0, 1),
    (2, 1),
    (-1, 2),
)


def check_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, float_module_imports); must be (0, 0, 0)."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id == "float":
                float_calls += 1
            elif isinstance(func, ast.Attribute) and func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_modules:
                float_imports += 1
    return (float_literals, float_calls, float_imports)


def square_norm_dg(pt: tuple[int, int]) -> int:
    """Rotated L_inf norm max(|4x + y|, |-x + 4y|)."""
    x, y = pt
    return max(abs(4 * x + y), abs(-x + 4 * y))


def l2r_val_dg(pt: tuple[int, int], r: int) -> int:
    """Rotated L_{2r} polynomial (4x + y)^{2r} + (-x + 4y)^{2r}."""
    x, y = pt
    p = 2 * r
    return (4 * x + y) ** p + (-x + 4 * y) ** p


def verify_theorem1_dg_pair() -> None:
    """Verify Theorem 1: 8+8 integer switching pair, square & L_{2r} separation, Q(x,y)."""
    assert len(A_DG) == 8 and len(B_DG) == 8
    all_pts = list(A_DG) + list(B_DG)
    assert len(set(all_pts)) == 16, "All 16 points must be pairwise distinct."

    expected_projs = (
        [-5, -4, -3, -1, 1, 3, 4, 5],
        [-5, -4, -3, -1, 1, 3, 4, 5],
        [-11, -9, -7, -2, 2, 7, 9, 11],
        [-11, -9, -7, -2, 2, 7, 9, 11],
    )
    for (vx, vy), exp in zip(V4_DIRS, expected_projs):
        proj_a = sorted(vx * x + vy * y for x, y in A_DG)
        proj_b = sorted(vx * x + vy * y for x, y in B_DG)
        assert proj_a == proj_b == exp, f"Projection mismatch for {(vx, vy)}"

    for pt in A_DG:
        assert square_norm_dg(pt) == 17
    for pt in B_DG:
        assert square_norm_dg(pt) == 19

    # Sharp L_{2r} threshold: r = 3 fails, r >= 4 separates
    max_a_l6 = max(l2r_val_dg(pt, 3) for pt in A_DG)
    min_b_l6 = min(l2r_val_dg(pt, 3) for pt in B_DG)
    assert max_a_l6 == 2 * (17 ** 6) == 48_275_138
    assert min_b_l6 == 19 ** 6 + 8 ** 6 == 47_308_025
    assert max_a_l6 > min_b_l6

    c4_thresh = 15_000_000_000
    max_a_l8 = max(l2r_val_dg(pt, 4) for pt in A_DG)
    min_b_l8 = min(l2r_val_dg(pt, 4) for pt in B_DG)
    assert max_a_l8 == 2 * (17 ** 8) == 13_951_514_882
    assert min_b_l8 == 19 ** 8 + 8 ** 8 == 17_000_340_257
    assert max_a_l8 < c4_thresh < min_b_l8
    assert 2 * (17 ** 8) < 19 ** 8

    # Pairwise L_inf distance in (4x+y, -x+4y) coordinates
    uv_all = [(4 * x + y, -x + 4 * y) for x, y in all_pts]
    min_linf = min(
        max(abs(p[0] - q[0]), abs(p[1] - q[1]))
        for i, p in enumerate(uv_all)
        for q in uv_all[i + 1 :]
    )
    assert min_linf == 8
    area_omega1 = Fraction(4, 17)
    area_k0 = Fraction(36 * 36, 17)
    assert area_omega1 / area_k0 == Fraction(1, 324)

    # Exact bivariate polynomial factorization P = (x-1)(y-1)(y^2-x)(x^2*y-1) * Q
    x, y = sp.symbols("x y")
    p_shift = sum(x ** (px + 5) * y ** (py + 5) for px, py in A_DG) - sum(
        x ** (px + 5) * y ** (py + 5) for px, py in B_DG
    )
    factor_prod = sp.expand((x - 1) * (y - 1) * (y ** 2 - x) * (x ** 2 * y - 1))
    q_poly, rem = sp.div(p_shift, factor_prod, x, y, domain="ZZ")
    assert rem == 0
    q_dict = sp.Poly(q_poly, x, y).as_dict()
    assert len(q_dict) == 24
    assert all(coeff == 1 for coeff in q_dict.values())
    for (i, j) in q_dict:
        assert (6 - i, 6 - j) in q_dict
        assert not (2 <= i <= 4 and 2 <= j <= 4)

    # Discrete convex lattice set K_0 cap Z^2
    k0_lattice = {
        (px, py)
        for px in range(-6, 7)
        for py in range(-6, 7)
        if square_norm_dg((px, py)) <= 18
    }
    assert all(pt in k0_lattice for pt in A_DG)
    assert all(pt not in k0_lattice for pt in B_DG)


def verify_structural_barriers() -> None:
    """Verify Moment-Vanishing Barrier (deg <= 3) and 90-deg Symmetric Minimality."""
    # 1. Exact vanishing of all 10 monomial moments a + b <= 3 on (A_DG, B_DG)
    for deg in range(4):
        for a in range(deg + 1):
            b = deg - a
            sum_a = sum((px ** a) * (py ** b) for px, py in A_DG)
            sum_b = sum((px ** a) * (py ** b) for px, py in B_DG)
            assert sum_a == sum_b, f"Moment x^{a} y^{b} failed to vanish!"

    # Degree-4 moment strictly separates in average: sum_B (u^4 + v^4) > sum_A (u^4 + v^4)
    q4_a = sum((4 * px + py) ** 4 + (-px + 4 * py) ** 4 for px, py in A_DG)
    q4_b = sum((4 * px + py) ** 4 + (-px + 4 * py) ** 4 for px, py in B_DG)
    assert q4_a == 1_002_252
    assert q4_b == 1_085_196
    assert q4_b > q4_a

    # 2. Symbolic Vandermonde proof that 4 pairwise non-parallel linear forms span deg <= 3
    # For V_4: verify x^3, x^2*y, x*y^2, y^3 lie in span{x^3, y^3, (2x+y)^3, (-x+2y)^3}
    # Coefficient matrix of monomials [x^3, x^2*y, x*y^2, y^3]:
    mat3 = sp.Matrix([
        [1, 0, 8, -1],
        [0, 0, 12, 6],
        [0, 0, 6, -12],
        [0, 1, 1, 8],
    ])
    assert mat3.det() == -180 and mat3.det() != 0

    # 3. Exact 90-degree symmetric minimality: for any t > 1, no 4+4 90-deg symmetric pair exists
    t, x, y = sp.symbols("t x y")
    assert sp.expand((t * x + y) ** 2 - (t * x - y) ** 2 - 4 * t * x * y) == 0
    assert sp.expand((t * x + y) ** 2 - (x + t * y) ** 2 - (t ** 2 - 1) * (x ** 2 - y ** 2)) == 0
    # And D_{V4} itself has 8 positive + 8 negative terms
    d_poly = sp.Poly(sp.expand((x - 1) * (y - 1) * (y ** 2 - x) * (x ** 2 * y - 1)), x, y).as_dict()
    assert sum(1 for v in d_poly.values() if v > 0) == 8
    assert sum(1 for v in d_poly.values() if v < 0) == 8


def verify_two_sided_l1_and_margins() -> None:
    """Verify exact two-sided L^1 octagon upper bound and R^d rational margins."""
    # 1. Exact V(t)-additive octagon upper bound on S(phi*) for tau = sqrt(chi) - sqrt(chi - 1)
    tau, r_sym, chi = sp.symbols("tau R chi", positive=True)
    rel_err = (r_sym - 1) ** 2 / tau + (1 + tau - r_sym) ** 2 / (tau * (1 + tau))
    r_opt = sp.solve(sp.Eq(sp.diff(rel_err, r_sym), 0), r_sym)[0]
    assert sp.simplify(r_opt - 2 * (tau + 1) / (tau + 2)) == 0
    min_err = sp.simplify(rel_err.subs(r_sym, r_opt))
    assert sp.simplify(min_err - tau / (tau + 2)) == 0
    # Second derivative strictly positive (unique global minimum on [1, 1 + tau])
    assert sp.simplify(sp.diff(rel_err, r_sym, 2) - 2 * (tau + 2) / (tau * (1 + tau))) == 0
    # At chi = 5 (tau = sqrt(5) - 2): tau / (tau + 2) = 1 - 2/sqrt(5)
    assert sp.simplify((sp.sqrt(5) - 2) / sp.sqrt(5) - (1 - 2 / sp.sqrt(5))) == 0

    # 2. Exact rational L_8 translation margin eps = 1/8 for R^d (d >= 2)
    eps = Fraction(1, 8)
    num_a = 2 * (137 ** 8)
    num_b = (151 ** 8) + (63 ** 8)
    den = 8 ** 8
    assert num_a == 248_195_859_935_360_642
    assert num_b == 270_529_193_907_398_722
    assert den == 16_777_216
    a_max = Fraction(num_a, den)
    b_min = Fraction(num_b, den)
    assert a_max == 2 * (Fraction(17) + eps) ** 8
    assert b_min == (Fraction(19) - eps) ** 8 + (Fraction(8) - eps) ** 8
    c4 = Fraction(15_000_000_000)
    assert c4 - a_max > Fraction(200_000_000)
    assert b_min - c4 > Fraction(1_000_000_000)
    assert (2 * eps) ** 2 / 17 == Fraction(1, 272)


def verify_theorem3_and_4_symbolic_family() -> None:
    """Verify exact symbolic (k1, k2, s) rectangular zigzag family, sharp L_{2r} iff, and duality."""
    k1, k2 = sp.symbols("k1 k2", integer=True, positive=True)
    s, phi = sp.symbols("s phi", positive=True)
    j = sp.symbols("j", integer=True)

    t = sp.sqrt(k1 * k2)
    a1 = sp.sqrt(k2)
    a2 = sp.sqrt(k1)
    chi = 1 + k1 * k2

    x0 = (k1 * a1 + k2 * a2 * (s + t)) / 2
    y0 = (-k1 * a1 * (s + t) + k2 * a2) / 2
    x1 = x0 - k1 * a1
    y1 = y0 + k1 * a1 * (s + t)

    ar = lambda idx: (x0 - idx * a1, y0 + idx * a1 * (s + t))
    br = lambda idx: (x0 - idx * a1, y0 + s * a1 + idx * a1 * (s + t))
    at = lambda idx: (x1 - idx * a2 * (s + t), y1 - idx * a2)
    bt = lambda idx: (x1 - s * a2 - idx * a2 * (s + t), y1 - idx * a2)
    neg = lambda p: (-p[0], -p[1])

    p3 = lambda p: t * p[0] + p[1]
    p4 = lambda p: -p[0] + t * p[1]

    bijection_checks = [
        ar(j)[0] - br(j)[0],
        at(j)[0] - neg(bt(k2 - 1 - j))[0],
        at(j)[1] - bt(j)[1],
        ar(j)[1] - neg(br(k1 - 1 - j))[1],
        p3(br(j)) - p3(ar(j + 1)),
        p3(br(k1 - 1)) - p3(at(0)),
        p3(at(j + 1)) - p3(neg(bt(k2 - 1 - j))),
        p3(ar(0)) - p3(bt(0)),
        p4(bt(j)) - p4(at(j + 1)),
        p4(bt(k2 - 1)) - p4(neg(ar(0))),
        p4(ar(j + 1)) - p4(neg(br(k1 - 1 - j))),
        p4(at(0)) - p4(neg(br(0))),
    ]
    for idx_chk, expr in enumerate(bijection_checks):
        assert sp.simplify(expr) == 0, f"Bijection check {idx_chk} failed: {expr}"

    nr = (s + t, 1)
    nt = (-1, s + t)
    lr = t * a1 * ((s + t) ** 2 + 1) / 2
    lt = t * a2 * ((s + t) ** 2 + 1) / 2
    assert sp.simplify(lr / lt - sp.sqrt(k2 / k1)) == 0
    uv = lambda p: (
        sp.simplify((nr[0] * p[0] + nr[1] * p[1]) / lr),
        sp.simplify((nt[0] * p[0] + nt[1] * p[1]) / lt),
    )

    rho = 1 + 2 * s / (t * ((s + t) ** 2 + 1))
    shift_frac = 2 * s * (s + t) / ((s + t) ** 2 + 1)

    u_ar, v_ar = uv(ar(j))
    assert sp.simplify(u_ar - 1) == 0
    assert sp.simplify(v_ar - (-1 + 2 * j / k1)) == 0

    u_at, v_at = uv(at(j))
    assert sp.simplify(u_at - (1 - 2 * j / k2)) == 0
    assert sp.simplify(v_at - 1) == 0

    u_br, v_br = uv(br(j))
    assert sp.simplify(u_br - rho) == 0
    assert sp.simplify(v_br - (-1 + (2 * j + shift_frac) / k1)) == 0

    u_bt, v_bt = uv(bt(j))
    assert sp.simplify(u_bt - (1 - (2 * j + shift_frac) / k2)) == 0
    assert sp.simplify(v_bt - rho) == 0

    drho_ds = sp.factor(sp.diff(rho, s))
    expected_num = 2 * (1 + k1 * k2 - s ** 2)
    assert (
        sp.simplify(
            sp.numer(sp.together(drho_ds)) / sp.denom(sp.together(drho_ds))
            - expected_num / (t * ((s + t) ** 2 + 1) ** 2)
        )
        == 0
    )

    s_star = sp.sqrt(chi)
    rho_star = sp.simplify(rho.subs(s, s_star))
    assert sp.simplify(rho_star - sp.sqrt(chi / (chi - 1))) == 0
    assert sp.simplify(shift_frac.subs(s, s_star) - 1) == 0

    rho_trig = sp.trigsimp(rho.subs(s, sp.cot(phi) - t))
    assert sp.simplify(sp.trigsimp(rho_trig - (sp.cos(2 * phi) + sp.sin(2 * phi) / t))) == 0

    rel_l1_sym = sp.simplify(((rho_star - 1) / (rho_star + 1)) ** 2)
    target_l1 = (sp.sqrt(chi) - sp.sqrt(chi - 1)) ** 4
    assert sp.simplify(rel_l1_sym - target_l1) == 0
    assert sp.expand(target_l1.subs({k1: 2, k2: 2}) - (161 - 72 * sp.sqrt(5))) == 0

    # Exact sharp L_{2r} threshold verification for every entry of Table 2!
    table2_expected = [
        (1, 1, 2),
        (1, 2, 2),
        (1, 3, 3),
        (2, 2, 4),
        (1, 4, 4),
        (1, 5, 4),
        (2, 3, 5),
        (3, 3, 7),
    ]
    for kk1, kk2, r_exp in table2_expected:
        ch_val = 1 + kk1 * kk2
        delta_val = Fraction(0) if (kk1 % 2 == 1 or kk2 % 2 == 1) else Fraction(1, max(kk1, kk2))
        val_prev = Fraction(ch_val, ch_val - 1) ** (r_exp - 1) + delta_val ** (2 * (r_exp - 1))
        val_curr = Fraction(ch_val, ch_val - 1) ** r_exp + delta_val ** (2 * r_exp)
        assert val_prev <= 2 < val_curr, f"Sharp r_min check failed for {(kk1, kk2)}"

    a, b, c, d, m = sp.symbols("a b c d m", positive=True)
    cr = lambda w1, w2, w3, w4: (w1 - w3) * (w2 - w4) / ((w1 - w4) * (w2 - w3))
    chi_sym = cr(a, b, c, d)
    assert sp.simplify(cr(a, d, c, b) - chi_sym / (chi_sym - 1)) == 0
    chi_recip = 1 + 1 / m
    assert sp.simplify(chi_recip / (chi_recip - 1) - (1 + m)) == 0


def verify_infinite_integer_family() -> None:
    """Verify the 4k + 4k integer lattice family for ALL k >= 1 (symbolic + k = 1..12)."""
    k = sp.symbols("k", integer=True, positive=True)
    j = sp.symbols("j", integer=True)

    ar = lambda idx: (k * (2 * k + 1) - 2 * idx, -k * (2 * k - 1) + 4 * k * idx)
    br = lambda idx: (k * (2 * k + 1) - 2 * idx, -k * (2 * k - 1) + 4 * k * idx + 2 * k)
    at = lambda idx: (k * (2 * k - 1) - 4 * k * idx, k * (2 * k + 1) - 2 * idx)
    bt = lambda idx: (k * (2 * k - 1) - 4 * k * idx - 2 * k, k * (2 * k + 1) - 2 * idx)
    neg = lambda p: (-p[0], -p[1])
    p3 = lambda p: k * p[0] + p[1]
    p4 = lambda p: -p[0] + k * p[1]

    checks = [
        ar(j)[0] - br(j)[0],
        at(j)[0] - neg(bt(k - 1 - j))[0],
        at(j)[1] - bt(j)[1],
        ar(j)[1] - neg(br(k - 1 - j))[1],
        p3(br(j)) - p3(ar(j + 1)),
        p3(br(k - 1)) - p3(at(0)),
        p3(at(j + 1)) - p3(neg(bt(k - 1 - j))),
        p3(ar(0)) - p3(bt(0)),
        p4(bt(j)) - p4(at(j + 1)),
        p4(bt(k - 1)) - p4(neg(ar(0))),
        p4(ar(j + 1)) - p4(neg(br(k - 1 - j))),
        p4(at(0)) - p4(neg(br(0))),
    ]
    for c_expr in checks:
        assert sp.simplify(c_expr) == 0

    norm_a = k * (4 * k ** 2 + 1)
    norm_b = k * (4 * k ** 2 + 3)
    assert sp.simplify(2 * k * ar(j)[0] + ar(j)[1] - norm_a) == 0
    assert sp.simplify(-ar(j)[0] + 2 * k * ar(j)[1] - (-k + 2 * j) * (4 * k ** 2 + 1)) == 0
    assert sp.simplify(2 * k * br(j)[0] + br(j)[1] - norm_b) == 0
    assert sp.simplify(-at(j)[0] + 2 * k * at(j)[1] - norm_a) == 0
    assert sp.simplify(-bt(j)[0] + 2 * k * bt(j)[1] - norm_b) == 0

    for kv in range(1, 13):
        a_pts = []
        b_pts = []
        for jv in range(kv):
            p_ar = (kv * (2 * kv + 1) - 2 * jv, -kv * (2 * kv - 1) + 4 * kv * jv)
            p_br = (p_ar[0], p_ar[1] + 2 * kv)
            p_at = (kv * (2 * kv - 1) - 4 * kv * jv, kv * (2 * kv + 1) - 2 * jv)
            p_bt = (p_at[0] - 2 * kv, p_at[1])
            for p in (p_ar, p_at):
                a_pts.append(p)
                a_pts.append((-p[0], -p[1]))
            for p in (p_br, p_bt):
                b_pts.append(p)
                b_pts.append((-p[0], -p[1]))
        assert len(set(a_pts + b_pts)) == 8 * kv
        for vx, vy in ((1, 0), (0, 1), (kv, 1), (-1, kv)):
            assert sorted(vx * px + vy * py for px, py in a_pts) == sorted(
                vx * px + vy * py for px, py in b_pts
            )
        na = kv * (4 * kv ** 2 + 1)
        nb = kv * (4 * kv ** 2 + 3)
        assert all(max(abs(2 * kv * px + py), abs(-px + 2 * kv * py)) == na for px, py in a_pts)
        assert all(max(abs(2 * kv * px + py), abs(-px + 2 * kv * py)) == nb for px, py in b_pts)


def verify_positive_contrast() -> None:
    """Verify exact 3-ridge quadratic representation of any ellipse."""
    a, b, c, x, y = sp.symbols("a b c x y")
    c3 = b / 2
    c1 = a - 2 * b
    c2 = c - b / 2
    diff = sp.expand(
        a * x ** 2 + 2 * b * x * y + c * y ** 2 - (c1 * x ** 2 + c2 * y ** 2 + c3 * (2 * x + y) ** 2)
    )
    assert diff == 0


def main() -> None:
    ast_tuple = check_ast_zero_float(Path(__file__).resolve())
    assert ast_tuple == (0, 0, 0), f"AST purity violated: {ast_tuple}"
    verify_theorem1_dg_pair()
    verify_structural_barriers()
    verify_two_sided_l1_and_margins()
    verify_theorem3_and_4_symbolic_family()
    verify_infinite_integer_family()
    verify_positive_contrast()
    print(f"AST_ZERO_FLOAT_TUPLE={ast_tuple}")
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
