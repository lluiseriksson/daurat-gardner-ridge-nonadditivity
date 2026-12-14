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

    # 1. Exact projection bijection along all four directions in V_4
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

    # 2. Exact rotated-square separation: 17 on A, 19 on B (threshold 18)
    for pt in A_DG:
        assert square_norm_dg(pt) == 17
    for pt in B_DG:
        assert square_norm_dg(pt) == 19

    # 3. Exact L_{2r} separation for r = 4 (and check r = 3 fails as sharp threshold)
    max_a_l6 = max(l2r_val_dg(pt, 3) for pt in A_DG)
    min_b_l6 = min(l2r_val_dg(pt, 3) for pt in B_DG)
    assert max_a_l6 == 2 * (17 ** 6)
    assert min_b_l6 == 19 ** 6 + 8 ** 6
    assert max_a_l6 > min_b_l6, "r=3 (L_6) must NOT separate the 8+8 integer pair."

    c4_thresh = 15_000_000_000
    max_a_l8 = max(l2r_val_dg(pt, 4) for pt in A_DG)
    min_b_l8 = min(l2r_val_dg(pt, 4) for pt in B_DG)
    assert max_a_l8 == 2 * (17 ** 8) == 13_951_514_882
    assert min_b_l8 == 19 ** 8 + 8 ** 8 == 17_000_340_257
    assert max_a_l8 < c4_thresh < min_b_l8
    assert 2 * (17 ** 8) < 19 ** 8

    # 4. Exact pairwise L_inf distance in (4x+y, -x+4y) coordinates among all 16 points
    uv_all = [(4 * x + y, -x + 4 * y) for x, y in all_pts]
    min_linf = min(
        max(abs(p[0] - q[0]), abs(p[1] - q[1]))
        for i, p in enumerate(uv_all)
        for q in uv_all[i + 1 :]
    )
    assert min_linf == 8, f"Expected min L_inf distance 8, got {min_linf}"
    area_omega1 = Fraction(4, 17)
    area_k0 = Fraction(36 * 36, 17)
    rel_l1 = area_omega1 / area_k0
    assert rel_l1 == Fraction(1, 324)

    # 5. Exact bivariate polynomial factorization P(x, y) = (x-1)(y-1)(y^2-x)(x^2*y-1) * Q(x, y)
    x, y = sp.symbols("x y")
    p_shift = sum(x ** (px + 5) * y ** (py + 5) for px, py in A_DG) - sum(
        x ** (px + 5) * y ** (py + 5) for px, py in B_DG
    )
    factor_prod = sp.expand((x - 1) * (y - 1) * (y ** 2 - x) * (x ** 2 * y - 1))
    q_poly, rem = sp.div(p_shift, factor_prod, x, y, domain="ZZ")
    assert rem == 0, "Exact factorization failed!"
    q_dict = sp.Poly(q_poly, x, y).as_dict()
    assert len(q_dict) == 24, f"Expected 24 terms in Q, got {len(q_dict)}"
    assert all(coeff == 1 for coeff in q_dict.values()), "Q must be a 0/1 polynomial!"
    for (i, j) in q_dict:
        assert (6 - i, 6 - j) in q_dict
        assert not (2 <= i <= 4 and 2 <= j <= 4), "Hollow interior must be empty!"

    # 6. Discrete convex lattice set K_0 \cap Z^2 check
    k0_lattice = {
        (px, py)
        for px in range(-6, 7)
        for py in range(-6, 7)
        if square_norm_dg((px, py)) <= 18
    }
    assert all(pt in k0_lattice for pt in A_DG)
    assert all(pt not in k0_lattice for pt in B_DG)


def verify_theorem2_and_5_margins() -> None:
    """Verify exact rational L_8 translation margin eps = 1/8 for R^d (d >= 2)."""
    eps = Fraction(1, 8)
    a_max = 2 * (Fraction(17) + eps) ** 8
    b_min = (Fraction(19) - eps) ** 8 + (Fraction(8) - eps) ** 8
    c4 = Fraction(15_000_000_000)
    margin_in = c4 - a_max
    margin_out = b_min - c4
    assert margin_in > Fraction(200_000_000), f"Inner margin too small: {margin_in}"
    assert margin_out > Fraction(1_000_000_000), f"Outer margin too small: {margin_out}"
    assert (2 * eps) ** 2 / 17 == Fraction(1, 272)


def verify_theorem3_and_4_symbolic_family() -> None:
    """Verify exact symbolic (k1, k2, s) rectangular zigzag family & cross-ratio duality."""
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

    a, b, c, d, m = sp.symbols("a b c d m", positive=True)
    cr = lambda w1, w2, w3, w4: (w1 - w3) * (w2 - w4) / ((w1 - w4) * (w2 - w3))
    chi_sym = cr(a, b, c, d)
    assert sp.simplify(cr(a, d, c, b) - chi_sym / (chi_sym - 1)) == 0
    chi_recip = 1 + 1 / m
    assert sp.simplify(chi_recip / (chi_recip - 1) - (1 + m)) == 0

    n = sp.symbols("n", positive=True)
    assert sp.simplify((sp.sqrt(n + 1) - sp.sqrt(n)) * (sp.sqrt(n + 1) + sp.sqrt(n)) - 1) == 0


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
    verify_theorem2_and_5_margins()
    verify_theorem3_and_4_symbolic_family()
    verify_infinite_integer_family()
    verify_positive_contrast()
    print(f"AST_ZERO_FLOAT_TUPLE={ast_tuple}")
    print("VERIFY_ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
