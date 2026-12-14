"""Pytest verification suite with adversarial negative controls."""

from __future__ import annotations

from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_ast_zero_float_purity() -> None:
    tup = vzf.check_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py")
    assert tup == (0, 0, 0)


def test_exact_zero_float_suite() -> None:
    vzf.verify_theorem1_dg_pair()
    vzf.verify_structural_barriers()
    vzf.verify_two_sided_l1_and_margins()
    vzf.verify_theorem3_and_4_symbolic_family()
    vzf.verify_infinite_integer_family()
    vzf.verify_positive_contrast()


def test_hp_50digit_suite() -> None:
    hp_check.main()


def test_adversarial_negative_control_aligned_squares_are_additive() -> None:
    """Aligned squares at phi in {0, arctan(1/2), pi/4, pi/4 + arctan(1/2)} ARE V_4-additive."""
    grid = [(x, y) for x in range(-6, 7) for y in range(-6, 7)]
    r = 4
    for x, y in grid:
        in_sq = max(abs(x), abs(y)) <= r
        val = (0 if abs(x) <= r else -10) + (0 if abs(y) <= r else -10)
        assert (val >= 0) == in_sq

    for x, y in grid:
        in_sq = abs(x) + abs(y) <= r
        val = (r - abs(x)) + (-abs(y))
        assert (val >= 0) == in_sq

    for x, y in grid:
        u, v = 2 * x + y, -x + 2 * y
        in_sq = max(abs(u), abs(v)) <= r
        val = (0 if abs(u) <= r else -10) + (0 if abs(v) <= r else -10)
        assert (val >= 0) == in_sq

    for x, y in grid:
        u, v = 2 * x + y, -x + 2 * y
        in_sq = abs(u) + abs(v) <= r
        val = (r - abs(u)) + (-abs(v))
        assert (val >= 0) == in_sq


def test_adversarial_negative_control_perturbation_breaks_balance() -> None:
    """Perturbing a single point of A_DG breaks projection balance along at least one direction."""
    perturbed_a = list(vzf.A_DG)
    perturbed_a[0] = (perturbed_a[0][0] + 1, perturbed_a[0][1])
    balanced_all = all(
        sorted(vx * x + vy * y for x, y in perturbed_a)
        == sorted(vx * x + vy * y for x, y in vzf.B_DG)
        for vx, vy in vzf.V4_DIRS
    )
    assert not balanced_all


def test_adversarial_negative_control_l6_does_not_separate_integer_pair() -> None:
    """Confirm sharpness: L_6 fails to separate (A_DG, B_DG), whereas L_8 strictly separates."""
    max_a6 = max(vzf.l2r_val_dg(p, 3) for p in vzf.A_DG)
    min_b6 = min(vzf.l2r_val_dg(p, 3) for p in vzf.B_DG)
    assert max_a6 > min_b6
    max_a8 = max(vzf.l2r_val_dg(p, 4) for p in vzf.A_DG)
    min_b8 = min(vzf.l2r_val_dg(p, 4) for p in vzf.B_DG)
    assert max_a8 < min_b8


def test_adversarial_negative_control_unit_disk_is_additive() -> None:
    """Unit disk x^2 + y^2 <= R^2 is 2-ridge additive (hence V_4-additive)."""
    r2 = 25
    for x in range(-6, 7):
        for y in range(-6, 7):
            val = (r2 - x * x) + (-y * y)
            assert (val >= 0) == (x * x + y * y <= r2)


def test_adversarial_negative_control_t1_octagon_4plus4_exists() -> None:
    """Contrast with Theorem (90-deg minimality): at t = 1 (chi = 2), a 4+4 pair DOES exist."""
    a_oct = [(2, 1), (-1, 2), (-2, -1), (1, -2)]
    b_oct = [(2, -1), (1, 2), (-2, 1), (-1, -2)]
    assert len(set(a_oct + b_oct)) == 8
    for vx, vy in ((1, 0), (0, 1), (1, 1), (-1, 1)):
        assert sorted(vx * x + vy * y for x, y in a_oct) == sorted(
            vx * x + vy * y for x, y in b_oct
        )
