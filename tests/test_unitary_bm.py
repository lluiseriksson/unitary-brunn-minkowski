"""
Pytest verification suite (including adversarial negative controls) for:
  Asymptotic Sectional Reduction, Universal Complex Refutations,
  and Spectral Thresholds for Unitary Brunn-Minkowski Inequalities.
"""
import math
import os
import sys
from fractions import Fraction
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))

import verify_zero_float as vzf
import hp_check


def test_zero_float_ast_policy():
    path = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
    assert vzf.check_ast_zero_float(path) == (0, 0, 0)


def test_zero_float_full_suite():
    assert vzf.main() == 0


def test_hp_50_digit_suite():
    hp_check.verify_50_digit()


def test_adversarial_negative_control_theorem1_k2_safe_zone():
    """Adversarial control: for k = 2 and cos^2(theta) <= (n+1)/(2n), H_{1,1} variation MUST NOT be positive."""
    for n in range(2, 10):
        t_crit = Fraction(n + 1, 2 * n)
        for theta in (Fraction(0), t_crit / 2, t_crit):
            val = Fraction(4, n * (n * n - 1)) * (4 * n * theta - 2 * (n + 1))
            assert val <= 0


def test_adversarial_negative_control_theorem1_k3_blindness():
    """Adversarial control: for EVERY k >= 3, even maximal Theta = floor(k/2) gives STRICTLY negative H_{1,1}."""
    for n in range(2, 15):
        for k in range(3, 2 * n):
            max_theta = Fraction(k // 2)
            val = Fraction(k + 2, n * (n * n - 1)) * (4 * n * max_theta - k * (k - 1) * (n + 1))
            assert val < 0


def test_adversarial_negative_control_theorem2_inside_window():
    """Adversarial control: strictly inside the spectral window, NO (p, q) with p+q >= 2 can have positive eigenvalue."""
    for d in range(2, 9):
        lo = Fraction(2 * (d - 1), 2 * d - 1)
        hi = Fraction(2 * (3 * d + 1), 4 * d + 1)
        mid = (lo + hi) / 2
        for p in range(0, 10):
            for q in range(0, 10 - p):
                if p + q >= 2:
                    assert vzf.eig_D_nu(d, p, q, Fraction(1), mid) < 0


def test_adversarial_negative_control_theorem2_below_lower_fails():
    """Adversarial control: perturbing even 1/1000 below the Lagrangian lower bound produces a positive H_{m,0} eigenvalue."""
    for d in range(2, 8):
        lo = Fraction(2 * (d - 1), 2 * d - 1)
        c1 = lo - Fraction(1, 1000)
        gap = 2 * (d - 1) - (2 * d - 1) * c1
        m = int((2 * (d - 1) + c1) // gap) + 1
        assert vzf.eig_D_nu(d, m, 0, Fraction(1), c1) > 0


def test_adversarial_negative_control_theorem3_two_disk_boundary():
    """Adversarial control: two-disk test does NOT violate BM when c1/c0 < pi/2."""
    pi_lo, pi_hi = vzf.exact_pi_bounds()
    c0 = Fraction(1)
    # Choose c1 = 157/100 < pi/2
    c1 = Fraction(157, 100)
    assert c1 < pi_lo / 2
    # nu(D1 + D2) / (4 nu(D1)) = (2*c1 + c0*pi) / (4*c1) > 1
    assert (2 * c1 + c0 * pi_lo) > 4 * c1


def test_adversarial_negative_control_theorem4_codim2_below_threshold():
    """Adversarial control: for codimension-2 E_theta with cos^2(theta) <= (5n+2)/(9n-2), d=2 section passes."""
    for n in range(2, 12):
        t_spec = Fraction(5 * n + 2, 9 * n - 2)
        for t in (Fraction(0), t_spec / 2, t_spec):
            c0 = Fraction(2 * n - 1) - t
            c1 = 2 * (n - 1) * (1 + t)
            assert vzf.eig_D_nu(2, 1, 1, c0, c1) <= 0


def test_adversarial_negative_control_theorem6_psi0_polydisk_safe():
    """Adversarial control: for degree-3 psi_0 (c1/c0 = 4/3 < pi/2), polydisks DO satisfy BM (no false positive)."""
    pi_lo, _ = vzf.exact_pi_bounds()
    c0 = Fraction(3)
    c1 = Fraction(4)
    for t in (Fraction(1), Fraction(10), Fraction(100), Fraction(1000)):
        # LHS/pi^2 - RHS/pi^2 = 2*t*(c0*pi - 2*c1) + 2*c1 > 0 since 3*pi > 8
        margin_lo = 2 * t * (c0 * pi_lo - 2 * c1) + 2 * c1
        assert margin_lo > 0


def test_smoothing_persistence_complex_m1():
    """
    Verify that for n=2, m=1 (E = C^1), the smoothed full-dimensional bodies
    K_eps = D_1 x (eps D_2) and L_eps = (eps D_1) x D_2 still strictly violate
    Brunn-Minkowski for explicit eps = 1/100!
    Exact formula: V_{C^1}(D(r1) x D(r2)) = (pi/2)*(r1^2 + r2^2) + (pi^2/4)*r1*r2.
    """
    pi_lo, pi_hi = vzf.exact_pi_bounds()
    eps = Fraction(1, 100)
    # V(K_eps)/pi = (1 + eps^2)/2 + (pi/4)*eps
    # V(K_eps + L_eps)/pi = V(D(1+eps) x D(1+eps))/pi = (1+eps)^2 * (1 + pi/4)
    # BM fails iff V(K_eps + L_eps) < 4 * V(K_eps)
    lhs_hi = ((1 + eps) ** 2) * (1 + pi_hi / 4)
    rhs_lo = 4 * ((1 + eps * eps) / 2 + (pi_lo / 4) * eps)
    assert lhs_hi < rhs_lo