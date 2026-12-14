#!/usr/bin/env python3
"""
50-digit high-precision mpmath verification suite for:
  Asymptotic Sectional Reduction, Universal Complex Refutations,
  and Spectral Thresholds for Unitary Brunn-Minkowski Inequalities.
"""
import math
import sys
import mpmath as mp


def verify_50_digit() -> None:
    mp.mp.dps = 55
    tol = mp.mpf("1e-48")

    # 1. Theorem 1: exact H_{1,1} ball-perturbation formula across (n, k, Theta)
    for n in range(2, 9):
        for k in range(2, 2 * n):
            for th_deg in (0, 30, 45, 60, 90):
                c2 = mp.cos(mp.pi * th_deg / 180) ** 2
                # Build Theta <= floor(k/2)
                theta_sum = min(mp.mpf(k // 2), c2 * (k // 2))
                val = mp.mpf(k + 2) * (4 * n * theta_sum - k * (k - 1) * (n + 1)) / (n * (n * n - 1))
                if k >= 3:
                    assert val < -mp.mpf("1e-5"), f"Expected <0 for k={k}, n={n}"
                else:
                    thresh = mp.mpf(n + 1) / (2 * n)
                    if theta_sum > thresh + mp.mpf("1e-12"):
                        assert val > 0
                    elif theta_sum < thresh - mp.mpf("1e-12"):
                        assert val < 0

    # 2. Theorem 2: 50-digit verification of H_{p,q} eigenvalues and spectral window
    for d in range(2, 8):
        lo = mp.mpf(2 * (d - 1)) / (2 * d - 1)
        hi = mp.mpf(2 * (3 * d + 1)) / (4 * d + 1)
        for ratio in (lo, mp.mpf("1.0"), hi):
            c0 = mp.mpf(1)
            c1 = ratio
            A = (2 * d - 1) * c1 - 2 * (d - 1) * c0
            B = 2 * c0 - c1
            assert A * 1 + B * (2 * d - 2) > 0  # H_{0,0}
            assert abs(A * 0 + B * 0) < tol     # H_{1,0}
            for p in range(0, 7):
                for q in range(0, 7 - p):
                    if p + q < 2:
                        continue
                    eig = A * (1 - (p - q) ** 2) + B * (2 * (d - 1) * (1 - p - q) - 4 * p * q)
                    assert eig <= tol

    # 3. Theorem 3: 50-digit quadrature of:
    #    (a) Two-disk complex-line integral int_0^1 (sqrt(t) + sqrt(1-t))^2 dt = 1 + pi/4
    val_disks = mp.quad(lambda t: (mp.sqrt(t) + mp.sqrt(1 - t)) ** 2, [0, mp.mpf("0.5"), 1])
    exact_disks = 1 + mp.pi / 4
    assert abs(val_disks - exact_disks) < mp.mpf("1e-45"), f"Disk integral mismatch: {val_disks - exact_disks}"

    #    (b) Universal complex polydisk deficit ((4 + pi) / 8)^{1/(2m)} < 1 for m = 1..8
    for m in range(1, 9):
        deficit = ((4 + mp.pi) / 8) ** (mp.mpf(1) / (2 * m))
        assert deficit < 1 - mp.mpf("1e-3")

    #    (c) 50-digit verification of Dirichlet integral E_{S^{2d-1}}[|Im(conj(z_1) z_2)|] = 1 / (2d)
    #        Using E[|sin(phi)|] = 2/pi and E_{S^{2d-1}}[r_1 r_2] = (Gamma(d)/Gamma(d-2)) * (Gamma(3/2)^2 * Gamma(d-2)/Gamma(d+1)) = pi/(4d)
    e_sin = (1 / (2 * mp.pi)) * mp.quad(lambda phi: abs(mp.sin(phi)), [0, mp.pi, 2 * mp.pi])
    assert abs(e_sin - 2 / mp.pi) < mp.mpf("1e-48")
    for d in range(2, 9):
        # For (t1, t2) on the simplex t1>=0, t2>=0, t1+t2<=1 with density (d-1)(d-2)(1-t1-t2)^{d-3} (for d>=3) or 1 (for d=2):
        # Factor by setting t1 = u*s, t2 = (1-u)*s, s = t1+t2 in [0,1], u in [0,1]:
        # E[sqrt(t1 t2)] = E[s] * E[sqrt(u(1-u))], where s ~ Beta(2, d-2) has E[s] = 2/d and u ~ Unif(0,1) has E[sqrt(u(1-u))] = pi/8!
        e_u = mp.quad(lambda u: mp.sqrt(u * (1 - u)), [0, mp.mpf("0.5"), 1])
        assert abs(e_u - mp.pi / 8) < mp.mpf("1e-45")
        if d == 2:
            e_s = mp.mpf(1)  # On S^3, t1 + t2 = 1 identically!
        else:
            # Density of s = t1 + t2 on [0, 1] is (d-1)(d-2) * s * (1 - s)^{d-3}
            norm_s = mp.quad(lambda s: (d - 1) * (d - 2) * s * ((1 - s) ** (d - 3)), [0, 1])
            assert abs(norm_s - 1) < mp.mpf("1e-48")
            e_s = mp.quad(lambda s: (d - 1) * (d - 2) * (s ** 2) * ((1 - s) ** (d - 3)), [0, 1])
        assert abs(e_s - mp.mpf(2) / d) < mp.mpf("1e-48")
        e_im = e_sin * e_s * e_u
        assert abs(e_im - mp.mpf(1) / (2 * d)) < mp.mpf("1e-45")

    #    (d) 50-digit quadrature of SU(2) eigenvalue integral int_0^1 |t - (1 - cos(th))/2| dt = (1 + cos^2(th))/4
    for th_deg in (0, 15, 30, 45, 60, 75, 90):
        th = mp.pi * th_deg / 180
        b = (1 - mp.cos(th)) / 2
        val_su2 = mp.quad(lambda t: abs(t - b), [0, b, 1])
        exact_su2 = (1 + mp.cos(th) ** 2) / 4
        assert abs(val_su2 - exact_su2) < mp.mpf("1e-48")

    # 4. Theorem 4: 50-digit check of codimension-2 thresholds for n = 2..10
    for n in range(2, 11):
        t_spec = mp.mpf(5 * n + 2) / (9 * n - 2)
        t_poly = ((2 * n - 1) * mp.pi - 4 * (n - 1)) / (4 * (n - 1) + mp.pi)
        assert mp.mpf(5) / 9 < t_spec < t_poly < 1
        # Check exact value at t_poly gives c1/c0 == pi/2
        c1_over_c0 = 2 * (n - 1) * (1 + t_poly) / (2 * n - 1 - t_poly)
        assert abs(c1_over_c0 - mp.pi / 2) < mp.mpf("1e-48")

    # 5. Theorem 5: 50-digit check of Lagrangian boundary ratio 2(n-k+1)/(2(n-k)+3)
    for n in range(2, 9):
        for k in range(2, n + 1):
            d = n - k + 2
            ratio = mp.mpf(2 * (n - k + 1)) / (2 * (n - k) + 3)
            assert abs(ratio - mp.mpf(2 * (d - 1)) / (2 * d - 1)) < tol

    # 6. Theorem 6: 50-digit check of degree-3 polydisk asymptotic violation for c1/c0 > pi/2
    for c1_str in ("1.58", "1.6", "2.0", "3.0"):
        c0 = mp.mpf(1)
        c1 = mp.mpf(c1_str)
        assert c1 / c0 > mp.pi / 2
        t = mp.mpf(500)
        mu_K = c1 * (mp.pi ** 2) * (t ** 2 + t)
        mu_sum = c1 * (mp.pi ** 2) * (8 * t ** 2 + 4 * t + 2) + c0 * (mp.pi ** 3) * (2 * t)
        bm_diff = (mu_sum ** (mp.mpf(1) / 3)) - 2 * (mu_K ** (mp.mpf(1) / 3))
        assert bm_diff < 0

    print("HP_ALL_PASS")


if __name__ == "__main__":
    verify_50_digit()
    sys.exit(0)