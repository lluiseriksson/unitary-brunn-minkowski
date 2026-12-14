# Unitary Brunn-Minkowski Inequalities for Hermitian Quermassintegrals

Companion manuscript and machine-checked verification package for:

**Asymptotic Sectional Reduction, Universal Complex Refutations, and Spectral Thresholds for Unitary Brunn-Minkowski Inequalities**
Author: **Lluis Eriksson**

## Problem Scope and Main Theorems

For a real $k$-dimensional subspace $E \subset \mathbb{C}^n$ ($n \ge 2$, $1 \le k \le 2n$), let
$$V_E(K) := \int_{U(n)} \operatorname{vol}_k\bigl(P_{\phi(E)}(K)\bigr)\,d\phi, \qquad K \in \mathcal{K}(\mathbb{C}^n),$$
be the unitary projection average (Hermitian quermassintegral), studied in the program of Alesker (2003), Bernig and Fu (2011), Abardia and Wannerer (2015), and Problem 1.45 of the AIM Problem List on Symmetry and Convexity in Geometric Inequalities.

This work proves six self-contained theorems characterizing the $k$-th root Brunn-Minkowski inequality $V_E(K+L)^{1/k} \ge V_E(K)^{1/k} + V_E(L)^{1/k}$:

1. **Theorem 1 ($\mathcal{H}_{1,1}$ Ball-Perturbation Barrier):** Exact $U(n)$ Weingarten integration shows that the second variation of $V_E(B+tf)^{1/k}$ on $\mathcal{H}_{1,1}(S^{2n-1})$ is governed by $4n\Theta(E) - k(k-1)(n+1)$. This recovers the sharp degree-2 threshold $\cos^2\theta \le (n+1)/(2n)$ and is strictly negative for every $E \in \mathrm{Gr}_k(\mathbb{C}^n)$ whenever $k \ge 3$.
2. **Theorem 2 (Asymptotic Sectional Reduction and Degree-2 Spectral Window):** For any $(k-2)$-plane $W$ with complex complement $\mathbb{C}^d \subset W^\perp$ ($d \ge 2$), $\nu_{E,W}(K) := \lim_{t\to\infty} t^{-(k-2)} V_E(K+tB_W) = \omega_{k-2}(c_0\mu_{2,0}^{(d)} + c_1\mu_{2,1}^{(d)})$ satisfies quadratic Brunn-Minkowski on $\mathcal{K}(\mathbb{C}^d)$ if and only if $2(d-1)/(2d-1) \le c_1/c_0 \le 2(3d+1)/(4d+1)$, and $k$-th root Brunn-Minkowski for $V_E$ forces this exact window for every admissible $W$.
3. **Theorem 3 (Universal Refutation for All Proper Complex Subspaces):** For every $1 \le m \le n-1$ ($k = 2m$), $\nu_{\mathbb{C}^m,\mathbb{C}^{m-1}} = \frac{d\omega_{2m-2}}{\binom{n}{m}} V_{\mathbb{C}^1}^{(d)}$ forces $c_1/c_0 = 2$ universally, refuting unitary Brunn-Minkowski for every $(n,m)$ with the exact two-polydisk deficit $((4+\pi)/8)^{1/(2m)} < 1$, together with the exact $SU(2)$ Klain formula $\mathrm{Kl}_{V_{\mathbb{C}^m}}(\mathbb{C}^{m-1}\oplus P_\theta) = (1+\cos^2\theta)/(2\binom{n}{m})$.
4. **Theorem 4 (Orthogonal-Complement Duality, Codimension-2 Refutation, and Transitivity):** $U(n)$-transitivity settles $k \in \{1, 2n-1, 2n\}$ positively; duality gives $V_{E_\theta}$ for every codimension-2 subspace $E_\theta \subset \mathbb{C}^n$, refuting Brunn-Minkowski whenever $\cos^2\theta > (5n+2)/(9n-2)$ (with explicit two-polydisk failure above $((2n-1)\pi - 4(n-1))/(4(n-1)+\pi)$).
5. **Theorem 5 (Boundary Rigidity of All Isotropic and Lagrangian Subspaces):** For every $E = \mathbb{R}^k \subset \mathbb{C}^n$ ($2 \le k \le n$), $\nu_{\mathbb{R}^k,\mathbb{R}^{k-2}} = \kappa_{n,k} V_{\mathbb{R}^2}^{(d)}$ places $V_{\mathbb{R}^k}$ identically on the lower degenerate-ellipticity boundary $c_1/c_0 = 2(n-k+1)/(2(n-k)+3)$.
6. **Theorem 6 (Degree-3 Polydisk Identity and Sharp Necessary Cone Bounds):** On $\mathrm{Val}_3^{U(n)}(\mathbb{C}^n)$ ($n \ge 3$), exact polydisk evaluation gives $\mu(D(r_1)\times\dots\times D(r_n)) = c_1\pi^2 \sum_{i\ne j} r_i^2 r_j + c_0\pi^3 \sum_{i<j<l} r_i r_j r_l$ and forces the necessary cone bounds $2(n-2)/(2n-3) \le c_1/c_0 \le \pi/2$.

## Repository Structure

- `paper/main.tex` and `paper/main.pdf`: Full 16-page self-contained manuscript.
- `verify/verify_zero_float.py`: Zero-float exact rational arithmetic verifier (AST policy `(0, 0, 0)`, Machin $\pi$ enclosure of width $< 10^{-32}$).
- `verify/hp_check.py`: 50-digit `mpmath` high-precision verifier confirming all theorems and exact integral identities to $< 10^{-45}$.
- `tests/test_unitary_bm.py`: Adversarial unit test suite (`pytest -W error`, 11 tests including AST gate and negative controls).
- `lean/`: Constructive `Init`-only Lean 4.36.0 formalization (`UnitaryBM.lean` and `AuditAxioms.lean`, 19 universally quantified theorems, `-DwarningAsError=true`, axioms strictly within `{propext, Quot.sound}`).

## Reproduction Commands

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (Copyright (c) 2026 Lluis Eriksson).
