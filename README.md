# Refutation of Daurat and Gardner's Ridge-Function Representation Problem (AIM Problem 1.46)

Author: **Lluis Eriksson**

This repository contains the complete paper, exact zero-float verification, 60-digit high-precision checks, adversarial `pytest` suite, and Lean 4.36.0 (`Init`-only) formalization refuting **Problem 1.46 of A. Daurat and R. J. Gardner** (AIM Problem List *Fourier Analytic Methods in Convex Geometry*) and establishing structural barriers and two-sided quantitative non-additivity bounds for planar convex bodies.

## Main Results

1. **Direct Refutation of Problem 1.46 (Theorem 1):** Explicit $8+8$ integer switching pair $(A, B) \subset \mathbb{Z}^2$ balanced along $V_4 = \{(1,0), (0,1), (2,1), (-1,2)\}$ with $\max(|4x+y|, |-x+4y|) = 17$ on $A$ and $19$ on $B$, refuting $V_4$-additivity for the rotated square $K_0 = \{\max(|4x+y|, |-x+4y|) \le 18\}$, every smooth real-analytic strictly convex rotated $L_{2r}$ ball $(4x+y)^{2r} + (-x+4y)^{2r} \le C$ ($r \ge 4$, arbitrary $C > 0$), and the finite convex lattice set $K_0 \cap \mathbb{Z}^2$, with exact 24-term hollow-loop factorization $P = (x-1)(y-1)(y^2-x)(x^2y-1)Q$.
2. **Structural Barriers (Theorem 2):** Proves that every $m$-direction balanced signed measure annihilates all bivariate polynomials of degree at most $m - 1$ (ruling out quadratic and cubic separators for $m = 4$), and that no disjoint $90^\circ$-symmetric $4+4$ switching pair exists for $V(t)$ whenever $t > 1$, proving $8+8$ is strictly minimal among $90^\circ$-symmetric switchings for $V_4$.
3. **Quantitative $L^1$ Deficit, Measurable Non-Uniqueness, and $C_c^\infty$ Ghost (Theorem 3):** Proves $\operatorname{Leb}(K_0 \triangle E)/\operatorname{Leb}(K_0) \ge 1/324$ for every measurable $V_4$-additive set $E$, exhibits an explicit measurable set $E_0 \neq K_0$ with identical four parallel X-rays, and uses a smooth ghost $g \in C_c^\infty(\mathbb{R}^2) \cap \ker X_{V_4}$ to refute locally integrable weak $L^1$ representations via Fubini's theorem.
4. **Universal Cross-Ratio Family, Sharp $L_{2r}$ Threshold, and Two-Sided $L^1$ Bounds (Theorem 4):** Explicit $(2k_1+2k_2) + (2k_1+2k_2)$ rectangular zigzag family for all $\chi \in \mathbb{Z}_{\ge 2} \cup \{1+1/m : m \in \mathbb{N}\}$, giving the angular continuum $\phi \in (0, \arctan(1/2))$ for $V_4$, the exact necessary and sufficient $L_{2r}$ threshold $(\chi/(\chi-1))^r + \delta_{k_1,k_2}^{2r} > 2$, an infinite $4k+4k$ integer family for $\chi = 1+k^2$, and exact two-sided $L^1$ bounds $\tau^4 \le \inf_E \operatorname{Leb}(S(\phi^*) \triangle E)/\operatorname{Leb}(S(\phi^*)) \le \tau/(\tau+2)$ ($\tau = \sqrt{\chi}-\sqrt{\chi-1}$).
5. **Higher-Dimensional Lifting & Positive Contrast (Corollary 1 & Proposition 1):** Lifts the obstruction to $\mathbb{R}^d$ ($d \ge 2$) against $d+2$ hyperplane ridge functions and contrasts with explicit representations of ellipses, polygons with normals in $V_4 \cup (-V_4)$, and aligned squares.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean DauratGardner/AuditAxioms.lean
```
