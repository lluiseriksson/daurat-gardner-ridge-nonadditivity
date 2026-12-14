# Refutation of Daurat and Gardner's Ridge-Function Representation Problem (AIM Problem 1.46)

Author: **Lluis Eriksson**

This repository contains the complete paper, exact zero-float verification, 60-digit high-precision checks, adversarial `pytest` suite, and Lean 4.36.0 (`Init`-only) formalization refuting **Problem 1.46 of A. Daurat and R. J. Gardner** (AIM Problem List *Fourier Analytic Methods in Convex Geometry*) and establishing quantitative non-additivity results for planar and higher-dimensional convex bodies.

## Main Results

1. **Direct Refutation of Daurat and Gardner Problem 1.46 (Theorem 1):** Explicit $8+8$ integer switching pair $(A, B) \subset \mathbb{Z}^2$ balanced along $V_4 = \{(1,0), (0,1), (2,1), (-1,2)\}$ with $\max(|4x+y|, |-x+4y|) = 17$ on $A$ and $19$ on $B$, refuting $V_4$-additivity for the rotated square $K_0 = \{\max(|4x+y|, |-x+4y|) \le 18\}$, smooth real-analytic $L_{2r}$ balls ($r \ge 4$), and the finite convex lattice set $K_0 \cap \mathbb{Z}^2$, together with the 24-term hollow-loop factorization $P = (x-1)(y-1)(y^2-x)(x^2y-1)Q$.
2. **Quantitative $L^1$ Deficit, Measurable Non-Uniqueness, and $C_c^\infty$ Ghost (Theorem 2):** Proves $\operatorname{Leb}(K_0 \triangle E)/\operatorname{Leb}(K_0) \ge 1/324$ for every measurable $V_4$-additive set $E$, exhibits an explicit measurable set $E_0 \neq K_0$ with identical four parallel X-rays, and constructs a smooth compactly supported kernel ghost $g \in C_c^\infty(\mathbb{R}^2) \cap \ker X_{V_4}$.
3. **Continuous Angular Continuum (Theorem 3):** Proves non-$V_4$-additivity for every rotated square $S(\phi)$ with $\phi \in (0, \arctan(1/2))$, with exact separation $\cos(2\phi) + \frac{1}{2}\sin(2\phi)$ peaking at $\sqrt{5}/2$ and improved relative $L^1$ deficit $(\sqrt{5}-2)^4 = 161 - 72\sqrt{5}$.
4. **Universal Cross-Ratio Family & Infinite Integer Lattice Family (Theorem 4):** Explicit $(2k_1+2k_2) + (2k_1+2k_2)$ rectangular zigzag family for all cross-ratios $\chi \in \mathbb{Z}_{\ge 2} \cup \{1+1/m : m \in \mathbb{N}\}$ with peak separation $\sqrt{\chi/(\chi-1)}$ and $GL_2(\mathbb{R})$-invariant $L^1$ deficit $(\sqrt{\chi}-\sqrt{\chi-1})^4$, plus an explicit $4k+4k$ integer family for all $\chi = 1+k^2$ ($k \ge 1$).
5. **Higher-Dimensional Lifting & Positive Contrast (Theorem 5 & Proposition 1):** Lifts the obstruction to $\mathbb{R}^d$ ($d \ge 2$) against $d+2$ hyperplane ridge functions and contrasts with explicit representations of ellipses and aligned squares.

## Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean DauratGardner/AuditAxioms.lean
```
