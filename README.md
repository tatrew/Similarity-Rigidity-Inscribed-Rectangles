# Similarity Rigidity, the Inverted 4D Picket-Fence, and Inscribed Rectangles on Non-Smooth Spirals

[![Lean 4 Verification](https://github.com/tatrew/Similarity-Rigidity-Inscribed-Rectangles/actions/workflows/lean.yml/badge.svg)](https://github.com/tatrew/Similarity-Rigidity-Inscribed-Rectangles/actions/workflows/lean.yml)

Companion Lean 4 formalization (`v4.37.0-rc1` + Mathlib4) and LaTeX manuscript for:

> **Elmir Salikhzyanov** (QAIRU — Qazaq AI Research University, `elmirelho@gmail.com`)  
> *Similarity Rigidity, the Inverted 4D Picket-Fence, and Inscribed Rectangles on Non-Smooth Spirals*

## Core Results

1. **Exact 4D Rectangle Intersection Jacobian & Unified Similarity Obstruction** (`RectRigidity/RectBasic.lean`): Exact trigonometric formula for $\det L_\alpha(u)$ for arbitrary diagonal angle $\alpha \in (0,\pi)$ (aspect ratio $\tan(\alpha/2)$) and its simplified square specialization $\det L_{\pi/2}(u)$, universal parallelogram identity, unified 1-parameter similarity obstruction $(1,1,1,1) \in \ker L_\alpha(aQ + bQ^\perp)$, and Banach 4D rectangle contraction lemma.
2. **Finite-Radius Duality, Universal Complex Rigidity PDE $\partial_z^2(e^{2i\theta}) = 0$, and Complete Classification** (`RectRigidity/RigidityPDE.lean`): Certified Fréchet derivative bridge (`psiGradJac_hasFDerivAt`), exact global finite-radius matrix duality $\det D\Psi_\alpha(c, R, a) = R \det L_\alpha(\nabla u(P_0),\dots,\nabla u(P_3))$ and bilinear-polynomial form $\mathcal{P}_\alpha(w_0,w_1,w_2,w_3) = 0$ ($w_k = e^{2i\theta_k}$, factoring at $\alpha=\pi/2$ as $2i(w_0-w_2)(w_3-w_1) - 4(w_0 w_2 - w_1 w_3)$), which fires even for non-$C^1$ Lipschitz foliations such as $u(x,y) = \max(|x|,|y|)$; exact leading $R^3$ Walsh–Hadamard expansion of $\det D\Psi_\alpha(c, R, a)$ (with identically vanishing $R^4$ term and certified `HasDerivAt` 3-jet Jacobian); plus Lean-verified algebraic cores for integrability elimination, polarized classification into the 4 similarity-orbit families (recovering the $q=2$ case of Balk's classification of constant-modulus polyanalytic functions), 3-jet elliptic/log-elliptic witnesses, polar-spiral rigidity collapse, and end-to-end $\ell^\infty$ / log-$\ell^\infty$ non-degeneracy witnesses for all $\alpha \in (0,\pi)$ (with the $C^3$ Taylor remainder, Schwarz integrability, $\mathbb{C}^2$ holomorphic polarization, and polar Wirtinger differentiation proved analytically in the manuscript).
3. **The Inverted 4D Picket-Fence Theorem & Single Non-Circular Spirals ($M = 1$)** (`RectRigidity/InvertedPicket.lean`): Quantitative Banach open-cube covering on $\mathbb{R}^4$, 4D lattice-hit lemma inside $\overline{B}_\infty(y_0, \rho_0)$, exact lattice-hit existence on $u^{-1}(\frac{1}{M}\mathbb{Z})$, quantitative stability under nowhere-differentiable Lipschitz perturbations, amplitude scaling to $M = 1$ on single embedded non-circular exponential spirals $w(z) = e^{-c\theta}$ (including $0$-homogeneous Lipschitz phase perturbations via `single_noncircular_exponential_spiral_M1_perturbed`), and a concrete zero-abstract-hypothesis end-to-end instantiation for the polygonal $\ell^\infty$ exponential spiral (`linf_exponential_spiral_inscribed_rectangles`) for all $\alpha \in (0,\pi)$ and all sufficiently small $c > 0$ (with Brouwer-degree $C^0$ stability and the finite-radius $C^{0,1}$ criterion proved analytically in the manuscript).
4. **Sharp Dichotomy on Unwarped Polar Spirals** (`RectRigidity/SpiralTheorem.lean`):
   - **Exponential obstruction:** Machine-verified zero inscribed rectangles of *any* aspect ratio on $r(\theta) = e^{-c\theta}$ for every $c \ge 1$ and exact scaling freeze for all $c > 0$ (plus analytic proof in the manuscript of countable-exception non-existence for arbitrarily small $c > 0$).
   - **Subexponential existence:** Machine-verified intrinsic equivalence $\forall \lambda \in (0,1),\, h(\lambda r) - h(r) \to +\infty \iff g(\theta + 2\pi)/g(\theta) \to 1$, unconditional Step 1 unique continuous root $\gamma^*(R, d)$, generalized $N$-step telescoping pigeonhole outer-phase growth $(1 - 1/N)C$ for arbitrary non-differentiable continuous spirals, strict monotonicity of the logarithmic mirror ratio $q(\delta) = \ln(1+\delta)/(-\ln(1-\delta)) < 1$, and the 3-variable 1D-path + nested-IVT closure (`nested_IVT_inscribed_rectangle_on_spiral`); combined with the 2D plane-crossing continuum construction in the manuscript to yield infinitely many inscribed squares and (under monotone log-slope) rectangles of arbitrary aspect ratio on unwarped spirals breaking Asano–Ike's Legendrian-lift criterion ($\int g^2\,d\theta = \infty$).
5. **Global Dichotomy for Planar Jordan Curves** (`RectRigidity/GlobalDichotomy.lean`): Machine-verified positive-area (Osgood) inscribed rectangles of every aspect ratio and orientation via Mathlib's Lebesgue density theorem, plus exact Liouville translation invariance, $O(\varepsilon^2)$ closing-chord bound, quadratic Green–Chebyshev winding-number blowup, and the end-to-end FTC/Cauchy–Schwarz bridge from concentrated $C^1$ arc Liouville action to winding-number blowup (complemented in the manuscript by the Arzelà–Ascoli bridge from non-Liouville regularity in the sense of Asano–Ike and Li–Pan).

## Verification Status

- **Lean 4 version:** `v4.37.0-rc1` + Mathlib4 (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Total formalized Lean code:** 5,060 lines across 5 library modules (`RectBasic`, `RigidityPDE`, `InvertedPicket`, `SpiralTheorem`, `GlobalDichotomy`; 5,130 lines including root import and `AuditAxioms.lean`)
- **Audited theorems:** **46 / 46** strictly on `[propext, Classical.choice, Quot.sound]`
- **Forbidden tokens:** `0 sorry`, `0 axiom`, `0 admit`, `0 native_decide`, `0 unsafe`
- **Manuscript:** `paper/similarity_rigidity_rectangles.pdf` (25 pages, `0` errors, `0` warnings, `0` `Overfull \hbox`, 3 vector TikZ figures, DCG/Springer-ready)

## Building Locally

```bash
# 1. Build and audit the Lean 4 formalization
cd rect_lean
lake build
lake env lean AuditAxioms.lean

# 2. Build the LaTeX manuscript
cd ../paper
tectonic similarity_rigidity_rectangles.tex
```
