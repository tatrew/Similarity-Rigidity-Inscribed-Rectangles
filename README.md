# Similarity Rigidity, the Inverted 4D Picket-Fence, and Inscribed Rectangles on Non-Smooth Spirals

[![Lean 4 Verification](https://github.com/tatrew/Similarity-Rigidity-Inscribed-Rectangles/actions/workflows/lean.yml/badge.svg)](https://github.com/tatrew/Similarity-Rigidity-Inscribed-Rectangles/actions/workflows/lean.yml)

Companion Lean 4 formalization (`v4.37.0-rc1` + Mathlib4) and LaTeX manuscript for:

> **Elmir Salikhzyanov** (QAIRU — Qazaq AI Research University, `elmirelho@gmail.com`)  
> *Similarity Rigidity, the Inverted 4D Picket-Fence, and Inscribed Rectangles on Non-Smooth Spirals*

## Core Results

1. **Exact 4D Rectangle Intersection Jacobian & Unified Similarity Obstruction** (`RectRigidity/RectBasic.lean`): Exact trigonometric formula for $\det L_\alpha(u)$ for arbitrary diagonal angle $\alpha \in (0,\pi)$ (aspect ratio $\tan(\alpha/2)$), universal parallelogram identity, unified 1-parameter similarity obstruction $(1,1,1,1) \in \ker L_\alpha(aQ + bQ^\perp)$, and Banach 4D rectangle contraction lemma.
2. **Finite-Radius Duality, Universal Complex Rigidity PDE $\partial_z^2(e^{2i\theta}) = 0$, and Complete Classification** (`RectRigidity/RigidityPDE.lean`): Exact global finite-radius matrix duality $\det D\Psi_\alpha(c, R, a) = R \det L_\alpha(\nabla u(P_0),\dots,\nabla u(P_3))$ and bilinear-polynomial form $\mathcal{P}_\alpha(w_0,w_1,w_2,w_3) = 0$ ($w_k = e^{2i\theta_k}$); exact leading $R^3$ Walsh–Hadamard expansion of $\det D\Psi_\alpha(c, R, a)$ (with identically vanishing $R^4$ term and certified `HasDerivAt` 3-jet Jacobian); integrability elimination of $|\nabla u|$-derivatives; complete algebraic classification via holomorphic polarization into precisely the 4 families of 1-parameter similarity-group orbits (parallel lines, concentric circles, radial rays, equiangular spirals); plus non-degeneracy witnesses for concentric ellipses, polar spirals, and the non-$C^1$ polygonal $\ell^\infty$ foliation $u(x,y) = \max(|x|,|y|)$ for all $\alpha \in (0,\pi)$.
3. **The Inverted 4D Picket-Fence Theorem** (`RectRigidity/InvertedPicket.lean`): Quantitative Banach open-cube covering on $\mathbb{R}^4$, 4D lattice-hit lemma inside $\overline{B}_\infty(y_0, \rho_0)$, exact lattice-hit existence on $u^{-1}(\frac{1}{M}\mathbb{Z})$, and quantitative stability under nowhere-differentiable Lipschitz perturbations (plus Brouwer-degree $C^0$ stability and the finite-radius $C^{0,1}$ non-smooth criterion in the manuscript).
4. **Sharp Dichotomy on Unwarped Polar Spirals** (`RectRigidity/SpiralTheorem.lean`):
   - **Exponential obstruction:** Zero inscribed rectangles of *any* aspect ratio on $r(\theta) = e^{-c\theta}$ for every $c \ge 1$, exact scaling freeze for all $c > 0$, and countable-exception non-existence for arbitrarily small $c > 0$.
   - **Subexponential existence:** Intrinsic equivalence $\forall \lambda \in (0,1),\, h(\lambda r) - h(r) \to +\infty \iff g(\theta + 2\pi)/g(\theta) \to 1$; unconditional Step 1 unique continuous root $\gamma^*(R, d)$; generalized $N$-step telescoping pigeonhole outer-phase growth $(1 - 1/N)C$ for arbitrary non-differentiable continuous spirals; and 3-variable nested-IVT master theorem plus 2D Brouwer arbitrary-aspect-ratio existence on unwarped spirals breaking Asano–Ike's Legendrian-lift criterion ($\int g^2\,d\theta = \infty$).
5. **Global Dichotomy for Planar Jordan Curves** (`RectRigidity/GlobalDichotomy.lean`): Positive-area (Osgood) inscribed rectangles of every aspect ratio and orientation via Mathlib's Lebesgue density theorem, plus exact Liouville translation invariance, $O(\varepsilon^2)$ closing-chord bound, and quadratic Green–Chebyshev winding-number blowup.

## Verification Status

- **Lean 4 version:** `v4.37.0-rc1` + Mathlib4 (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Total formalized Lean code:** 3,658 lines across 5 library modules (`RectBasic`, `RigidityPDE`, `InvertedPicket`, `SpiralTheorem`, `GlobalDichotomy`; 3,717 lines including root import and `AuditAxioms.lean`)
- **Audited theorems:** **35 / 35** strictly on `[propext, Classical.choice, Quot.sound]`
- **Forbidden tokens:** `0 sorry`, `0 axiom`, `0 admit`, `0 native_decide`, `0 unsafe`
- **Manuscript:** `paper/similarity_rigidity_rectangles.pdf` (22 pages, `0` errors, `0` warnings, `0` `Overfull \hbox`, 3 vector TikZ figures, DCG/Springer-ready)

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
