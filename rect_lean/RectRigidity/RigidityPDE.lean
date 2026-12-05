import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic
import RectRigidity.RectBasic

/-!
# RigidityPDE: Exact Leading $R^3$ Jacobian Expansion, Complex Rigidity PDE $\partial_z^2(e^{2i\theta}) = 0$, and Complete Similarity Classification

This module formalizes the second core pillar of the paper:

1. **Theorem 2.1 (`det_DPsi_leading_R3`)**: For the inverted 4D map
   `Ψ_α(cx, cy, R, a) = (u(P₀), u(P₁), u(P₂), u(P₃))` applied to any $C^3$ function `u`
   whose gradient at the center is `(g, 0)` (in rotated local coordinates where `θ(c) = 0`),
   applying the Walsh–Hadamard row matrix `W` (`det W = -8`) isolates the exact leading `R³`
   coefficient of `det DΨ_α(0, 0, R, a)` for every diagonal angle `α ∈ ℝ`:
   `c_{R³} = -2 g² sin² α (P₁ sin(2a - α) + 2 P₂ cos(2a - α))`,
   where `P₁ = g t₀₃ - g t₂₁ + 2 hₓₓ hₓᵧ - 6 hₓᵧ hᵧᵧ` and
   `P₂ = g t₁₂ - hₓₓ hᵧᵧ - 2 hₓᵧ² + hᵧᵧ²`.
2. **Theorem 2.2 (`rigidity_integrability_complex_pde`)**: Writing `∇u = (e^φ cos θ, e^φ sin θ)`,
   the integrability equations `u_{xy} = u_{yx}` eliminate ALL `φ`-derivatives identically,
   yielding `P₁ = g² (θ_{yy} - θ_{xx} - 4 θ_x θ_y)`, `P₂ = g² (θ_{xy} - θ_x² + θ_y²)`, and
   `c_{R³} = -4 g⁴ sin² α · Re(e^{i(2a - α)} · ∂_z²(e^{2iθ})|_{θ=0})`.
3. **Theorem 2.3 (`rigidity_classification_polarized`)**: Complete algebraic classification of all
   conjugate-symmetric polarized solutions `(ã(ζ) z + b̃(ζ))(a(z) ζ + b(z)) = 1` on any set `U ⊂ ℂ`
   with at least 3 distinct points: either `a ≡ 0` and `w(z) ≡ w₀` (`‖w₀‖ = 1`, parallel lines),
   or `∃ z₀ c₀, ‖c₀‖ = 1 ∧ ∀ z ∈ U, z ≠ z₀ ∧ w(z) = c₀ (z - z₀) / (z̄ - z̄₀)` (concentric circles,
   radial rays, and equiangular logarithmic spirals).
4. **Theorem 2.4 (`ellipse_nondegenerate_R3`)**: Concentric ellipses `u(x, y) = x² + k y²` satisfy
   `c_{R³} ≠ 0` whenever `k ∉ {0, 1}` (for squares `α = π/2` at `(cₓ, 0)`, `c_{R³} = -64 k(k - 1) cₓ² sin(2a)`).
5. **Theorem 2.5 (`polar_spiral_rigidity_iff_exponential`)**: For any polar spiral foliation
   `u(r, φ) = h(r) - φ` with `q(r) = r h'(r)`, the complex rigidity PDE
   `∂_z²(e^{2iθ}) = i (r (q + i) q'' - 2 r (q')² + 3 (q + i) q') / (2 r (q + i)³)`
   vanishes pointwise at `r > 0` if and only if `q'(r) = 0 ∧ q''(r) = 0` — isolating the
   equiangular exponential spirals `r h'(r) ≡ const` as the unique degenerate polar spirals.
-/

namespace RectRigidity

open Complex

/-! ### 1. Exact Leading $R^3$ Expansion of $\det D\Psi_\alpha$ -/

/-- Exact 3rd-order jet invariants `P₁` and `P₂` in local coordinates with `∇u(c) = (g, 0)`. -/
def rigP1 (g hxx hxy hyy t21 t03 : ℝ) : ℝ :=
  g * t03 - g * t21 + 2 * hxx * hxy - 6 * hxy * hyy

def rigP2 (g hxx hxy hyy t12 : ℝ) : ℝ :=
  g * t12 - hxx * hyy - 2 * hxy ^ 2 + hyy ^ 2

/-- Walsh–Hadamard row-reduction matrix `W` with `det W = -8`. -/
def walshRectMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1,  1,  1,  1;
      1, -1,  1, -1;
      1,  0, -1,  0;
      0,  1,  0, -1 ]

theorem det_walshRectMat : walshRectMat.det = -8 := by
  rw [det_fin4]
  simp only [walshRectMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Exact 3-jet Taylor polynomial `u(x, y)` in local coordinates with `∇u(0) = (g, 0)`. -/
noncomputable def uJet (g hxx hxy hyy t30 t21 t12 t03 x y : ℝ) : ℝ :=
  g * x + (1 / 2) * (hxx * x ^ 2 + 2 * hxy * x * y + hyy * y ^ 2) +
    (1 / 6) * (t30 * x ^ 3 + 3 * t21 * x ^ 2 * y + 3 * t12 * x * y ^ 2 + t03 * y ^ 3)

/-- Partial derivatives `(∂_x uJet, ∂_y uJet)` at `(x, y)`. -/
noncomputable def uJetDx (g hxx hxy hyy t30 t21 t12 x y : ℝ) : ℝ :=
  g + hxx * x + hxy * y + (1 / 2) * (t30 * x ^ 2 + 2 * t21 * x * y + t12 * y ^ 2)

noncomputable def uJetDy (hxx hxy hyy t21 t12 t03 x y : ℝ) : ℝ :=
  hxy * x + hyy * y + (1 / 2) * (t21 * x ^ 2 + 2 * t12 * x * y + t03 * y ^ 2)

/-- Exact `4 × 4` Jacobian matrix `DΨ_α(0, 0, R, a)` of `(cx, cy, R, a) ↦ (uJet(P_k))`
for `P₀ = c + R e_r(a)`, `P₁ = c + R e_r(a - α)`, `P₂ = c - R e_r(a)`, `P₃ = c - R e_r(a - α)`. -/
noncomputable def psiJetJac (α a R g hxx hxy hyy t30 t21 t12 t03 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := Real.cos a; let s0 := Real.sin a
  let c1 := Real.cos (a - α); let s1 := Real.sin (a - α)
  let dx0p := uJetDx g hxx hxy hyy t30 t21 t12 (R * c0) (R * s0)
  let dy0p := uJetDy hxx hxy hyy t21 t12 t03 (R * c0) (R * s0)
  let dx1p := uJetDx g hxx hxy hyy t30 t21 t12 (R * c1) (R * s1)
  let dy1p := uJetDy hxx hxy hyy t21 t12 t03 (R * c1) (R * s1)
  let dx0m := uJetDx g hxx hxy hyy t30 t21 t12 (-R * c0) (-R * s0)
  let dy0m := uJetDy hxx hxy hyy t21 t12 t03 (-R * c0) (-R * s0)
  let dx1m := uJetDx g hxx hxy hyy t30 t21 t12 (-R * c1) (-R * s1)
  let dy1m := uJetDy hxx hxy hyy t21 t12 t03 (-R * c1) (-R * s1)
  !![ dx0p, dy0p,  c0 * dx0p + s0 * dy0p,  R * (-s0 * dx0p + c0 * dy0p);
      dx1p, dy1p,  c1 * dx1p + s1 * dy1p,  R * (-s1 * dx1p + c1 * dy1p);
      dx0m, dy0m, -c0 * dx0m - s0 * dy0m,  R * ( s0 * dx0m - c0 * dy0m);
      dx1m, dy1m, -c1 * dx1m - s1 * dy1m,  R * ( s1 * dx1m - c1 * dy1m) ]

/-- Chain rule for the 3-jet polynomial `uJet`: along any differentiable curve `t ↦ (x t, y t)`,
the exact derivative of `uJet (x t) (y t)` is `uJetDx (x t) (y t) * x' + uJetDy (x t) (y t) * y'`. -/
lemma hasDerivAt_uJet_comp (g hxx hxy hyy t30 t21 t12 t03 : ℝ)
    {x y : ℝ → ℝ} {t x' y' : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => uJet g hxx hxy hyy t30 t21 t12 t03 (x s) (y s))
      (uJetDx g hxx hxy hyy t30 t21 t12 (x t) (y t) * x' +
       uJetDy hxx hxy hyy t21 t12 t03 (x t) (y t) * y') t := by
  unfold uJet uJetDx uJetDy
  have h1 : HasDerivAt (fun s => g * x s) (g * x') t := hx.const_mul g
  have hx2 : HasDerivAt (fun s => x s * x s) (x' * x t + x t * x') t := hx.mul hx
  have hy2 : HasDerivAt (fun s => y s * y s) (y' * y t + y t * y') t := hy.mul hy
  have hxy' : HasDerivAt (fun s => x s * y s) (x' * y t + x t * y') t := hx.mul hy
  have hx3 : HasDerivAt (fun s => x s * x s * x s)
      ((x' * x t + x t * x') * x t + x t * x t * x') t := hx2.mul hx
  have hy3 : HasDerivAt (fun s => y s * y s * y s)
      ((y' * y t + y t * y') * y t + y t * y t * y') t := hy2.mul hy
  have hx2y : HasDerivAt (fun s => x s * x s * y s)
      ((x' * x t + x t * x') * y t + x t * x t * y') t := hx2.mul hy
  have hxy2 : HasDerivAt (fun s => x s * (y s * y s))
      (x' * (y t * y t) + x t * (y' * y t + y t * y')) t := hx.mul hy2
  have h2 := (((hx2.const_mul hxx).add (hxy'.const_mul (2 * hxy))).add
    (hy2.const_mul hyy)).const_mul (1 / 2 : ℝ)
  have h3 := ((((hx3.const_mul t30).add (hx2y.const_mul (3 * t21))).add
    (hxy2.const_mul (3 * t12))).add (hy3.const_mul t03)).const_mul (1 / 6 : ℝ)
  have htot := (h1.add h2).add h3
  have hfun : (fun s => g * x s + 1 / 2 * (hxx * x s ^ 2 + 2 * hxy * x s * y s + hyy * y s ^ 2) +
      1 / 6 * (t30 * x s ^ 3 + 3 * t21 * x s ^ 2 * y s + 3 * t12 * x s * y s ^ 2 + t03 * y s ^ 3)) =
      (((fun s => g * x s) + (fun s => 1 / 2 *
        (((fun s => hxx * (x s * x s)) + (fun s => 2 * hxy * (x s * y s))) +
          (fun s => hyy * (y s * y s))) s)) +
       (fun s => 1 / 6 *
        ((((fun s => t30 * (x s * x s * x s)) + (fun s => 3 * t21 * (x s * x s * y s))) +
          (fun s => 3 * t12 * (x s * (y s * y s)))) +
          (fun s => t03 * (y s * y s * y s))) s)) := by
    ext s; simp only [Pi.add_apply]; ring
  rw [hfun]
  convert htot using 1
  ring

/-- **Certified Jacobian Bridge**: every entry `(k, j)` of `psiJetJac α a R ...` is literally the
exact Mathlib `HasDerivAt` partial derivative of `(cx, cy, R, a) ↦ uJet (rectQuadPos α cx cy R a k)`
at `(0, 0, R, a)` with respect to `cx` (`j=0`), `cy` (`j=1`), `R` (`j=2`), and `a` (`j=3`). -/
theorem psiJetJac_hasDerivAt (α a R g hxx hxy hyy t30 t21 t12 t03 : ℝ) (k : Fin 4) :
    let J := psiJetJac α a R g hxx hxy hyy t30 t21 t12 t03
    let u := fun p : Pt => uJet g hxx hxy hyy t30 t21 t12 t03 p.1 p.2
    HasDerivAt (fun cx => u (rectQuadPos α cx 0 R a k)) (J k 0) 0 ∧
    HasDerivAt (fun cy => u (rectQuadPos α 0 cy R a k)) (J k 1) 0 ∧
    HasDerivAt (fun r  => u (rectQuadPos α 0 0 r a k))  (J k 2) R ∧
    HasDerivAt (fun φ  => u (rectQuadPos α 0 0 R φ k))  (J k 3) a := by
  intro J u
  have hsub : HasDerivAt (fun φ : ℝ => φ - α) 1 a := by
    simpa using (hasDerivAt_id a).sub_const α
  have hcos_sub : HasDerivAt (fun φ : ℝ => Real.cos (φ - α)) (-Real.sin (a - α)) a := by
    have h := (Real.hasDerivAt_cos (a - α)).comp a hsub
    simpa [Function.comp_def] using h
  have hsin_sub : HasDerivAt (fun φ : ℝ => Real.sin (φ - α)) (Real.cos (a - α)) a := by
    have h := (Real.hasDerivAt_sin (a - α)).comp a hsub
    simpa [Function.comp_def] using h
  fin_cases k
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hasDerivAt_id (0 : ℝ)).add_const (R * Real.cos a))
        (hasDerivAt_const (0 : ℝ) (0 + R * Real.sin a))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (hasDerivAt_const (0 : ℝ) (0 + R * Real.cos a))
        ((hasDerivAt_id (0 : ℝ)).add_const (R * Real.sin a))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((hasDerivAt_id R).mul_const (Real.cos a)).const_add 0)
        (((hasDerivAt_id R).mul_const (Real.sin a)).const_add 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((Real.hasDerivAt_cos a).const_mul R).const_add 0)
        (((Real.hasDerivAt_sin a).const_mul R).const_add 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hasDerivAt_id (0 : ℝ)).add_const (R * Real.cos (a - α)))
        (hasDerivAt_const (0 : ℝ) (0 + R * Real.sin (a - α)))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (hasDerivAt_const (0 : ℝ) (0 + R * Real.cos (a - α)))
        ((hasDerivAt_id (0 : ℝ)).add_const (R * Real.sin (a - α)))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((hasDerivAt_id R).mul_const (Real.cos (a - α))).const_add 0)
        (((hasDerivAt_id R).mul_const (Real.sin (a - α))).const_add 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hcos_sub.const_mul R).const_add 0)
        ((hsin_sub.const_mul R).const_add 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hasDerivAt_id (0 : ℝ)).sub_const (R * Real.cos a))
        (hasDerivAt_const (0 : ℝ) (0 - R * Real.sin a))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (hasDerivAt_const (0 : ℝ) (0 - R * Real.cos a))
        ((hasDerivAt_id (0 : ℝ)).sub_const (R * Real.sin a))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((hasDerivAt_id R).mul_const (Real.cos a)).const_sub 0)
        (((hasDerivAt_id R).mul_const (Real.sin a)).const_sub 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((Real.hasDerivAt_cos a).const_mul R).const_sub 0)
        (((Real.hasDerivAt_sin a).const_mul R).const_sub 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hasDerivAt_id (0 : ℝ)).sub_const (R * Real.cos (a - α)))
        (hasDerivAt_const (0 : ℝ) (0 - R * Real.sin (a - α)))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (hasDerivAt_const (0 : ℝ) (0 - R * Real.cos (a - α)))
        ((hasDerivAt_id (0 : ℝ)).sub_const (R * Real.sin (a - α)))
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        (((hasDerivAt_id R).mul_const (Real.cos (a - α))).const_sub 0)
        (((hasDerivAt_id R).mul_const (Real.sin (a - α))).const_sub 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring
    · have h := hasDerivAt_uJet_comp g hxx hxy hyy t30 t21 t12 t03
        ((hcos_sub.const_mul R).const_sub 0)
        ((hsin_sub.const_mul R).const_sub 0)
      convert h using 1
      · ext s; simp [u, rectQuadPos]
      · simp [J, psiJetJac]; ring

/-- Constant (`R^0`) block of the rescaled Walsh–Hadamard Jacobian
`diag(1, R⁻¹, 1, 1) * W * DΨ_α * diag(1, 1, 1, R⁻¹)`. -/
noncomputable def walshM0 (α a g hxx hxy hyy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := Real.cos a; let s0 := Real.sin a
  let c1 := Real.cos (a - α); let s1 := Real.sin (a - α)
  let q0 := hxx * c0 ^ 2 + 2 * hxy * c0 * s0 + hyy * s0 ^ 2
  let q1 := hxx * c1 ^ 2 + 2 * hxy * c1 * s1 + hyy * s1 ^ 2
  let dq0 := -hxx * c0 * s0 + hxy * (c0 ^ 2 - s0 ^ 2) + hyy * c0 * s0
  let dq1 := -hxx * c1 * s1 + hxy * (c1 ^ 2 - s1 ^ 2) + hyy * c1 * s1
  !![ 4 * g, 0,  0,            0;
      0,     0,  2 * (q0 - q1), 2 * (dq0 - dq1);
      0,     0,  2 * g * c0,   -2 * g * s0;
      0,     0,  2 * g * c1,   -2 * g * s1 ]

/-- Linear (`R^1`) block of the rescaled Walsh–Hadamard Jacobian. -/
noncomputable def walshM1 (α a g hxx hxy hyy t30 t21 t12 t03 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := Real.cos a; let s0 := Real.sin a
  let c1 := Real.cos (a - α); let s1 := Real.sin (a - α)
  let q0 := hxx * c0 ^ 2 + 2 * hxy * c0 * s0 + hyy * s0 ^ 2
  let q1 := hxx * c1 ^ 2 + 2 * hxy * c1 * s1 + hyy * s1 ^ 2
  let dq0 := -hxx * c0 * s0 + hxy * (c0 ^ 2 - s0 ^ 2) + hyy * c0 * s0
  let dq1 := -hxx * c1 * s1 + hxy * (c1 ^ 2 - s1 ^ 2) + hyy * c1 * s1
  let d1x := (t30 * (c0 ^ 2 - c1 ^ 2) + 2 * t21 * (c0 * s0 - c1 * s1) + t12 * (s0 ^ 2 - s1 ^ 2))
  let d1y := (t21 * (c0 ^ 2 - c1 ^ 2) + 2 * t12 * (c0 * s0 - c1 * s1) + t03 * (s0 ^ 2 - s1 ^ 2))
  !![ 0, 0, 2 * (q0 + q1), 2 * (dq0 + dq1);
      d1x, d1y, 0, 0;
      2 * (hxx * c0 + hxy * s0), 2 * (hxy * c0 + hyy * s0), 0, 0;
      2 * (hxx * c1 + hxy * s1), 2 * (hxy * c1 + hyy * s1), 0, 0 ]

/-- Quadratic (`R^2`) remainder block of the rescaled Walsh–Hadamard Jacobian. -/
noncomputable def walshM2 (α a t30 t21 t12 t03 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := Real.cos a; let s0 := Real.sin a
  let c1 := Real.cos (a - α); let s1 := Real.sin (a - α)
  let k0 := t30 * c0 ^ 3 + 3 * t21 * c0 ^ 2 * s0 + 3 * t12 * c0 * s0 ^ 2 + t03 * s0 ^ 3
  let k1 := t30 * c1 ^ 3 + 3 * t21 * c1 ^ 2 * s1 + 3 * t12 * c1 * s1 ^ 2 + t03 * s1 ^ 3
  let dk0 := -t30 * c0 ^ 2 * s0 + t21 * (c0 ^ 3 - 2 * c0 * s0 ^ 2) +
              t12 * (2 * c0 ^ 2 * s0 - s0 ^ 3) + t03 * c0 * s0 ^ 2
  let dk1 := -t30 * c1 ^ 2 * s1 + t21 * (c1 ^ 3 - 2 * c1 * s1 ^ 2) +
              t12 * (2 * c1 ^ 2 * s1 - s1 ^ 3) + t03 * c1 * s1 ^ 2
  let s0x := t30 * (c0 ^ 2 + c1 ^ 2) + 2 * t21 * (c0 * s0 + c1 * s1) + t12 * (s0 ^ 2 + s1 ^ 2)
  let s0y := t21 * (c0 ^ 2 + c1 ^ 2) + 2 * t12 * (c0 * s0 + c1 * s1) + t03 * (s0 ^ 2 + s1 ^ 2)
  !![ s0x, s0y, 0,  0;
      0,   0,   0,  0;
      0,   0,   k0, dk0;
      0,   0,   k1, dk1 ]

/-- Exact algebraic factorization of `W * psiJetJac` into `diag(1, R, 1, 1) * (M0 + R M1 + R^2 M2) * diag(1, 1, 1, R)`. -/
lemma walsh_mul_psiJetJac (α a R g hxx hxy hyy t30 t21 t12 t03 : ℝ) :
    walshRectMat * psiJetJac α a R g hxx hxy hyy t30 t21 t12 t03 =
      Matrix.diagonal ![1, R, 1, 1] *
        (walshM0 α a g hxx hxy hyy + R • walshM1 α a g hxx hxy hyy t30 t21 t12 t03 +
          (R ^ 2) • walshM2 α a t30 t21 t12 t03) *
        Matrix.diagonal ![1, 1, 1, R] := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_four, walshRectMat, psiJetJac,
      walshM0, walshM1, walshM2, uJetDx, uJetDy];
     try ring)

/-- General `4 × 4` block-structured pencil determinant lemma:
there exist `R`-independent coefficients `C₃, C₅, C₇ ∈ ℝ` such that for **every** `R ∈ ℝ`,
all even powers of `R` vanish identically and `det M(R) = C₁ * R + C₃ * R³ + C₅ * R⁵ + C₇ * R⁷`. -/
lemma det_block_pencil
    (a00 b12 b13 b22 b23 b32 b33 : ℝ)
    (c02 c03 d10 d11 d20 d21 d30 d31 : ℝ)
    (e00 e01 f22 f23 f32 f33 : ℝ) :
    ∃ C3 C5 C7 : ℝ, ∀ R : ℝ,
      let M : Matrix (Fin 4) (Fin 4) ℝ :=
        !![ a00 + R ^ 2 * e00, R ^ 2 * e01, R * c02,               R * c03;
            R * d10,           R * d11,     b12,                   b13;
            R * d20,           R * d21,     b22 + R ^ 2 * f22,     b23 + R ^ 2 * f23;
            R * d30,           R * d31,     b32 + R ^ 2 * f32,     b33 + R ^ 2 * f33 ]
      M.det =
        (a00 * (d11 * (b22 * b33 - b23 * b32) -
                d21 * (b12 * b33 - b13 * b32) +
                d31 * (b12 * b23 - b13 * b22))) * R +
        C3 * R ^ 3 + C5 * R ^ 5 + C7 * R ^ 7 := by
  let C3 : ℝ :=
    -a00*b12*d21*f33 + a00*b12*d31*f23 + a00*b13*d21*f32 - a00*b13*d31*f22 +
     a00*b22*d11*f33 - a00*b23*d11*f32 - a00*b32*d11*f23 + a00*b33*d11*f22 -
     b12*b23*d30*e01 + b12*b23*d31*e00 + b12*b33*d20*e01 - b12*b33*d21*e00 -
     b12*c03*d20*d31 + b12*c03*d21*d30 + b13*b22*d30*e01 - b13*b22*d31*e00 -
     b13*b32*d20*e01 + b13*b32*d21*e00 + b13*c02*d20*d31 - b13*c02*d21*d30 -
     b22*b33*d10*e01 + b22*b33*d11*e00 + b22*c03*d10*d31 - b22*c03*d11*d30 +
     b23*b32*d10*e01 - b23*b32*d11*e00 - b23*c02*d10*d31 + b23*c02*d11*d30 -
     b32*c03*d10*d21 + b32*c03*d11*d20 + b33*c02*d10*d21 - b33*c02*d11*d20
  let C5 : ℝ :=
    a00*d11*f22*f33 - a00*d11*f23*f32 + b12*d20*e01*f33 - b12*d21*e00*f33 -
    b12*d30*e01*f23 + b12*d31*e00*f23 - b13*d20*e01*f32 + b13*d21*e00*f32 +
    b13*d30*e01*f22 - b13*d31*e00*f22 - b22*d10*e01*f33 + b22*d11*e00*f33 +
    b23*d10*e01*f32 - b23*d11*e00*f32 + b32*d10*e01*f23 - b32*d11*e00*f23 -
    b33*d10*e01*f22 + b33*d11*e00*f22 + c02*d10*d21*f33 - c02*d10*d31*f23 -
    c02*d11*d20*f33 + c02*d11*d30*f23 - c03*d10*d21*f32 + c03*d10*d31*f22 +
    c03*d11*d20*f32 - c03*d11*d30*f22
  let C7 : ℝ := -d10*e01*f22*f33 + d10*e01*f23*f32 + d11*e00*f22*f33 - d11*e00*f23*f32
  refine ⟨C3, C5, C7, fun R => ?_⟩
  intro M
  rw [det_fin4]
  simp only [M, C3, C5, C7, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Theorem 2.1 (Exact Polynomial $R^3$ Expansion of $\det D\Psi_\alpha$)**:
For ANY diagonal angle `α`, orientation `a`, and 3-jet `(g, hxx, hxy, hyy, t30, t21, t12, t03)`
with `∇u(0) = (g, 0)`, there exist `R`-independent polynomial coefficients `C₅, C₇, C₉ ∈ ℝ`
such that for **EVERY** radius `R ∈ ℝ`, the exact Jacobian determinant `det (psiJetJac α a R ...)` equals
`(-2 g² sin² α · (P₁ sin(2a - α) + 2 P₂ cos(2a - α))) · R³ + C₅ R⁵ + C₇ R⁷ + C₉ R⁹`
(uniquely pinning down the `R³` coefficient and vanishing identically at every even power of `R`). -/
theorem det_DPsi_leading_R3 (α a g hxx hxy hyy t30 t21 t12 t03 : ℝ) :
    ∃ C5 C7 C9 : ℝ, ∀ R : ℝ,
      (psiJetJac α a R g hxx hxy hyy t30 t21 t12 t03).det =
        (-2 * g ^ 2 * Real.sin α ^ 2 *
          (rigP1 g hxx hxy hyy t21 t03 * Real.sin (2 * a - α) +
           2 * rigP2 g hxx hxy hyy t12 * Real.cos (2 * a - α))) * R ^ 3 +
        C5 * R ^ 5 + C7 * R ^ 7 + C9 * R ^ 9 := by
  set c0 := Real.cos a; set s0 := Real.sin a
  set c1 := Real.cos (a - α); set s1 := Real.sin (a - α)
  set q0 := hxx * c0 ^ 2 + 2 * hxy * c0 * s0 + hyy * s0 ^ 2
  set q1 := hxx * c1 ^ 2 + 2 * hxy * c1 * s1 + hyy * s1 ^ 2
  set dq0 := -hxx * c0 * s0 + hxy * (c0 ^ 2 - s0 ^ 2) + hyy * c0 * s0
  set dq1 := -hxx * c1 * s1 + hxy * (c1 ^ 2 - s1 ^ 2) + hyy * c1 * s1
  set d1x := t30 * (c0 ^ 2 - c1 ^ 2) + 2 * t21 * (c0 * s0 - c1 * s1) + t12 * (s0 ^ 2 - s1 ^ 2)
  set d1y := t21 * (c0 ^ 2 - c1 ^ 2) + 2 * t12 * (c0 * s0 - c1 * s1) + t03 * (s0 ^ 2 - s1 ^ 2)
  set k0 := t30 * c0 ^ 3 + 3 * t21 * c0 ^ 2 * s0 + 3 * t12 * c0 * s0 ^ 2 + t03 * s0 ^ 3
  set k1 := t30 * c1 ^ 3 + 3 * t21 * c1 ^ 2 * s1 + 3 * t12 * c1 * s1 ^ 2 + t03 * s1 ^ 3
  set dk0 := -t30 * c0 ^ 2 * s0 + t21 * (c0 ^ 3 - 2 * c0 * s0 ^ 2) +
              t12 * (2 * c0 ^ 2 * s0 - s0 ^ 3) + t03 * c0 * s0 ^ 2
  set dk1 := -t30 * c1 ^ 2 * s1 + t21 * (c1 ^ 3 - 2 * c1 * s1 ^ 2) +
              t12 * (2 * c1 ^ 2 * s1 - s1 ^ 3) + t03 * c1 * s1 ^ 2
  set s0x := t30 * (c0 ^ 2 + c1 ^ 2) + 2 * t21 * (c0 * s0 + c1 * s1) + t12 * (s0 ^ 2 + s1 ^ 2)
  set s0y := t21 * (c0 ^ 2 + c1 ^ 2) + 2 * t12 * (c0 * s0 + c1 * s1) + t03 * (s0 ^ 2 + s1 ^ 2)
  obtain ⟨Q3, Q5, Q7, hpen⟩ := det_block_pencil
    (4 * g) (2 * (q0 - q1)) (2 * (dq0 - dq1)) (2 * g * c0) (-2 * g * s0) (2 * g * c1) (-2 * g * s1)
    (2 * (q0 + q1)) (2 * (dq0 + dq1)) d1x d1y
    (2 * (hxx * c0 + hxy * s0)) (2 * (hxy * c0 + hyy * s0))
    (2 * (hxx * c1 + hxy * s1)) (2 * (hxy * c1 + hyy * s1))
    s0x s0y k0 dk0 k1 dk1
  -- Verify the exact trigonometric simplification of the linear coefficient via `linear_combination`!
  have htrig_coeff :
      ((4 * g) *
        (d1y * (2 * g * c0 * (-2 * g * s1) - (-2 * g * s0) * (2 * g * c1)) -
         2 * (hxy * c0 + hyy * s0) * (2 * (q0 - q1) * (-2 * g * s1) - 2 * (dq0 - dq1) * (2 * g * c1)) +
         2 * (hxy * c1 + hyy * s1) * (2 * (q0 - q1) * (-2 * g * s0) - 2 * (dq0 - dq1) * (2 * g * c0)))) =
      16 * g ^ 2 * Real.sin α ^ 2 *
        (rigP1 g hxx hxy hyy t21 t03 * Real.sin (2 * a - α) +
         2 * rigP2 g hxx hxy hyy t12 * Real.cos (2 * a - α)) := by
    simp only [d1y, q0, q1, dq0, dq1, rigP1, rigP2, c0, s0, c1, s1]
    rw [Real.cos_sub, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul]
    have hca := Real.cos_sq_add_sin_sq a
    have hcA := Real.cos_sq_add_sin_sq α
    set ca := Real.cos a; set sa := Real.sin a
    set cA := Real.cos α; set sA := Real.sin α
    linear_combination
      (-16 * g ^ 2 * sA * (ca ^ 2 + sa ^ 2) *
        (ca ^ 2 * g * t21 - 2 * ca ^ 2 * hxx * hxy + 2 * ca ^ 2 * hxy * hyy +
         2 * ca * g * sa * t12 - 2 * ca * hxx * hyy * sa - 4 * ca * hxy ^ 2 * sa +
         2 * ca * hyy ^ 2 * sa + g * sa ^ 2 * t03 - 4 * hxy * hyy * sa ^ 2)) * hcA +
      (16 * g ^ 2 * sA ^ 2 *
        (2 * cA * ca ^ 2 * g * t12 - 2 * cA * ca ^ 2 * hxx * hyy - 4 * cA * ca ^ 2 * hxy ^ 2 +
         2 * cA * ca ^ 2 * hyy ^ 2 + 2 * cA * ca * g * sa * t03 - 2 * cA * ca * g * sa * t21 +
         4 * cA * ca * hxx * hxy * sa - 12 * cA * ca * hxy * hyy * sa - 2 * cA * g * sa ^ 2 * t12 -
         2 * cA * g * t12 + 2 * cA * hxx * hyy * sa ^ 2 + 2 * cA * hxx * hyy +
         4 * cA * hxy ^ 2 * sa ^ 2 + 4 * cA * hxy ^ 2 - 2 * cA * hyy ^ 2 * sa ^ 2 - 2 * cA * hyy ^ 2 -
         ca ^ 2 * g * sA * t03 + ca ^ 2 * g * sA * t21 - 2 * ca ^ 2 * hxx * hxy * sA +
         6 * ca ^ 2 * hxy * hyy * sA + 4 * ca * g * sA * sa * t12 - 4 * ca * hxx * hyy * sA * sa -
         8 * ca * hxy ^ 2 * sA * sa + 4 * ca * hyy ^ 2 * sA * sa + g * sA * sa ^ 2 * t03 -
         g * sA * sa ^ 2 * t21 + g * sA * t03 - g * sA * t21 + 2 * hxx * hxy * sA * sa ^ 2 +
         2 * hxx * hxy * sA - 6 * hxy * hyy * sA * sa ^ 2 - 6 * hxy * hyy * sA)) * hca
  refine ⟨-Q3 / 8, -Q5 / 8, -Q7 / 8, fun R => ?_⟩
  have hmul := walsh_mul_psiJetJac α a R g hxx hxy hyy t30 t21 t12 t03
  have hdet_eq :
      -8 * (psiJetJac α a R g hxx hxy hyy t30 t21 t12 t03).det =
      R ^ 2 * (walshM0 α a g hxx hxy hyy +
               R • walshM1 α a g hxx hxy hyy t30 t21 t12 t03 +
               (R ^ 2) • walshM2 α a t30 t21 t12 t03).det := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_walshRectMat,
      Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    linarith
  have hmat_eq :
      walshM0 α a g hxx hxy hyy +
      R • walshM1 α a g hxx hxy hyy t30 t21 t12 t03 +
      (R ^ 2) • walshM2 α a t30 t21 t12 t03 =
      !![ 4 * g + R ^ 2 * s0x,      R ^ 2 * s0y,                  R * (2 * (q0 + q1)), R * (2 * (dq0 + dq1));
          R * d1x,                  R * d1y,                      2 * (q0 - q1),       2 * (dq0 - dq1);
          R * (2 * (hxx * c0 + hxy * s0)), R * (2 * (hxy * c0 + hyy * s0)), 2 * g * c0 + R ^ 2 * k0, -2 * g * s0 + R ^ 2 * dk0;
          R * (2 * (hxx * c1 + hxy * s1)), R * (2 * (hxy * c1 + hyy * s1)), 2 * g * c1 + R ^ 2 * k1, -2 * g * s1 + R ^ 2 * dk1 ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [walshM0, walshM1, walshM2, c0, s0, c1, s1, q0, q1, dq0, dq1, d1x, d1y,
        k0, k1, dk0, dk1, s0x, s0y];
       try ring)
  rw [hmat_eq] at hdet_eq
  have hpenR := hpen R
  dsimp only at hpenR
  rw [hpenR, htrig_coeff] at hdet_eq
  linarith

/-! ### 2. Integrability Reduction & Universal Complex Rigidity PDE $\partial_z^2(e^{2i\theta}) = 0$ -/

/-- Complex Wirtinger second derivative `∂_z²(e^{2iθ})|_{θ=0}` in terms of the 2-jet of `θ`. -/
noncomputable def wirtingerD2Exp2IThetaAtZero (thx thy thxx thxy thyy : ℝ) : ℂ :=
  ⟨thxy - thx ^ 2 + thy ^ 2, (1 / 2) * (thxx - thyy + 4 * thx * thy)⟩

/-- **Theorem 2.2 (Integrability Elimination & Complex Rigidity PDE)**:
Writing `∇u = (e^φ cos θ, e^φ sin θ)` at a point where `θ = 0` (`g = e^φ`), the mixed-partial
integrability relations `u_{xy} = u_{yx}` force
`hxx = g φ_x`, `hxy = g θ_x`, `hyy = g θ_y`,
`t₂₁ = g (2 φ_x θ_x + θ_{xx})`, `t₁₂ = g (φ_x θ_y + θ_x² + θ_{xy})`, `t₀₃ = g (2 θ_x θ_y + θ_{yy})`,
under which ALL `φ`-derivatives cancel identically:
1. `P₁ = g² (θ_{yy} - θ_{xx} - 4 θ_x θ_y)`
2. `P₂ = g² (θ_{xy} - θ_x² + θ_y²)`
3. `-2 g² sin² α (P₁ sin(2a - α) + 2 P₂ cos(2a - α)) = -4 g⁴ sin² α · Re(e^{i(2a - α)} · ∂_z²(e^{2iθ})|_{θ=0})`. -/
theorem rigidity_integrability_complex_pde
    (α a g phix thx thy thxx thxy thyy : ℝ) :
    let hxx := g * phix
    let hxy := g * thx
    let hyy := g * thy
    let t21 := g * (2 * phix * thx + thxx)
    let t12 := g * (phix * thy + thx ^ 2 + thxy)
    let t03 := g * (2 * thx * thy + thyy)
    rigP1 g hxx hxy hyy t21 t03 = g ^ 2 * (thyy - thxx - 4 * thx * thy) ∧
    rigP2 g hxx hxy hyy t12 = g ^ 2 * (thxy - thx ^ 2 + thy ^ 2) ∧
    -2 * g ^ 2 * Real.sin α ^ 2 *
      (rigP1 g hxx hxy hyy t21 t03 * Real.sin (2 * a - α) +
       2 * rigP2 g hxx hxy hyy t12 * Real.cos (2 * a - α)) =
    -4 * g ^ 4 * Real.sin α ^ 2 *
      (⟨Real.cos (2 * a - α), Real.sin (2 * a - α)⟩ *
        wirtingerD2Exp2IThetaAtZero thx thy thxx thxy thyy).re := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rigP1; ring
  · unfold rigP2; ring
  · simp only [rigP1, rigP2, wirtingerD2Exp2IThetaAtZero, Complex.mul_re]
    ring

/-! ### 3. Complete Algebraic Classification of the Polarized Rigidity Equation -/

/-- Auxiliary lemma: a quadratic polynomial `A ζ² + B ζ + C` vanishing at 3 distinct complex
numbers `ζ₁, ζ₂, ζ₃` vanishes identically for all `ζ ∈ ℂ`. -/
lemma quadratic_eq_zero_of_three_roots {A B C ζ₁ ζ₂ ζ₃ : ℂ}
    (h12 : ζ₁ ≠ ζ₂) (h13 : ζ₁ ≠ ζ₃) (h23 : ζ₂ ≠ ζ₃)
    (hz1 : A * ζ₁ ^ 2 + B * ζ₁ + C = 0)
    (hz2 : A * ζ₂ ^ 2 + B * ζ₂ + C = 0)
    (hz3 : A * ζ₃ ^ 2 + B * ζ₃ + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h12' : ζ₁ - ζ₂ ≠ 0 := sub_ne_zero.2 h12
  have h13' : ζ₁ - ζ₃ ≠ 0 := sub_ne_zero.2 h13
  have h23' : ζ₂ - ζ₃ ≠ 0 := sub_ne_zero.2 h23
  have hd12 : A * (ζ₁ + ζ₂) + B = 0 := by
    have : (ζ₁ - ζ₂) * (A * (ζ₁ + ζ₂) + B) = 0 := by linear_combination hz1 - hz2
    exact (mul_eq_zero.1 this).resolve_left h12'
  have hd13 : A * (ζ₁ + ζ₃) + B = 0 := by
    have : (ζ₁ - ζ₃) * (A * (ζ₁ + ζ₃) + B) = 0 := by linear_combination hz1 - hz3
    exact (mul_eq_zero.1 this).resolve_left h13'
  have hA : A = 0 := by
    have : (ζ₂ - ζ₃) * A = 0 := by linear_combination hd12 - hd13
    exact (mul_eq_zero.1 this).resolve_left h23'
  have hB : B = 0 := by linear_combination hd12 - (ζ₁ + ζ₂) * hA
  have hC : C = 0 := by linear_combination hz1 - ζ₁ ^ 2 * hA - ζ₁ * hB
  exact ⟨hA, hB, hC⟩

/-- **Theorem 2.3 (Complete Similarity-Orbit Classification of Polarized $\partial_z^2 w = 0, |w| = 1$)**:
Suppose `a, b : ℂ → ℂ` define `w(z) = star(a z) * z + star(b z)` on a domain `U ⊂ ℂ` containing
at least three distinct points `z₁, z₂, z₃ ∈ U`, and satisfy the polarized unit-modulus identity
`(star(a(star ζ)) * z + star(b(star ζ))) * (a z * ζ + b z) = 1` for all `z ∈ U` and `ζ ∈ star '' U`.
Then EITHER:
1. **(Parallel lines)**: `∀ z ∈ U, a z = 0` and `∃ w₀ : ℂ, ‖w₀‖ = 1 ∧ ∀ z ∈ U, w z = w₀`; OR
2. **(Concentric circles, radial rays, or equiangular logarithmic spirals)**:
   `∃ z₀ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∀ z ∈ U, z ≠ z₀ ∧ w z = c₀ * (z - z₀) / (star z - star z₀)`. -/
theorem rigidity_classification_polarized
    (U : Set ℂ) (a b : ℂ → ℂ)
    (z₁ z₂ z₃ : ℂ) (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U) (hz₃ : z₃ ∈ U)
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hpol : ∀ z ∈ U, ∀ u ∈ U,
      (star (a u) * z + star (b u)) * (a z * star u + b z) = 1) :
    (∃ w₀ : ℂ, ‖w₀‖ = 1 ∧ ∀ z ∈ U, star (a z) * z + star (b z) = w₀) ∨
    (∃ z₀ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∀ z ∈ U,
      z ≠ z₀ ∧ star (a z) * z + star (b z) = c₀ * (z - z₀) / (star z - star z₀)) := by
  -- Helper: linear-combination identity for any three distinct points `p, q, r ∈ U` and any `u ∈ U`
  have hlin_rel : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q →
      ∀ u ∈ U,
        let lam1 : ℂ := (r - q) / (p - q)
        let lam2 : ℂ := (r - p) / (q - p)
        lam1 * (a q * star u + b q) * (a r * star u + b r) +
        lam2 * (a p * star u + b p) * (a r * star u + b r) -
        (a p * star u + b p) * (a q * star u + b q) = 0 := by
    intro p hp q hq r hr hpq u hu
    have hpq' : p - q ≠ 0 := sub_ne_zero.2 hpq
    have hqp' : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
    have hp_eq := hpol p hp u hu
    have hq_eq := hpol q hq u hu
    have hr_eq := hpol r hr u hu
    set Dp := a p * star u + b p
    set Dq := a q * star u + b q
    set Dr := a r * star u + b r
    have hNp : star (a u) * p + star (b u) = Dp⁻¹ := eq_inv_of_mul_eq_one_left hp_eq
    have hNq : star (a u) * q + star (b u) = Dq⁻¹ := eq_inv_of_mul_eq_one_left hq_eq
    have hNr : star (a u) * r + star (b u) = Dr⁻¹ := eq_inv_of_mul_eq_one_left hr_eq
    have hDp : Dp ≠ 0 := right_ne_zero_of_mul_eq_one hp_eq
    have hDq : Dq ≠ 0 := right_ne_zero_of_mul_eq_one hq_eq
    have hDr : Dr ≠ 0 := right_ne_zero_of_mul_eq_one hr_eq
    have hbar : ((r - q) / (p - q)) * (star (a u) * p + star (b u)) +
                ((r - p) / (q - p)) * (star (a u) * q + star (b u)) =
                star (a u) * r + star (b u) := by
      field_simp [hpq', hqp']
      ring
    rw [hNp, hNq, hNr] at hbar
    have hclear := congrArg (fun x => x * (Dp * Dq * Dr)) hbar
    dsimp only at hclear ⊢
    field_simp [hDp, hDq, hDr, hpq', hqp'] at hclear ⊢
    linear_combination hclear
  -- Consequence: for any distinct `p, q, r ∈ U`, the quadratic polynomial in `ζ` vanishes identically!
  have hpoly_zero : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p ≠ q →
      let lam1 : ℂ := (r - q) / (p - q)
      let lam2 : ℂ := (r - p) / (q - p)
      (lam1 * a q * a r + lam2 * a p * a r - a p * a q = 0) ∧
      (lam1 * (a q * b r + b q * a r) + lam2 * (a p * b r + b p * a r) -
        (a p * b q + b p * a q) = 0) ∧
      (lam1 * b q * b r + lam2 * b p * b r - b p * b q = 0) := by
    intro p hp q hq r hr hpq
    set lam1 : ℂ := (r - q) / (p - q)
    set lam2 : ℂ := (r - p) / (q - p)
    set A : ℂ := lam1 * a q * a r + lam2 * a p * a r - a p * a q
    set B : ℂ := lam1 * (a q * b r + b q * a r) + lam2 * (a p * b r + b p * a r) -
                  (a p * b q + b p * a q)
    set C : ℂ := lam1 * b q * b r + lam2 * b p * b r - b p * b q
    have heval : ∀ u ∈ U, A * (star u) ^ 2 + B * (star u) + C = 0 := by
      intro u hu
      have h0 := hlin_rel p hp q hq r hr hpq u hu
      dsimp only at h0
      linear_combination h0
    have hs12 : star z₁ ≠ star z₂ := fun h => h12 (star_injective h)
    have hs13 : star z₁ ≠ star z₃ := fun h => h13 (star_injective h)
    have hs23 : star z₂ ≠ star z₃ := fun h => h23 (star_injective h)
    exact quadratic_eq_zero_of_three_roots hs12 hs13 hs23
      (heval z₁ hz₁) (heval z₂ hz₂) (heval z₃ hz₃)
  -- Case split: does `a` vanish anywhere in `U`?
  by_cases hzero : ∃ p ∈ U, a p = 0
  · -- Case 1: Parallel lines (`a ≡ 0`, `w ≡ const`)
    left
    obtain ⟨p, hp, hap⟩ := hzero
    -- First show `a z = 0` for all `z ∈ U`!
    have ha_all : ∀ z ∈ U, a z = 0 := by
      intro z hz
      by_contra haz
      -- Pick a third point `r ∈ {z₁, z₂, z₃}` distinct from `p` and `z`!
      have hthird : ∃ r ∈ U, r ≠ p ∧ r ≠ z := by
        by_cases h1 : z₁ ≠ p ∧ z₁ ≠ z
        · exact ⟨z₁, hz₁, h1.1, h1.2⟩
        · by_cases h2 : z₂ ≠ p ∧ z₂ ≠ z
          · exact ⟨z₂, hz₂, h2.1, h2.2⟩
          · refine ⟨z₃, hz₃, ?_, ?_⟩ <;> intro heq <;> simp_all
      obtain ⟨r, hr, hrp, hrz⟩ := hthird
      have hpz : p ≠ z := fun h => haz (h ▸ hap)
      obtain ⟨hA, hB, hC⟩ := hpoly_zero z hz p hp r hr hpz.symm
      set lam1 : ℂ := (r - p) / (z - p)
      set lam2 : ℂ := (r - z) / (p - z)
      have hlam1_ne : lam1 ≠ 0 := div_ne_zero (sub_ne_zero.2 hrp) (sub_ne_zero.2 hpz.symm)
      have hlam2_ne : lam2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hrz) (sub_ne_zero.2 hpz)
      rw [hap] at hA hB
      -- From `hA`: `lam2 * a z * a r = 0`, so `a r = 0`!
      have har : a r = 0 := by
        have : lam2 * a z * a r = 0 := by linear_combination hA
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hlam2_ne haz)
      rw [har] at hB
      -- From `hB`: `a z * (lam2 * b r - b p) = 0`, so `lam2 * b r = b p`!
      have hbp_eq : lam2 * b r = b p := by
        have : a z * (lam2 * b r - b p) = 0 := by linear_combination hB
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left haz)
      -- From `hC`: `lam1 * b p * b r + b z * (lam2 * b r - b p) = 0`, so `lam1 * b p * b r = 0`!
      have hbp_ne : b p ≠ 0 := by
        have h1 := hpol p hp p hp; rw [hap, zero_mul, zero_add] at h1
        exact right_ne_zero_of_mul_eq_one h1
      have hbr_ne : b r ≠ 0 := by
        have h1 := hpol r hr r hr; rw [har, zero_mul, zero_add] at h1
        exact right_ne_zero_of_mul_eq_one h1
      have hcontra : lam1 * b p * b r = 0 := by
        linear_combination hC - b z * (by linear_combination hbp_eq : lam2 * b r - b p = 0)
      exact mul_ne_zero (mul_ne_zero hlam1_ne hbp_ne) hbr_ne hcontra
    -- Now `a ≡ 0`, so `star (b u) * b z = 1` for all `z, u ∈ U`, hence `b z = b p` and `‖star (b p)‖ = 1`!
    refine ⟨star (b p), ?_, ?_⟩
    · have h1 := hpol p hp p hp
      rw [ha_all p hp] at h1
      simp only [star_zero, zero_mul, zero_add] at h1
      have hsq : ‖star (b p)‖ ^ 2 = 1 := by
        have hnorm : ‖star (b p) * b p‖ = 1 := by rw [h1, norm_one]
        rw [norm_mul, norm_star] at hnorm
        rw [norm_star, sq]
        exact hnorm
      nlinarith [norm_nonneg (star (b p))]
    · intro z hz
      rw [ha_all z hz, star_zero, zero_mul, zero_add]
      have hzp := hpol z hz p hp
      have hpp := hpol p hp p hp
      rw [ha_all z hz, ha_all p hp] at hzp
      rw [ha_all p hp] at hpp
      simp only [star_zero, zero_mul, zero_add] at hzp hpp
      have hbp_ne : star (b p) ≠ 0 := left_ne_zero_of_mul_eq_one hpp
      have hbz : b z = b p := mul_left_cancel₀ hbp_ne (hzp.trans hpp.symm)
      rw [hbz]
  · -- Case 2: `a z ≠ 0` for all `z ∈ U` → common root `ζ₀ = -b z / a z`!
    right
    have hzero' : ∀ p ∈ U, a p ≠ 0 := fun p hp hap => hzero ⟨p, hp, hap⟩
    -- Step 2a: Prove `-b z / a z` is constant across `U`!
    set ζ₀ : ℂ := -(b z₁) / a z₁
    have hroot : ∀ z ∈ U, b z = -a z * ζ₀ := by
      intro z hz
      by_cases hz1 : z = z₁
      · rw [hz1]
        have ha1 := hzero' z₁ hz₁
        simp only [ζ₀]
        field_simp [ha1]
      · -- Pick a third point `r ∈ {z₂, z₃}` distinct from `z₁` and `z`!
        have hthird : ∃ r ∈ U, r ≠ z₁ ∧ r ≠ z := by
          by_cases h2 : z₂ ≠ z₁ ∧ z₂ ≠ z
          · exact ⟨z₂, hz₂, h2.1, h2.2⟩
          · refine ⟨z₃, hz₃, h13.symm, ?_⟩
            intro heq; subst heq; exact h2 ⟨h12.symm, h23⟩
        obtain ⟨r, hr, hr1, hrz⟩ := hthird
        obtain ⟨hA, hB, hC⟩ := hpoly_zero z₁ hz₁ z hz r hr (Ne.symm hz1)
        set lam1 : ℂ := (r - z) / (z₁ - z)
        set lam2 : ℂ := (r - z₁) / (z - z₁)
        have hlam1_ne : lam1 ≠ 0 := div_ne_zero (sub_ne_zero.2 hrz) (sub_ne_zero.2 (Ne.symm hz1))
        have hlam2_ne : lam2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hr1) (sub_ne_zero.2 hz1)
        have ha1 := hzero' z₁ hz₁; have haz := hzero' z hz; have har := hzero' r hr
        set r1 := -(b z₁) / a z₁
        set rz := -(b z) / a z
        set rr := -(b r) / a r
        have hb1 : b z₁ = -a z₁ * r1 := by simp only [r1]; field_simp [ha1]
        have hbz : b z = -a z * rz := by simp only [rz]; field_simp [haz]
        have hbr : b r = -a r * rr := by simp only [rr]; field_simp [har]
        -- Evaluate the zero quadratic polynomial at `ζ = r1`, `ζ = rz`, `ζ = rr`!
        have hev : ∀ ζ : ℂ,
            lam1 * (a z * ζ + b z) * (a r * ζ + b r) +
            lam2 * (a z₁ * ζ + b z₁) * (a r * ζ + b r) -
            (a z₁ * ζ + b z₁) * (a z * ζ + b z) = 0 := by
          intro ζ
          linear_combination ζ ^ 2 * hA + ζ * hB + hC
        have hev1 : lam1 * (a z * (r1 - rz)) * (a r * (r1 - rr)) = 0 := by
          have h := hev r1; rw [hb1, hbz, hbr] at h; linear_combination h
        have hevz : lam2 * (a z₁ * (rz - r1)) * (a r * (rz - rr)) = 0 := by
          have h := hev rz; rw [hb1, hbz, hbr] at h; linear_combination h
        have h1_or : r1 = rz ∨ r1 = rr := by
          rcases mul_eq_zero.1 hev1 with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact absurd h hlam1_ne
            · left; exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left haz)
          · right; exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left har)
        have hz_or : rz = r1 ∨ rz = rr := by
          rcases mul_eq_zero.1 hevz with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact absurd h hlam2_ne
            · left; exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha1)
          · right; exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left har)
        have hreq : rz = r1 := by
          rcases h1_or with h | h
          · exact h.symm
          · rcases hz_or with h' | h'
            · exact h'
            · exact h'.trans h.symm
        rw [hbz, hreq]
    -- Step 2b: Set `z₀ := star ζ₀`. Then `(star (a u) * (z - z₀)) * (a z * (star u - star z₀)) = 1`!
    set z₀ : ℂ := star ζ₀
    have hfac : ∀ z ∈ U, ∀ u ∈ U,
        (star (a u) * (z - z₀)) * (a z * (star u - star z₀)) = 1 := by
      intro z hz u hu
      have h := hpol z hz u hu
      rw [hroot z hz, hroot u hu] at h
      simp only [star_mul', star_neg] at h
      have hst : star z₀ = ζ₀ := star_star ζ₀
      rw [hst]
      linear_combination h
    -- Hence `z ≠ z₀` for all `z ∈ U`, and `a z * (z - z₀)` is a constant `d₀` with `‖d₀‖ = 1`!
    have hne : ∀ z ∈ U, z ≠ z₀ := by
      intro z hz heq
      have h := hfac z hz z hz
      rw [heq, sub_self, mul_zero, zero_mul] at h
      exact zero_ne_one h
    -- Let `c₀ := star (a z₁ * (z₁ - z₀))`!
    set d₁ : ℂ := a z₁ * (z₁ - z₀)
    have hd1_prod : star d₁ * d₁ = 1 := by
      have h := hfac z₁ hz₁ z₁ hz₁
      simp only [d₁, star_mul', star_sub]
      linear_combination h
    have hd1_ne : d₁ ≠ 0 := right_ne_zero_of_mul_eq_one hd1_prod
    have hconst : ∀ z ∈ U, star (a z) * (star z - star z₀) = star d₁ := by
      intro z hz
      have h1 := hfac z₁ hz₁ z hz
      have h2 : (star (a z) * (star z - star z₀)) * d₁ = 1 := by
        simp only [d₁]; linear_combination h1
      exact mul_right_cancel₀ hd1_ne (h2.trans hd1_prod.symm)
    refine ⟨z₀, star d₁, ?_, ?_⟩
    · have hsq : ‖star d₁‖ ^ 2 = 1 := by
        have hnorm : ‖star d₁ * d₁‖ = 1 := by rw [hd1_prod, norm_one]
        rw [norm_mul, norm_star] at hnorm
        rw [norm_star, sq]
        exact hnorm
      nlinarith [norm_nonneg (star d₁)]
    · intro z hz
      refine ⟨hne z hz, ?_⟩
      have hsz : star z - star z₀ ≠ 0 := by
        intro h; exact hne z hz (star_injective (sub_eq_zero.1 h))
      rw [hroot z hz]
      have hst : star (a z) * z + star (-a z * ζ₀) = star (a z) * (z - z₀) := by
        simp only [star_neg, star_mul', z₀]; ring
      rw [hst]
      field_simp [hsz]
      have hc := hconst z hz
      linear_combination (z - z₀) * hc

/-! ### 4. Concrete Non-Degeneracy Witnesses: Concentric Ellipses & Polar Spirals -/

/-- **Theorem 2.4 (Non-Degeneracy of Concentric Ellipses `u(x, y) = x² + k y²`)**:
At `(cₓ, 0)`, the 3-jet of `u(x, y) = x² + k y²` has `g = 2 cₓ`, `hxx = 2`, `hxy = 0`, `hyy = 2 k`,
`t₃₀ = t₂₁ = t₁₂ = t₀₃ = 0`, giving `P₁ = 0` and `P₂ = 4 k (k - 1)`.
For any diagonal angle `α`, the leading `R³` coefficient is
`-64 k (k - 1) cₓ² sin² α cos(2a - α)`, which for squares (`α = π/2`) equals
`-64 k (k - 1) cₓ² sin(2a)` — nonzero whenever `k ∉ {0, 1}`, `cₓ ≠ 0`, and `sin(2a) ≠ 0`! -/
theorem ellipse_nondegenerate_R3 (α a cx k : ℝ) :
    -2 * (2 * cx) ^ 2 * Real.sin α ^ 2 *
      (rigP1 (2 * cx) 2 0 (2 * k) 0 0 * Real.sin (2 * a - α) +
       2 * rigP2 (2 * cx) 2 0 (2 * k) 0 * Real.cos (2 * a - α)) =
    -64 * k * (k - 1) * cx ^ 2 * Real.sin α ^ 2 * Real.cos (2 * a - α) := by
  unfold rigP1 rigP2
  ring

/-- Square specialization (`α = π/2`) of concentric ellipse non-degeneracy:
the leading `R³` coefficient is `-64 k (k - 1) cₓ² sin(2a)`. -/
theorem ellipse_nondegenerate_square_R3 (a cx k : ℝ) :
    -2 * (2 * cx) ^ 2 * Real.sin (Real.pi / 2) ^ 2 *
      (rigP1 (2 * cx) 2 0 (2 * k) 0 0 * Real.sin (2 * a - Real.pi / 2) +
       2 * rigP2 (2 * cx) 2 0 (2 * k) 0 * Real.cos (2 * a - Real.pi / 2)) =
    -64 * k * (k - 1) * cx ^ 2 * Real.sin (2 * a) := by
  rw [ellipse_nondegenerate_R3, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- **Non-Degeneracy of the Log-Elliptic Foliation `u₀(x, y) = -(1/2) ln(x² + k y²)`**:
At `c = (1, 0)` (strictly inside `{x > 0}`), the 3-jet of `-u₀(1 + x, y) = (1/2) ln((1 + x)² + k y²)`
has `g = 1`, `hxx = -1`, `hxy = 0`, `hyy = k`, `t₃₀ = 2`, `t₂₁ = 0`, `t₁₂ = -2 k`, `t₀₃ = 0`,
giving `P₁ = 0`, `P₂ = k(k - 1)`, and leading `R³` coefficient
`-4 k (k - 1) sin² α cos(2a - α)` — strictly nonzero for all `k ∉ {0, 1}`, `α ∈ (0, π)`,
and `a = α / 2` (where `cos(2a - α) = 1`). Since `det DΨ_α[-U] = det DΨ_α[U]`, this directly
supplies the base non-degeneracy for single elliptic exponential spirals (`M = 1`). -/
theorem log_ellipse_nondegenerate_R3 (α a k : ℝ) :
    -2 * (1 : ℝ) ^ 2 * Real.sin α ^ 2 *
      (rigP1 1 (-1) 0 k 0 0 * Real.sin (2 * a - α) +
       2 * rigP2 1 (-1) 0 k (-2 * k) * Real.cos (2 * a - α)) =
    -4 * k * (k - 1) * Real.sin α ^ 2 * Real.cos (2 * a - α) := by
  unfold rigP1 rigP2
  ring

/-- Complex rigidity expression for a polar spiral foliation `u(r, φ) = h(r) - φ`
with `q = r h'(r)`, `q₁ = q'(r)`, `q₂ = q''(r)`:
`∂_z²((z / z̄) · (q - i)/(q + i)) = i (r (q + i) q₂ - 2 r q₁² + 3 (q + i) q₁) / (2 r (q + i)³)`. -/
noncomputable def polarSpiralRigidityPDE (r q q1 q2 : ℝ) : ℂ :=
  Complex.I *
    ((r : ℂ) * ((q : ℂ) + Complex.I) * (q2 : ℂ) -
     2 * (r : ℂ) * (q1 : ℂ) ^ 2 +
     3 * ((q : ℂ) + Complex.I) * (q1 : ℂ)) /
    (2 * (r : ℂ) * ((q : ℂ) + Complex.I) ^ 3)

/-- **Theorem 2.5 (Exact Pointwise Collapse for Polar Spiral Foliations `u(r, φ) = h(r) - φ`)**:
At any radius `r > 0`, the complex rigidity PDE `polarSpiralRigidityPDE r q q1 q2` vanishes
**if and only if** `q'(r) = 0 ∧ q''(r) = 0`!
Consequently, a smooth polar spiral foliation satisfies `∂_z²(e^{2iθ}) ≡ 0` on an open radial
interval if and only if `q(r) = r h'(r)` is constant — i.e., the spiral is equiangular
(`r(θ) = C e^{-cθ}`). -/
theorem polar_spiral_rigidity_iff_exponential {r q q1 q2 : ℝ} (hr : 0 < r) :
    polarSpiralRigidityPDE r q q1 q2 = 0 ↔ q1 = 0 ∧ q2 = 0 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
  have hqi_ne : ((q : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hden_ne : (2 * (r : ℂ) * ((q : ℂ) + Complex.I) ^ 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hrC) (pow_ne_zero 3 hqi_ne)
  unfold polarSpiralRigidityPDE
  rw [div_eq_zero_iff]
  constructor
  · intro h
    have hnum : Complex.I *
        ((r : ℂ) * ((q : ℂ) + Complex.I) * (q2 : ℂ) -
         2 * (r : ℂ) * (q1 : ℂ) ^ 2 +
         3 * ((q : ℂ) + Complex.I) * (q1 : ℂ)) = 0 := h.resolve_right hden_ne
    have hinner :
        (r : ℂ) * ((q : ℂ) + Complex.I) * (q2 : ℂ) -
        2 * (r : ℂ) * (q1 : ℂ) ^ 2 +
        3 * ((q : ℂ) + Complex.I) * (q1 : ℂ) = 0 :=
      (mul_eq_zero.1 hnum).resolve_left Complex.I_ne_zero
    have hre := congrArg Complex.re hinner
    have him := congrArg Complex.im hinner
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_im,
      sq, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hre him
    -- Imaginary part: `r * q2 + 3 * q1 = 0`; Real part: `q * (r * q2 + 3 * q1) - 2 * r * q1 ^ 2 = 0`!
    have hq1_sq : r * (q1 * q1) = 0 := by linear_combination (q * him - hre) / 2
    have hq1 : q1 = 0 := by
      have : q1 * q1 = 0 := (mul_eq_zero.1 hq1_sq).resolve_left (ne_of_gt hr)
      exact mul_self_eq_zero.1 this
    have hq2 : q2 = 0 := by
      have : r * q2 = 0 := by linear_combination him - 3 * hq1
      exact (mul_eq_zero.1 this).resolve_left (ne_of_gt hr)
    exact ⟨hq1, hq2⟩
  · rintro ⟨rfl, rfl⟩
    left
    simp

/-! ### 5. Exact Finite-Radius Duality Identity, Polynomial Rigidity Form, and Polygonal $C^{0,1}$ Witness -/

/-- General `4 × 4` Jacobian matrix `DΨ_α(c, R, a)` of `(cx, cy, R, a) ↦ (u(P_k))` at any finite
radius `R > 0` in terms of the four vertex gradients `g k = ∇u(P_k)`. -/
noncomputable def psiGradJac (α a R : ℝ) (g : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := Real.cos a; let s0 := Real.sin a
  let c1 := Real.cos (a - α); let s1 := Real.sin (a - α)
  !![ (g 0).1, (g 0).2,  c0 * (g 0).1 + s0 * (g 0).2,  R * (-s0 * (g 0).1 + c0 * (g 0).2);
      (g 1).1, (g 1).2,  c1 * (g 1).1 + s1 * (g 1).2,  R * (-s1 * (g 1).1 + c1 * (g 1).2);
      (g 2).1, (g 2).2, -c0 * (g 2).1 - s0 * (g 2).2,  R * ( s0 * (g 2).1 - c0 * (g 2).2);
      (g 3).1, (g 3).2, -c1 * (g 3).1 - s1 * (g 3).2,  R * ( s1 * (g 3).1 - c1 * (g 3).2) ]

/-- Continuous linear functional `Pt →L[ℝ] ℝ` given by dot product with a planar gradient vector `v`. -/
noncomputable def gradCLM (v : Pt) : Pt →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] lemma gradCLM_apply (v w : Pt) : gradCLM v w = v.1 * w.1 + v.2 * w.2 := rfl

private lemma hasFDerivAt_clm_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L₁ x) (heq : ∀ v, L₁ v = L₂ v) : HasFDerivAt f L₂ x := by
  rwa [ContinuousLinearMap.ext heq] at h

/-- **Certified Finite-Radius Fréchet Derivative Bridge**:
For ANY planar function `u : Pt → ℝ` that is Fréchet-differentiable at the four vertices
`P_k = rectQuadPos α (q 0) (q 1) (q 2) (q 3) k` with gradients `g k`
(`HasFDerivAt u (gradCLM (g k)) (P k)`), the 4D evaluation map `evalFoliationOnRect α u : Vec4 → Vec4`
is Fréchet-differentiable at `q` with exact derivative `mat4ToCLM (psiGradJac α (q 3) (q 2) g)`. -/
theorem psiGradJac_hasFDerivAt (α : ℝ) (u : Pt → ℝ) (q : Vec4) (g : Quad)
    (hu : ∀ k : Fin 4, HasFDerivAt u (gradCLM (g k)) (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k)) :
    HasFDerivAt (evalFoliationOnRect α u) (mat4ToCLM (psiGradJac α (q 3) (q 2) g)) q := by
  let pCLM : Fin 4 → (Vec4 →L[ℝ] ℝ) :=
    fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have hp0 : HasFDerivAt (fun x : Vec4 => x 0) (pCLM 0) q := hasFDerivAt_apply (0 : Fin 4) q
  have hp1 : HasFDerivAt (fun x : Vec4 => x 1) (pCLM 1) q := hasFDerivAt_apply (1 : Fin 4) q
  have hp2 : HasFDerivAt (fun x : Vec4 => x 2) (pCLM 2) q := hasFDerivAt_apply (2 : Fin 4) q
  have hp3 : HasFDerivAt (fun x : Vec4 => x 3) (pCLM 3) q := hasFDerivAt_apply (3 : Fin 4) q
  have hcos0 := (Real.hasDerivAt_cos (q 3)).comp_hasFDerivAt q hp3
  have hsin0 := (Real.hasDerivAt_sin (q 3)).comp_hasFDerivAt q hp3
  have hsub3 := hp3.sub_const α
  have hcos1 := (Real.hasDerivAt_cos (q 3 - α)).comp_hasFDerivAt q hsub3
  have hsin1 := (Real.hasDerivAt_sin (q 3 - α)).comp_hasFDerivAt q hsub3
  have hrc0 := hp2.mul hcos0
  have hrs0 := hp2.mul hsin0
  have hrc1 := hp2.mul hcos1
  have hrs1 := hp2.mul hsin1
  have hmat_pi : mat4ToCLM (psiGradJac α (q 3) (q 2) g) =
      ContinuousLinearMap.pi (fun k => (pCLM k).comp (mat4ToCLM (psiGradJac α (q 3) (q 2) g))) := by
    ext x k; rfl
  rw [hmat_pi,
      show evalFoliationOnRect α u = fun x k => u (rectQuadPos α (x 0) (x 1) (x 2) (x 3) k) from rfl,
      hasFDerivAt_pi]
  intro k
  fin_cases k
  · change HasFDerivAt (fun x : Vec4 => u (x 0 + x 2 * Real.cos (x 3), x 1 + x 2 * Real.sin (x 3)))
      ((pCLM 0).comp (mat4ToCLM (psiGradJac α (q 3) (q 2) g))) q
    have hu0 : HasFDerivAt u (gradCLM (g 0)) (q 0 + q 2 * Real.cos (q 3), q 1 + q 2 * Real.sin (q 3)) := by
      simpa [rectQuadPos] using hu 0
    have hP0 := (hp0.add hrc0).prodMk (hp1.add hrs0)
    change HasFDerivAt (fun x : Vec4 => (x 0 + x 2 * Real.cos (x 3), x 1 + x 2 * Real.sin (x 3))) _ q at hP0
    refine hasFDerivAt_clm_congr (hu0.comp q hP0) (fun v => ?_)
    simp [pCLM, gradCLM_apply, mat4ToCLM, psiGradJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt
      (fun x : Vec4 => u (x 0 + x 2 * Real.cos (x 3 - α), x 1 + x 2 * Real.sin (x 3 - α)))
      ((pCLM 1).comp (mat4ToCLM (psiGradJac α (q 3) (q 2) g))) q
    have hu1 : HasFDerivAt u (gradCLM (g 1))
        (q 0 + q 2 * Real.cos (q 3 - α), q 1 + q 2 * Real.sin (q 3 - α)) := by
      simpa [rectQuadPos] using hu 1
    have hP1 := (hp0.add hrc1).prodMk (hp1.add hrs1)
    change HasFDerivAt
      (fun x : Vec4 => (x 0 + x 2 * Real.cos (x 3 - α), x 1 + x 2 * Real.sin (x 3 - α))) _ q at hP1
    refine hasFDerivAt_clm_congr (hu1.comp q hP1) (fun v => ?_)
    simp [pCLM, gradCLM_apply, mat4ToCLM, psiGradJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt (fun x : Vec4 => u (x 0 - x 2 * Real.cos (x 3), x 1 - x 2 * Real.sin (x 3)))
      ((pCLM 2).comp (mat4ToCLM (psiGradJac α (q 3) (q 2) g))) q
    have hu2 : HasFDerivAt u (gradCLM (g 2)) (q 0 - q 2 * Real.cos (q 3), q 1 - q 2 * Real.sin (q 3)) := by
      simpa [rectQuadPos] using hu 2
    have hP2 := (hp0.sub hrc0).prodMk (hp1.sub hrs0)
    change HasFDerivAt (fun x : Vec4 => (x 0 - x 2 * Real.cos (x 3), x 1 - x 2 * Real.sin (x 3))) _ q at hP2
    refine hasFDerivAt_clm_congr (hu2.comp q hP2) (fun v => ?_)
    simp [pCLM, gradCLM_apply, mat4ToCLM, psiGradJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · change HasFDerivAt
      (fun x : Vec4 => u (x 0 - x 2 * Real.cos (x 3 - α), x 1 - x 2 * Real.sin (x 3 - α)))
      ((pCLM 3).comp (mat4ToCLM (psiGradJac α (q 3) (q 2) g))) q
    have hu3 : HasFDerivAt u (gradCLM (g 3))
        (q 0 - q 2 * Real.cos (q 3 - α), q 1 - q 2 * Real.sin (q 3 - α)) := by
      simpa [rectQuadPos] using hu 3
    have hP3 := (hp0.sub hrc1).prodMk (hp1.sub hrs1)
    change HasFDerivAt
      (fun x : Vec4 => (x 0 - x 2 * Real.cos (x 3 - α), x 1 - x 2 * Real.sin (x 3 - α))) _ q at hP3
    refine hasFDerivAt_clm_congr (hu3.comp q hP3) (fun v => ?_)
    simp [pCLM, gradCLM_apply, mat4ToCLM, psiGradJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- **Exact Finite-Radius Duality Identity**:
For ANY diagonal angle `α`, orientation `a`, finite radius `R`, and ANY four vertex gradients
`g : Fin 4 → ℝ²`, the inverted Jacobian `DΨ_α` factors as
`psiGradJac α a R g = diag(1, -1, 1, -1) * (rectMat α g)ᵀ * B(a, R)` with `det B = R`,
and therefore `det (psiGradJac α a R g) = R * det (rectMat α g)` identically (independent of `a`!).
This immediately explains why all `|∇u|`-derivatives vanish in the `R³` expansion: the gradient
magnitudes factor out globally as `∏ |∇u(P_k)|` before any Taylor expansion in `R`. -/
theorem det_psiGradJac_eq_R_mul_det_rectMat (α a R : ℝ) (g : Quad) :
    (psiGradJac α a R g).det = R * (rectMat α g).det := by
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, -1]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![ 1, 0,  0,                0;
        0, 1,  0,                0;
        0, 0, -Real.cos a,       R * Real.sin a;
        0, 0, -Real.sin a,      -R * Real.cos a ]
  have hfac : psiGradJac α a R g = D * (rectMat α g).transpose * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [psiGradJac, D, B, rectMat, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose,
        Fin.sum_univ_four, Real.cos_sub, Real.sin_sub] <;>
      ring
  have hdetD : D.det = 1 := by
    simp only [D, Matrix.det_diagonal, Fin.prod_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdetB : B.det = R := by
    rw [det_fin4]
    simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    have hc := Real.cos_sq_add_sin_sq a
    linear_combination R * hc
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetD, hdetB]
  ring

/-- Complex bilinear-polynomial form of the finite-radius Jacobian degeneracy locus in terms of
the squared unit gradient phases `w_k = e^{2iθ_k} ∈ S¹` and `A = e^{iα}`:
`P_α(w₀, w₁, w₂, w₃) = (A - 1)² (w₀ w₁ + w₂ w₃) + (A + 1)² (w₀ w₃ + w₁ w₂) - 4 (w₀ w₂ + A² w₁ w₃)`. -/
noncomputable def polyRigidity (α : ℝ) (w : Fin 4 → ℂ) : ℂ :=
  let A : ℂ := Complex.exp (Complex.I * (α : ℂ))
  (A - 1) ^ 2 * (w 0 * w 1 + w 2 * w 3) +
  (A + 1) ^ 2 * (w 0 * w 3 + w 1 * w 2) -
  4 * (w 0 * w 2 + A ^ 2 * w 1 * w 3)

/-- Exact complex factorization linking `polyRigidity α` to the trigonometric determinant factor
of `det L_α`:
`P_α(e^{2iθ₀}, e^{2iθ₁}, e^{2iθ₂}, e^{2iθ₃}) = 8 e^{i(θ₀ + θ₁ + θ₂ + θ₃ + α)} (sin(θ₀-θ₂) sin(θ₁-θ₃) + cos(θ₀-θ₂) cos(θ₁-θ₃) cos α - cos(θ₀+θ₂-θ₁-θ₃-α))`. -/
theorem polyRigidity_eq_eight_phase_trig (α : ℝ) (θ : Fin 4 → ℝ) :
    polyRigidity α (fun k => Complex.exp (2 * Complex.I * (θ k : ℂ))) =
      8 * Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 + θ 3 + α : ℝ) : ℂ)) *
        ((Real.sin (θ 0 - θ 2) * Real.sin (θ 1 - θ 3) +
          Real.cos (θ 0 - θ 2) * Real.cos (θ 1 - θ 3) * Real.cos α -
          Real.cos (θ 0 + θ 2 - θ 1 - θ 3 - α) : ℝ) : ℂ) := by
  have hcos : ∀ z : ℂ, Complex.cos z =
      (Complex.exp (Complex.I * z) + (Complex.exp (Complex.I * z))⁻¹) / 2 := by
    intro z
    rw [Complex.cos, ← Complex.exp_neg]
    have h1 : z * Complex.I = Complex.I * z := by ring
    have h2 : -z * Complex.I = -(Complex.I * z) := by ring
    rw [h1, h2]
  have hsin : ∀ z : ℂ, Complex.sin z =
      (Complex.exp (Complex.I * z) - (Complex.exp (Complex.I * z))⁻¹) / (2 * Complex.I) := by
    intro z
    rw [Complex.sin, ← Complex.exp_neg]
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi]
    have h1 : z * Complex.I = Complex.I * z := by ring
    rw [h1]
    linear_combination (Complex.exp (-(Complex.I * z)) - Complex.exp (Complex.I * z)) * Complex.I_sq
  set e0 := Complex.exp (Complex.I * (θ 0 : ℂ))
  set e1 := Complex.exp (Complex.I * (θ 1 : ℂ))
  set e2 := Complex.exp (Complex.I * (θ 2 : ℂ))
  set e3 := Complex.exp (Complex.I * (θ 3 : ℂ))
  set eA := Complex.exp (Complex.I * (α : ℂ))
  have he0 : e0 ≠ 0 := Complex.exp_ne_zero _
  have he1 : e1 ≠ 0 := Complex.exp_ne_zero _
  have he2 : e2 ≠ 0 := Complex.exp_ne_zero _
  have he3 : e3 ≠ 0 := Complex.exp_ne_zero _
  have heA : eA ≠ 0 := Complex.exp_ne_zero _
  have hexp2 : ∀ k : Fin 4, Complex.exp (2 * Complex.I * (θ k : ℂ)) =
      Complex.exp (Complex.I * (θ k : ℂ)) ^ 2 := by
    intro k
    rw [sq, ← Complex.exp_add]
    congr 1; ring
  have hsum : Complex.exp (Complex.I * ((θ 0 + θ 1 + θ 2 + θ 3 + α : ℝ) : ℂ)) =
      e0 * e1 * e2 * e3 * eA := by
    push_cast
    simp only [e0, e1, e2, e3, eA, ← Complex.exp_add]
    congr 1; ring
  have h02 : Complex.exp (Complex.I * ((θ 0 : ℂ) - (θ 2 : ℂ))) = e0 * e2⁻¹ := by
    simp only [e0, e2, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have h13 : Complex.exp (Complex.I * ((θ 1 : ℂ) - (θ 3 : ℂ))) = e1 * e3⁻¹ := by
    simp only [e1, e3, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hall : Complex.exp (Complex.I * ((θ 0 : ℂ) + (θ 2 : ℂ) - (θ 1 : ℂ) - (θ 3 : ℂ) - (α : ℂ))) =
      e0 * e2 * e1⁻¹ * e3⁻¹ * eA⁻¹ := by
    simp only [e0, e1, e2, e3, eA, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  unfold polyRigidity
  simp only [hexp2, hsum]
  push_cast
  rw [hcos ((θ 0 : ℂ) - (θ 2 : ℂ)), hcos ((θ 1 : ℂ) - (θ 3 : ℂ)), hcos (α : ℂ),
      hcos ((θ 0 : ℂ) + (θ 2 : ℂ) - (θ 1 : ℂ) - (θ 3 : ℂ) - (α : ℂ)),
      hsin ((θ 0 : ℂ) - (θ 2 : ℂ)), hsin ((θ 1 : ℂ) - (θ 3 : ℂ))]
  rw [h02, h13, hall]
  change (eA - 1) ^ 2 * (e0 ^ 2 * e1 ^ 2 + e2 ^ 2 * e3 ^ 2) +
      (eA + 1) ^ 2 * (e0 ^ 2 * e3 ^ 2 + e1 ^ 2 * e2 ^ 2) -
      4 * (e0 ^ 2 * e2 ^ 2 + eA ^ 2 * e1 ^ 2 * e3 ^ 2) =
    8 * (e0 * e1 * e2 * e3 * eA) *
      ((e0 * e2⁻¹ - (e0 * e2⁻¹)⁻¹) / (2 * Complex.I) *
        ((e1 * e3⁻¹ - (e1 * e3⁻¹)⁻¹) / (2 * Complex.I)) +
       (e0 * e2⁻¹ + (e0 * e2⁻¹)⁻¹) / 2 * ((e1 * e3⁻¹ + (e1 * e3⁻¹)⁻¹) / 2) * ((eA + eA⁻¹) / 2) -
       (e0 * e2 * e1⁻¹ * e3⁻¹ * eA⁻¹ + (e0 * e2 * e1⁻¹ * e3⁻¹ * eA⁻¹)⁻¹) / 2)
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [he0, he1, he2, he3, heA, hi]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Square Factorization (`α = π / 2`) of the Bilinear Rigidity Polynomial**:
At `α = π / 2` (`A = e^{iπ/2} = i`), `(A - 1)² = -2i`, `(A + 1)² = 2i`, and `A² = -1`,
collapsing `polyRigidity (π / 2)` into the compact factored identity
`P_{π/2}(w₀, w₁, w₂, w₃) = 2i (w₀ - w₂)(w₃ - w₁) - 4 (w₀ w₂ - w₁ w₃)`. -/
theorem polyRigidity_square_factorization (w : Fin 4 → ℂ) :
    polyRigidity (Real.pi / 2) w =
      2 * Complex.I * (w 0 - w 2) * (w 3 - w 1) - 4 * (w 0 * w 2 - w 1 * w 3) := by
  unfold polyRigidity
  have hA : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    push_cast
    rw [mul_comm]
    exact Complex.exp_pi_div_two_mul_I
  rw [hA]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Certified Non-Smooth Polygonal $C^{0,1}$ Witness (`u(x, y) = max(|x|, |y|)`)**:
Although the piecewise-linear $\ell^\infty$-square foliation `u(x, y) = max(|x|, |y|)` has
vanishing local rigidity invariant `∂_z²(e^{2iθ}) ≡ 0` on every open quadrant, at finite radius
`R = 1/2`, center `c = (1, 1)`, and angle `a = -π/4 + α/2`, for **EVERY** diagonal angle
`α ∈ (0, π)`:
1. Vertices `P₀, P₁` lie strictly in the open East cone `{x > |y|}` (where `u(x, y) = x`, `∇u = (1, 0)`),
2. Vertices `P₂, P₃` lie strictly in the open North cone `{y > |x|}` (where `u(x, y) = y`, `∇u = (0, 1)`),
3. The finite-radius Jacobian determinant equals `2 sin²(α / 2) > 0`! -/
theorem linf_square_foliation_nondegenerate {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    let Q := rectQuadPos α 1 1 (1 / 2) (-Real.pi / 4 + α / 2)
    (|(Q 0).2| < (Q 0).1 ∧ |(Q 1).2| < (Q 1).1) ∧
    (|(Q 2).1| < (Q 2).2 ∧ |(Q 3).1| < (Q 3).2) ∧
    (psiGradJac α (-Real.pi / 4 + α / 2) (1 / 2) ![(1, 0), (1, 0), (0, 1), (0, 1)]).det =
      2 * Real.sin (α / 2) ^ 2 ∧
    0 < 2 * Real.sin (α / 2) ^ 2 := by
  intro Q
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (α / 2) ≤ 1 := Real.sin_le_one _
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hca : Real.cos (-Real.pi / 4 + α / 2) =
      (Real.sqrt 2 / 2) * (Real.cos (α / 2) + Real.sin (α / 2)) := by
    have h1 : -Real.pi / 4 + α / 2 = α / 2 - Real.pi / 4 := by ring
    rw [h1, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsa : Real.sin (-Real.pi / 4 + α / 2) =
      (Real.sqrt 2 / 2) * (Real.sin (α / 2) - Real.cos (α / 2)) := by
    have h1 : -Real.pi / 4 + α / 2 = α / 2 - Real.pi / 4 := by ring
    rw [h1, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hca1 : Real.cos (-Real.pi / 4 + α / 2 - α) =
      (Real.sqrt 2 / 2) * (Real.cos (α / 2) - Real.sin (α / 2)) := by
    have h1 : -Real.pi / 4 + α / 2 - α = -(α / 2 + Real.pi / 4) := by ring
    rw [h1, Real.cos_neg, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsa1 : Real.sin (-Real.pi / 4 + α / 2 - α) =
      -(Real.sqrt 2 / 2) * (Real.sin (α / 2) + Real.cos (α / 2)) := by
    have h1 : -Real.pi / 4 + α / 2 - α = -(α / 2 + Real.pi / 4) := by ring
    rw [h1, Real.sin_neg, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hdet :
      (psiGradJac α (-Real.pi / 4 + α / 2) (1 / 2) ![(1, 0), (1, 0), (0, 1), (0, 1)]).det =
        2 * Real.sin (α / 2) ^ 2 := by
    rw [det_psiGradJac_eq_R_mul_det_rectMat]
    have hgrad : (![(1, 0), (1, 0), (0, 1), (0, 1)] : Quad) =
        fun k => ((1 : ℝ) * Real.cos (![0, 0, Real.pi / 2, Real.pi / 2] k),
                  (1 : ℝ) * Real.sin (![0, 0, Real.pi / 2, Real.pi / 2] k)) := by
      ext k <;> fin_cases k <;> simp
    rw [hgrad, det_rectMat_trig]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by ring
    have h2 : (0 : ℝ) + Real.pi / 2 - 0 - Real.pi / 2 - α = -α := by ring
    rw [h1, h2, Real.sin_neg, Real.cos_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hcos_double : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul (α / 2)
      have harg : 2 * (α / 2) = α := by ring
      rw [harg] at this
      have hc := Real.cos_sq_add_sin_sq (α / 2)
      linarith
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hdet, by positivity⟩
  · rw [abs_lt]
    change -(1 + 1 / 2 * Real.cos (-Real.pi / 4 + α / 2)) <
        1 + 1 / 2 * Real.sin (-Real.pi / 4 + α / 2) ∧
      1 + 1 / 2 * Real.sin (-Real.pi / 4 + α / 2) <
        1 + 1 / 2 * Real.cos (-Real.pi / 4 + α / 2)
    rw [hca, hsa]; constructor <;> nlinarith
  · rw [abs_lt]
    change -(1 + 1 / 2 * Real.cos (-Real.pi / 4 + α / 2 - α)) <
        1 + 1 / 2 * Real.sin (-Real.pi / 4 + α / 2 - α) ∧
      1 + 1 / 2 * Real.sin (-Real.pi / 4 + α / 2 - α) <
        1 + 1 / 2 * Real.cos (-Real.pi / 4 + α / 2 - α)
    rw [hca1, hsa1]; constructor <;> nlinarith
  · rw [abs_lt]
    change -(1 - 1 / 2 * Real.sin (-Real.pi / 4 + α / 2)) <
        1 - 1 / 2 * Real.cos (-Real.pi / 4 + α / 2) ∧
      1 - 1 / 2 * Real.cos (-Real.pi / 4 + α / 2) <
        1 - 1 / 2 * Real.sin (-Real.pi / 4 + α / 2)
    rw [hca, hsa]; constructor <;> nlinarith
  · rw [abs_lt]
    change -(1 - 1 / 2 * Real.sin (-Real.pi / 4 + α / 2 - α)) <
        1 - 1 / 2 * Real.cos (-Real.pi / 4 + α / 2 - α) ∧
      1 - 1 / 2 * Real.cos (-Real.pi / 4 + α / 2 - α) <
        1 - 1 / 2 * Real.sin (-Real.pi / 4 + α / 2 - α)
    rw [hca1, hsa1]; constructor <;> nlinarith

/-- **Certified Log-$\ell^\infty$ Finite-Radius Witness for Single Polygonal Spirals (`M = 1`)**:
For `u₀(x, y) = -ln(max(|x|, |y|))` at `q₀ = (1, 1, 1/2, -π/4 + α/2)` and EVERY `α ∈ (0, π)`:
1. All four vertices lie strictly in `[1/2, 3/2] × [1/2, 3/2]` (hence in the open first quadrant
   `{x > 0, y > 0}`, where polar angle `φ = arctan(y / x) ∈ (0, π/2)` is smooth and bounded),
2. `P₀, P₁` lie in the open East cone (`|y| < x`, `∇u₀ = (-1/x, 0)`) and `P₂, P₃` lie in the
   open North cone (`|x| < y`, `∇u₀ = (0, -1/y)`), so `u₀` is locally `C^∞` near all four vertices,
3. The exact finite-radius Jacobian determinant equals
   `2 sin²(α / 2) / ((Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2) ≥ (32 / 81) sin²(α / 2) > 0`! -/
theorem log_linf_square_foliation_nondegenerate {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    let Q := rectQuadPos α 1 1 (1 / 2) (-Real.pi / 4 + α / 2)
    let g : Quad := ![(-(1 / (Q 0).1), 0), (-(1 / (Q 1).1), 0),
                      (0, -(1 / (Q 2).2)), (0, -(1 / (Q 3).2))]
    (∀ k : Fin 4, 1 / 2 ≤ (Q k).1 ∧ (Q k).1 ≤ 3 / 2 ∧ 1 / 2 ≤ (Q k).2 ∧ (Q k).2 ≤ 3 / 2) ∧
    (|(Q 0).2| < (Q 0).1 ∧ |(Q 1).2| < (Q 1).1) ∧
    (|(Q 2).1| < (Q 2).2 ∧ |(Q 3).1| < (Q 3).2) ∧
    (psiGradJac α (-Real.pi / 4 + α / 2) (1 / 2) g).det =
      2 * Real.sin (α / 2) ^ 2 / ((Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2) ∧
    (32 / 81 : ℝ) * Real.sin (α / 2) ^ 2 ≤
      (psiGradJac α (-Real.pi / 4 + α / 2) (1 / 2) g).det ∧
    0 < (32 / 81 : ℝ) * Real.sin (α / 2) ^ 2 := by
  intro Q g
  obtain ⟨hE, hN, _, _⟩ := linf_square_foliation_nondegenerate hα0 hαpi
  have hbox : ∀ k : Fin 4,
      1 / 2 ≤ (Q k).1 ∧ (Q k).1 ≤ 3 / 2 ∧ 1 / 2 ≤ (Q k).2 ∧ (Q k).2 ≤ 3 / 2 := by
    intro k
    have hc1 := abs_le.1 (Real.abs_cos_le_one (-Real.pi / 4 + α / 2))
    have hs1 := abs_le.1 (Real.abs_sin_le_one (-Real.pi / 4 + α / 2))
    have hc2 := abs_le.1 (Real.abs_cos_le_one (-Real.pi / 4 + α / 2 - α))
    have hs2 := abs_le.1 (Real.abs_sin_le_one (-Real.pi / 4 + α / 2 - α))
    fin_cases k
    · change 1 / 2 ≤ 1 + 1 / 2 * Real.cos _ ∧ 1 + 1 / 2 * Real.cos _ ≤ 3 / 2 ∧
             1 / 2 ≤ 1 + 1 / 2 * Real.sin _ ∧ 1 + 1 / 2 * Real.sin _ ≤ 3 / 2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · change 1 / 2 ≤ 1 + 1 / 2 * Real.cos _ ∧ 1 + 1 / 2 * Real.cos _ ≤ 3 / 2 ∧
             1 / 2 ≤ 1 + 1 / 2 * Real.sin _ ∧ 1 + 1 / 2 * Real.sin _ ≤ 3 / 2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · change 1 / 2 ≤ 1 - 1 / 2 * Real.cos _ ∧ 1 - 1 / 2 * Real.cos _ ≤ 3 / 2 ∧
             1 / 2 ≤ 1 - 1 / 2 * Real.sin _ ∧ 1 - 1 / 2 * Real.sin _ ≤ 3 / 2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · change 1 / 2 ≤ 1 - 1 / 2 * Real.cos _ ∧ 1 - 1 / 2 * Real.cos _ ≤ 3 / 2 ∧
             1 / 2 ≤ 1 - 1 / 2 * Real.sin _ ∧ 1 - 1 / 2 * Real.sin _ ≤ 3 / 2
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hdet :
      (psiGradJac α (-Real.pi / 4 + α / 2) (1 / 2) g).det =
        2 * Real.sin (α / 2) ^ 2 / ((Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2) := by
    rw [det_psiGradJac_eq_R_mul_det_rectMat]
    let r : Fin 4 → ℝ := ![1 / (Q 0).1, 1 / (Q 1).1, 1 / (Q 2).2, 1 / (Q 3).2]
    let θ : Fin 4 → ℝ := ![Real.pi, Real.pi, 3 * Real.pi / 2, 3 * Real.pi / 2]
    have hgrad : g = fun k => (r k * Real.cos (θ k), r k * Real.sin (θ k)) := by
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
        have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
      ext k <;> fin_cases k <;> simp [g, r, θ, hcos3, hsin3]
    rw [hgrad, det_rectMat_trig]
    simp only [r, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) := by ring
    have h2 : Real.pi + 3 * Real.pi / 2 - Real.pi - 3 * Real.pi / 2 - α = -α := by ring
    rw [h1, h2, Real.sin_neg, Real.cos_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hcos_double : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul (α / 2)
      have harg : 2 * (α / 2) = α := by ring
      rw [harg] at this
      have hc := Real.cos_sq_add_sin_sq (α / 2)
      linarith
    rw [hcos_double]
    ring
  have hsin_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hx0_pos : 0 < (Q 0).1 := by linarith [(hbox 0).1]
  have hx1_pos : 0 < (Q 1).1 := by linarith [(hbox 1).1]
  have hy2_pos : 0 < (Q 2).2 := by linarith [(hbox 2).2.2.1]
  have hy3_pos : 0 < (Q 3).2 := by linarith [(hbox 3).2.2.1]
  have hprod_pos : 0 < (Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2 := by positivity
  have hprod_le : (Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2 ≤ (81 / 16 : ℝ) := by
    have h0 : (Q 0).1 ≤ 3 / 2 := (hbox 0).2.1
    have h1 : (Q 1).1 ≤ 3 / 2 := (hbox 1).2.1
    have h2 : (Q 2).2 ≤ 3 / 2 := (hbox 2).2.2.2
    have h3 : (Q 3).2 ≤ 3 / 2 := (hbox 3).2.2.2
    have h01 : (Q 0).1 * (Q 1).1 ≤ (3 / 2) * (3 / 2) :=
      mul_le_mul h0 h1 (le_of_lt hx1_pos) (by norm_num)
    have h23 : (Q 2).2 * (Q 3).2 ≤ (3 / 2) * (3 / 2) :=
      mul_le_mul h2 h3 (le_of_lt hy3_pos) (by norm_num)
    have h0123 : ((Q 0).1 * (Q 1).1) * ((Q 2).2 * (Q 3).2) ≤
        ((3 / 2) * (3 / 2)) * ((3 / 2) * (3 / 2)) :=
      mul_le_mul h01 h23 (by positivity) (by norm_num)
    linarith
  have hlb : (32 / 81 : ℝ) * Real.sin (α / 2) ^ 2 ≤
      2 * Real.sin (α / 2) ^ 2 / ((Q 0).1 * (Q 1).1 * (Q 2).2 * (Q 3).2) := by
    rw [le_div_iff₀ hprod_pos]
    nlinarith [sq_nonneg (Real.sin (α / 2))]
  exact ⟨hbox, hE, hN, hdet, hdet ▸ hlb, by positivity⟩

end RectRigidity
