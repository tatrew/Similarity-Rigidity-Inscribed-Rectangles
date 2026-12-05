import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import RectRigidity.RectBasic

/-!
# SpiralTheorem: Sharp Exponential Non-Existence, Scaling Freeze, and Subexponential Spiral Rectangles

This module formalizes the fourth and fifth core pillars of the paper — the sharp boundary
between exponential (equiangular) and subexponential polar spirals `Γ(θ) = g(θ) (cos θ, sin θ)`:

1. **Theorem 4.1 (`spiral_no_monotone_radius_rectangle`)**:
   On ANY strictly decreasing polar spiral `r = g(θ)`, no inscribed rectangle of ANY diagonal
   angle `α` can have strictly monotone vertex radii `r₀ > r₁ > r₂ > r₃`.
2. **Theorem 4.2 (`exponential_spiral_no_rectangle_of_c_ge_one`)**:
   For EVERY decay rate `c ≥ 1`, the exponential spiral `Γ_c(θ) = (e^{-cθ} cos θ, e^{-cθ} sin θ)`
   contains **ZERO** non-degenerate inscribed rectangles of **ANY** aspect ratio whatsoever
   (in fact, no four distinct spiral points can even satisfy `P₀ + P₂ = P₁ + P₃` with a right angle
   at the outermost vertex!).
3. **Theorem 4.3 (`exponential_spiral_scaling_freeze`)**:
   For EVERY `c > 0` (even arbitrarily small `c = 10⁻¹⁰⁰`), on `h_c(r) = -(1/c) log r`, all three
   relative spiral-phase functions `F₁, F₂, F₃` of the centered rectangle family are identically
   invariant under `(R, d) ↦ (λ R, λ d)` (`λ > 0`), freezing the outer-vertex phase `M₂(R) ≡ const`.
4. **Theorem 4.4 (`subexponential_equiv_turn_ratio_one`)**:
   Intrinsic characterization of continuous strictly decreasing subexponential spirals (`g = h⁻¹`):
   `(∀ λ ∈ (0, 1), h(λ r) - h(r) → +∞ as r → 0⁺) ↔ (g(θ + 2π) / g(θ) → 1 as θ → +∞)`.
5. **Theorem 4.5 (`spiral_step1_unique_continuous_gamma`)**:
   Unconditional Step 1 of the 3-variable reduction for **EVERY** continuous strictly decreasing
   spiral `h` (ZERO differentiability, ZERO convexity!): for every `0 < R < d` (`d + R < r_max`),
   `γ ↦ F₂(R, d, γ) = (h(r₂) - h(r₀)) - (Φ₂ - Φ₀)` is strictly increasing on `[0, π/2]`, with a
   unique root `γ*(R, d) ∈ (0, π/2)` that depends continuously on `(R, d)`.
6. **Theorem 4.6 (`subexponential_pigeonhole_outer_phase_growth`)**:
   Elementary $N$-step telescoping pigeonhole theorem for **EVERY** continuous strictly decreasing
   `H` with `∀ λ ∈ (0, 1), H(λ s) - H(s) → +∞` (ZERO differentiability, ZERO convexity, even
   Cantor-singular!): for every integer `N ≥ 2`, `C > 0`, and `s_cap > 0`, there exist
   `s₀ ∈ (0, s_cap)` and `Δ ∈ (0, s₀)` such that `H(s₀ - Δ) - H(s₀) = C` and
   `H(s₀) - H(s₀ + Δ) ≥ (1 - 1/N) C`.
7. **Theorem 4.7 (`nested_IVT_inscribed_rectangle_on_spiral`)**:
   Complete 3-variable nested-IVT existence theorem: given ANY continuous strictly decreasing
   polar spiral `g` with inverse `h` and ANY diagonal angle `α ∈ (0, π)`, whenever the outer
   phase `F₃` crosses an integer multiple `2π M_out` along a continuous `(R(t), d(t))` branch of
   `{F₂ = 0, F₁ = 2π M_in}`, rotating `rectQuadPos α 0 d* R* γ*` by `Δφ = h(r₀) - Φ₀`
   yields an exact non-degenerate rectangle `rectQuadPos α cx cy R* a*` (`F_rect α Q* = 0`,
   circumradius `R* > 0`, pairwise distinct vertices) with ALL FOUR vertices lying on `Γ(θ)`!
-/

namespace RectRigidity

open Filter Topology

/-! ### 0. Rotation Invariance of `F_rect α` & Upper-Half-Plane Polar Coordinates -/

/-- Planar rotation `rot2 φ` preserves the rectangle equation `F_rect α P = 0`. -/
lemma F_rect_rot2 (α φ : ℝ) (P : Quad) (hP : F_rect α P = 0) :
    F_rect α (fun k => rot2 φ (P k)) = 0 := by
  have h0 : (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0 := by simpa [F_rect] using congrFun hP 0
  have h1 : (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0 := by simpa [F_rect] using congrFun hP 1
  have h2 : ((P 2).1 - (P 0).1) -
      (Real.cos α * ((P 3).1 - (P 1).1) - Real.sin α * ((P 3).2 - (P 1).2)) = 0 := by
    simpa [F_rect] using congrFun hP 2
  have h3 : ((P 2).2 - (P 0).2) -
      (Real.sin α * ((P 3).1 - (P 1).1) + Real.cos α * ((P 3).2 - (P 1).2)) = 0 := by
    simpa [F_rect] using congrFun hP 3
  ext i
  fin_cases i
  · change (Real.cos φ * (P 0).1 - Real.sin φ * (P 0).2) -
           (Real.cos φ * (P 1).1 - Real.sin φ * (P 1).2) +
           (Real.cos φ * (P 2).1 - Real.sin φ * (P 2).2) -
           (Real.cos φ * (P 3).1 - Real.sin φ * (P 3).2) = 0
    linear_combination Real.cos φ * h0 - Real.sin φ * h1
  · change (Real.sin φ * (P 0).1 + Real.cos φ * (P 0).2) -
           (Real.sin φ * (P 1).1 + Real.cos φ * (P 1).2) +
           (Real.sin φ * (P 2).1 + Real.cos φ * (P 2).2) -
           (Real.sin φ * (P 3).1 + Real.cos φ * (P 3).2) = 0
    linear_combination Real.sin φ * h0 + Real.cos φ * h1
  · change ((Real.cos φ * (P 2).1 - Real.sin φ * (P 2).2) -
            (Real.cos φ * (P 0).1 - Real.sin φ * (P 0).2)) -
           (Real.cos α * ((Real.cos φ * (P 3).1 - Real.sin φ * (P 3).2) -
                          (Real.cos φ * (P 1).1 - Real.sin φ * (P 1).2)) -
            Real.sin α * ((Real.sin φ * (P 3).1 + Real.cos φ * (P 3).2) -
                          (Real.sin φ * (P 1).1 + Real.cos φ * (P 1).2))) = 0
    linear_combination Real.cos φ * h2 - Real.sin φ * h3
  · change ((Real.sin φ * (P 2).1 + Real.cos φ * (P 2).2) -
            (Real.sin φ * (P 0).1 + Real.cos φ * (P 0).2)) -
           (Real.sin α * ((Real.cos φ * (P 3).1 - Real.sin φ * (P 3).2) -
                          (Real.cos φ * (P 1).1 - Real.sin φ * (P 1).2)) +
            Real.cos α * ((Real.sin φ * (P 3).1 + Real.cos φ * (P 3).2) -
                          (Real.sin φ * (P 1).1 + Real.cos φ * (P 1).2))) = 0
    linear_combination Real.sin φ * h2 + Real.cos φ * h3

/-- Smooth, branch-cut-free polar angle `π/2 - arctan(x / y) ∈ (0, π)` on the open upper half-plane `{y > 0}`. -/
noncomputable def uhpAngle (p : Pt) : ℝ :=
  Real.pi / 2 - Real.arctan (p.1 / p.2)

/-- Euclidean radius `√(x² + y²)`. -/
noncomputable def ptRad (p : Pt) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- Exact polar reconstruction on the open upper half-plane `{y > 0}`:
`(ptRad p * cos (uhpAngle p), ptRad p * sin (uhpAngle p)) = p`. -/
lemma uhpAngle_polar_eq {p : Pt} (hy : 0 < p.2) :
    ptRad p * Real.cos (uhpAngle p) = p.1 ∧ ptRad p * Real.sin (uhpAngle p) = p.2 := by
  have hy_ne : p.2 ≠ 0 := ne_of_gt hy
  have h1 : 1 + (p.1 / p.2) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / p.2 ^ 2 := by
    field_simp [hy_ne]; ring
  have hsqrt : Real.sqrt (1 + (p.1 / p.2) ^ 2) = ptRad p / p.2 := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hy)]
    rfl
  have hrad_pos : 0 < ptRad p := Real.sqrt_pos.2 (by positivity)
  have hcos : Real.cos (uhpAngle p) = p.1 / ptRad p := by
    unfold uhpAngle
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hsqrt]
    field_simp [hy_ne, ne_of_gt hrad_pos]
  have hsin : Real.sin (uhpAngle p) = p.2 / ptRad p := by
    unfold uhpAngle
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hsqrt]
    field_simp [hy_ne, ne_of_gt hrad_pos]
  exact ⟨by rw [hcos]; field_simp [ne_of_gt hrad_pos],
         by rw [hsin]; field_simp [ne_of_gt hrad_pos]⟩

/-- Rotating an upper-half-plane point `p` by `Δφ` shifts its polar angle to `uhpAngle p + Δφ`. -/
lemma rot2_uhp_polar {p : Pt} (hy : 0 < p.2) (Δφ : ℝ) :
    rot2 Δφ p = (ptRad p * Real.cos (uhpAngle p + Δφ), ptRad p * Real.sin (uhpAngle p + Δφ)) := by
  obtain ⟨hx, hy'⟩ := uhpAngle_polar_eq hy
  unfold rot2
  ext
  · dsimp only
    rw [← hx, ← hy', Real.cos_add]
    ring
  · dsimp only
    rw [← hx, ← hy', Real.sin_add]
    ring

/-! ### 1. Universal Obstructions & Sharp Exponential Counterexample ($r(\theta) = e^{-c\theta}$) -/

/-- Polar spiral curve `θ ↦ (g θ * cos θ, g θ * sin θ)`. -/
noncomputable def polarSpiral (g : ℝ → ℝ) (θ : ℝ) : Pt :=
  (g θ * Real.cos θ, g θ * Real.sin θ)

/-- **Theorem 4.1 (No Monotone-Radius Inscribed Rectangle on Any Strictly Decreasing Spiral)**:
On ANY polar curve `r = g(θ)` with positive radii `r_k = g(θ_k) > 0`, no inscribed rectangle
of ANY diagonal angle `α` can have strictly monotone vertex radii `r₀ > r₁ > r₂ > r₃`. -/
theorem spiral_no_monotone_radius_rectangle
    (α : ℝ) (g : ℝ → ℝ) (θ : Fin 4 → ℝ)
    (hrect : F_rect α (fun k => polarSpiral g (θ k)) = 0)
    (hpos : ∀ k : Fin 4, 0 ≤ g (θ k))
    (h01 : g (θ 1) < g (θ 0)) (h23 : g (θ 3) < g (θ 2)) : False := by
  have hpara := rect_parallelogram_identity hrect
  have hnorm : ∀ k : Fin 4,
      (polarSpiral g (θ k)).1 ^ 2 + (polarSpiral g (θ k)).2 ^ 2 = (g (θ k)) ^ 2 := by
    intro k
    simp only [polarSpiral]
    have hc := Real.cos_sq_add_sin_sq (θ k)
    linear_combination (g (θ k)) ^ 2 * hc
  simp only [hnorm] at hpara
  have hsq01 : (g (θ 1)) ^ 2 < (g (θ 0)) ^ 2 := by nlinarith [hpos 0, hpos 1]
  have hsq23 : (g (θ 3)) ^ 2 < (g (θ 2)) ^ 2 := by nlinarith [hpos 2, hpos 3]
  linarith

/-- Exponential (equiangular) spiral `Γ_c(θ) = (e^{-cθ} cos θ, e^{-cθ} sin θ)`. -/
noncomputable def expSpiral (c θ : ℝ) : Pt :=
  polarSpiral (fun t => Real.exp (-c * t)) θ

/-- Key elementary inequality for Theorem 4.2: for EVERY `c ≥ 1` and EVERY `Δ > 0`,
`e^{-cΔ} |sin Δ| < 1 - e^{-cΔ} cos Δ`. -/
lemma exp_spiral_angle_cone {c Δ : ℝ} (hc : 1 ≤ c) (hΔ : 0 < Δ) :
    Real.exp (-c * Δ) * |Real.sin Δ| < 1 - Real.exp (-c * Δ) * Real.cos Δ := by
  have hsin : |Real.sin Δ| ≤ Δ := by
    rw [abs_le]
    refine ⟨?_, Real.sin_le (le_of_lt hΔ)⟩
    by_cases hle : Δ ≤ Real.pi
    · linarith [Real.sin_nonneg_of_mem_Icc ⟨le_of_lt hΔ, hle⟩]
    · linarith [Real.neg_one_le_sin Δ, Real.two_le_pi]
  have hcos : Real.cos Δ ≤ 1 := Real.cos_le_one Δ
  have hexp1 : 1 + Δ < Real.exp Δ := by
    linarith [Real.add_one_lt_exp (ne_of_gt hΔ)]
  have hexp_c : Real.exp Δ ≤ Real.exp (c * Δ) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsum_lt : Real.cos Δ + |Real.sin Δ| < Real.exp (c * Δ) := by linarith
  have hpos : 0 < Real.exp (-c * Δ) := Real.exp_pos _
  have hmul : Real.exp (-c * Δ) * (Real.cos Δ + |Real.sin Δ|) <
      Real.exp (-c * Δ) * Real.exp (c * Δ) :=
    mul_lt_mul_of_pos_left hsum_lt hpos
  have hinv : Real.exp (-c * Δ) * Real.exp (c * Δ) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hinv] at hmul
  linarith

/-- **Theorem 4.2 (Unconditional Zero-Rectangle Obstruction on Exponential Spirals for `c ≥ 1`)**:
For EVERY `c ≥ 1`, the exponential spiral `Γ_c(θ) = (e^{-cθ} cos θ, e^{-cθ} sin θ)` contains
**ZERO** non-degenerate inscribed rectangles of **ANY** aspect ratio whatsoever!
More strongly: no four distinct angles `θ₀, θ₁, θ₂, θ₃ ∈ ℝ` can form a rectangle
(`P₀ + P₂ = P₁ + P₃` and `(P₁ - P₀) · (P₃ - P₀) = 0`) on `Γ_c`. -/
theorem exponential_spiral_no_rectangle_of_c_ge_one
    {c : ℝ} (hc : 1 ≤ c) (θ : Fin 4 → ℝ)
    (hinj : Function.Injective θ)
    (hmid : (expSpiral c (θ 0)).1 + (expSpiral c (θ 2)).1 =
              (expSpiral c (θ 1)).1 + (expSpiral c (θ 3)).1 ∧
            (expSpiral c (θ 0)).2 + (expSpiral c (θ 2)).2 =
              (expSpiral c (θ 1)).2 + (expSpiral c (θ 3)).2)
    (horth : ((expSpiral c (θ 1)).1 - (expSpiral c (θ 0)).1) *
             ((expSpiral c (θ 3)).1 - (expSpiral c (θ 0)).1) +
             ((expSpiral c (θ 1)).2 - (expSpiral c (θ 0)).2) *
             ((expSpiral c (θ 3)).2 - (expSpiral c (θ 0)).2) = 0) : False := by
  -- Helper: a rectangle has right angles at ALL 4 vertices! So if `P_a` has `θ_a < θ_b` and
  -- `θ_a < θ_d` for its two adjacent vertices `P_b, P_d`, then `(P_b - P_a) · (P_d - P_a) > 0`!
  have hcorner_pos : ∀ (t0 t1 t3 : ℝ), t0 < t1 → t0 < t3 →
      0 < ((expSpiral c t1).1 - (expSpiral c t0).1) *
          ((expSpiral c t3).1 - (expSpiral c t0).1) +
          ((expSpiral c t1).2 - (expSpiral c t0).2) *
          ((expSpiral c t3).2 - (expSpiral c t0).2) := by
    intro t0 t1 t3 h01 h03
    set Δ1 := t1 - t0; set Δ3 := t3 - t0
    have hΔ1 : 0 < Δ1 := sub_pos.2 h01
    have hΔ3 : 0 < Δ3 := sub_pos.2 h03
    set u_r : ℝ := 1 - Real.exp (-c * Δ1) * Real.cos Δ1
    set u_t : ℝ := -Real.exp (-c * Δ1) * Real.sin Δ1
    set v_r : ℝ := 1 - Real.exp (-c * Δ3) * Real.cos Δ3
    set v_t : ℝ := -Real.exp (-c * Δ3) * Real.sin Δ3
    have hu : |u_t| < u_r := by
      have h := exp_spiral_angle_cone hc hΔ1
      have habs : |u_t| = Real.exp (-c * Δ1) * |Real.sin Δ1| := by
        simp only [u_t, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      rw [habs]; exact h
    have hv : |v_t| < v_r := by
      have h := exp_spiral_angle_cone hc hΔ3
      have habs : |v_t| = Real.exp (-c * Δ3) * |Real.sin Δ3| := by
        simp only [v_t, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      rw [habs]; exact h
    have hu_pos : 0 < u_r := lt_of_le_of_lt (abs_nonneg u_t) hu
    have hv_pos : 0 < v_r := lt_of_le_of_lt (abs_nonneg v_t) hv
    have huv_pos : 0 < u_r * v_r + u_t * v_t := by
      have h1 : |u_t| * |v_t| < u_r * v_r := by nlinarith [abs_nonneg u_t, abs_nonneg v_t]
      have h2 : -(u_t * v_t) ≤ |u_t| * |v_t| := by
        rw [← abs_mul]; exact neg_le_abs (u_t * v_t)
      linarith
    have hrot_eq :
        ((expSpiral c t1).1 - (expSpiral c t0).1) *
        ((expSpiral c t3).1 - (expSpiral c t0).1) +
        ((expSpiral c t1).2 - (expSpiral c t0).2) *
        ((expSpiral c t3).2 - (expSpiral c t0).2) =
        Real.exp (-c * t0) ^ 2 * (u_r * v_r + u_t * v_t) := by
      simp only [expSpiral, polarSpiral, u_r, u_t, v_r, v_t]
      have he1 : Real.exp (-c * t1) = Real.exp (-c * t0) * Real.exp (-c * Δ1) := by
        rw [← Real.exp_add]; congr 1; simp only [Δ1]; ring
      have he3 : Real.exp (-c * t3) = Real.exp (-c * t0) * Real.exp (-c * Δ3) := by
        rw [← Real.exp_add]; congr 1; simp only [Δ3]; ring
      have ht1 : t1 = t0 + Δ1 := by simp only [Δ1]; ring
      have ht3 : t3 = t0 + Δ3 := by simp only [Δ3]; ring
      rw [he1, he3, ht1, ht3, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
      have hcs := Real.cos_sq_add_sin_sq t0
      set e0 := Real.exp (-c * t0)
      set e1 := Real.exp (-c * Δ1); set e3 := Real.exp (-c * Δ3)
      set c0 := Real.cos t0; set s0 := Real.sin t0
      set c1 := Real.cos Δ1; set s1 := Real.sin Δ1
      set c3 := Real.cos Δ3; set s3 := Real.sin Δ3
      linear_combination
        e0 ^ 2 * (e1 * e3 * c1 * c3 + e1 * e3 * s1 * s3 - e1 * c1 - e3 * c3 + 1) * hcs
    rw [hrot_eq]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) huv_pos
  -- Right angles at all 4 vertices follow from parallelogram `P₀ + P₂ = P₁ + P₃` + `horth`:
  set P : Fin 4 → Pt := fun k => expSpiral c (θ k)
  have horth1 : ((P 0).1 - (P 1).1) * ((P 2).1 - (P 1).1) +
                ((P 0).2 - (P 1).2) * ((P 2).2 - (P 1).2) = 0 := by
    have hx : (P 2).1 - (P 1).1 = (P 3).1 - (P 0).1 := by linarith [hmid.1]
    have hy : (P 2).2 - (P 1).2 = (P 3).2 - (P 0).2 := by linarith [hmid.2]
    rw [hx, hy]; linear_combination -horth
  have horth2 : ((P 1).1 - (P 2).1) * ((P 3).1 - (P 2).1) +
                ((P 1).2 - (P 2).2) * ((P 3).2 - (P 2).2) = 0 := by
    have hx1 : (P 1).1 - (P 2).1 = (P 0).1 - (P 3).1 := by linarith [hmid.1]
    have hy1 : (P 1).2 - (P 2).2 = (P 0).2 - (P 3).2 := by linarith [hmid.2]
    have hx3 : (P 3).1 - (P 2).1 = (P 0).1 - (P 1).1 := by linarith [hmid.1]
    have hy3 : (P 3).2 - (P 2).2 = (P 0).2 - (P 1).2 := by linarith [hmid.2]
    rw [hx1, hy1, hx3, hy3]; linear_combination horth
  have horth3 : ((P 2).1 - (P 3).1) * ((P 0).1 - (P 3).1) +
                ((P 2).2 - (P 3).2) * ((P 0).2 - (P 3).2) = 0 := by
    have hx : (P 2).1 - (P 3).1 = (P 1).1 - (P 0).1 := by linarith [hmid.1]
    have hy : (P 2).2 - (P 3).2 = (P 1).2 - (P 0).2 := by linarith [hmid.2]
    rw [hx, hy]; linear_combination -horth
  -- Pick the minimum angle among `{θ 0, θ 1, θ 2, θ 3}` and apply `hcorner_pos`!
  have hne : ∀ i j : Fin 4, i ≠ j → θ i ≠ θ j := fun i j hij h => hij (hinj h)
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ θ Finset.univ_nonempty
  fin_cases k_min
  · have h01 : θ 0 < θ 1 := lt_of_le_of_ne (hk_min 1 (Finset.mem_univ _)) (hne 0 1 (by decide))
    have h03 : θ 0 < θ 3 := lt_of_le_of_ne (hk_min 3 (Finset.mem_univ _)) (hne 0 3 (by decide))
    linarith [hcorner_pos (θ 0) (θ 1) (θ 3) h01 h03]
  · have h10 : θ 1 < θ 0 := lt_of_le_of_ne (hk_min 0 (Finset.mem_univ _)) (hne 1 0 (by decide))
    have h12 : θ 1 < θ 2 := lt_of_le_of_ne (hk_min 2 (Finset.mem_univ _)) (hne 1 2 (by decide))
    linarith [hcorner_pos (θ 1) (θ 0) (θ 2) h10 h12]
  · have h21 : θ 2 < θ 1 := lt_of_le_of_ne (hk_min 1 (Finset.mem_univ _)) (hne 2 1 (by decide))
    have h23 : θ 2 < θ 3 := lt_of_le_of_ne (hk_min 3 (Finset.mem_univ _)) (hne 2 3 (by decide))
    linarith [hcorner_pos (θ 2) (θ 1) (θ 3) h21 h23]
  · have h32 : θ 3 < θ 2 := lt_of_le_of_ne (hk_min 2 (Finset.mem_univ _)) (hne 3 2 (by decide))
    have h30 : θ 3 < θ 0 := lt_of_le_of_ne (hk_min 0 (Finset.mem_univ _)) (hne 3 0 (by decide))
    linarith [hcorner_pos (θ 3) (θ 2) (θ 0) h32 h30]

/-! ### 2. Centered Upper-Half-Plane Rectangle Family & Exponential Scaling Freeze -/

/-- Centered upper-half-plane rectangle `rectQuadPos α 0 d R γ`:
`P₀ = (R cos γ, d + R sin γ)`, `P₁ = (R cos(γ - α), d + R sin(γ - α))`,
`P₂ = (-R cos γ, d - R sin γ)`, `P₃ = (-R cos(γ - α), d - R sin(γ - α))`.
For `0 < R < d`, ALL FOUR vertices lie strictly in `{y > 0}`. -/
noncomputable def spiralRect (α R d γ : ℝ) : Quad :=
  rectQuadPos α 0 d R γ

lemma spiralRect_y_pos {α R d γ : ℝ} (hR : 0 < R) (hRd : R < d) (k : Fin 4) :
    0 < (spiralRect α R d γ k).2 := by
  have h1 : |Real.sin γ| ≤ 1 := Real.abs_sin_le_one γ
  have h2 : |Real.sin (γ - α)| ≤ 1 := Real.abs_sin_le_one (γ - α)
  have hs1 := abs_le.1 h1
  have hs2 := abs_le.1 h2
  fin_cases k
  · change 0 < d + R * Real.sin γ; nlinarith
  · change 0 < d + R * Real.sin (γ - α); nlinarith
  · change 0 < d - R * Real.sin γ; nlinarith
  · change 0 < d - R * Real.sin (γ - α); nlinarith

/-- Relative spiral phase between vertex `k` and vertex `0` for `h : ℝ → ℝ`:
`spiralPhaseDiff α h R d γ k = (h(r_k) - h(r₀)) - (Φ_k - Φ₀)`. -/
noncomputable def spiralPhaseDiff (α : ℝ) (h : ℝ → ℝ) (R d γ : ℝ) (k : Fin 4) : ℝ :=
  (h (ptRad (spiralRect α R d γ k)) - h (ptRad (spiralRect α R d γ 0))) -
    (uhpAngle (spiralRect α R d γ k) - uhpAngle (spiralRect α R d γ 0))

/-- **Theorem 4.3 (Exponential Spiral Scaling Freeze for Arbitrary `c > 0`)**:
For EVERY `c > 0` (even `c = 10⁻¹⁰⁰`), the inverse radial function `h_c(r) = -(1/c) log r`
makes ALL relative spiral phases `spiralPhaseDiff α h_c (λ R) (λ d) γ k` identically
invariant under rescaling `(R, d) ↦ (λ R, λ d)` for every `λ > 0`. -/
theorem exponential_spiral_scaling_freeze
    (α c : ℝ) {R d γ lam : ℝ} (hR : 0 < R) (hRd : R < d) (hlam : 0 < lam) (k : Fin 4) :
    spiralPhaseDiff α (fun r => -(1 / c) * Real.log r) (lam * R) (lam * d) γ k =
      spiralPhaseDiff α (fun r => -(1 / c) * Real.log r) R d γ k := by
  have hscale_pt : ∀ j : Fin 4,
      spiralRect α (lam * R) (lam * d) γ j =
        (lam * (spiralRect α R d γ j).1, lam * (spiralRect α R d γ j).2) := by
    intro j
    fin_cases j
    · change (0 + lam * R * Real.cos γ, lam * d + lam * R * Real.sin γ) =
        (lam * (0 + R * Real.cos γ), lam * (d + R * Real.sin γ)); ext <;> ring
    · change (0 + lam * R * Real.cos (γ - α), lam * d + lam * R * Real.sin (γ - α)) =
        (lam * (0 + R * Real.cos (γ - α)), lam * (d + R * Real.sin (γ - α))); ext <;> ring
    · change (0 - lam * R * Real.cos γ, lam * d - lam * R * Real.sin γ) =
        (lam * (0 - R * Real.cos γ), lam * (d - R * Real.sin γ)); ext <;> ring
    · change (0 - lam * R * Real.cos (γ - α), lam * d - lam * R * Real.sin (γ - α)) =
        (lam * (0 - R * Real.cos (γ - α)), lam * (d - R * Real.sin (γ - α))); ext <;> ring
  have hscale_rad : ∀ j : Fin 4,
      ptRad (spiralRect α (lam * R) (lam * d) γ j) =
        lam * ptRad (spiralRect α R d γ j) := by
    intro j
    rw [hscale_pt j]
    unfold ptRad
    have hsq : (lam * (spiralRect α R d γ j).1) ^ 2 + (lam * (spiralRect α R d γ j).2) ^ 2 =
        lam ^ 2 * ((spiralRect α R d γ j).1 ^ 2 + (spiralRect α R d γ j).2 ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq (le_of_lt hlam)]
  have hscale_ang : ∀ j : Fin 4,
      uhpAngle (spiralRect α (lam * R) (lam * d) γ j) =
        uhpAngle (spiralRect α R d γ j) := by
    intro j
    rw [hscale_pt j]
    unfold uhpAngle
    have hy : (spiralRect α R d γ j).2 ≠ 0 := ne_of_gt (spiralRect_y_pos hR hRd j)
    congr 2
    field_simp [ne_of_gt hlam, hy]
  have hrad_pos : ∀ j : Fin 4, 0 < ptRad (spiralRect α R d γ j) := fun j => by
    have hy := spiralRect_y_pos (α := α) (γ := γ) hR hRd j
    exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy))
  unfold spiralPhaseDiff
  rw [hscale_rad k, hscale_rad 0, hscale_ang k, hscale_ang 0]
  dsimp only
  rw [Real.log_mul (ne_of_gt hlam) (ne_of_gt (hrad_pos k)),
      Real.log_mul (ne_of_gt hlam) (ne_of_gt (hrad_pos 0))]
  ring

/-! ### 3. Subexponential Equivalence, Step 1 Unique Continuous Root, and Pigeonhole Growth -/

/-- Helper characterizing `∀ᶠ r in 𝓝[>] 0, P r` cleanly via `∃ δ > 0, ∀ r, 0 < r → r < δ → P r`. -/
lemma eventually_nhdsGT_zero_iff {P : ℝ → Prop} :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P r) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → P r := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun r hr0 hrδ =>
      h (by simpa [Real.dist_eq, abs_of_pos hr0] using hrδ) hr0⟩
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun r hrδ hr0 => ?_⟩
    have hr0' : 0 < r := hr0
    exact h r hr0' (by simpa [Real.dist_eq, abs_of_pos hr0'] using hrδ)

/-- **Theorem 4.4 (Intrinsic Characterization of Subexponential Polar Spirals)**:
Let `g : ℝ → ℝ` be strictly decreasing and positive on `[θ₀, ∞)` with inverse `h : (0, g θ₀] → [θ₀, ∞)`
(`h (g θ) = θ` and `g (h r) = r`). Then super-logarithmic winding
`∀ λ ∈ (0, 1), Tendsto (fun r => h (λ * r) - h r) (𝓝[>] 0) atTop`
holds **if and only if** the turn-by-turn radial ratio satisfies
`Tendsto (fun θ => g (θ + 2 * π) / g θ) atTop (𝓝 1)`. -/
theorem subexponential_equiv_turn_ratio_one
    {g h : ℝ → ℝ} {θ₀ : ℝ}
    (hg_anti : StrictAntiOn g (Set.Ici θ₀))
    (hg_pos : ∀ θ ≥ θ₀, 0 < g θ)
    (hg_zero : Tendsto g atTop (𝓝 0))
    (hh_anti : StrictAntiOn h (Set.Ioc 0 (g θ₀)))
    (h_hg : ∀ θ ≥ θ₀, h (g θ) = θ)
    (h_gh : ∀ r ∈ Set.Ioc 0 (g θ₀), g (h r) = r)
    (hh_ge : ∀ r ∈ Set.Ioc 0 (g θ₀), θ₀ ≤ h r) :
    (∀ lam ∈ Set.Ioo (0 : ℝ) 1, Tendsto (fun r => h (lam * r) - h r) (𝓝[>] 0) atTop) ↔
    Tendsto (fun θ => g (θ + 2 * Real.pi) / g θ) atTop (𝓝 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  constructor
  · intro hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    set lam : ℝ := max (1 / 2 : ℝ) (1 - ε / 2)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlam_lt1 : lam < 1 := max_lt (by norm_num) (by linarith)
    have hlim := hsub lam ⟨hlam_pos, hlam_lt1⟩
    have hev := (tendsto_atTop.1 hlim) (2 * Real.pi + 1)
    rw [eventually_nhdsGT_zero_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hg_zero) (min δ (g θ₀))
      (lt_min hδ (hg_pos θ₀ (le_refl _)))
    refine ⟨max θ₀ M, fun θ hθ => ?_⟩
    have hθ0 : θ₀ ≤ θ := (le_max_left _ _).trans hθ
    have hθM : M ≤ θ := (le_max_right _ _).trans hθ
    have hgθ_pos : 0 < g θ := hg_pos θ hθ0
    have hdist_g : g θ < min δ (g θ₀) := by
      have := hM θ hθM
      simpa [Real.dist_eq, abs_of_pos hgθ_pos] using this
    have hgθ_lt_δ : g θ < δ := lt_of_lt_of_le hdist_g (min_le_left _ _)
    have hgθ_le : g θ ≤ g θ₀ := le_of_lt (lt_of_lt_of_le hdist_g (min_le_right _ _))
    have hdiff := hδ_prop (g θ) hgθ_pos hgθ_lt_δ
    have hlam_g_mem : lam * g θ ∈ Set.Ioc 0 (g θ₀) :=
      ⟨mul_pos hlam_pos hgθ_pos, (mul_le_of_le_one_left (le_of_lt hgθ_pos) (le_of_lt hlam_lt1)).trans hgθ_le⟩
    rw [h_hg θ hθ0] at hdiff
    have hlt_h : θ + 2 * Real.pi < h (lam * g θ) := by linarith
    have hgt_g : lam * g θ < g (θ + 2 * Real.pi) := by
      have h1 := hg_anti (by linarith : θ₀ ≤ θ + 2 * Real.pi) (hh_ge _ hlam_g_mem) hlt_h
      rwa [h_gh _ hlam_g_mem] at h1
    have hle_g : g (θ + 2 * Real.pi) < g θ :=
      hg_anti (Set.mem_Ici.2 hθ0) (Set.mem_Ici.2 (by linarith)) (by linarith)
    have hrat_gt : lam < g (θ + 2 * Real.pi) / g θ := (lt_div_iff₀ hgθ_pos).2 hgt_g
    have hrat_lt : g (θ + 2 * Real.pi) / g θ < 1 := (div_lt_one hgθ_pos).2 hle_g
    rw [Real.dist_eq, abs_lt]
    have hlam_ge : 1 - ε / 2 ≤ lam := le_max_right _ _
    constructor <;> linarith
  · intro hrat lam ⟨hlam_pos, hlam_lt1⟩
    rw [tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 / (2 * Real.pi) + 1)
    have hN_pos : 0 < N := by
      have h0 : (0 : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt (add_nonneg (div_nonneg (le_max_right B 0) (le_of_lt h2pi)) (by norm_num)) hN
      exact Nat.cast_pos.1 h0
    have hBN : B ≤ (N : ℝ) * (2 * Real.pi) := by
      have h1 : max B 0 / (2 * Real.pi) < (N : ℝ) := by linarith
      have h2 := (div_lt_iff₀ h2pi).1 h1
      linarith [le_max_left B 0]
    set δ_step : ℝ := (1 - lam) / (2 * (N : ℝ))
    have hδ_pos : 0 < δ_step := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
      positivity
    have hδ_lt1 : δ_step < 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have : 1 - lam < 2 * (N : ℝ) := by linarith
      exact (div_lt_one (by linarith)).2 this
    have hpow_gt : lam < (1 - δ_step) ^ N := by
      have hbern : 1 - (N : ℝ) * δ_step ≤ (1 - δ_step) ^ N := by
        have h1 := one_add_mul_le_pow (a := -δ_step) (by linarith : (-2 : ℝ) ≤ -δ_step) N
        rw [show (1 : ℝ) + -δ_step = 1 - δ_step by ring] at h1
        linarith
      have hNδ : (N : ℝ) * δ_step = (1 - lam) / 2 := by
        simp only [δ_step]
        have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 hN_pos)
        field_simp [hNne]
      linarith
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hrat) δ_step hδ_pos
    set θ₁ : ℝ := max θ₀ M
    have hθ₁_ge : θ₀ ≤ θ₁ := le_max_left _ _
    have hg1_pos : 0 < g θ₁ := hg_pos θ₁ hθ₁_ge
    rw [eventually_nhdsGT_zero_iff]
    refine ⟨g θ₁, hg1_pos, fun r hr_pos hr_lt => ?_⟩
    have hr_mem : r ∈ Set.Ioc 0 (g θ₀) :=
      ⟨hr_pos, (le_of_lt hr_lt).trans (hg_anti.antitoneOn (Set.mem_Ici.2 (le_refl θ₀)) (Set.mem_Ici.2 hθ₁_ge) hθ₁_ge)⟩
    have hθ_gt : θ₁ < h r := by
      by_contra hle
      have hle' : h r ≤ θ₁ := le_of_not_gt hle
      have := hg_anti.antitoneOn (hh_ge r hr_mem) hθ₁_ge hle'
      rw [h_gh r hr_mem] at this
      linarith
    have hθ_ge0 : θ₀ ≤ h r := hθ₁_ge.trans (le_of_lt hθ_gt)
    have hiter : ∀ k : ℕ, (1 - δ_step) ^ k * r ≤ g (h r + (k : ℝ) * (2 * Real.pi)) := by
      intro k
      induction k with
      | zero => simp [h_gh r hr_mem]
      | succ k ih =>
        have hk_geM : M ≤ h r + (k : ℝ) * (2 * Real.pi) := by
          have : M ≤ θ₁ := le_max_right _ _
          have : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := by positivity
          linarith
        have hk_ge0 : θ₀ ≤ h r + (k : ℝ) * (2 * Real.pi) := by
          have : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := by positivity
          linarith
        have hstep := hM (h r + (k : ℝ) * (2 * Real.pi)) hk_geM
        rw [Real.dist_eq, abs_lt] at hstep
        have hgk_pos : 0 < g (h r + (k : ℝ) * (2 * Real.pi)) := hg_pos _ hk_ge0
        have hmul_step : (1 - δ_step) * g (h r + (k : ℝ) * (2 * Real.pi)) ≤
            g (h r + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi) :=
          (le_div_iff₀ hgk_pos).1 (by linarith)
        have harg : h r + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            h r + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
        rw [harg, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans hmul_step
    have hlam_lt_g : lam * r < g (h r + (N : ℝ) * (2 * Real.pi)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow_gt hr_pos) (hiter N)
    have hlam_mem : lam * r ∈ Set.Ioc 0 (g θ₀) :=
      ⟨mul_pos hlam_pos hr_pos, (mul_le_of_le_one_left (le_of_lt hr_pos) (le_of_lt hlam_lt1)).trans hr_mem.2⟩
    have hN2pi_nn : 0 ≤ (N : ℝ) * (2 * Real.pi) := by positivity
    have hgN_mem : g (h r + (N : ℝ) * (2 * Real.pi)) ∈ Set.Ioc 0 (g θ₀) :=
      ⟨hg_pos _ (by linarith),
       hg_anti.antitoneOn (Set.mem_Ici.2 (le_refl θ₀)) (Set.mem_Ici.2 (by linarith)) (by linarith)⟩
    have hh_gt := hh_anti hlam_mem hgN_mem hlam_lt_g
    rw [h_hg _ (by linarith)] at hh_gt
    linarith

/-- Helper: exact radii of `P₀` and `P₂` in `spiralRect α R d γ`:
`r₀² = d² + R² + 2 d R sin γ`, `r₂² = d² + R² - 2 d R sin γ`. -/
lemma spiralRect_rad02_sq (α R d γ : ℝ) :
    (spiralRect α R d γ 0).1 ^ 2 + (spiralRect α R d γ 0).2 ^ 2 =
      d ^ 2 + R ^ 2 + 2 * d * R * Real.sin γ ∧
    (spiralRect α R d γ 2).1 ^ 2 + (spiralRect α R d γ 2).2 ^ 2 =
      d ^ 2 + R ^ 2 - 2 * d * R * Real.sin γ := by
  have hc := Real.cos_sq_add_sin_sq γ
  constructor
  · change (0 + R * Real.cos γ) ^ 2 + (d + R * Real.sin γ) ^ 2 = _
    linear_combination R ^ 2 * hc
  · change (0 - R * Real.cos γ) ^ 2 + (d - R * Real.sin γ) ^ 2 = _
    linear_combination R ^ 2 * hc

/-- Exact cosine of the angle difference `Φ₂ - Φ₀` on `[0, π/2]`:
`cos (Φ₂ - Φ₀) = (d² - R²) / (r₂ * r₀)` — strictly increasing in `γ ∈ [0, π/2]`,
so `Φ₂ - Φ₀` is **strictly decreasing** in `γ ∈ [0, π/2]` with zero derivatives! -/
lemma spiralRect_angleDiff02_strictAnti
    {α R d : ℝ} (hR : 0 < R) (hRd : R < d) :
    StrictAntiOn (fun γ => uhpAngle (spiralRect α R d γ 2) - uhpAngle (spiralRect α R d γ 0))
      (Set.Icc 0 (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hin : ∀ γ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      uhpAngle (spiralRect α R d γ 2) - uhpAngle (spiralRect α R d γ 0) ∈ Set.Icc 0 Real.pi := by
    intro γ hγ
    have hcos_nn : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hγ.1], hγ.2⟩
    have hy0 : 0 < (spiralRect α R d γ 0).2 := spiralRect_y_pos hR hRd 0
    have hy2 : 0 < (spiralRect α R d γ 2).2 := spiralRect_y_pos hR hRd 2
    have hx0 : (spiralRect α R d γ 0).1 = R * Real.cos γ := by
      change 0 + R * Real.cos γ = _; ring
    have hx2 : (spiralRect α R d γ 2).1 = -(R * Real.cos γ) := by
      change 0 - R * Real.cos γ = _; ring
    have heq : uhpAngle (spiralRect α R d γ 2) - uhpAngle (spiralRect α R d γ 0) =
        Real.arctan (R * Real.cos γ / (spiralRect α R d γ 2).2) +
        Real.arctan (R * Real.cos γ / (spiralRect α R d γ 0).2) := by
      unfold uhpAngle
      rw [hx0, hx2, neg_div, Real.arctan_neg]
      ring
    rw [heq]
    have ha2 : 0 ≤ Real.arctan (R * Real.cos γ / (spiralRect α R d γ 2).2) :=
      Real.arctan_nonneg.2 (div_nonneg (mul_nonneg (le_of_lt hR) hcos_nn) (le_of_lt hy2))
    have ha0 : 0 ≤ Real.arctan (R * Real.cos γ / (spiralRect α R d γ 0).2) :=
      Real.arctan_nonneg.2 (div_nonneg (mul_nonneg (le_of_lt hR) hcos_nn) (le_of_lt hy0))
    have hb2 := Real.arctan_lt_pi_div_two (R * Real.cos γ / (spiralRect α R d γ 2).2)
    have hb0 := Real.arctan_lt_pi_div_two (R * Real.cos γ / (spiralRect α R d γ 0).2)
    exact ⟨by linarith, by linarith⟩
  have hcos_eq : ∀ γ,
      Real.cos (uhpAngle (spiralRect α R d γ 2) - uhpAngle (spiralRect α R d γ 0)) =
        (d ^ 2 - R ^ 2) / Real.sqrt ((d ^ 2 + R ^ 2) ^ 2 - 4 * d ^ 2 * R ^ 2 * Real.sin γ ^ 2) := by
    intro γ
    have hy0 := spiralRect_y_pos (α := α) (γ := γ) hR hRd 0
    have hy2 := spiralRect_y_pos (α := α) (γ := γ) hR hRd 2
    obtain ⟨hx0, hy0'⟩ := uhpAngle_polar_eq hy0
    obtain ⟨hx2, hy2'⟩ := uhpAngle_polar_eq hy2
    have hr0_pos : 0 < ptRad (spiralRect α R d γ 0) :=
      Real.sqrt_pos.2 (by positivity)
    have hr2_pos : 0 < ptRad (spiralRect α R d γ 2) :=
      Real.sqrt_pos.2 (by positivity)
    have hdot : (spiralRect α R d γ 2).1 * (spiralRect α R d γ 0).1 +
                (spiralRect α R d γ 2).2 * (spiralRect α R d γ 0).2 = d ^ 2 - R ^ 2 := by
      change (0 - R * Real.cos γ) * (0 + R * Real.cos γ) +
             (d - R * Real.sin γ) * (d + R * Real.sin γ) = d ^ 2 - R ^ 2
      linear_combination -(R ^ 2) * Real.cos_sq_add_sin_sq γ
    have hprod_rad : ptRad (spiralRect α R d γ 2) * ptRad (spiralRect α R d γ 0) =
        Real.sqrt ((d ^ 2 + R ^ 2) ^ 2 - 4 * d ^ 2 * R ^ 2 * Real.sin γ ^ 2) := by
      unfold ptRad
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      obtain ⟨hs0, hs2⟩ := spiralRect_rad02_sq α R d γ
      rw [hs0, hs2]
      ring
    rw [← hprod_rad, ← hdot, Real.cos_sub]
    have hmul : ptRad (spiralRect α R d γ 2) * ptRad (spiralRect α R d γ 0) *
        (Real.cos (uhpAngle (spiralRect α R d γ 2)) * Real.cos (uhpAngle (spiralRect α R d γ 0)) +
         Real.sin (uhpAngle (spiralRect α R d γ 2)) * Real.sin (uhpAngle (spiralRect α R d γ 0))) =
        (spiralRect α R d γ 2).1 * (spiralRect α R d γ 0).1 +
        (spiralRect α R d γ 2).2 * (spiralRect α R d γ 0).2 := by
      rw [← hx0, ← hy0', ← hx2, ← hy2']; ring
    exact eq_div_of_mul_eq (ne_of_gt (mul_pos hr2_pos hr0_pos)) (by linarith)
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hsin_lt : Real.sin γ₁ < Real.sin γ₂ :=
    Real.strictMonoOn_sin ⟨by linarith [hγ₁.1], hγ₁.2⟩ ⟨by linarith [hγ₂.1], hγ₂.2⟩ hlt
  have hsin1_nn : 0 ≤ Real.sin γ₁ := Real.sin_nonneg_of_mem_Icc ⟨hγ₁.1, by linarith [hγ₁.2]⟩
  have hsin_sq_lt : Real.sin γ₁ ^ 2 < Real.sin γ₂ ^ 2 := by nlinarith
  have hden2_pos : 0 < (d ^ 2 + R ^ 2) ^ 2 - 4 * d ^ 2 * R ^ 2 * Real.sin γ₂ ^ 2 := by
    have hle1 : Real.sin γ₂ ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one γ₂, Real.neg_one_le_sin γ₂]
    have hdiff : 0 < (d ^ 2 - R ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    nlinarith [sq_nonneg (d * R)]
  have hden_lt : Real.sqrt ((d ^ 2 + R ^ 2) ^ 2 - 4 * d ^ 2 * R ^ 2 * Real.sin γ₂ ^ 2) <
      Real.sqrt ((d ^ 2 + R ^ 2) ^ 2 - 4 * d ^ 2 * R ^ 2 * Real.sin γ₁ ^ 2) :=
    Real.sqrt_lt_sqrt (le_of_lt hden2_pos) (by nlinarith [sq_pos_of_pos (mul_pos (by linarith : 0 < d) hR)])
  have hcos_lt :
      Real.cos (uhpAngle (spiralRect α R d γ₁ 2) - uhpAngle (spiralRect α R d γ₁ 0)) <
      Real.cos (uhpAngle (spiralRect α R d γ₂ 2) - uhpAngle (spiralRect α R d γ₂ 0)) := by
    rw [hcos_eq γ₁, hcos_eq γ₂]
    exact div_lt_div_of_pos_left (by nlinarith) (Real.sqrt_pos.2 hden2_pos) hden_lt
  by_contra hge
  have hge' := le_of_not_gt hge
  rcases lt_or_eq_of_le hge' with hgt | heq
  · exact not_lt_of_gt hcos_lt (Real.strictAntiOn_cos (hin γ₁ hγ₁) (hin γ₂ hγ₂) hgt)
  · dsimp only at heq; rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt

/-- **Theorem 4.5 (Unconditional Step 1: Unique Continuous Root `γ*(R, d) ∈ (0, π/2)`)**:
For **EVERY** continuous strictly decreasing function `h` on `(0, r_max)` (ZERO differentiability,
ZERO convexity!) and ANY diagonal angle `α`:
1. For every `(R, d)` with `0 < R < d` and `d + R < r_max`, `γ ↦ F₂(R, d, γ) := spiralPhaseDiff α h R d γ 2`
   is strictly increasing on `[0, π/2]` with `F₂(R, d, 0) < 0 < F₂(R, d, π/2)`.
2. Therefore there exists a UNIQUE root `γ*(R, d) ∈ (0, π/2)` solving `F₂(R, d, γ*(R, d)) = 0`.
3. Moreover, `(R, d) ↦ γ*(R, d)` is jointly continuous on `{(R, d) : 0 < R < d ∧ d + R < r_max}`! -/
theorem spiral_step1_unique_continuous_gamma
    (α r_max : ℝ) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ioo 0 r_max))
    (hh_anti : StrictAntiOn h (Set.Ioo 0 r_max)) :
    let Ω : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 + p.1 < r_max}
    ∃ γ_star : ℝ × ℝ → ℝ,
      (∀ p ∈ Ω, γ_star p ∈ Set.Ioo 0 (Real.pi / 2) ∧
        spiralPhaseDiff α h p.1 p.2 (γ_star p) 2 = 0 ∧
        (∀ γ ∈ Set.Icc 0 (Real.pi / 2), spiralPhaseDiff α h p.1 p.2 γ 2 = 0 → γ = γ_star p)) ∧
      ContinuousOn γ_star Ω := by
  intro Ω
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_mem : ∀ p ∈ Ω, ∀ γ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ptRad (spiralRect α p.1 p.2 γ 0) ∈ Set.Ioo 0 r_max ∧
      ptRad (spiralRect α p.1 p.2 γ 2) ∈ Set.Ioo 0 r_max := by
    intro ⟨R, d⟩ ⟨hR, hRd, hsum⟩ γ hγ
    obtain ⟨hs0, hs2⟩ := spiralRect_rad02_sq α R d γ
    have hsin_le : Real.sin γ ≤ 1 := Real.sin_le_one γ
    have hsin_nn : 0 ≤ Real.sin γ := Real.sin_nonneg_of_mem_Icc ⟨hγ.1, by linarith [hγ.2]⟩
    have hd_pos : 0 < d := lt_trans hR hRd
    have h2dR_pos : 0 < 2 * d * R := by positivity
    constructor
    · refine ⟨Real.sqrt_pos.2 (by rw [hs0]; nlinarith), ?_⟩
      unfold ptRad; rw [hs0]
      calc Real.sqrt (d ^ 2 + R ^ 2 + 2 * d * R * Real.sin γ)
          ≤ Real.sqrt ((d + R) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = d + R := Real.sqrt_sq (by linarith)
        _ < r_max := hsum
    · refine ⟨Real.sqrt_pos.2 (by rw [hs2]; nlinarith [sq_pos_of_pos (sub_pos.2 hRd)]), ?_⟩
      unfold ptRad; rw [hs2]
      calc Real.sqrt (d ^ 2 + R ^ 2 - 2 * d * R * Real.sin γ)
          ≤ Real.sqrt ((d + R) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = d + R := Real.sqrt_sq (by linarith)
        _ < r_max := hsum
  have hF1_cont_gamma : ∀ p ∈ Ω,
      ContinuousOn (fun γ => spiralPhaseDiff α h p.1 p.2 γ 2) (Set.Icc 0 (Real.pi / 2)) := by
    intro ⟨R, d⟩ hp
    unfold spiralPhaseDiff
    have hcos_c : ContinuousOn (fun γ : ℝ => R * Real.cos γ) (Set.Icc 0 (Real.pi / 2)) :=
      continuousOn_const.mul Real.continuous_cos.continuousOn
    have hsin_c : ContinuousOn (fun γ : ℝ => R * Real.sin γ) (Set.Icc 0 (Real.pi / 2)) :=
      continuousOn_const.mul Real.continuous_sin.continuousOn
    have hrad0_c : ContinuousOn (fun γ => ptRad (spiralRect α R d γ 0)) (Set.Icc 0 (Real.pi / 2)) := by
      have : (fun γ => ptRad (spiralRect α R d γ 0)) =
          fun γ => Real.sqrt ((0 + R * Real.cos γ) ^ 2 + (d + R * Real.sin γ) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.add hcos_c).pow 2).add ((continuousOn_const.add hsin_c).pow 2)).sqrt
    have hrad2_c : ContinuousOn (fun γ => ptRad (spiralRect α R d γ 2)) (Set.Icc 0 (Real.pi / 2)) := by
      have : (fun γ => ptRad (spiralRect α R d γ 2)) =
          fun γ => Real.sqrt ((0 - R * Real.cos γ) ^ 2 + (d - R * Real.sin γ) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.sub hcos_c).pow 2).add ((continuousOn_const.sub hsin_c).pow 2)).sqrt
    have hang0_c : ContinuousOn (fun γ => uhpAngle (spiralRect α R d γ 0)) (Set.Icc 0 (Real.pi / 2)) := by
      have : (fun γ => uhpAngle (spiralRect α R d γ 0)) =
          fun γ => Real.pi / 2 - Real.arctan ((0 + R * Real.cos γ) / (d + R * Real.sin γ)) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.add hcos_c).div (continuousOn_const.add hsin_c)
        (fun γ _ => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ) hp.1 hp.2.1 0))
    have hang2_c : ContinuousOn (fun γ => uhpAngle (spiralRect α R d γ 2)) (Set.Icc 0 (Real.pi / 2)) := by
      have : (fun γ => uhpAngle (spiralRect α R d γ 2)) =
          fun γ => Real.pi / 2 - Real.arctan ((0 - R * Real.cos γ) / (d - R * Real.sin γ)) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.sub hcos_c).div (continuousOn_const.sub hsin_c)
        (fun γ _ => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ) hp.1 hp.2.1 2))
    exact ((hh_cont.comp hrad2_c (fun γ hγ => (hrad_mem _ hp γ hγ).2)).sub
           (hh_cont.comp hrad0_c (fun γ hγ => (hrad_mem _ hp γ hγ).1))).sub
          (hang2_c.sub hang0_c)
  have hF1_cont_p : ∀ γ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ContinuousOn (fun p : ℝ × ℝ => spiralPhaseDiff α h p.1 p.2 γ 2) Ω := by
    intro γ hγ
    unfold spiralPhaseDiff
    have hf1 : ContinuousOn (fun p : ℝ × ℝ => p.1) Ω := continuous_fst.continuousOn
    have hf2 : ContinuousOn (fun p : ℝ × ℝ => p.2) Ω := continuous_snd.continuousOn
    have hpc : ContinuousOn (fun p : ℝ × ℝ => p.1 * Real.cos γ) Ω := hf1.mul continuousOn_const
    have hps : ContinuousOn (fun p : ℝ × ℝ => p.1 * Real.sin γ) Ω := hf1.mul continuousOn_const
    have hrad0_c : ContinuousOn (fun p : ℝ × ℝ => ptRad (spiralRect α p.1 p.2 γ 0)) Ω := by
      have : (fun p : ℝ × ℝ => ptRad (spiralRect α p.1 p.2 γ 0)) =
          fun p => Real.sqrt ((0 + p.1 * Real.cos γ) ^ 2 + (p.2 + p.1 * Real.sin γ) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.add hpc).pow 2).add ((hf2.add hps).pow 2)).sqrt
    have hrad2_c : ContinuousOn (fun p : ℝ × ℝ => ptRad (spiralRect α p.1 p.2 γ 2)) Ω := by
      have : (fun p : ℝ × ℝ => ptRad (spiralRect α p.1 p.2 γ 2)) =
          fun p => Real.sqrt ((0 - p.1 * Real.cos γ) ^ 2 + (p.2 - p.1 * Real.sin γ) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.sub hpc).pow 2).add ((hf2.sub hps).pow 2)).sqrt
    have hang0_c : ContinuousOn (fun p : ℝ × ℝ => uhpAngle (spiralRect α p.1 p.2 γ 0)) Ω := by
      have : (fun p : ℝ × ℝ => uhpAngle (spiralRect α p.1 p.2 γ 0)) =
          fun p => Real.pi / 2 - Real.arctan ((0 + p.1 * Real.cos γ) / (p.2 + p.1 * Real.sin γ)) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.add hpc).div (hf2.add hps)
        (fun p hp => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ) hp.1 hp.2.1 0))
    have hang2_c : ContinuousOn (fun p : ℝ × ℝ => uhpAngle (spiralRect α p.1 p.2 γ 2)) Ω := by
      have : (fun p : ℝ × ℝ => uhpAngle (spiralRect α p.1 p.2 γ 2)) =
          fun p => Real.pi / 2 - Real.arctan ((0 - p.1 * Real.cos γ) / (p.2 - p.1 * Real.sin γ)) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.sub hpc).div (hf2.sub hps)
        (fun p hp => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ) hp.1 hp.2.1 2))
    exact ((hh_cont.comp hrad2_c (fun p hp => (hrad_mem p hp γ hγ).2)).sub
           (hh_cont.comp hrad0_c (fun p hp => (hrad_mem p hp γ hγ).1))).sub
          (hang2_c.sub hang0_c)
  -- Strict monotonicity of `γ ↦ F₁(p.1, p.2, γ)` on `[0, π/2]`!
  have hF1_mono : ∀ p ∈ Ω,
      StrictMonoOn (fun γ => spiralPhaseDiff α h p.1 p.2 γ 2) (Set.Icc 0 (Real.pi / 2)) := by
    intro ⟨R, d⟩ hp γ₁ hγ₁ γ₂ hγ₂ hlt
    have hR_pos : 0 < R := hp.1
    have hd_pos : 0 < d := lt_trans hR_pos hp.2.1
    have h2dR : 0 < 2 * d * R := by positivity
    have hsin_lt : Real.sin γ₁ < Real.sin γ₂ :=
      Real.strictMonoOn_sin ⟨by linarith [hγ₁.1], hγ₁.2⟩ ⟨by linarith [hγ₂.1], hγ₂.2⟩ hlt
    have hr0_lt : ptRad (spiralRect α R d γ₁ 0) < ptRad (spiralRect α R d γ₂ 0) := by
      unfold ptRad
      obtain ⟨hs1, _⟩ := spiralRect_rad02_sq α R d γ₁
      obtain ⟨hs2, _⟩ := spiralRect_rad02_sq α R d γ₂
      rw [hs1, hs2]
      exact Real.sqrt_lt_sqrt (by nlinarith [Real.sin_nonneg_of_mem_Icc ⟨hγ₁.1, by linarith [hγ₁.2]⟩])
        (by nlinarith)
    have hr2_lt : ptRad (spiralRect α R d γ₂ 2) < ptRad (spiralRect α R d γ₁ 2) := by
      unfold ptRad
      obtain ⟨_, hs1⟩ := spiralRect_rad02_sq α R d γ₁
      obtain ⟨_, hs2⟩ := spiralRect_rad02_sq α R d γ₂
      rw [hs1, hs2]
      exact Real.sqrt_lt_sqrt
        (by nlinarith [Real.sin_le_one γ₂, sq_pos_of_pos (sub_pos.2 hp.2.1)])
        (by nlinarith)
    have hh0 : h (ptRad (spiralRect α R d γ₂ 0)) < h (ptRad (spiralRect α R d γ₁ 0)) :=
      hh_anti (hrad_mem _ hp γ₁ hγ₁).1 (hrad_mem _ hp γ₂ hγ₂).1 hr0_lt
    have hh2 : h (ptRad (spiralRect α R d γ₁ 2)) < h (ptRad (spiralRect α R d γ₂ 2)) :=
      hh_anti (hrad_mem _ hp γ₂ hγ₂).2 (hrad_mem _ hp γ₁ hγ₁).2 hr2_lt
    have hang : uhpAngle (spiralRect α R d γ₂ 2) - uhpAngle (spiralRect α R d γ₂ 0) <
        uhpAngle (spiralRect α R d γ₁ 2) - uhpAngle (spiralRect α R d γ₁ 0) :=
      spiralRect_angleDiff02_strictAnti hp.1 hp.2.1 hγ₁ hγ₂ hlt
    unfold spiralPhaseDiff
    linarith
  -- Endpoint signs `F₁(R, d, 0) < 0 < F₁(R, d, π/2)`!
  have hF1_zero : ∀ p ∈ Ω, spiralPhaseDiff α h p.1 p.2 0 2 < 0 := by
    intro ⟨R, d⟩ ⟨hR, hRd, _⟩
    unfold spiralPhaseDiff
    have hr_eq : ptRad (spiralRect α R d 0 2) = ptRad (spiralRect α R d 0 0) := by
      unfold ptRad
      obtain ⟨hs0, hs2⟩ := spiralRect_rad02_sq α R d 0
      rw [hs0, hs2, Real.sin_zero]; ring_nf
    rw [hr_eq, sub_self, zero_sub]
    have hang_pos : 0 < uhpAngle (spiralRect α R d 0 2) - uhpAngle (spiralRect α R d 0 0) := by
      unfold uhpAngle
      have h0 : (spiralRect α R d 0 0).1 / (spiralRect α R d 0 0).2 = R / d := by
        change (0 + R * Real.cos 0) / (d + R * Real.sin 0) = R / d
        simp
      have h2 : (spiralRect α R d 0 2).1 / (spiralRect α R d 0 2).2 = -(R / d) := by
        change (0 - R * Real.cos 0) / (d - R * Real.sin 0) = -(R / d)
        simp [neg_div]
      rw [h0, h2, Real.arctan_neg]
      have hpos : 0 < Real.arctan (R / d) := Real.arctan_pos.2 (div_pos hR (by linarith))
      linarith
    linarith
  have hF1_pi2 : ∀ p ∈ Ω, 0 < spiralPhaseDiff α h p.1 p.2 (Real.pi / 2) 2 := by
    intro ⟨R, d⟩ hp
    unfold spiralPhaseDiff
    have hang_eq : uhpAngle (spiralRect α R d (Real.pi / 2) 2) =
        uhpAngle (spiralRect α R d (Real.pi / 2) 0) := by
      unfold uhpAngle
      have h0 : (spiralRect α R d (Real.pi / 2) 0).1 = 0 := by
        change 0 + R * Real.cos (Real.pi / 2) = 0; simp
      have h2 : (spiralRect α R d (Real.pi / 2) 2).1 = 0 := by
        change 0 - R * Real.cos (Real.pi / 2) = 0; simp
      rw [h0, h2, zero_div, zero_div]
    rw [hang_eq, sub_self, sub_zero]
    have hr_lt : ptRad (spiralRect α R d (Real.pi / 2) 2) <
        ptRad (spiralRect α R d (Real.pi / 2) 0) := by
      unfold ptRad
      obtain ⟨hs0, hs2⟩ := spiralRect_rad02_sq α R d (Real.pi / 2)
      rw [hs0, hs2, Real.sin_pi_div_two]
      exact Real.sqrt_lt_sqrt (by nlinarith [sq_pos_of_pos (sub_pos.2 hp.2.1)])
        (by nlinarith [hp.1, hp.2.1])
    have hh := hh_anti (hrad_mem _ hp (Real.pi / 2) ⟨by positivity, le_refl _⟩).2
      (hrad_mem _ hp (Real.pi / 2) ⟨by positivity, le_refl _⟩).1 hr_lt
    linarith
  -- Existence & uniqueness via 1D IVT!
  have hex : ∀ p ∈ Ω, ∃ γ ∈ Set.Ioo 0 (Real.pi / 2), spiralPhaseDiff α h p.1 p.2 γ 2 = 0 := by
    intro p hp
    have h0_mem : (0 : ℝ) ∈ Set.Icc (spiralPhaseDiff α h p.1 p.2 0 2)
        (spiralPhaseDiff α h p.1 p.2 (Real.pi / 2) 2) :=
      ⟨le_of_lt (hF1_zero p hp), le_of_lt (hF1_pi2 p hp)⟩
    obtain ⟨γ, hγ_icc, hγ_eq⟩ := intermediate_value_Icc (le_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))
      (hF1_cont_gamma p hp) h0_mem
    refine ⟨γ, ⟨?_, ?_⟩, hγ_eq⟩
    · exact lt_of_le_of_ne hγ_icc.1 (fun h => by rw [← h] at hγ_eq; linarith [hF1_zero p hp])
    · exact lt_of_le_of_ne hγ_icc.2 (fun h => by rw [h] at hγ_eq; linarith [hF1_pi2 p hp])
  -- Choose `γ_star` via Classical.choose and prove continuity via 8-line monotonicity bracketing!
  classical
  let γ_star : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Ω then (hex p hp).choose else 0
  have hγ_spec : ∀ p ∈ Ω, γ_star p ∈ Set.Ioo 0 (Real.pi / 2) ∧
      spiralPhaseDiff α h p.1 p.2 (γ_star p) 2 = 0 := by
    intro p hp
    simp only [γ_star, hp, ↓reduceDIte]
    exact (hex p hp).choose_spec
  have hγ_uniq : ∀ p ∈ Ω, ∀ γ ∈ Set.Icc 0 (Real.pi / 2),
      spiralPhaseDiff α h p.1 p.2 γ 2 = 0 → γ = γ_star p := by
    intro p hp γ hγ hval
    have hspec := hγ_spec p hp
    have hstar_icc : γ_star p ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_of_lt hspec.1.1, le_of_lt hspec.1.2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hF1_mono p hp hγ hstar_icc hlt; linarith [hspec.2]
    · have := hF1_mono p hp hstar_icc hγ hgt; linarith [hspec.2]
  refine ⟨γ_star, fun p hp => ⟨(hγ_spec p hp).1, (hγ_spec p hp).2, hγ_uniq p hp⟩, ?_⟩
  -- Prove `ContinuousOn γ_star Ω` at each `p₀ ∈ Ω`!
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t₀ := γ_star p₀
  have ht₀ := hγ_spec p₀ hp₀
  set t_lo := max (0 : ℝ) (t₀ - ε / 2)
  set t_hi := min (Real.pi / 2) (t₀ + ε / 2)
  have ht_lo_lt : t_lo < t₀ := max_lt ht₀.1.1 (by linarith)
  have ht_hi_gt : t₀ < t_hi := lt_min ht₀.1.2 (by linarith)
  have ht_lo_icc : t_lo ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨le_max_left _ _, le_of_lt (ht_lo_lt.trans ht₀.1.2)⟩
  have ht_hi_icc : t_hi ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨le_of_lt (ht₀.1.1.trans ht_hi_gt), min_le_left _ _⟩
  have hlo_neg : spiralPhaseDiff α h p₀.1 p₀.2 t_lo 2 < 0 := by
    rw [← ht₀.2]
    exact hF1_mono p₀ hp₀ ht_lo_icc ⟨le_of_lt ht₀.1.1, le_of_lt ht₀.1.2⟩ ht_lo_lt
  have hhi_pos : 0 < spiralPhaseDiff α h p₀.1 p₀.2 t_hi 2 := by
    rw [← ht₀.2]
    exact hF1_mono p₀ hp₀ ⟨le_of_lt ht₀.1.1, le_of_lt ht₀.1.2⟩ ht_hi_icc ht_hi_gt
  have hclo := Metric.continuousWithinAt_iff.1 (hF1_cont_p t_lo ht_lo_icc p₀ hp₀)
    (-spiralPhaseDiff α h p₀.1 p₀.2 t_lo 2) (by linarith)
  have hchi := Metric.continuousWithinAt_iff.1 (hF1_cont_p t_hi ht_hi_icc p₀ hp₀)
    (spiralPhaseDiff α h p₀.1 p₀.2 t_hi 2) hhi_pos
  obtain ⟨δ₁, hδ₁, h1⟩ := hclo
  obtain ⟨δ₂, hδ₂, h2⟩ := hchi
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist => ?_⟩
  have hneg_p : spiralPhaseDiff α h p.1 p.2 t_lo 2 < 0 := by
    have hd := h1 hp (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hpos_p : 0 < spiralPhaseDiff α h p.1 p.2 t_hi 2 := by
    have hd := h2 hp (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd; linarith
  have hp_spec := hγ_spec p hp
  have hp_icc : γ_star p ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_of_lt hp_spec.1.1, le_of_lt hp_spec.1.2⟩
  have hgt_lo : t_lo < γ_star p := by
    by_contra hle
    have hle' := le_of_not_gt hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · linarith [hF1_mono p hp hp_icc ht_lo_icc hlt, hp_spec.2]
    · rw [heq] at hp_spec; linarith [hp_spec.2]
  have hlt_hi : γ_star p < t_hi := by
    by_contra hge
    have hge' := le_of_not_gt hge
    rcases lt_or_eq_of_le hge' with hlt | heq
    · linarith [hF1_mono p hp ht_hi_icc hp_icc hlt, hp_spec.2]
    · rw [← heq] at hp_spec; linarith [hp_spec.2]
  rw [Real.dist_eq, abs_lt]
  have hlo_ge : t₀ - ε / 2 ≤ t_lo := le_max_right _ _
  have hhi_le : t_hi ≤ t₀ + ε / 2 := min_le_right _ _
  constructor <;> linarith

/-- **Theorem 4.6 (Generalized $N$-Step Telescoping Pigeonhole Theorem for Subexponential Spirals)**:
Let `H : ℝ → ℝ` be ANY continuous strictly decreasing function on `(0, s_max)` (ZERO differentiability,
ZERO convexity — even Cantor-singular!) such that
`∀ λ ∈ (0, 1), Tendsto (fun s => H (λ * s) - H s) (𝓝[>] 0) atTop`.
Then for EVERY integer `N ≥ 2`, EVERY `C > 0`, and EVERY `s_cap ∈ (0, s_max)`, there exist
`s₀ ∈ (0, s_cap)` and `Δ ∈ (0, s₀)` such that `s₀ + Δ < s_max`,
`H (s₀ - Δ) - H s₀ = C`, AND `H s₀ - H (s₀ + Δ) ≥ (1 - 1 / N) * C`! -/
theorem subexponential_pigeonhole_outer_phase_growth
    {s_max : ℝ} {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Set.Ioo 0 s_max))
    (hH_anti : StrictAntiOn H (Set.Ioo 0 s_max))
    (hH_sub : ∀ lam : ℝ, 0 < lam → lam < 1 →
      Tendsto (fun s => H (lam * s) - H s) (𝓝[>] 0) atTop)
    {N : ℕ} (hN : 2 ≤ N)
    {C s_cap : ℝ} (hC : 0 < C) (hs_cap : 0 < s_cap) (hs_cap_lt : s_cap < s_max) :
    ∃ s₀ Δ : ℝ, 0 < s₀ ∧ s₀ < s_cap ∧ 0 < Δ ∧ Δ < s₀ ∧ s₀ + Δ < s_max ∧
      H (s₀ - Δ) - H s₀ = C ∧ (1 - 1 / (N : ℝ)) * C ≤ H s₀ - H (s₀ + Δ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hstep_pos : 0 < C / (N : ℝ) := div_pos hC hN_pos
  have hstep_le : C / (N : ℝ) ≤ C := div_le_self (le_of_lt hC) (by linarith)
  have hH_top : Tendsto H (𝓝[>] 0) atTop := by
    have hev := (tendsto_atTop.1 (hH_sub (1 / 2) (by norm_num) (by norm_num))) 1
    rw [eventually_nhdsGT_zero_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set r₀ : ℝ := min (δ / 2) (s_cap / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hr₀_lt : r₀ < s_max := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hstep : ∀ k : ℕ, H r₀ + (k : ℝ) ≤ H (r₀ / (2 : ℝ) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_pos : 0 < r₀ / (2 : ℝ) ^ k := by positivity
        have hk_lt_δ : r₀ / (2 : ℝ) ^ k < δ := by
          have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hle : r₀ / (2 : ℝ) ^ k ≤ r₀ := div_le_self (le_of_lt hr₀_pos) hpow1
          linarith [min_le_left (δ / 2) (s_cap / 2)]
        have h1 := hδ_prop (r₀ / (2 : ℝ) ^ k) hk_pos hk_lt_δ
        have heq : r₀ / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (r₀ / (2 : ℝ) ^ k) := by
          rw [pow_succ]; ring
        rw [heq]; push_cast; linarith
    rw [tendsto_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt (B - H r₀ + 1)
    rw [eventually_nhdsGT_zero_iff]
    refine ⟨r₀ / (2 : ℝ) ^ K, by positivity, fun s hs_pos hs_lt => ?_⟩
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hrK_lt : r₀ / (2 : ℝ) ^ K < s_max :=
      lt_of_le_of_lt (div_le_self (le_of_lt hr₀_pos) hpow1) hr₀_lt
    have hgt := hH_anti ⟨hs_pos, hs_lt.trans hrK_lt⟩ ⟨by positivity, hrK_lt⟩ hs_lt
    linarith [hstep K]
  have hnext : ∀ s ∈ Set.Ioo (0 : ℝ) s_cap,
      ∃ s' ∈ Set.Ioo (0 : ℝ) s, H s' = H s + C / (N : ℝ) := by
    intro s hs
    have hev := (tendsto_atTop.1 hH_top) (H s + C)
    rw [eventually_nhdsGT_zero_iff] at hev
    obtain ⟨δ, hδ, hδ_prop⟩ := hev
    set a : ℝ := min (s / 2) (δ / 2)
    have ha_pos : 0 < a := lt_min (by linarith [hs.1]) (by linarith)
    have ha_lt_s : a < s := lt_of_le_of_lt (min_le_left _ _) (by linarith [hs.1])
    have ha_lt_δ : a < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hHa : H s + C ≤ H a := hδ_prop a ha_pos ha_lt_δ
    have hcont_sub : ContinuousOn H (Set.Icc a s) :=
      hH_cont.mono (fun x hx => ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 (hs.2.trans hs_cap_lt)⟩)
    have hmem_val : H s + C / (N : ℝ) ∈ Set.Icc (H s) (H a) := ⟨by linarith, by linarith⟩
    obtain ⟨s', hs'_icc, hs'_eq⟩ := intermediate_value_Icc' (le_of_lt ha_lt_s) hcont_sub hmem_val
    refine ⟨s', ⟨lt_of_lt_of_le ha_pos hs'_icc.1,
      lt_of_le_of_ne hs'_icc.2 (fun h => by rw [h] at hs'_eq; linarith)⟩, hs'_eq⟩
  classical
  let step : {s : ℝ // s ∈ Set.Ioo (0 : ℝ) s_cap} → {s : ℝ // s ∈ Set.Ioo (0 : ℝ) s_cap} :=
    fun x =>
      let s' := (hnext x.1 x.2).choose
      let hs' := (hnext x.1 x.2).choose_spec
      ⟨s', ⟨hs'.1.1, hs'.1.2.trans x.2.2⟩⟩
  let seq : ℕ → {s : ℝ // s ∈ Set.Ioo (0 : ℝ) s_cap} :=
    fun n => Nat.rec ⟨s_cap / 2, ⟨by linarith, by linarith⟩⟩ (fun _ prev => step prev) n
  let t : ℕ → ℝ := fun n => (seq n).1
  have ht_mem : ∀ n, t n ∈ Set.Ioo (0 : ℝ) s_cap := fun n => (seq n).2
  have ht_dec : ∀ n, t (n + 1) < t n := fun n => ((hnext (seq n).1 (seq n).2).choose_spec).1.2
  have ht_H : ∀ n, H (t (n + 1)) = H (t n) + C / (N : ℝ) :=
    fun n => ((hnext (seq n).1 (seq n).2).choose_spec).2
  have ht_H_n : ∀ n : ℕ, H (t n) = H (t 0) + (n : ℝ) * (C / (N : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ht_H n, ih]; push_cast; ring
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt ht_dec
  have ht_zero : Tendsto t atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := min (ε / 2) (s_cap / 2)
    have hu_pos : 0 < u := lt_min (by linarith) (by linarith)
    have hu_lt : u < s_max := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt ((H u - H (t 0)) / (C / (N : ℝ)) + 1)
    refine ⟨M, fun n hn => ?_⟩
    have hH_gt : H u < H (t n) := by
      have h1 : (H u - H (t 0)) / (C / (N : ℝ)) < (n : ℝ) := by
        have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 := (div_lt_iff₀ hstep_pos).1 h1
      rw [ht_H_n n]; linarith
    have ht_lt_u : t n < u := by
      by_contra hge
      have hge' := le_of_not_gt hge
      rcases lt_or_eq_of_le hge' with hlt | heq
      · exact not_lt_of_gt hH_gt (hH_anti ⟨hu_pos, hu_lt⟩ ⟨(ht_mem n).1, (ht_mem n).2.trans hs_cap_lt⟩ hlt)
      · rw [← heq] at hH_gt; exact lt_irrefl _ hH_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_mem n).1]
    linarith [min_le_left (ε / 2) (s_cap / 2)]
  set lamN : ℝ := ((N : ℝ) - 1) / (N : ℝ)
  have hlamN_pos : 0 < lamN := div_pos (by linarith) hN_pos
  have hlamN_lt : lamN < 1 := (div_lt_one hN_pos).2 (by linarith)
  have hevC := (tendsto_atTop.1 (hH_sub lamN hlamN_pos hlamN_lt)) (2 * C)
  rw [eventually_nhdsGT_zero_iff] at hevC
  obtain ⟨δC, hδC, hδC_prop⟩ := hevC
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 ht_zero) δC hδC
  have hex_m : ∃ m ≥ K, t m - t (m + (N - 1)) ≤ t (m + (N - 1)) - t (m + (2 * N - 1)) := by
    by_contra hnone
    have hnone' : ∀ m ≥ K, t (m + (N - 1)) - t (m + (2 * N - 1)) < t m - t (m + (N - 1)) := by
      intro m hm
      exact lt_of_not_ge (fun h => hnone ⟨m, hm, h⟩)
    have htelescope : ∀ (p M L : ℕ),
        ∑ i ∈ Finset.range L, (t (M + i) - t (M + i + p)) =
          ∑ j ∈ Finset.range p, t (M + j) - ∑ j ∈ Finset.range p, t (M + L + j) := by
      intro p M L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih]
        have hshift : ∑ j ∈ Finset.range p, t (M + (L + 1) + j) -
            ∑ j ∈ Finset.range p, t (M + L + j) = t (M + L + p) - t (M + L) := by
          have h1 : ∑ j ∈ Finset.range (p + 1), t (M + L + j) =
              t (M + L) + ∑ j ∈ Finset.range p, t (M + (L + 1) + j) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun j _ =>
              congrArg t (show M + L + (j + 1) = M + (L + 1) + j by omega)
          have h2 : ∑ j ∈ Finset.range (p + 1), t (M + L + j) =
              ∑ j ∈ Finset.range p, t (M + L + j) + t (M + L + p) :=
            Finset.sum_range_succ _ _
          linarith
        linarith
    have hsum_step : ∀ L : ℕ, 1 ≤ L →
        ∑ j ∈ Finset.range N, t (K + (N - 1) + j) -
          ∑ j ∈ Finset.range N, t (K + (N - 1) + L + j) <
        ∑ j ∈ Finset.range (N - 1), t (K + j) -
          ∑ j ∈ Finset.range (N - 1), t (K + L + j) := by
      intro L hL
      rw [← htelescope N (K + (N - 1)) L, ← htelescope (N - 1) K L]
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) fun i _ => ?_
      have hi := hnone' (K + i) (by omega)
      have h1 : K + (N - 1) + i = (K + i) + (N - 1) := by omega
      have h2 : (K + i) + (N - 1) + N = (K + i) + (2 * N - 1) := by omega
      rw [h1, h2]
      exact hi
    have hN_le : (N : ℝ) * t (K + (2 * N - 2)) ≤ ((N : ℝ) - 1) * t K := by
      by_contra hgt
      have hgt' := lt_of_not_ge hgt
      set gap : ℝ := (N : ℝ) * t (K + (2 * N - 2)) - ((N : ℝ) - 1) * t K
      have hgap_pos : 0 < gap := by linarith
      obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.1 ht_zero) (gap / ((N : ℝ) + 1)) (by positivity)
      set L := max L0 1
      have hL1 : 1 ≤ L := le_max_right _ _
      have hstep_L := hsum_step L hL1
      have hLHS_ge : (N : ℝ) * t (K + (2 * N - 2)) ≤
          ∑ j ∈ Finset.range N, t (K + (N - 1) + j) := by
        calc (N : ℝ) * t (K + (2 * N - 2))
            = ∑ _j ∈ Finset.range N, t (K + (2 * N - 2)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range N, t (K + (N - 1) + j) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hj' : j < N := Finset.mem_range.1 hj
                exact ht_anti.antitone (by omega)
      have hRHS_le : ∑ j ∈ Finset.range (N - 1), t (K + j) ≤ ((N : ℝ) - 1) * t K := by
        calc ∑ j ∈ Finset.range (N - 1), t (K + j)
            ≤ ∑ _j ∈ Finset.range (N - 1), t K := by
                refine Finset.sum_le_sum fun j _ => ht_anti.antitone (by omega)
          _ = ((N - 1 : ℕ) : ℝ) * t K := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ((N : ℝ) - 1) * t K := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
      have htail1_lt : ∑ j ∈ Finset.range N, t (K + (N - 1) + L + j) < gap := by
        have hsum_le : ∑ j ∈ Finset.range N, t (K + (N - 1) + L + j) ≤
            (N : ℝ) * (gap / ((N : ℝ) + 1)) := by
          calc ∑ j ∈ Finset.range N, t (K + (N - 1) + L + j)
              ≤ ∑ _j ∈ Finset.range N, (gap / ((N : ℝ) + 1)) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hgeL0 : L0 ≤ K + (N - 1) + L + j := le_trans (le_max_left L0 1) (by omega)
                  have hd := hL0 (K + (N - 1) + L + j) hgeL0
                  rw [Real.dist_eq, sub_zero, abs_of_pos (ht_mem _).1] at hd
                  exact le_of_lt hd
            _ = (N : ℝ) * (gap / ((N : ℝ) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
        have hlt_gap : (N : ℝ) * (gap / ((N : ℝ) + 1)) < gap := by
          have h1 : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
          have h2 : (N : ℝ) * (gap / ((N : ℝ) + 1)) = ((N : ℝ) / ((N : ℝ) + 1)) * gap := by ring
          rw [h2]; nlinarith
        linarith
      have htail2_nonneg : 0 ≤ ∑ j ∈ Finset.range (N - 1), t (K + L + j) :=
        Finset.sum_nonneg fun j _ => le_of_lt (ht_mem _).1
      linarith
    have ht_le_lam : t (K + (2 * N - 2)) ≤ lamN * t K := by
      have h1 : t (K + (2 * N - 2)) ≤ (((N : ℝ) - 1) * t K) / (N : ℝ) :=
        (le_div_iff₀ hN_pos).2 (by linarith)
      have h2 : (((N : ℝ) - 1) * t K) / (N : ℝ) = lamN * t K := by simp only [lamN]; ring
      linarith
    have htK_lt : t K < δC := by
      have := hK K (le_refl K)
      simpa [Real.dist_eq, abs_of_pos (ht_mem K).1] using this
    have hC2 : 2 * C ≤ H (lamN * t K) - H (t K) := hδC_prop (t K) (ht_mem K).1 htK_lt
    have hlam_mem : lamN * t K ∈ Set.Ioo (0 : ℝ) s_max := by
      refine ⟨mul_pos hlamN_pos (ht_mem K).1, ?_⟩
      have : lamN * t K < 1 * t K := mul_lt_mul_of_pos_right hlamN_lt (ht_mem K).1
      linarith [(ht_mem K).2, hs_cap_lt]
    have hH_le : H (lamN * t K) ≤ H (t (K + (2 * N - 2))) :=
      hH_anti.antitoneOn ⟨(ht_mem (K + (2 * N - 2))).1, (ht_mem (K + (2 * N - 2))).2.trans hs_cap_lt⟩
        hlam_mem ht_le_lam
    have hH_diff : H (t (K + (2 * N - 2))) - H (t K) < 2 * C := by
      rw [ht_H_n (K + (2 * N - 2)), ht_H_n K]
      have hcast : ((K + (2 * N - 2) : ℕ) : ℝ) - (K : ℝ) = 2 * (N : ℝ) - 2 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ 2 * N)]
        push_cast; ring
      have hmul : (((K + (2 * N - 2) : ℕ) : ℝ) - (K : ℝ)) * (C / (N : ℝ)) =
          2 * C - 2 * (C / (N : ℝ)) := by
        rw [hcast]
        field_simp [ne_of_gt hN_pos]
      linarith
    linarith
  obtain ⟨m, _, hm⟩ := hex_m
  set s₀ := t (m + (N - 1))
  set Δ := t (m + (N - 1)) - t (m + (2 * N - 1))
  have hs0_lt_half : s₀ ≤ s_cap / 2 := by
    have hle : t (m + (N - 1)) < t 0 := ht_anti (by omega : 0 < m + (N - 1))
    have ht0 : t 0 = s_cap / 2 := rfl
    linarith
  have hΔ_pos : 0 < Δ := sub_pos.2 (ht_anti (by omega : m + (N - 1) < m + (2 * N - 1)))
  have hΔ_lt_s0 : Δ < s₀ := by simp only [Δ, s₀]; linarith [(ht_mem (m + (2 * N - 1))).1]
  have hsum_lt_max : s₀ + Δ < s_max := by linarith [hs0_lt_half, hs_cap_lt]
  refine ⟨s₀, Δ, (ht_mem (m + (N - 1))).1, (ht_mem (m + (N - 1))).2, hΔ_pos, hΔ_lt_s0,
    hsum_lt_max, ?_, ?_⟩
  · have hsub : s₀ - Δ = t (m + (2 * N - 1)) := by simp only [s₀, Δ]; ring
    rw [hsub, ht_H_n (m + (2 * N - 1)), ht_H_n (m + (N - 1))]
    have hcast : ((m + (2 * N - 1) : ℕ) : ℝ) - ((m + (N - 1) : ℕ) : ℝ) = (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * N),
        Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast; ring
    have hmul : (((m + (2 * N - 1) : ℕ) : ℝ) - ((m + (N - 1) : ℕ) : ℝ)) * (C / (N : ℝ)) = C := by
      rw [hcast]
      field_simp [ne_of_gt hN_pos]
    linarith
  · have hge_tm : t m ≤ s₀ + Δ := by simp only [s₀, Δ]; linarith
    have hH_le : H (s₀ + Δ) ≤ H (t m) :=
      hH_anti.antitoneOn ⟨(ht_mem m).1, (ht_mem m).2.trans hs_cap_lt⟩
        ⟨by linarith [(ht_mem (m + (N - 1))).1, hΔ_pos], hsum_lt_max⟩ hge_tm
    have hH1 : H s₀ - H (t m) = (1 - 1 / (N : ℝ)) * C := by
      simp only [s₀]
      rw [ht_H_n (m + (N - 1)), ht_H_n m]
      have hcast : ((m + (N - 1) : ℕ) : ℝ) - (m : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast; ring
      have hmul : (((m + (N - 1) : ℕ) : ℝ) - (m : ℝ)) * (C / (N : ℝ)) =
          (1 - 1 / (N : ℝ)) * C := by
        rw [hcast]
        field_simp [ne_of_gt hN_pos]
      linarith
    linarith

/-- **Theorem 4.7 (3-Variable Nested-IVT Master Theorem for Unwarped Polar Spirals)**:
Let `g : ℝ → ℝ` be a polar spiral with inverse `h` on `(0, r_max)` (`g (h r) = r` and `h r ≥ θ₀`),
and let `α ∈ ℝ` be ANY rectangle diagonal angle.
Suppose there is a continuous curve `t ↦ (R t, d t)` on `[a, b]` (`a ≤ b`) inside
`{(R, d) : 0 < R < d ∧ d + R < r_max}` together with a continuous angle function `γ : [a, b] → ℝ`
and integers `M_in, M_out : ℤ` such that:
1. `∀ t ∈ [a, b], spiralPhaseDiff α h (R t) (d t) (γ t) 2 = 0` (Step 1: `F₂ = 0`, `P₂` synced with `P₀`),
2. `∀ t ∈ [a, b], spiralPhaseDiff α h (R t) (d t) (γ t) 1 = 2 * π * M_in` (Step 2: `F₁ = 2π M_in`, `P₁` synced),
3. `spiralPhaseDiff α h (R a) (d a) (γ a) 3 ≤ 2 * π * M_out` and
   `2 * π * M_out ≤ spiralPhaseDiff α h (R b) (d b) (γ b) 3` (Step 3: `F₃` brackets `2π M_out`).
Then by 1D `intermediate_value_Icc`, there exist circumcenter `(cx, cy)`, strictly positive
circumradius `R_star > 0`, and orientation `a_star` such that the exact non-degenerate rectangle
`Q* = rectQuadPos α cx cy R_star a_star` satisfies:
- `F_rect α Q* = 0` (exact rectangle of diagonal angle `α` and circumradius `R_star > 0`),
- `Function.Injective Q*` whenever `α ∈ (0, π)` (all 4 vertices pairwise distinct), AND
- `∀ k : Fin 4, ∃ θ_k ≥ θ₀, Q* k = polarSpiral g θ_k` (all 4 vertices lie on the unwarped spiral)! -/
theorem nested_IVT_inscribed_rectangle_on_spiral
    (α r_max θ₀ : ℝ) {g h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ioo 0 r_max))
    (h_gh : ∀ r ∈ Set.Ioo 0 r_max, g (h r) = r)
    (hh_ge : ∀ r ∈ Set.Ioo 0 r_max, θ₀ ≤ h r)
    {a b : ℝ} (hab : a ≤ b)
    (R d γ : ℝ → ℝ)
    (hR_cont : ContinuousOn R (Set.Icc a b))
    (hd_cont : ContinuousOn d (Set.Icc a b))
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hdom : ∀ t ∈ Set.Icc a b, 0 < R t ∧ R t < d t ∧ d t + R t < r_max)
    (M_in M_out : ℤ)
    (hStep1 : ∀ t ∈ Set.Icc a b, spiralPhaseDiff α h (R t) (d t) (γ t) 2 = 0)
    (hStep2 : ∀ t ∈ Set.Icc a b,
      spiralPhaseDiff α h (R t) (d t) (γ t) 1 = 2 * Real.pi * (M_in : ℝ))
    (hStep3_lo : spiralPhaseDiff α h (R a) (d a) (γ a) 3 ≤ 2 * Real.pi * (M_out : ℝ))
    (hStep3_hi : 2 * Real.pi * (M_out : ℝ) ≤ spiralPhaseDiff α h (R b) (d b) (γ b) 3) :
    ∃ cx cy R_star a_star : ℝ,
      0 < R_star ∧
      F_rect α (rectQuadPos α cx cy R_star a_star) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α cx cy R_star a_star)) ∧
      (∀ k : Fin 4, ∃ θ_k : ℝ, θ₀ ≤ θ_k ∧
        rectQuadPos α cx cy R_star a_star k = polarSpiral g θ_k) := by
  have hrad_in : ∀ t ∈ Set.Icc a b, ∀ k : Fin 4,
      ptRad (spiralRect α (R t) (d t) (γ t) k) ∈ Set.Ioo 0 r_max := by
    intro t ht k
    obtain ⟨hRt, hRdt, hsum⟩ := hdom t ht
    have hdt : 0 < d t := lt_trans hRt hRdt
    have h2dR : 0 < 2 * d t * R t := by positivity
    have hy := spiralRect_y_pos (α := α) (γ := γ t) hRt hRdt k
    refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
    have hsq_le : (spiralRect α (R t) (d t) (γ t) k).1 ^ 2 +
                  (spiralRect α (R t) (d t) (γ t) k).2 ^ 2 ≤ (d t + R t) ^ 2 := by
      fin_cases k
      · change (0 + R t * Real.cos (γ t)) ^ 2 + (d t + R t * Real.sin (γ t)) ^ 2 ≤ _
        have h1 : (0 + R t * Real.cos (γ t)) ^ 2 + (d t + R t * Real.sin (γ t)) ^ 2 =
            d t ^ 2 + R t ^ 2 + 2 * d t * R t * Real.sin (γ t) := by
          linear_combination (R t) ^ 2 * Real.cos_sq_add_sin_sq (γ t)
        rw [h1]; nlinarith [Real.sin_le_one (γ t)]
      · change (0 + R t * Real.cos (γ t - α)) ^ 2 + (d t + R t * Real.sin (γ t - α)) ^ 2 ≤ _
        have h1 : (0 + R t * Real.cos (γ t - α)) ^ 2 + (d t + R t * Real.sin (γ t - α)) ^ 2 =
            d t ^ 2 + R t ^ 2 + 2 * d t * R t * Real.sin (γ t - α) := by
          linear_combination (R t) ^ 2 * Real.cos_sq_add_sin_sq (γ t - α)
        rw [h1]; nlinarith [Real.sin_le_one (γ t - α)]
      · change (0 - R t * Real.cos (γ t)) ^ 2 + (d t - R t * Real.sin (γ t)) ^ 2 ≤ _
        have h1 : (0 - R t * Real.cos (γ t)) ^ 2 + (d t - R t * Real.sin (γ t)) ^ 2 =
            d t ^ 2 + R t ^ 2 - 2 * d t * R t * Real.sin (γ t) := by
          linear_combination (R t) ^ 2 * Real.cos_sq_add_sin_sq (γ t)
        rw [h1]; nlinarith [Real.neg_one_le_sin (γ t)]
      · change (0 - R t * Real.cos (γ t - α)) ^ 2 + (d t - R t * Real.sin (γ t - α)) ^ 2 ≤ _
        have h1 : (0 - R t * Real.cos (γ t - α)) ^ 2 + (d t - R t * Real.sin (γ t - α)) ^ 2 =
            d t ^ 2 + R t ^ 2 - 2 * d t * R t * Real.sin (γ t - α) := by
          linear_combination (R t) ^ 2 * Real.cos_sq_add_sin_sq (γ t - α)
        rw [h1]; nlinarith [Real.neg_one_le_sin (γ t - α)]
    calc ptRad (spiralRect α (R t) (d t) (γ t) k)
        ≤ Real.sqrt ((d t + R t) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = d t + R t := Real.sqrt_sq (by linarith)
      _ < r_max := hsum
  have hF3_cont : ContinuousOn (fun t => spiralPhaseDiff α h (R t) (d t) (γ t) 3) (Set.Icc a b) := by
    unfold spiralPhaseDiff
    have hc0 : ContinuousOn (fun t => R t * Real.cos (γ t)) (Set.Icc a b) :=
      hR_cont.mul (Real.continuous_cos.comp_continuousOn hγ_cont)
    have hs0 : ContinuousOn (fun t => R t * Real.sin (γ t)) (Set.Icc a b) :=
      hR_cont.mul (Real.continuous_sin.comp_continuousOn hγ_cont)
    have hγa : ContinuousOn (fun t => γ t - α) (Set.Icc a b) := hγ_cont.sub continuousOn_const
    have hc3 : ContinuousOn (fun t => R t * Real.cos (γ t - α)) (Set.Icc a b) :=
      hR_cont.mul (Real.continuous_cos.comp_continuousOn hγa)
    have hs3 : ContinuousOn (fun t => R t * Real.sin (γ t - α)) (Set.Icc a b) :=
      hR_cont.mul (Real.continuous_sin.comp_continuousOn hγa)
    have hrad0_c : ContinuousOn (fun t => ptRad (spiralRect α (R t) (d t) (γ t) 0)) (Set.Icc a b) := by
      have : (fun t => ptRad (spiralRect α (R t) (d t) (γ t) 0)) =
          fun t => Real.sqrt ((0 + R t * Real.cos (γ t)) ^ 2 + (d t + R t * Real.sin (γ t)) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.add hc0).pow 2).add ((hd_cont.add hs0).pow 2)).sqrt
    have hrad3_c : ContinuousOn (fun t => ptRad (spiralRect α (R t) (d t) (γ t) 3)) (Set.Icc a b) := by
      have : (fun t => ptRad (spiralRect α (R t) (d t) (γ t) 3)) =
          fun t => Real.sqrt ((0 - R t * Real.cos (γ t - α)) ^ 2 + (d t - R t * Real.sin (γ t - α)) ^ 2) := rfl
      rw [this]
      exact (((continuousOn_const.sub hc3).pow 2).add ((hd_cont.sub hs3).pow 2)).sqrt
    have hang0_c : ContinuousOn (fun t => uhpAngle (spiralRect α (R t) (d t) (γ t) 0)) (Set.Icc a b) := by
      have : (fun t => uhpAngle (spiralRect α (R t) (d t) (γ t) 0)) =
          fun t => Real.pi / 2 - Real.arctan ((0 + R t * Real.cos (γ t)) / (d t + R t * Real.sin (γ t))) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.add hc0).div (hd_cont.add hs0)
        (fun t ht => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ t) (hdom t ht).1 (hdom t ht).2.1 0))
    have hang3_c : ContinuousOn (fun t => uhpAngle (spiralRect α (R t) (d t) (γ t) 3)) (Set.Icc a b) := by
      have : (fun t => uhpAngle (spiralRect α (R t) (d t) (γ t) 3)) =
          fun t => Real.pi / 2 - Real.arctan ((0 - R t * Real.cos (γ t - α)) / (d t - R t * Real.sin (γ t - α))) := rfl
      rw [this]
      refine ContinuousOn.sub continuousOn_const (Real.continuous_arctan.comp_continuousOn ?_)
      exact (continuousOn_const.sub hc3).div (hd_cont.sub hs3)
        (fun t ht => ne_of_gt (spiralRect_y_pos (α := α) (γ := γ t) (hdom t ht).1 (hdom t ht).2.1 3))
    exact ((hh_cont.comp hrad3_c (fun t ht => hrad_in t ht 3)).sub
           (hh_cont.comp hrad0_c (fun t ht => hrad_in t ht 0))).sub
          (hang3_c.sub hang0_c)
  -- Apply 1D IVT to hit `2 * π * M_out`!
  obtain ⟨t_star, ht_star, hStep3⟩ := intermediate_value_Icc hab hF3_cont ⟨hStep3_lo, hStep3_hi⟩
  -- Rotate the rectangle `P := spiralRect α (R t*) (d t*) (γ t*)` by `Δφ := h(r₀) - Φ₀`!
  set P : Quad := spiralRect α (R t_star) (d t_star) (γ t_star)
  set Δφ : ℝ := h (ptRad (P 0)) - uhpAngle (P 0)
  have hR_pos : 0 < R t_star := (hdom t_star ht_star).1
  have hrot_eq :
      (fun k => rot2 Δφ (P k)) =
        rectQuadPos α (rot2 Δφ (0, d t_star)).1 (rot2 Δφ (0, d t_star)).2 (R t_star) (γ t_star + Δφ) :=
    rot2_rectQuadPos Δφ α 0 (d t_star) (R t_star) (γ t_star)
  refine ⟨(rot2 Δφ (0, d t_star)).1, (rot2 Δφ (0, d t_star)).2, R t_star, γ t_star + Δφ,
    hR_pos, F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hR_pos hα0 hαpi, ?_⟩
  intro k
  have hmem_k := hrad_in t_star ht_star k
  refine ⟨h (ptRad (P k)), hh_ge _ hmem_k, ?_⟩
  have hy_k := spiralRect_y_pos (α := α) (γ := γ t_star) hR_pos (hdom t_star ht_star).2.1 k
  have hpt_eq : rectQuadPos α (rot2 Δφ (0, d t_star)).1 (rot2 Δφ (0, d t_star)).2
      (R t_star) (γ t_star + Δφ) k = rot2 Δφ (P k) :=
    (congrFun hrot_eq k).symm
  rw [hpt_eq, rot2_uhp_polar hy_k Δφ]
  unfold polarSpiral
  rw [h_gh _ hmem_k]
  have hphase : ∃ m : ℤ, h (ptRad (P k)) = uhpAngle (P k) + Δφ + (m : ℝ) * (2 * Real.pi) := by
    fin_cases k
    · refine ⟨0, ?_⟩
      change h (ptRad (P 0)) = uhpAngle (P 0) + Δφ + ((0 : ℤ) : ℝ) * (2 * Real.pi)
      simp only [Δφ, Int.cast_zero, zero_mul, add_zero]; ring
    · refine ⟨M_in, ?_⟩
      change h (ptRad (P 1)) = uhpAngle (P 1) + Δφ + (M_in : ℝ) * (2 * Real.pi)
      have h1 := hStep2 t_star ht_star
      unfold spiralPhaseDiff at h1
      simp only [P, Δφ] at h1 ⊢; linarith
    · refine ⟨0, ?_⟩
      change h (ptRad (P 2)) = uhpAngle (P 2) + Δφ + ((0 : ℤ) : ℝ) * (2 * Real.pi)
      have h2 := hStep1 t_star ht_star
      unfold spiralPhaseDiff at h2
      simp only [P, Δφ, Int.cast_zero, zero_mul, add_zero] at h2 ⊢; linarith
    · refine ⟨M_out, ?_⟩
      change h (ptRad (P 3)) = uhpAngle (P 3) + Δφ + (M_out : ℝ) * (2 * Real.pi)
      unfold spiralPhaseDiff at hStep3
      simp only [P, Δφ] at hStep3 ⊢; linarith
  obtain ⟨m, hm⟩ := hphase
  rw [hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The logarithmic mirror-pair ratio `q(δ) = ln(1 + δ) / (-ln(1 - δ))` governing the outer/inner
phase ratio for arbitrary-aspect-ratio rectangles on subexponential spirals with non-increasing
logarithmic slope `r |h'(r)|`. -/
noncomputable def logRatio (δ : ℝ) : ℝ :=
  Real.log (1 + δ) / (-Real.log (1 - δ))

/-- **Analytic Engine of Arbitrary-Aspect-Ratio Subexponential Spirals**:
On `(0, 1)`, `q(δ) = ln(1 + δ) / (-ln(1 - δ))` satisfies `0 < q(δ) < 1` and is strictly
decreasing (`StrictAntiOn logRatio (Set.Ioo 0 1)`). -/
theorem log_ratio_strictAntiOn_lt_one :
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, 0 < logRatio δ ∧ logRatio δ < 1) ∧
    StrictAntiOn logRatio (Set.Ioo (0 : ℝ) 1) := by
  have hbounds : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, 0 < logRatio δ ∧ logRatio δ < 1 := by
    intro δ ⟨hδ0, hδ1⟩
    have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
    have hden_pos : 0 < -Real.log (1 - δ) := by linarith
    refine ⟨div_pos hlog_pos hden_pos, ?_⟩
    rw [logRatio, div_lt_one hden_pos]
    have hprod : (1 + δ) * (1 - δ) = 1 - δ ^ 2 := by ring
    have hsum : Real.log (1 + δ) + Real.log (1 - δ) = Real.log (1 - δ ^ 2) := by
      rw [← Real.log_mul (by linarith) (by linarith), hprod]
    have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
    have hsq_lt1 : δ ^ 2 < 1 := by nlinarith
    have hlog_sq : Real.log (1 - δ ^ 2) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  -- Helper numerator `f(δ) = -(1 - δ) ln(1 - δ) - (1 + δ) ln(1 + δ)` has `f(0) = 0` and `f' < 0`:
  let f : ℝ → ℝ := fun δ => -(1 - δ) * Real.log (1 - δ) - (1 + δ) * Real.log (1 + δ)
  have hf_deriv : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (Real.log (1 - δ) - Real.log (1 + δ)) δ := by
    intro δ ⟨hδ0, hδ1⟩
    have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
      simpa using (hasDerivAt_id δ).const_sub (1 : ℝ)
    have h1p : HasDerivAt (fun x : ℝ => 1 + x) 1 δ := by
      simpa using (hasDerivAt_id δ).const_add (1 : ℝ)
    have hlog1m : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - δ)) δ :=
      h1m.log (by linarith)
    have hlog1p : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + δ)) δ :=
      h1p.log (by linarith)
    have hneg1m : HasDerivAt (fun x : ℝ => -(1 - x)) 1 δ := by
      have h := h1m.neg
      convert h using 1; ring
    have hterm1 : HasDerivAt (fun x : ℝ => -(1 - x) * Real.log (1 - x))
        (1 * Real.log (1 - δ) + -(1 - δ) * ((-1) / (1 - δ))) δ :=
      hneg1m.mul hlog1m
    have hterm2 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + δ) + (1 + δ) * (1 / (1 + δ))) δ := h1p.mul hlog1p
    convert hterm1.sub hterm2 using 1
    field_simp [show (1 - δ : ℝ) ≠ 0 by linarith, show (1 + δ : ℝ) ≠ 0 by linarith]
    ring
  have hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1) := by
    intro δ ⟨hδ0, hδ1⟩
    have hc1m : ContinuousAt (fun x : ℝ => 1 - x) δ := continuousAt_const.sub continuousAt_id
    have hc1p : ContinuousAt (fun x : ℝ => 1 + x) δ := continuousAt_const.add continuousAt_id
    have hcl1m : ContinuousAt (fun x : ℝ => Real.log (1 - x)) δ :=
      (Real.continuousAt_log (by linarith)).comp hc1m
    have hcl1p : ContinuousAt (fun x : ℝ => Real.log (1 + x)) δ :=
      (Real.continuousAt_log (by linarith)).comp hc1p
    exact ((hc1m.neg.mul hcl1m).sub (hc1p.mul hcl1p)).continuousWithinAt
  have hf_anti : StrictAntiOn f (Set.Ico (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) hf_cont (fun δ hδ => ?_)
    rw [interior_Ico] at hδ
    rw [(hf_deriv δ hδ).deriv]
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith [hδ.2]) (by linarith [hδ.1])
    have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith [hδ.1])
    linarith
  have hf_neg : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, f δ < 0 := by
    intro δ ⟨hδ0, hδ1⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hlt := hf_anti (Set.left_mem_Ico.2 (by norm_num)) ⟨le_of_lt hδ0, hδ1⟩ hδ0
    linarith
  have hq_deriv : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt logRatio (f δ / ((1 - δ ^ 2) * (-Real.log (1 - δ)) ^ 2)) δ := by
    intro δ ⟨hδ0, hδ1⟩
    have h1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) δ := by
      simpa using (hasDerivAt_id δ).const_sub (1 : ℝ)
    have h1p : HasDerivAt (fun x : ℝ => 1 + x) 1 δ := by
      simpa using (hasDerivAt_id δ).const_add (1 : ℝ)
    have hnum : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + δ)) δ :=
      h1p.log (by linarith)
    have hden : HasDerivAt (fun x : ℝ => -Real.log (1 - x)) (-((-1) / (1 - δ))) δ :=
      (h1m.log (by linarith)).neg
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
    have hden_ne : -Real.log (1 - δ) ≠ 0 := by linarith
    convert hnum.div hden hden_ne using 1
    · ext x; rfl
    · have h1m_ne : (1 - δ : ℝ) ≠ 0 := by linarith
      have h1p_ne : (1 + δ : ℝ) ≠ 0 := by linarith
      have h1sq_ne : (1 - δ ^ 2 : ℝ) ≠ 0 := by nlinarith
      dsimp only [f]
      field_simp [h1m_ne, h1p_ne, h1sq_ne, hden_ne]
      ring
  refine ⟨hbounds, strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_⟩
  · intro δ hδ
    exact (hq_deriv δ hδ).continuousAt.continuousWithinAt
  · intro δ hδ
    rw [interior_Ioo] at hδ
    rw [(hq_deriv δ hδ).deriv]
    have hnum_neg : f δ < 0 := hf_neg δ hδ
    have h1sq_pos : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith [hδ.2]) (by linarith [hδ.1])
    have hneg_pos : 0 < -Real.log (1 - δ) := by linarith
    have hden_pos : 0 < (1 - δ ^ 2) * (-Real.log (1 - δ)) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

end RectRigidity
