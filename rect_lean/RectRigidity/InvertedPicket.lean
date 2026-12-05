import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import RectRigidity.RectBasic
import RectRigidity.RigidityPDE

/-!
# InvertedPicket: The Inverted 4D Picket-Fence Theorem

Instead of solving `F_α(γ(t₀), γ(t₁), γ(t₂), γ(t₃)) = 0` on a 4-torus of curve parameters,
the **Inverted 4D Picket-Fence** fixes the smooth 4-manifold of all planar rectangles of diagonal
angle `α ∈ (0, π)` parameterized by `q = (cx, cy, R, a) ∈ ℝ⁴` and studies the evaluation map
`Ψ_α(q) = (u(P₀(q)), u(P₁(q)), u(P₂(q)), u(P₃(q))) ∈ ℝ⁴`.

This module formalizes:
1. **Theorem 3.1 (`banach_surjective_open_cube`)**: Quantitative open-cube covering theorem on `ℝ⁴`
   (in `ℓ∞` norm) via Banach's contraction mapping theorem — if `Ψ` has an invertible linear
   approximation `L` at `q₀` (`‖L⁻¹‖ ≤ C₀`) and remainder Lipschitz constant `lam` on `B̄(0, r₀)`
   with `C₀ * lam ≤ 1 / 2`, then `Ψ(B̄(q₀, r₀))` covers the entire closed `ℓ∞` 4-cube
   `B̄(Ψ(q₀), r₀ / (2 C₀))`, with a unique `2 C₀`-Lipschitz local inverse.
2. **Theorem 3.2 (`lattice_hit_in_closed_cube`)**: Every closed `ℓ∞` 4-cube `B̄(y₀, ρ₀)` with
   `2 * M * ρ₀ ≥ 1` (`M : ℕ`, `M ≥ 1`) contains a lattice point `j / M ∈ (1/M · ℤ)⁴`.
3. **Theorem 3.3 (`inverted_4D_picket_fence`)**: Whenever `det DΨ_α(q₀) ≠ 0` (witnessed by
   `L_equiv` with `‖L_equiv⁻¹‖ ≤ C₀`, `C₀ * lam ≤ 1 / 2`) and `C₀ ≤ M * r₀`, there exists a
   non-degenerate rectangle `Q(q*)` (`R* ≥ R₀ - r₀ > 0`, `F_rect α (Q(q*)) = 0`) whose four
   vertices lie simultaneously on the level-set picket fence `u⁻¹((1/M) · ℤ)`.
4. **Theorem 3.4 (`inverted_4D_picket_fence_perturbed`)**: Quantitative stability under arbitrary
   Lipschitz (`C^{0,1}`, possibly nowhere-differentiable) perturbations `ũ = u + δu`.
-/

namespace RectRigidity

/-- **Theorem 3.1 (Quantitative Banach Open-Cube Covering & Lipschitz Local Inverse on `ℝ⁴`)**:
If `Ψ : Vec4 → Vec4` satisfies `‖(Ψ(q₀ + x) - Ψ(q₀) - L x) - (Ψ(q₀ + y) - Ψ(q₀) - L y)‖ ≤ lam * ‖x - y‖`
on `B̄(0, r₀)` with `‖L⁻¹‖ ≤ C₀` and `C₀ * lam ≤ 1 / 2`, then for every target `y ∈ Vec4` with
`‖y - Ψ q₀‖ ≤ r₀ / (2 * C₀)` (written multiplicatively as `2 * C₀ * ‖y - Ψ q₀‖ ≤ r₀`),
there exists a UNIQUE `x ∈ B̄(0, r₀)` solving `Ψ(q₀ + x) = y`, satisfying
`‖x‖ ≤ 2 * C₀ * ‖y - Ψ q₀‖`. -/
theorem banach_surjective_open_cube
    (Ψ : Vec4 → Vec4) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {C₀ r₀ lam : ℝ} (hC₀_nn : 0 ≤ C₀) (hr₀_nn : 0 ≤ r₀) (hlam_nn : 0 ≤ lam)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(Ψ (q₀ + x) - Ψ q₀ - L x) - (Ψ (q₀ + y) - Ψ q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (h_contr : C₀ * lam ≤ 1 / 2)
    (y : Vec4) (hy : 2 * C₀ * ‖y - Ψ q₀‖ ≤ r₀) :
    ∃ x : Vec4, ‖x‖ ≤ 2 * C₀ * ‖y - Ψ q₀‖ ∧ Ψ (q₀ + x) = y ∧
      (∀ x' : Vec4, ‖x'‖ ≤ r₀ → Ψ (q₀ + x') = y → x' = x) := by
  let E : Vec4 → Vec4 := fun x => Ψ (q₀ + x) - Ψ q₀ - L x
  have hE0 : E 0 = 0 := by simp [E]
  let G : Vec4 → Vec4 := fun x => L.symm ((y - Ψ q₀) - E x)
  have hfix_iff : ∀ x : Vec4, G x = x ↔ Ψ (q₀ + x) = y := by
    intro x
    constructor
    · intro hG
      have h1 : L x = (y - Ψ q₀) - E x := by
        have := congrArg L hG
        simpa [G] using this.symm
      have h2 : Ψ (q₀ + x) - Ψ q₀ = y - Ψ q₀ := by
        have : E x = Ψ (q₀ + x) - Ψ q₀ - L x := rfl
        have hsum : L x + E x = y - Ψ q₀ := eq_sub_iff_add_eq.1 h1
        have hsum2 : L x + E x = Ψ (q₀ + x) - Ψ q₀ := by
          simp only [E]; abel
        exact hsum2.symm.trans hsum
      exact sub_left_inj.1 h2
    · intro hΨ
      have h1 : (y - Ψ q₀) - E x = L x := by
        simp only [E, hΨ]; abel
      change L.symm ((y - Ψ q₀) - E x) = x
      rw [h1, L.symm_apply_apply]
  have hG_lip : ∀ x₁ x₂ : Vec4, ‖x₁‖ ≤ r₀ → ‖x₂‖ ≤ r₀ →
      ‖G x₁ - G x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
    intro x₁ x₂ hx₁ hx₂
    have hsub : G x₁ - G x₂ = -(L.symm (E x₁ - E x₂)) := by
      simp only [G]
      rw [← map_sub, ← map_neg]
      congr 1
      abel
    rw [hsub, norm_neg]
    calc ‖L.symm (E x₁ - E x₂)‖
        ≤ ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ * ‖E x₁ - E x₂‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₀ * (lam * ‖x₁ - x₂‖) :=
          mul_le_mul hC₀ (hLip x₁ x₂ hx₁ hx₂) (norm_nonneg _) hC₀_nn
      _ = (C₀ * lam) * ‖x₁ - x₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right h_contr (norm_nonneg _)
  set ρ : ℝ := 2 * C₀ * ‖y - Ψ q₀‖
  have hρ_nn : 0 ≤ ρ := by positivity
  have hG0 : ‖G 0‖ ≤ ρ / 2 := by
    simp only [G, hE0, sub_zero]
    calc ‖L.symm (y - Ψ q₀)‖
        ≤ ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ * ‖y - Ψ q₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₀ * ‖y - Ψ q₀‖ := mul_le_mul_of_nonneg_right hC₀ (norm_nonneg _)
      _ = ρ / 2 := by ring
  have hG_mem : ∀ x : Vec4, ‖x‖ ≤ r₀ → ‖G x‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ρ / 2 := by
    intro x hx
    have h0 : ‖(0 : Vec4)‖ ≤ r₀ := by simpa using hr₀_nn
    have hdiff := hG_lip x 0 hx h0
    simp only [sub_zero] at hdiff
    calc ‖G x‖ = ‖(G x - G 0) + G 0‖ := by abel_nf
      _ ≤ ‖G x - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖x‖ + ρ / 2 := add_le_add hdiff hG0
  let B := Metric.closedBall (0 : Vec4) r₀
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hB_mem : ∀ u : B, ‖u.1‖ ≤ r₀ := fun u => by
    have hu : u.1 ∈ Metric.closedBall (0 : Vec4) r₀ := u.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hu
  let GB : B → B := fun u =>
    ⟨G u.1, by
      change G u.1 ∈ Metric.closedBall (0 : Vec4) r₀
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := hG_mem u.1 (hB_mem u)
      linarith [hB_mem u, hy]⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hGB_contr : ContractingWith K GB := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    change dist (G u.1) (G v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hG_lip u.1 v.1 (hB_mem u) (hB_mem v)
  let u0 : B := ⟨0, by
    change (0 : Vec4) ∈ Metric.closedBall (0 : Vec4) r₀
    simp [Metric.mem_closedBall, hr₀_nn]⟩
  have : Nonempty B := ⟨u0⟩
  obtain ⟨u_star, hu_fix, _, _⟩ := hGB_contr.exists_fixedPoint u0 (edist_ne_top _ _)
  have hx_eq : G u_star.1 = u_star.1 := congrArg Subtype.val hu_fix
  have hx_norm : ‖u_star.1‖ ≤ ρ := by
    have h1 := hG_mem u_star.1 (hB_mem u_star)
    rw [hx_eq] at h1
    linarith
  refine ⟨u_star.1, hx_norm, (hfix_iff u_star.1).1 hx_eq, ?_⟩
  intro x' hx' hΨx'
  let ux' : B := ⟨x', by
    change x' ∈ Metric.closedBall (0 : Vec4) r₀
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx'⟩
  have hux'_fix : Function.IsFixedPt GB ux' := by
    apply Subtype.ext
    exact (hfix_iff x').2 hΨx'
  have heq : ux' = u_star :=
    (hGB_contr.fixedPoint_unique hux'_fix).trans (hGB_contr.fixedPoint_unique hu_fix).symm
  exact congrArg Subtype.val heq

/-- **Lipschitz Stability of the Local Inverse**: under the hypotheses of Theorem 3.1,
any two solutions `Ψ(q₀ + x₁) = y₁` and `Ψ(q₀ + x₂) = y₂` in `B̄(0, r₀)` satisfy
`‖x₁ - x₂‖ ≤ 2 * C₀ * ‖y₁ - y₂‖`. -/
theorem banach_local_inverse_lip
    (Ψ : Vec4 → Vec4) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {C₀ r₀ lam : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(Ψ (q₀ + x) - Ψ q₀ - L x) - (Ψ (q₀ + y) - Ψ q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (h_contr : C₀ * lam ≤ 1 / 2)
    {x₁ x₂ : Vec4} (hx₁ : ‖x₁‖ ≤ r₀) (hx₂ : ‖x₂‖ ≤ r₀) :
    ‖x₁ - x₂‖ ≤ 2 * C₀ * ‖Ψ (q₀ + x₁) - Ψ (q₀ + x₂)‖ := by
  let E : Vec4 → Vec4 := fun x => Ψ (q₀ + x) - Ψ q₀ - L x
  set Δy : Vec4 := Ψ (q₀ + x₁) - Ψ (q₀ + x₂)
  set ΔE : Vec4 := E x₁ - E x₂
  have h1 : Δy - ΔE = L (x₁ - x₂) := by
    rw [map_sub]
    simp only [Δy, ΔE, E]
    abel
  have hdiff : x₁ - x₂ = L.symm (Δy - ΔE) := by
    rw [h1, L.symm_apply_apply]
  have hE_le : ‖ΔE‖ ≤ lam * ‖x₁ - x₂‖ := hLip x₁ x₂ hx₁ hx₂
  have hsub_le : ‖Δy - ΔE‖ ≤ ‖Δy‖ + ‖ΔE‖ := norm_sub_le Δy ΔE
  have hnorm : ‖x₁ - x₂‖ ≤ C₀ * ‖Δy‖ + (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
    calc ‖x₁ - x₂‖
        = ‖L.symm (Δy - ΔE)‖ := by rw [hdiff]
      _ ≤ ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ * ‖Δy - ΔE‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₀ * (‖Δy‖ + ‖ΔE‖) := mul_le_mul hC₀ hsub_le (norm_nonneg _) hC₀_nn
      _ ≤ C₀ * (‖Δy‖ + lam * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖Δy‖) hE_le) hC₀_nn
      _ = C₀ * ‖Δy‖ + (C₀ * lam) * ‖x₁ - x₂‖ := by ring
      _ ≤ C₀ * ‖Δy‖ + (1 / 2 : ℝ) * ‖x₁ - x₂‖ :=
          add_le_add (le_refl (C₀ * ‖Δy‖)) (mul_le_mul_of_nonneg_right h_contr (norm_nonneg (x₁ - x₂)))
  linarith

/-- **Theorem 3.2 (4D Lattice-Hit Lemma)**:
For any center `y₀ ∈ ℝ⁴`, radius `ρ₀ ≥ 0`, and positive integer density `M ≥ 1` with
`1 ≤ 2 * (M : ℝ) * ρ₀` (i.e. `1 / (2M) ≤ ρ₀`), there exists an integer 4-tuple `j : Fin 4 → ℤ`
such that the grid point `k ↦ (j k : ℝ) / M` lies inside the closed `ℓ∞` 4-cube `B̄(y₀, ρ₀)`. -/
theorem lattice_hit_in_closed_cube (y₀ : Vec4) {ρ₀ : ℝ} {M : ℕ}
    (hM : 0 < M) (hρ : 1 ≤ 2 * (M : ℝ) * ρ₀) :
    ∃ j : Fin 4 → ℤ, ‖(fun k => (j k : ℝ) / (M : ℝ)) - y₀‖ ≤ ρ₀ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hρ_nn : 0 ≤ ρ₀ := by nlinarith
  -- Round each coordinate `M * y₀ k` to the nearest integer `⌊M * y₀ k + 1/2⌋`!
  refine ⟨fun k => ⌊(M : ℝ) * y₀ k + 1 / 2⌋, ?_⟩
  refine (pi_norm_le_iff_of_nonneg hρ_nn).2 (fun k => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  set z : ℝ := (M : ℝ) * y₀ k
  have hlo : (⌊z + 1 / 2⌋ : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
  have hhi : z + 1 / 2 < (⌊z + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (z + 1 / 2)
  have habs_num : |(⌊z + 1 / 2⌋ : ℝ) - z| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have heq : (⌊z + 1 / 2⌋ : ℝ) / (M : ℝ) - y₀ k = ((⌊z + 1 / 2⌋ : ℝ) - z) / (M : ℝ) := by
    simp only [z]
    field_simp [ne_of_gt hMpos]
  rw [heq, abs_div, abs_of_pos hMpos]
  rw [div_le_iff₀ hMpos]
  nlinarith

/-- **Theorem 3.3 (The Inverted 4D Picket-Fence Theorem)**:
Let `u : Pt → ℝ` be a planar foliation and `α ∈ ℝ` an arbitrary rectangle diagonal angle.
Suppose that at a base rectangle parameter `q₀ = (cx₀, cy₀, R₀, a₀)` with `R₀ > r₀ ≥ 0`,
the evaluation map `Ψ_α = evalFoliationOnRect α u` is approximated by an invertible linear map
`L : Vec4 ≃L[ℝ] Vec4` (`‖L⁻¹‖ ≤ C₀`) with remainder Lipschitz constant `lam` on `B̄(0, r₀)`
satisfying `C₀ * lam ≤ 1 / 2`.
Then for EVERY integer frequency `M ≥ 1` with `C₀ ≤ (M : ℝ) * r₀` (equivalently `1 / (2M) ≤ r₀ / (2 C₀)`),
there exists a non-degenerate rectangle `Q* = rectQuadPos α cx* cy* R* a*` with `‖q* - q₀‖ ≤ r₀`
(`F_rect α Q* = 0`, `R* ≥ R₀ - r₀ > 0`) and integers `j : Fin 4 → ℤ` such that ALL FOUR vertices
lie simultaneously on the picket-fence level sets `u(Q*_k) = j_k / M`! -/
theorem inverted_4D_picket_fence
    (α : ℝ) (u : Pt → ℝ) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {C₀ r₀ lam : ℝ} (hC₀_pos : 0 < C₀) (hr₀_nn : 0 ≤ r₀) (hlam_nn : 0 ≤ lam)
    (hR₀ : r₀ < q₀ 2)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u (q₀ + x) - evalFoliationOnRect α u q₀ - L x) -
       (evalFoliationOnRect α u (q₀ + y) - evalFoliationOnRect α u q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (h_contr : C₀ * lam ≤ 1 / 2)
    {M : ℕ} (hM : 0 < M) (hfreq : C₀ ≤ (M : ℝ) * r₀) :
    ∃ q : Vec4, ∃ j : Fin 4 → ℤ,
      ‖q - q₀‖ ≤ r₀ ∧
      0 < q 2 ∧
      F_rect α (rectQuadPos α (q 0) (q 1) (q 2) (q 3)) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α (q 0) (q 1) (q 2) (q 3))) ∧
      (∀ k : Fin 4, u (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k) = (j k : ℝ) / (M : ℝ)) := by
  set ρ₀ : ℝ := r₀ / (2 * C₀)
  have hρ_cond : 1 ≤ 2 * (M : ℝ) * ρ₀ := by
    simp only [ρ₀]
    have h2C : 0 < 2 * C₀ := by linarith
    have heq : 2 * (M : ℝ) * (r₀ / (2 * C₀)) = ((M : ℝ) * r₀) / C₀ := by
      field_simp [ne_of_gt hC₀_pos]
    rw [heq, le_div_iff₀ hC₀_pos]
    linarith
  obtain ⟨j, hj⟩ := lattice_hit_in_closed_cube (evalFoliationOnRect α u q₀) hM hρ_cond
  have hy_bound : 2 * C₀ * ‖(fun k => (j k : ℝ) / (M : ℝ)) - evalFoliationOnRect α u q₀‖ ≤ r₀ := by
    have hmul := mul_le_mul_of_nonneg_left hj (by linarith : (0 : ℝ) ≤ 2 * C₀)
    have hsimp : 2 * C₀ * ρ₀ = r₀ := by simp only [ρ₀]; field_simp [ne_of_gt hC₀_pos]
    linarith
  obtain ⟨x, hx_norm, hx_sol, _⟩ := banach_surjective_open_cube
    (evalFoliationOnRect α u) q₀ L (le_of_lt hC₀_pos) hr₀_nn hlam_nn hC₀ hLip h_contr
    (fun k => (j k : ℝ) / (M : ℝ)) hy_bound
  have hx_le : ‖x‖ ≤ r₀ := hx_norm.trans hy_bound
  have hq2_pos : 0 < (q₀ + x) 2 := by
    have hx2 : |x 2| ≤ r₀ := by
      have := (norm_le_pi_norm x 2).trans hx_le
      simpa [Real.norm_eq_abs] using this
    have hx2_lo := (abs_le.1 hx2).1
    simp only [Pi.add_apply]
    linarith
  refine ⟨q₀ + x, j, by simpa [add_sub_cancel_left] using hx_le, hq2_pos,
    F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hq2_pos hα0 hαpi, ?_⟩
  intro k
  exact congrFun hx_sol k

/-- **Theorem 3.4 (Quantitative Non-Smooth Stability of the Inverted 4D Picket-Fence)**:
Under any possibly nowhere-differentiable Lipschitz perturbation `ũ = u + δu` whose evaluation
remainder `δΨ(q) = evalFoliationOnRect α ũ q - evalFoliationOnRect α u q` satisfies
`‖δΨ(q₀)‖ ≤ η₀` and `‖δΨ(q₀ + x) - δΨ(q₀ + y)‖ ≤ lam_δ * ‖x - y‖` on `B̄(0, r₀)` with
`C₀ * (lam + lam_δ) ≤ 1 / 2` and `2 * C₀ * (η₀ + 1 / (2M)) ≤ r₀`, the perturbed foliation `ũ`
STILL admits a non-degenerate inscribed rectangle `q* ∈ B̄(q₀, r₀)` hitting `ũ⁻¹((1/M) · ℤ)`. -/
theorem inverted_4D_picket_fence_perturbed
    (α : ℝ) (u u_tilde : Pt → ℝ) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {C₀ r₀ lam lam_δ η₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hr₀_nn : 0 ≤ r₀) (hlam_nn : 0 ≤ lam) (hlamδ_nn : 0 ≤ lam_δ)
    (hR₀ : r₀ < q₀ 2)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u (q₀ + x) - evalFoliationOnRect α u q₀ - L x) -
       (evalFoliationOnRect α u (q₀ + y) - evalFoliationOnRect α u q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (hδ0 : ‖evalFoliationOnRect α u_tilde q₀ - evalFoliationOnRect α u q₀‖ ≤ η₀)
    (hδLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u_tilde (q₀ + x) - evalFoliationOnRect α u (q₀ + x)) -
       (evalFoliationOnRect α u_tilde (q₀ + y) - evalFoliationOnRect α u (q₀ + y))‖ ≤
        lam_δ * ‖x - y‖)
    (h_contr : C₀ * (lam + lam_δ) ≤ 1 / 2)
    {M : ℕ} (hM : 0 < M) (hfreq : 2 * C₀ * (η₀ + 1 / (2 * (M : ℝ))) ≤ r₀) :
    ∃ q : Vec4, ∃ j : Fin 4 → ℤ,
      ‖q - q₀‖ ≤ r₀ ∧
      0 < q 2 ∧
      F_rect α (rectQuadPos α (q 0) (q 1) (q 2) (q 3)) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α (q 0) (q 1) (q 2) (q 3))) ∧
      (∀ k : Fin 4, u_tilde (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k) = (j k : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  -- Combined Lipschitz bound for `evalFoliationOnRect α u_tilde` relative to `L`:
  have hLip_tilde : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u_tilde (q₀ + x) - evalFoliationOnRect α u_tilde q₀ - L x) -
       (evalFoliationOnRect α u_tilde (q₀ + y) - evalFoliationOnRect α u_tilde q₀ - L y)‖ ≤
        (lam + lam_δ) * ‖x - y‖ := by
    intro x y hx hy
    have hsplit :
        (evalFoliationOnRect α u_tilde (q₀ + x) - evalFoliationOnRect α u_tilde q₀ - L x) -
        (evalFoliationOnRect α u_tilde (q₀ + y) - evalFoliationOnRect α u_tilde q₀ - L y) =
        ((evalFoliationOnRect α u (q₀ + x) - evalFoliationOnRect α u q₀ - L x) -
         (evalFoliationOnRect α u (q₀ + y) - evalFoliationOnRect α u q₀ - L y)) +
        ((evalFoliationOnRect α u_tilde (q₀ + x) - evalFoliationOnRect α u (q₀ + x)) -
         (evalFoliationOnRect α u_tilde (q₀ + y) - evalFoliationOnRect α u (q₀ + y))) := by
      abel
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ lam * ‖x - y‖ + lam_δ * ‖x - y‖ := add_le_add (hLip x y hx hy) (hδLip x y hx hy)
      _ = (lam + lam_δ) * ‖x - y‖ := by ring
  -- Pick lattice point `j / M` within `1 / (2M)` of `evalFoliationOnRect α u q₀`!
  have hρ_base : 1 ≤ 2 * (M : ℝ) * (1 / (2 * (M : ℝ))) := by
    have : 2 * (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 := by field_simp [ne_of_gt hMpos]
    linarith
  obtain ⟨j, hj⟩ := lattice_hit_in_closed_cube (evalFoliationOnRect α u q₀) hM hρ_base
  have hy_tilde :
      2 * C₀ * ‖(fun k => (j k : ℝ) / (M : ℝ)) - evalFoliationOnRect α u_tilde q₀‖ ≤ r₀ := by
    have htri :
        ‖(fun k => (j k : ℝ) / (M : ℝ)) - evalFoliationOnRect α u_tilde q₀‖ ≤
        1 / (2 * (M : ℝ)) + η₀ := by
      have hsub :
          (fun k => (j k : ℝ) / (M : ℝ)) - evalFoliationOnRect α u_tilde q₀ =
          ((fun k => (j k : ℝ) / (M : ℝ)) - evalFoliationOnRect α u q₀) -
          (evalFoliationOnRect α u_tilde q₀ - evalFoliationOnRect α u q₀) := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add hj hδ0)
    have hmul := mul_le_mul_of_nonneg_left htri (by linarith : (0 : ℝ) ≤ 2 * C₀)
    linarith
  obtain ⟨x, hx_norm, hx_sol, _⟩ := banach_surjective_open_cube
    (evalFoliationOnRect α u_tilde) q₀ L (le_of_lt hC₀_pos) hr₀_nn (add_nonneg hlam_nn hlamδ_nn)
    hC₀ hLip_tilde h_contr (fun k => (j k : ℝ) / (M : ℝ)) hy_tilde
  have hx_le : ‖x‖ ≤ r₀ := hx_norm.trans hy_tilde
  have hq2_pos : 0 < (q₀ + x) 2 := by
    have hx2 : |x 2| ≤ r₀ := by
      have := (norm_le_pi_norm x 2).trans hx_le
      simpa [Real.norm_eq_abs] using this
    have hx2_lo := (abs_le.1 hx2).1
    simp only [Pi.add_apply]
    linarith
  refine ⟨q₀ + x, j, by simpa [add_sub_cancel_left] using hx_le, hq2_pos,
    F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hq2_pos hα0 hαpi, ?_⟩
  intro k
  exact congrFun hx_sol k

/-- **Theorem 3.5 (Amplitude-Scaling Single-Level `M = 1` Theorem)**:
Suppose a base foliation `u₀` satisfies the Banach open-cube covering hypotheses at `q₀` with
strict contraction margin `C₀ * lam < 1 / 2`, and `v` is any (possibly nowhere-differentiable)
Lipschitz perturbation (`‖Ψ_α[v](q₀)‖ ≤ η_v`, remainder Lipschitz constant `lam_v` on `B̄(q₀, r₀)`).
Then for EVERY amplitude `A > 0` satisfying
`C₀ * (lam + lam_v / A) ≤ 1 / 2` and `2 * C₀ * (η_v + 1 / 2) ≤ A * r₀`,
the combined foliation `u_A = A · u₀ + v` hits the **integer lattice `ℤ⁴` (`M = 1`!)** at a
non-degenerate rectangle `Q* = Q_α(q*)` with `q* ∈ B̄(q₀, r₀)` and `R* > 0`. -/
theorem inverted_4D_picket_fence_single_level_M1
    (α : ℝ) (u₀ v : Pt → ℝ) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {A C₀ r₀ lam lam_v η_v : ℝ}
    (hA_pos : 0 < A) (hC₀_pos : 0 < C₀) (hr₀_nn : 0 ≤ r₀)
    (hlam_nn : 0 ≤ lam) (hlamv_nn : 0 ≤ lam_v)
    (hR₀ : r₀ < q₀ 2)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x) -
       (evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y)‖ ≤
        lam * ‖x - y‖)
    (hv0 : ‖evalFoliationOnRect α v q₀‖ ≤ η_v)
    (hvLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α v (q₀ + x) - evalFoliationOnRect α v (q₀ + y)‖ ≤
        lam_v * ‖x - y‖)
    (h_contr : C₀ * (lam + lam_v / A) ≤ 1 / 2)
    (h_amp : 2 * C₀ * (η_v + 1 / 2) ≤ A * r₀) :
    ∃ q : Vec4, ∃ j : Fin 4 → ℤ,
      ‖q - q₀‖ ≤ r₀ ∧
      0 < q 2 ∧
      F_rect α (rectQuadPos α (q 0) (q 1) (q 2) (q 3)) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α (q 0) (q 1) (q 2) (q 3))) ∧
      (∀ k : Fin 4, A * u₀ (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k) +
        v (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k) = (j k : ℝ)) := by
  let uA : Pt → ℝ := fun p => A * u₀ p + v p
  let LA : Vec4 ≃L[ℝ] Vec4 :=
    { toFun := fun x => A • L x
      invFun := fun y => A⁻¹ • L.symm y
      left_inv := fun x => by
        simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hA_pos)]
      right_inv := fun y => by
        simp [smul_smul, mul_inv_cancel₀ (ne_of_gt hA_pos)]
      map_add' := fun x y => by simp [smul_add]
      map_smul' := fun c x => by rw [map_smul, smul_comm]; rfl
      continuous_toFun := L.continuous.const_smul A
      continuous_invFun := L.symm.continuous.const_smul A⁻¹ }
  have hCA_bound : ‖(LA.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀ / A := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
    change ‖A⁻¹ • L.symm y‖ ≤ C₀ / A * ‖y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hA_pos)]
    have hLy : ‖L.symm y‖ ≤ C₀ * ‖y‖ :=
      ((L.symm : Vec4 →L[ℝ] Vec4).le_opNorm y).trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg y))
    calc A⁻¹ * ‖L.symm y‖ ≤ A⁻¹ * (C₀ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hLy (le_of_lt (inv_pos.2 hA_pos))
      _ = C₀ / A * ‖y‖ := by ring
  have hLipA : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α uA (q₀ + x) - evalFoliationOnRect α uA q₀ - LA x) -
       (evalFoliationOnRect α uA (q₀ + y) - evalFoliationOnRect α uA q₀ - LA y)‖ ≤
        (A * lam + lam_v) * ‖x - y‖ := by
    intro x y hx hy
    have hsplit :
        (evalFoliationOnRect α uA (q₀ + x) - evalFoliationOnRect α uA q₀ - LA x) -
        (evalFoliationOnRect α uA (q₀ + y) - evalFoliationOnRect α uA q₀ - LA y) =
        A • ((evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x) -
             (evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y)) +
        (evalFoliationOnRect α v (q₀ + x) - evalFoliationOnRect α v (q₀ + y)) := by
      ext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalFoliationOnRect, uA]
      change (A * u₀ (rectQuadPos α (q₀ 0 + x 0) (q₀ 1 + x 1) (q₀ 2 + x 2) (q₀ 3 + x 3) k) +
              v (rectQuadPos α (q₀ 0 + x 0) (q₀ 1 + x 1) (q₀ 2 + x 2) (q₀ 3 + x 3) k) -
              (A * u₀ (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k) +
               v (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k)) -
              A * L x k) -
             (A * u₀ (rectQuadPos α (q₀ 0 + y 0) (q₀ 1 + y 1) (q₀ 2 + y 2) (q₀ 3 + y 3) k) +
              v (rectQuadPos α (q₀ 0 + y 0) (q₀ 1 + y 1) (q₀ 2 + y 2) (q₀ 3 + y 3) k) -
              (A * u₀ (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k) +
               v (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k)) -
              A * L y k) =
        A * ((u₀ (rectQuadPos α (q₀ 0 + x 0) (q₀ 1 + x 1) (q₀ 2 + x 2) (q₀ 3 + x 3) k) -
              u₀ (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k) - L x k) -
             (u₀ (rectQuadPos α (q₀ 0 + y 0) (q₀ 1 + y 1) (q₀ 2 + y 2) (q₀ 3 + y 3) k) -
              u₀ (rectQuadPos α (q₀ 0) (q₀ 1) (q₀ 2) (q₀ 3) k) - L y k)) +
        (v (rectQuadPos α (q₀ 0 + x 0) (q₀ 1 + x 1) (q₀ 2 + x 2) (q₀ 3 + x 3) k) -
         v (rectQuadPos α (q₀ 0 + y 0) (q₀ 1 + y 1) (q₀ 2 + y 2) (q₀ 3 + y 3) k))
      ring
    rw [hsplit]
    calc ‖A • _ + _‖
        ≤ ‖A • ((evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x) -
                (evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y))‖ +
          ‖evalFoliationOnRect α v (q₀ + x) - evalFoliationOnRect α v (q₀ + y)‖ := norm_add_le _ _
      _ = A * ‖(evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x) -
               (evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y)‖ +
          ‖evalFoliationOnRect α v (q₀ + x) - evalFoliationOnRect α v (q₀ + y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
      _ ≤ A * (lam * ‖x - y‖) + lam_v * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (hLip x y hx hy) (le_of_lt hA_pos)) (hvLip x y hx hy)
      _ = (A * lam + lam_v) * ‖x - y‖ := by ring
  have hcontrA : (C₀ / A) * (A * lam + lam_v) ≤ 1 / 2 := by
    have heq : (C₀ / A) * (A * lam + lam_v) = C₀ * (lam + lam_v / A) := by
      field_simp [ne_of_gt hA_pos]
    rw [heq]; exact h_contr
  -- Choose `j ∈ ℤ⁴` within `1/2` of `evalFoliationOnRect α (fun p => A * u₀ p) q₀`:
  have h1_le : (1 : ℝ) ≤ 2 * (1 : ℕ) * (1 / 2 : ℝ) := by norm_num
  obtain ⟨j, hj⟩ := lattice_hit_in_closed_cube
    (evalFoliationOnRect α (fun p => A * u₀ p) q₀) (M := 1) (by norm_num) h1_le
  have hj' : ‖(fun k => (j k : ℝ)) - evalFoliationOnRect α (fun p => A * u₀ p) q₀‖ ≤ 1 / 2 := by
    simpa using hj
  have hy_bound :
      2 * (C₀ / A) * ‖(fun k => (j k : ℝ)) - evalFoliationOnRect α uA q₀‖ ≤ r₀ := by
    have hsub : (fun k => (j k : ℝ)) - evalFoliationOnRect α uA q₀ =
        ((fun k => (j k : ℝ)) - evalFoliationOnRect α (fun p => A * u₀ p) q₀) -
        evalFoliationOnRect α v q₀ := by
      ext k
      simp only [Pi.sub_apply, evalFoliationOnRect, uA]
      ring
    have htri : ‖(fun k => (j k : ℝ)) - evalFoliationOnRect α uA q₀‖ ≤ η_v + 1 / 2 := by
      rw [hsub]
      calc ‖_ - _‖ ≤ ‖(fun k => (j k : ℝ)) - evalFoliationOnRect α (fun p => A * u₀ p) q₀‖ +
            ‖evalFoliationOnRect α v q₀‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + η_v := add_le_add hj' hv0
        _ = η_v + 1 / 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 2 * (C₀ / A))
    have hrad : 2 * (C₀ / A) * (η_v + 1 / 2) ≤ r₀ := by
      have heq : 2 * (C₀ / A) * (η_v + 1 / 2) = (2 * C₀ * (η_v + 1 / 2)) / A := by ring
      rw [heq, div_le_iff₀ hA_pos]
      linarith
    exact hmul.trans hrad
  obtain ⟨x, hx_norm, hx_sol, _⟩ := banach_surjective_open_cube
    (evalFoliationOnRect α uA) q₀ LA (by positivity) hr₀_nn (by positivity)
    hCA_bound hLipA hcontrA (fun k => (j k : ℝ)) hy_bound
  have hx_le : ‖x‖ ≤ r₀ := hx_norm.trans hy_bound
  have hq2_pos : 0 < (q₀ + x) 2 := by
    have hx2 : |x 2| ≤ r₀ := by
      have := (norm_le_pi_norm x 2).trans hx_le
      simpa [Real.norm_eq_abs] using this
    have hx2_lo := (abs_le.1 hx2).1
    simp only [Pi.add_apply]
    linarith
  refine ⟨q₀ + x, j, by simpa [add_sub_cancel_left] using hx_le, hq2_pos,
    F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hq2_pos hα0 hαpi, ?_⟩
  intro k
  exact congrFun hx_sol k

/-- Single embedded 1-homogeneous non-circular exponential spiral `w(x, y) = e^{-c θ}`,
parametrized explicitly in polar form as `Γ_{w, c}(θ) = (e^{-c θ} / w(cos θ, sin θ)) (cos θ, sin θ)`.
For `w(x, y) = √(x² + k y²)` (`k ≠ 1`) this is an elliptic exponential spiral; for
`w(x, y) = max(|x|, |y|)` it is a polygonal `ℓ∞` exponential spiral. -/
noncomputable def noncircularExpSpiral (w : Pt → ℝ) (c θ : ℝ) : Pt :=
  let rad := Real.exp (-c * θ) / w (Real.cos θ, Real.sin θ)
  (rad * Real.cos θ, rad * Real.sin θ)

/-- **Theorem 3.6 (Exact `M = 1` Inscribed Rectangles on Single Non-Circular Exponential Spirals)**:
Let `w : ℝ² → ℝ` be positively 1-homogeneous and positive on `{x > 0}` (e.g., `√(x² + k y²)`
with `k ≠ 1`, or `max(|x|, |y|)`), and suppose `u₀(p) = -ln w(p)` satisfies the local Banach
covering hypothesis at `q₀` (`C₀ * lam < 1 / 2`) with all vertices in `B̄(q₀, r₀)` staying in
`{x > 0}` (where `v(p) = -(1 / (2π)) arctan(p.2 / p.1)` is smooth and Lipschitz).
Then for EVERY sufficiently small decay rate `c > 0` (`A = 1 / (2π c)` satisfying the explicit
thresholds of Theorem 3.5), EVERY angle cutoff `θ₀ ∈ ℝ`, and EVERY radius bound `ε > 0`, there
exists a non-degenerate inscribed rectangle `Q* = Q_α(cx*, cy*, R*, a*)` with `0 < R* < ε`
whose four distinct vertices ALL lie on the **single** spiral curve `noncircularExpSpiral w c`
with spiral angles `θ_k ≥ θ₀`!
(In stark contrast to circular exponential spirals `w(x, y) = √(x² + y²)`, which have ZERO
inscribed rectangles for all `c ∉ E_α` even for arbitrarily small `c > 0`.) -/
theorem single_noncircular_exponential_spiral_M1
    (α : ℝ) (w : Pt → ℝ) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {c C₀ r₀ lam lam_v η_v : ℝ}
    (hc_pos : 0 < c) (hC₀_pos : 0 < C₀) (hr₀_nn : 0 ≤ r₀)
    (hlam_nn : 0 ≤ lam) (hlamv_nn : 0 ≤ lam_v)
    (hR₀ : r₀ < q₀ 2)
    (hw_pos : ∀ p : Pt, 0 < p.1 → 0 < w p)
    (hw_hom : ∀ s : ℝ, 0 < s → ∀ p : Pt, 0 < p.1 → w (s * p.1, s * p.2) = s * w p)
    (hright : ∀ q : Vec4, ‖q - q₀‖ ≤ r₀ → ∀ k : Fin 4,
      0 < (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k).1)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α (fun p => -Real.log (w p)) (q₀ + x) -
        evalFoliationOnRect α (fun p => -Real.log (w p)) q₀ - L x) -
       (evalFoliationOnRect α (fun p => -Real.log (w p)) (q₀ + y) -
        evalFoliationOnRect α (fun p => -Real.log (w p)) q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (hv0 : ‖evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) q₀‖ ≤ η_v)
    (hvLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + x) -
       evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + y)‖ ≤
        lam_v * ‖x - y‖)
    (h_contr : C₀ * (lam + lam_v * (2 * Real.pi * c)) ≤ 1 / 2)
    (h_amp : 2 * C₀ * (η_v + 1 / 2) ≤ (1 / (2 * Real.pi * c)) * r₀)
    (θ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cx cy R_star a_star : ℝ,
      0 < R_star ∧ R_star < ε ∧
      F_rect α (rectQuadPos α cx cy R_star a_star) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α cx cy R_star a_star)) ∧
      (∀ k : Fin 4, ∃ θ_k : ℝ, θ₀ ≤ θ_k ∧
        rectQuadPos α cx cy R_star a_star k = noncircularExpSpiral w c θ_k) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set A : ℝ := 1 / (2 * Real.pi * c)
  have hA_pos : 0 < A := by positivity
  have hcontr' : C₀ * (lam + lam_v / A) ≤ 1 / 2 := by
    have heq : lam_v / A = lam_v * (2 * Real.pi * c) := by
      simp only [A]; field_simp [ne_of_gt h2pi_pos, ne_of_gt hc_pos]
    rw [heq]; exact h_contr
  obtain ⟨q, j, hq_ball, hR_pos, _, _, hj_eq⟩ :=
    inverted_4D_picket_fence_single_level_M1 α
      (fun p => -Real.log (w p))
      (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1))
      q₀ L hA_pos hC₀_pos hr₀_nn hlam_nn hlamv_nn hR₀ hC₀ hLip hv0 hvLip hcontr' h_amp
  -- Each base vertex `P_k = rectQuadPos α (q 0) (q 1) (q 2) (q 3) k` lies on `noncircularExpSpiral w c`
  -- at `θ_base k = arctan(P_k.2 / P_k.1) + 2π j_k`:
  let P : Quad := rectQuadPos α (q 0) (q 1) (q 2) (q 3)
  let θ_base : Fin 4 → ℝ := fun k => Real.arctan ((P k).2 / (P k).1) + 2 * Real.pi * (j k : ℝ)
  have hbase : ∀ k : Fin 4, P k = noncircularExpSpiral w c (θ_base k) := by
    intro k
    have hx_pos : 0 < (P k).1 := hright q hq_ball k
    have hwP_pos : 0 < w (P k) := hw_pos (P k) hx_pos
    set φ : ℝ := Real.arctan ((P k).2 / (P k).1)
    set r : ℝ := Real.sqrt ((P k).1 ^ 2 + (P k).2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx_pos) (sq_nonneg _))
    have hsqrt_div : Real.sqrt (1 + ((P k).2 / (P k).1) ^ 2) = r / (P k).1 := by
      have h1 : 1 + ((P k).2 / (P k).1) ^ 2 = ((P k).1 ^ 2 + (P k).2 ^ 2) / (P k).1 ^ 2 := by
        field_simp [ne_of_gt hx_pos]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hx_pos)]
    have hcos_φ : Real.cos φ = (P k).1 / r := by
      rw [show φ = Real.arctan ((P k).2 / (P k).1) from rfl, Real.cos_arctan, hsqrt_div]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr_pos]
    have hsin_φ : Real.sin φ = (P k).2 / r := by
      rw [show φ = Real.arctan ((P k).2 / (P k).1) from rfl, Real.sin_arctan, hsqrt_div]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr_pos]
    have hcos_θ : Real.cos (θ_base k) = Real.cos φ := by
      simpa [θ_base, φ, mul_comm] using Real.cos_add_int_mul_two_pi φ (j k)
    have hsin_θ : Real.sin (θ_base k) = Real.sin φ := by
      simpa [θ_base, φ, mul_comm] using Real.sin_add_int_mul_two_pi φ (j k)
    have hcos_pos : 0 < Real.cos (θ_base k) := by rw [hcos_θ, hcos_φ]; positivity
    have hlog_eq : Real.log (w (P k)) = -c * θ_base k := by
      have hjk := hj_eq k
      have h2pic_ne : 2 * Real.pi * c ≠ 0 := by positivity
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hmul := congrArg (fun t => -(2 * Real.pi * c) * t) hjk
      dsimp only [A] at hmul
      have hlhs : -(2 * Real.pi * c) *
          (1 / (2 * Real.pi * c) * -Real.log (w (P k)) +
           -(1 / (2 * Real.pi)) * Real.arctan ((P k).2 / (P k).1)) =
          Real.log (w (P k)) + c * Real.arctan ((P k).2 / (P k).1) := by
        field_simp [h2pic_ne, h2pi_ne]; ring
      rw [hlhs] at hmul
      simp only [θ_base]
      linarith
    have hexp_eq : Real.exp (-c * θ_base k) = w (P k) := by
      rw [← hlog_eq, Real.exp_log hwP_pos]
    have hw_eq : w (P k) = r * w (Real.cos (θ_base k), Real.sin (θ_base k)) := by
      have hP_eq : P k = (r * Real.cos (θ_base k), r * Real.sin (θ_base k)) := by
        rw [hcos_θ, hsin_θ, hcos_φ, hsin_φ]
        ext
        · field_simp [ne_of_gt hr_pos]
        · field_simp [ne_of_gt hr_pos]
      conv_lhs => rw [hP_eq]
      exact hw_hom r hr_pos (Real.cos (θ_base k), Real.sin (θ_base k)) hcos_pos
    have hw_unit_pos : 0 < w (Real.cos (θ_base k), Real.sin (θ_base k)) :=
      hw_pos _ hcos_pos
    have hrad : Real.exp (-c * θ_base k) / w (Real.cos (θ_base k), Real.sin (θ_base k)) = r := by
      rw [hexp_eq, hw_eq]
      field_simp [ne_of_gt hw_unit_pos]
    unfold noncircularExpSpiral
    dsimp only
    rw [hrad, hcos_θ, hsin_θ, hcos_φ, hsin_φ]
    ext
    · field_simp [ne_of_gt hr_pos]
    · field_simp [ne_of_gt hr_pos]
  -- Choose `N : ℕ` large enough that scaling by `s = exp(-2π c N)` makes `s * q 2 < ε` and
  -- shifts all four angles `θ_base k + 2π N ≥ θ₀`:
  let mθ : ℝ := min (min (θ_base 0) (θ_base 1)) (min (θ_base 2) (θ_base 3))
  have hmθ_le : ∀ k : Fin 4, mθ ≤ θ_base k := by
    intro k; fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((θ₀ - mθ) / (2 * Real.pi))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log (q 2 / ε) / (2 * Real.pi * c))
  set N : ℕ := max N₁ N₂
  set s : ℝ := Real.exp (-(2 * Real.pi * c * (N : ℝ)))
  have hs_pos : 0 < s := Real.exp_pos _
  have hR_lt : s * q 2 < ε := by
    have hN_ge : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
    have hgt : Real.log (q 2 / ε) < 2 * Real.pi * c * (N : ℝ) := by
      have h1 : Real.log (q 2 / ε) < 2 * Real.pi * c * (N₂ : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * c)).1 hN₂
        linarith
      nlinarith [show 0 < 2 * Real.pi * c by positivity]
    have hqε_pos : 0 < q 2 / ε := div_pos hR_pos hε
    have hexp_gt : q 2 / ε < Real.exp (2 * Real.pi * c * (N : ℝ)) := by
      rw [← Real.exp_log hqε_pos]
      exact Real.exp_lt_exp.2 hgt
    have hs_inv : s = (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ := by
      simp only [s, Real.exp_neg]
    rw [hs_inv]
    have hpos_e : 0 < Real.exp (2 * Real.pi * c * (N : ℝ)) := Real.exp_pos _
    have h1 : q 2 < Real.exp (2 * Real.pi * c * (N : ℝ)) * ε := (div_lt_iff₀ hε).1 hexp_gt
    calc (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ * q 2
        < (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ * (Real.exp (2 * Real.pi * c * (N : ℝ)) * ε) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.2 hpos_e)
      _ = ε := by field_simp [ne_of_gt hpos_e]
  refine ⟨s * q 0, s * q 1, s * q 2, q 3, mul_pos hs_pos hR_pos, hR_lt,
    F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective (mul_pos hs_pos hR_pos) hα0 hαpi, ?_⟩
  intro k
  refine ⟨θ_base k + 2 * Real.pi * (N : ℝ), ?_, ?_⟩
  · have hN_ge : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₁ N₂
    have h1 : θ₀ - mθ < 2 * Real.pi * (N₁ : ℝ) := by
      have := (div_lt_iff₀ h2pi_pos).1 hN₁
      linarith
    have h2 : mθ ≤ θ_base k := hmθ_le k
    nlinarith
  · have hscale_rect :
        rectQuadPos α (s * q 0) (s * q 1) (s * q 2) (q 3) k = (s * (P k).1, s * (P k).2) := by
      fin_cases k <;> (ext <;> simp [P, rectQuadPos] <;> ring)
    rw [hscale_rect, hbase k]
    unfold noncircularExpSpiral
    dsimp only
    have hcos_shift : Real.cos (θ_base k + 2 * Real.pi * (N : ℝ)) = Real.cos (θ_base k) := by
      simpa [mul_comm] using Real.cos_add_nat_mul_two_pi (θ_base k) N
    have hsin_shift : Real.sin (θ_base k + 2 * Real.pi * (N : ℝ)) = Real.sin (θ_base k) := by
      simpa [mul_comm] using Real.sin_add_nat_mul_two_pi (θ_base k) N
    rw [hcos_shift, hsin_shift]
    have hexp_shift :
        Real.exp (-c * (θ_base k + 2 * Real.pi * (N : ℝ))) = s * Real.exp (-c * θ_base k) := by
      simp only [s, ← Real.exp_add]
      congr 1; ring
    rw [hexp_shift]
    ext <;> ring

/-- Phase-perturbed single embedded 1-homogeneous non-circular exponential spiral
`Γ_{w, δ, c}(θ) = (e^{-c (θ + 2π δ(cos θ, sin θ))} / w(cos θ, sin θ)) (cos θ, sin θ)`,
where `δ : Pt → ℝ` is a `0`-homogeneous (possibly nowhere-differentiable Lipschitz) phase
perturbation on `{x > 0}`. For `δ ≡ 0` this coincides identically with `noncircularExpSpiral w c`. -/
noncomputable def perturbedNoncircularExpSpiral (w δ : Pt → ℝ) (c θ : ℝ) : Pt :=
  let rad := Real.exp (-c * (θ + 2 * Real.pi * δ (Real.cos θ, Real.sin θ))) /
    w (Real.cos θ, Real.sin θ)
  (rad * Real.cos θ, rad * Real.sin θ)

/-- **Theorem 3.6' (Lipschitz Phase-Perturbed Single Non-Circular Exponential Spirals, `M = 1`)**:
Extends `single_noncircular_exponential_spiral_M1` to arbitrary `0`-homogeneous (possibly
nowhere-differentiable) Lipschitz phase perturbations `δ : Pt → ℝ` on `{x > 0}`: for every
sufficiently small decay rate `c > 0`, every angle cutoff `θ₀`, and every radius bound `ε > 0`,
the single perturbed embedded spiral `perturbedNoncircularExpSpiral w δ c` admits an exact
non-degenerate inscribed rectangle of diagonal angle `α` and circumradius `0 < R* < ε` with all
four spiral angles `θ_k ≥ θ₀`. -/
theorem single_noncircular_exponential_spiral_M1_perturbed
    (α : ℝ) (w δ : Pt → ℝ) (q₀ : Vec4) (L : Vec4 ≃L[ℝ] Vec4)
    {c C₀ r₀ lam lam_v lam_δ η_v η_δ : ℝ}
    (hc_pos : 0 < c) (hC₀_pos : 0 < C₀) (hr₀_nn : 0 ≤ r₀)
    (hlam_nn : 0 ≤ lam) (hlamv_nn : 0 ≤ lam_v) (hlamδ_nn : 0 ≤ lam_δ)
    (hR₀ : r₀ < q₀ 2)
    (hw_pos : ∀ p : Pt, 0 < p.1 → 0 < w p)
    (hw_hom : ∀ s : ℝ, 0 < s → ∀ p : Pt, 0 < p.1 → w (s * p.1, s * p.2) = s * w p)
    (hδ_hom : ∀ s : ℝ, 0 < s → ∀ p : Pt, 0 < p.1 → δ (s * p.1, s * p.2) = δ p)
    (hright : ∀ q : Vec4, ‖q - q₀‖ ≤ r₀ → ∀ k : Fin 4,
      0 < (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k).1)
    (hC₀ : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀)
    (hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α (fun p => -Real.log (w p)) (q₀ + x) -
        evalFoliationOnRect α (fun p => -Real.log (w p)) q₀ - L x) -
       (evalFoliationOnRect α (fun p => -Real.log (w p)) (q₀ + y) -
        evalFoliationOnRect α (fun p => -Real.log (w p)) q₀ - L y)‖ ≤ lam * ‖x - y‖)
    (hv0 : ‖evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) q₀‖ ≤ η_v)
    (hvLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + x) -
       evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + y)‖ ≤
        lam_v * ‖x - y‖)
    (hδ0 : ‖evalFoliationOnRect α δ q₀‖ ≤ η_δ)
    (hδLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α δ (q₀ + x) - evalFoliationOnRect α δ (q₀ + y)‖ ≤
        lam_δ * ‖x - y‖)
    (h_contr : C₀ * (lam + (lam_v + lam_δ) * (2 * Real.pi * c)) ≤ 1 / 2)
    (h_amp : 2 * C₀ * ((η_v + η_δ) + 1 / 2) ≤ (1 / (2 * Real.pi * c)) * r₀)
    (θ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ cx cy R_star a_star : ℝ,
      0 < R_star ∧ R_star < ε ∧
      F_rect α (rectQuadPos α cx cy R_star a_star) = 0 ∧
      ((0 < α ∧ α < Real.pi) → Function.Injective (rectQuadPos α cx cy R_star a_star)) ∧
      (∀ k : Fin 4, ∃ θ_k : ℝ, θ₀ ≤ θ_k ∧
        rectQuadPos α cx cy R_star a_star k = perturbedNoncircularExpSpiral w δ c θ_k) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set A : ℝ := 1 / (2 * Real.pi * c)
  have hA_pos : 0 < A := by positivity
  let v_tot : Pt → ℝ := fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1) - δ p
  have hv_tot0 : ‖evalFoliationOnRect α v_tot q₀‖ ≤ η_v + η_δ := by
    have hsub : evalFoliationOnRect α v_tot q₀ =
        evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) q₀ -
        evalFoliationOnRect α δ q₀ := by
      ext k; rfl
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add hv0 hδ0)
  have hv_totLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α v_tot (q₀ + x) - evalFoliationOnRect α v_tot (q₀ + y)‖ ≤
        (lam_v + lam_δ) * ‖x - y‖ := by
    intro x y hx hy
    have hsplit : evalFoliationOnRect α v_tot (q₀ + x) - evalFoliationOnRect α v_tot (q₀ + y) =
        (evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + x) -
         evalFoliationOnRect α (fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)) (q₀ + y)) -
        (evalFoliationOnRect α δ (q₀ + x) - evalFoliationOnRect α δ (q₀ + y)) := by
      ext k
      simp only [Pi.sub_apply, evalFoliationOnRect, v_tot]
      ring
    rw [hsplit]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ lam_v * ‖x - y‖ + lam_δ * ‖x - y‖ := add_le_add (hvLip x y hx hy) (hδLip x y hx hy)
      _ = (lam_v + lam_δ) * ‖x - y‖ := by ring
  have hcontr' : C₀ * (lam + (lam_v + lam_δ) / A) ≤ 1 / 2 := by
    have heq : (lam_v + lam_δ) / A = (lam_v + lam_δ) * (2 * Real.pi * c) := by
      simp only [A]; field_simp [ne_of_gt h2pi_pos, ne_of_gt hc_pos]
    rw [heq]; exact h_contr
  obtain ⟨q, j, hq_ball, hR_pos, _, _, hj_eq⟩ :=
    inverted_4D_picket_fence_single_level_M1 α
      (fun p => -Real.log (w p)) v_tot q₀ L
      hA_pos hC₀_pos hr₀_nn hlam_nn (add_nonneg hlamv_nn hlamδ_nn)
      hR₀ hC₀ hLip hv_tot0 hv_totLip hcontr' h_amp
  let P : Quad := rectQuadPos α (q 0) (q 1) (q 2) (q 3)
  let θ_base : Fin 4 → ℝ := fun k => Real.arctan ((P k).2 / (P k).1) + 2 * Real.pi * (j k : ℝ)
  have hbase : ∀ k : Fin 4, P k = perturbedNoncircularExpSpiral w δ c (θ_base k) := by
    intro k
    have hx_pos : 0 < (P k).1 := hright q hq_ball k
    have hwP_pos : 0 < w (P k) := hw_pos (P k) hx_pos
    set φ : ℝ := Real.arctan ((P k).2 / (P k).1)
    set r : ℝ := Real.sqrt ((P k).1 ^ 2 + (P k).2 ^ 2)
    have hr_pos : 0 < r :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx_pos) (sq_nonneg _))
    have hsqrt_div : Real.sqrt (1 + ((P k).2 / (P k).1) ^ 2) = r / (P k).1 := by
      have h1 : 1 + ((P k).2 / (P k).1) ^ 2 = ((P k).1 ^ 2 + (P k).2 ^ 2) / (P k).1 ^ 2 := by
        field_simp [ne_of_gt hx_pos]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hx_pos)]
    have hcos_φ : Real.cos φ = (P k).1 / r := by
      rw [show φ = Real.arctan ((P k).2 / (P k).1) from rfl, Real.cos_arctan, hsqrt_div]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr_pos]
    have hsin_φ : Real.sin φ = (P k).2 / r := by
      rw [show φ = Real.arctan ((P k).2 / (P k).1) from rfl, Real.sin_arctan, hsqrt_div]
      field_simp [ne_of_gt hx_pos, ne_of_gt hr_pos]
    have hcos_θ : Real.cos (θ_base k) = Real.cos φ := by
      simpa [θ_base, φ, mul_comm] using Real.cos_add_int_mul_two_pi φ (j k)
    have hsin_θ : Real.sin (θ_base k) = Real.sin φ := by
      simpa [θ_base, φ, mul_comm] using Real.sin_add_int_mul_two_pi φ (j k)
    have hcos_pos : 0 < Real.cos (θ_base k) := by rw [hcos_θ, hcos_φ]; positivity
    have hP_eq : P k = (r * Real.cos (θ_base k), r * Real.sin (θ_base k)) := by
      rw [hcos_θ, hsin_θ, hcos_φ, hsin_φ]
      ext
      · field_simp [ne_of_gt hr_pos]
      · field_simp [ne_of_gt hr_pos]
    have hδ_eq : δ (P k) = δ (Real.cos (θ_base k), Real.sin (θ_base k)) := by
      conv_lhs => rw [hP_eq]
      exact hδ_hom r hr_pos (Real.cos (θ_base k), Real.sin (θ_base k)) hcos_pos
    have hlog_eq : Real.log (w (P k)) =
        -c * (θ_base k + 2 * Real.pi * δ (Real.cos (θ_base k), Real.sin (θ_base k))) := by
      have hjk := hj_eq k
      have h2pic_ne : 2 * Real.pi * c ≠ 0 := by positivity
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      have hmul := congrArg (fun t => -(2 * Real.pi * c) * t) hjk
      dsimp only [A, v_tot] at hmul
      have hlhs : -(2 * Real.pi * c) *
          (1 / (2 * Real.pi * c) * -Real.log (w (P k)) +
           (-(1 / (2 * Real.pi)) * Real.arctan ((P k).2 / (P k).1) - δ (P k))) =
          Real.log (w (P k)) + c * Real.arctan ((P k).2 / (P k).1) + 2 * Real.pi * c * δ (P k) := by
        field_simp [h2pic_ne, h2pi_ne]; ring
      rw [hlhs, hδ_eq] at hmul
      simp only [θ_base]
      linarith
    have hexp_eq :
        Real.exp (-c * (θ_base k + 2 * Real.pi * δ (Real.cos (θ_base k), Real.sin (θ_base k)))) =
        w (P k) := by
      rw [← hlog_eq, Real.exp_log hwP_pos]
    have hw_eq : w (P k) = r * w (Real.cos (θ_base k), Real.sin (θ_base k)) := by
      conv_lhs => rw [hP_eq]
      exact hw_hom r hr_pos (Real.cos (θ_base k), Real.sin (θ_base k)) hcos_pos
    have hw_unit_pos : 0 < w (Real.cos (θ_base k), Real.sin (θ_base k)) := hw_pos _ hcos_pos
    have hrad :
        Real.exp (-c * (θ_base k + 2 * Real.pi * δ (Real.cos (θ_base k), Real.sin (θ_base k)))) /
          w (Real.cos (θ_base k), Real.sin (θ_base k)) = r := by
      rw [hexp_eq, hw_eq]
      field_simp [ne_of_gt hw_unit_pos]
    unfold perturbedNoncircularExpSpiral
    dsimp only
    rw [hrad, hcos_θ, hsin_θ, hcos_φ, hsin_φ]
    ext
    · field_simp [ne_of_gt hr_pos]
    · field_simp [ne_of_gt hr_pos]
  let mθ : ℝ := min (min (θ_base 0) (θ_base 1)) (min (θ_base 2) (θ_base 3))
  have hmθ_le : ∀ k : Fin 4, mθ ≤ θ_base k := by
    intro k; fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((θ₀ - mθ) / (2 * Real.pi))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log (q 2 / ε) / (2 * Real.pi * c))
  set N : ℕ := max N₁ N₂
  set s : ℝ := Real.exp (-(2 * Real.pi * c * (N : ℝ)))
  have hs_pos : 0 < s := Real.exp_pos _
  have hR_lt : s * q 2 < ε := by
    have hN_ge : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
    have hgt : Real.log (q 2 / ε) < 2 * Real.pi * c * (N : ℝ) := by
      have h1 : Real.log (q 2 / ε) < 2 * Real.pi * c * (N₂ : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * c)).1 hN₂
        linarith
      nlinarith [show 0 < 2 * Real.pi * c by positivity]
    have hqε_pos : 0 < q 2 / ε := div_pos hR_pos hε
    have hexp_gt : q 2 / ε < Real.exp (2 * Real.pi * c * (N : ℝ)) := by
      rw [← Real.exp_log hqε_pos]
      exact Real.exp_lt_exp.2 hgt
    have hs_inv : s = (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ := by
      simp only [s, Real.exp_neg]
    rw [hs_inv]
    have hpos_e : 0 < Real.exp (2 * Real.pi * c * (N : ℝ)) := Real.exp_pos _
    have h1 : q 2 < Real.exp (2 * Real.pi * c * (N : ℝ)) * ε := (div_lt_iff₀ hε).1 hexp_gt
    calc (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ * q 2
        < (Real.exp (2 * Real.pi * c * (N : ℝ)))⁻¹ * (Real.exp (2 * Real.pi * c * (N : ℝ)) * ε) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.2 hpos_e)
      _ = ε := by field_simp [ne_of_gt hpos_e]
  refine ⟨s * q 0, s * q 1, s * q 2, q 3, mul_pos hs_pos hR_pos, hR_lt,
    F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective (mul_pos hs_pos hR_pos) hα0 hαpi, ?_⟩
  intro k
  refine ⟨θ_base k + 2 * Real.pi * (N : ℝ), ?_, ?_⟩
  · have hN_ge : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N₁ N₂
    have h1 : θ₀ - mθ < 2 * Real.pi * (N₁ : ℝ) := by
      have := (div_lt_iff₀ h2pi_pos).1 hN₁
      linarith
    have h2 : mθ ≤ θ_base k := hmθ_le k
    nlinarith
  · have hscale_rect :
        rectQuadPos α (s * q 0) (s * q 1) (s * q 2) (q 3) k = (s * (P k).1, s * (P k).2) := by
      fin_cases k <;> (ext <;> simp [P, rectQuadPos] <;> ring)
    rw [hscale_rect, hbase k]
    unfold perturbedNoncircularExpSpiral
    dsimp only
    have hcos_shift : Real.cos (θ_base k + 2 * Real.pi * (N : ℝ)) = Real.cos (θ_base k) := by
      simpa [mul_comm] using Real.cos_add_nat_mul_two_pi (θ_base k) N
    have hsin_shift : Real.sin (θ_base k + 2 * Real.pi * (N : ℝ)) = Real.sin (θ_base k) := by
      simpa [mul_comm] using Real.sin_add_nat_mul_two_pi (θ_base k) N
    rw [hcos_shift, hsin_shift]
    have hexp_shift :
        Real.exp (-c * (θ_base k + 2 * Real.pi * (N : ℝ) +
          2 * Real.pi * δ (Real.cos (θ_base k), Real.sin (θ_base k)))) =
        s * Real.exp (-c * (θ_base k +
          2 * Real.pi * δ (Real.cos (θ_base k), Real.sin (θ_base k)))) := by
      simp only [s, ← Real.exp_add]
      congr 1; ring
    rw [hexp_shift]
    ext <;> ring

/-! ### Concrete End-to-End Instantiation: Polygonal $\ell^\infty$ Exponential Spiral ($M = 1$) -/

private lemma hasFDerivAt_neg_log_max_east {p : Pt} (hp : |p.2| < p.1) :
    HasFDerivAt (fun z : Pt => -Real.log (max |z.1| |z.2|)) (gradCLM (-(1 / p.1), 0)) p := by
  have hp1 : 0 < p.1 := lt_of_le_of_lt (abs_nonneg p.2) hp
  have hopen : IsOpen {z : Pt | |z.2| < z.1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst
  have hEq : (fun z : Pt => -Real.log (max |z.1| |z.2|)) =ᶠ[nhds p] (fun z : Pt => -Real.log z.1) := by
    filter_upwards [hopen.mem_nhds hp] with z hz
    have hz1 : 0 < z.1 := lt_of_le_of_lt (abs_nonneg z.2) hz
    rw [abs_of_pos hz1, max_eq_left (le_of_lt hz)]
  have hderiv : HasFDerivAt (fun z : Pt => -Real.log z.1) (gradCLM (-(1 / p.1), 0)) p := by
    have h1 := ((Real.hasDerivAt_log (ne_of_gt hp1)).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).neg
    have heq : -((p.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) = gradCLM (-(1 / p.1), 0) := by
      apply ContinuousLinearMap.ext; intro v
      simp [gradCLM_apply]
    rw [heq] at h1
    exact h1
  exact hderiv.congr_of_eventuallyEq hEq

private lemma hasFDerivAt_neg_log_max_north {p : Pt} (hp : |p.1| < p.2) :
    HasFDerivAt (fun z : Pt => -Real.log (max |z.1| |z.2|)) (gradCLM (0, -(1 / p.2))) p := by
  have hp2 : 0 < p.2 := lt_of_le_of_lt (abs_nonneg p.1) hp
  have hopen : IsOpen {z : Pt | |z.1| < z.2} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd
  have hEq : (fun z : Pt => -Real.log (max |z.1| |z.2|)) =ᶠ[nhds p] (fun z : Pt => -Real.log z.2) := by
    filter_upwards [hopen.mem_nhds hp] with z hz
    have hz2 : 0 < z.2 := lt_of_le_of_lt (abs_nonneg z.1) hz
    rw [abs_of_pos hz2, max_eq_right (le_of_lt hz)]
  have hderiv : HasFDerivAt (fun z : Pt => -Real.log z.2) (gradCLM (0, -(1 / p.2))) p := by
    have h1 := ((Real.hasDerivAt_log (ne_of_gt hp2)).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).neg
    have heq : -((p.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) = gradCLM (0, -(1 / p.2)) := by
      apply ContinuousLinearMap.ext; intro v
      simp [gradCLM_apply]
    rw [heq] at h1
    exact h1
  exact hderiv.congr_of_eventuallyEq hEq

private lemma hasFDerivAt_pt_congr {f : Pt → ℝ} {f₁ f₂ : Pt →L[ℝ] ℝ} {p : Pt}
    (h : HasFDerivAt f f₁ p) (heq : ∀ v : Pt, f₁ v = f₂ v) :
    HasFDerivAt f f₂ p := by
  have : f₁ = f₂ := ContinuousLinearMap.ext heq
  rwa [this] at h

private lemma hasFDerivAt_polarPhase {p : Pt} (hp1 : 0 < p.1) :
    HasFDerivAt (fun z : Pt => -(1 / (2 * Real.pi)) * Real.arctan (z.2 / z.1))
      (gradCLM (-(1 / (2 * Real.pi)) * (-(p.2 / (p.1 ^ 2 + p.2 ^ 2))),
                -(1 / (2 * Real.pi)) * (p.1 / (p.1 ^ 2 + p.2 ^ 2)))) p := by
  have hinv := (hasDerivAt_inv (ne_of_gt hp1)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hdiv := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => div_eq_mul_inv z.2 z.1)
  have hmul := ((Real.hasDerivAt_arctan (p.2 / p.1)).comp_hasFDerivAt p hdiv).const_mul
    (-(1 / (2 * Real.pi)))
  refine hasFDerivAt_pt_congr hmul fun v => ?_
  have hp1_ne : p.1 ≠ 0 := ne_of_gt hp1
  have hden_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
  have h1_ne : 1 + (p.2 / p.1) ^ 2 ≠ 0 := by positivity
  simp [gradCLM_apply]
  field_simp [hp1_ne, hden_ne, h1_ne]

private lemma continuousAt_sum_fin4 {f : Fin 4 → Vec4 → ℝ} {q : Vec4}
    (hf : ∀ i : Fin 4, ContinuousAt (f i) q) :
    ContinuousAt (fun x : Vec4 => ∑ i : Fin 4, f i x) q := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma continuous_rectQuadPos_vertex (α : ℝ) (k : Fin 4) :
    Continuous (fun q : Vec4 => rectQuadPos α (q 0) (q 1) (q 2) (q 3) k) := by
  have hc0 : Continuous (fun q : Vec4 => q 0) := continuous_apply 0
  have hc1 : Continuous (fun q : Vec4 => q 1) := continuous_apply 1
  have hc2 : Continuous (fun q : Vec4 => q 2) := continuous_apply 2
  have hc3 : Continuous (fun q : Vec4 => q 3) := continuous_apply 3
  fin_cases k
  · exact (hc0.add (hc2.mul (Real.continuous_cos.comp hc3))).prodMk
      (hc1.add (hc2.mul (Real.continuous_sin.comp hc3)))
  · exact (hc0.add (hc2.mul (Real.continuous_cos.comp (hc3.sub continuous_const)))).prodMk
      (hc1.add (hc2.mul (Real.continuous_sin.comp (hc3.sub continuous_const))))
  · exact (hc0.sub (hc2.mul (Real.continuous_cos.comp hc3))).prodMk
      (hc1.sub (hc2.mul (Real.continuous_sin.comp hc3)))
  · exact (hc0.sub (hc2.mul (Real.continuous_cos.comp (hc3.sub continuous_const)))).prodMk
      (hc1.sub (hc2.mul (Real.continuous_sin.comp (hc3.sub continuous_const))))

private lemma continuousAt_psiGradJac_entry (α : ℝ) {q : Vec4} {g : Vec4 → Quad}
    (hg : ∀ k : Fin 4, ContinuousAt (fun z => (g z k).1) q ∧ ContinuousAt (fun z => (g z k).2) q)
    (i j : Fin 4) :
    ContinuousAt (fun z : Vec4 => psiGradJac α (z 3) (z 2) (g z) i j) q := by
  have hc2 : ContinuousAt (fun z : Vec4 => z 2) q := (continuous_apply 2).continuousAt
  have hc3 : ContinuousAt (fun z : Vec4 => z 3) q := (continuous_apply 3).continuousAt
  have hcos0 : ContinuousAt (fun z : Vec4 => Real.cos (z 3)) q :=
    Real.continuous_cos.continuousAt.comp hc3
  have hsin0 : ContinuousAt (fun z : Vec4 => Real.sin (z 3)) q :=
    Real.continuous_sin.continuousAt.comp hc3
  have hcos1 : ContinuousAt (fun z : Vec4 => Real.cos (z 3 - α)) q :=
    Real.continuous_cos.continuousAt.comp (hc3.sub continuousAt_const)
  have hsin1 : ContinuousAt (fun z : Vec4 => Real.sin (z 3 - α)) q :=
    Real.continuous_sin.continuousAt.comp (hc3.sub continuousAt_const)
  fin_cases i <;> fin_cases j
  · exact (hg 0).1
  · exact (hg 0).2
  · exact (hcos0.mul (hg 0).1).add (hsin0.mul (hg 0).2)
  · exact hc2.mul ((hsin0.neg.mul (hg 0).1).add (hcos0.mul (hg 0).2))
  · exact (hg 1).1
  · exact (hg 1).2
  · exact (hcos1.mul (hg 1).1).add (hsin1.mul (hg 1).2)
  · exact hc2.mul ((hsin1.neg.mul (hg 1).1).add (hcos1.mul (hg 1).2))
  · exact (hg 2).1
  · exact (hg 2).2
  · exact (hcos0.neg.mul (hg 2).1).sub (hsin0.mul (hg 2).2)
  · exact hc2.mul ((hsin0.mul (hg 2).1).sub (hcos0.mul (hg 2).2))
  · exact (hg 3).1
  · exact (hg 3).2
  · exact (hcos1.neg.mul (hg 3).1).sub (hsin1.mul (hg 3).2)
  · exact hc2.mul ((hsin1.mul (hg 3).1).sub (hcos1.mul (hg 3).2))

/-- **Theorem 3.7 (Concrete End-to-End `M = 1` Polygonal $\ell^\infty$ Exponential Spiral)**:
For **EVERY** rectangle diagonal angle `α ∈ (0, π)`, there exists `c₀ > 0` such that for
**EVERY** decay rate `c ∈ (0, c₀)`, EVERY angle cutoff `θ₀ ∈ ℝ`, and EVERY radius bound `ε > 0`,
the single embedded polygonal $\ell^\infty$ exponential spiral
`Γ_{ℓ∞, c}(θ) = (e^{-c θ} / max(|cos θ|, |sin θ|)) (cos θ, sin θ)`
contains an exact non-degenerate inscribed rectangle of diagonal angle `α` and circumradius
`0 < R* < ε` with all four pairwise distinct vertices lying on `Γ_{ℓ∞, c}` at angles `θ_k ≥ θ₀`.
This connects `RigidityPDE.log_linf_square_foliation_nondegenerate`, `RigidityPDE.psiGradJac_hasFDerivAt`,
and `InvertedPicket.single_noncircular_exponential_spiral_M1` with zero abstract hypotheses. -/
theorem linf_exponential_spiral_inscribed_rectangles
    {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∀ (θ₀ : ℝ) {ε : ℝ}, 0 < ε →
        ∃ cx cy R_star a_star : ℝ,
          0 < R_star ∧ R_star < ε ∧
          F_rect α (rectQuadPos α cx cy R_star a_star) = 0 ∧
          Function.Injective (rectQuadPos α cx cy R_star a_star) ∧
          (∀ k : Fin 4, ∃ θ_k : ℝ, θ₀ ≤ θ_k ∧
            rectQuadPos α cx cy R_star a_star k =
              noncircularExpSpiral (fun p => max |p.1| |p.2|) c θ_k) := by
  let w : Pt → ℝ := fun p => max |p.1| |p.2|
  let u₀ : Pt → ℝ := fun p => -Real.log (w p)
  let v : Pt → ℝ := fun p => -(1 / (2 * Real.pi)) * Real.arctan (p.2 / p.1)
  set a₀ : ℝ := -Real.pi / 4 + α / 2
  let q₀ : Vec4 := ![1, 1, 1 / 2, a₀]
  let Pfun : Vec4 → Quad := fun q => rectQuadPos α (q 0) (q 1) (q 2) (q 3)
  have hP0_eq : Pfun q₀ = rectQuadPos α 1 1 (1 / 2) a₀ := rfl
  obtain ⟨hbox0, hE0, hN0, _, hdet_lb, hlb_pos⟩ :=
    log_linf_square_foliation_nondegenerate hα0 hαpi
  let gU : Vec4 → Quad := fun q =>
    ![(-(1 / (Pfun q 0).1), 0), (-(1 / (Pfun q 1).1), 0),
      (0, -(1 / (Pfun q 2).2)), (0, -(1 / (Pfun q 3).2))]
  let J₀ : Matrix (Fin 4) (Fin 4) ℝ := psiGradJac α (q₀ 3) (q₀ 2) (gU q₀)
  have hdet0_pos : 0 < J₀.det := lt_of_lt_of_le hlb_pos hdet_lb
  let L : Vec4 ≃L[ℝ] Vec4 := mat4EquivOfDetNeZero J₀ (ne_of_gt hdet0_pos)
  have hL_eq : (L : Vec4 →L[ℝ] Vec4) = mat4ToCLM J₀ := by ext x i; rfl
  set C₀ : ℝ := ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₀_le : ‖(L.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C₀ := by linarith
  -- Open neighborhood `U` of `q₀` staying inside the East/North cones and `[1/4, ∞)²`:
  let U : Set Vec4 :=
    {q | |(Pfun q 0).2| < (Pfun q 0).1 ∧ |(Pfun q 1).2| < (Pfun q 1).1 ∧
         |(Pfun q 2).1| < (Pfun q 2).2 ∧ |(Pfun q 3).1| < (Pfun q 3).2 ∧
         (1 / 4 : ℝ) < (Pfun q 0).1 ∧ (1 / 4 : ℝ) < (Pfun q 1).1 ∧
         (1 / 4 : ℝ) < (Pfun q 2).1 ∧ (1 / 4 : ℝ) < (Pfun q 3).1 ∧
         (1 / 4 : ℝ) < (Pfun q 2).2 ∧ (1 / 4 : ℝ) < (Pfun q 3).2}
  have hP_cont : ∀ k : Fin 4, Continuous (fun q : Vec4 => Pfun q k) :=
    continuous_rectQuadPos_vertex α
  have hU_open : IsOpen U := by
    refine (isOpen_lt (continuous_abs.comp (continuous_snd.comp (hP_cont 0)))
        (continuous_fst.comp (hP_cont 0))).inter <|
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp (hP_cont 1)))
        (continuous_fst.comp (hP_cont 1))).inter <|
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp (hP_cont 2)))
        (continuous_snd.comp (hP_cont 2))).inter <|
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp (hP_cont 3)))
        (continuous_snd.comp (hP_cont 3))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_fst.comp (hP_cont 0))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_fst.comp (hP_cont 1))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_fst.comp (hP_cont 2))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_fst.comp (hP_cont 3))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_snd.comp (hP_cont 2))).inter <|
      (isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) (continuous_snd.comp (hP_cont 3)))
  have hq0_U : q₀ ∈ U := by
    have hb : ∀ k : Fin 4, 1 / 2 ≤ (Pfun q₀ k).1 ∧ 1 / 2 ≤ (Pfun q₀ k).2 :=
      fun k => ⟨by simpa [hP0_eq] using (hbox0 k).1, by simpa [hP0_eq] using (hbox0 k).2.2.1⟩
    refine ⟨by simpa [hP0_eq] using hE0.1, by simpa [hP0_eq] using hE0.2,
      by simpa [hP0_eq] using hN0.1, by simpa [hP0_eq] using hN0.2,
      by linarith [(hb 0).1], by linarith [(hb 1).1],
      by linarith [(hb 2).1], by linarith [(hb 3).1],
      by linarith [(hb 2).2], by linarith [(hb 3).2]⟩
  have hU_x_pos : ∀ q ∈ U, ∀ k : Fin 4, 0 < (Pfun q k).1 := by
    intro q hqU k
    fin_cases k
    · exact lt_trans (by norm_num) hqU.2.2.2.2.1
    · exact lt_trans (by norm_num) hqU.2.2.2.2.2.1
    · exact lt_trans (by norm_num) hqU.2.2.2.2.2.2.1
    · exact lt_trans (by norm_num) hqU.2.2.2.2.2.2.2.1
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.1 hU_open q₀ hq0_U
  -- Derivative continuity for `u₀` at `q₀`: pick `r₂ > 0` so `‖J(q) - J₀‖ ≤ 1 / (4 * C₀)` on `B̄(q₀, r₂)`.
  set lam : ℝ := 1 / (4 * C₀)
  have hlam_pos : 0 < lam := by positivity
  let Jfun : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q => psiGradJac α (q 3) (q 2) (gU q)
  let φ : Vec4 → ℝ := fun q => ∑ i : Fin 4, ∑ j : Fin 4, |(Jfun q - J₀) i j|
  have hφ_cont : ContinuousAt φ q₀ := by
    have hP_pos0 : (Pfun q₀ 0).1 ≠ 0 := by linarith [hq0_U.2.2.2.2.1]
    have hP_pos1 : (Pfun q₀ 1).1 ≠ 0 := by linarith [hq0_U.2.2.2.2.2.1]
    have hP_pos2 : (Pfun q₀ 2).2 ≠ 0 := by linarith [hq0_U.2.2.2.2.2.2.2.2.1]
    have hP_pos3 : (Pfun q₀ 3).2 ≠ 0 := by linarith [hq0_U.2.2.2.2.2.2.2.2.2]
    have hgU_cont : ∀ k : Fin 4,
        ContinuousAt (fun z => (gU z k).1) q₀ ∧ ContinuousAt (fun z => (gU z k).2) q₀ := by
      intro k
      fin_cases k
      · exact ⟨(continuousAt_const.div (continuous_fst.comp (hP_cont 0)).continuousAt hP_pos0).neg,
               continuousAt_const⟩
      · exact ⟨(continuousAt_const.div (continuous_fst.comp (hP_cont 1)).continuousAt hP_pos1).neg,
               continuousAt_const⟩
      · exact ⟨continuousAt_const,
               (continuousAt_const.div (continuous_snd.comp (hP_cont 2)).continuousAt hP_pos2).neg⟩
      · exact ⟨continuousAt_const,
               (continuousAt_const.div (continuous_snd.comp (hP_cont 3)).continuousAt hP_pos3).neg⟩
    have hc_entry : ∀ i j : Fin 4, ContinuousAt (fun q => (Jfun q - J₀) i j) q₀ :=
      fun i j => (continuousAt_psiGradJac_entry α hgU_cont i j).sub continuousAt_const
    exact continuousAt_sum_fin4 fun i =>
      continuousAt_sum_fin4 fun j => continuous_abs.continuousAt.comp (hc_entry i j)
  have hφ0 : φ q₀ = 0 := by simp [φ, Jfun, J₀]
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousAt_iff.1 hφ_cont lam hlam_pos
  set r₀ : ℝ := min (min (r₁ / 2) (r₂ / 2)) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hr₀_lt_R : r₀ < q₀ 2 := by
    have h1 : r₀ ≤ 1 / 4 := min_le_right _ _
    have hq2 : q₀ 2 = 1 / 2 := rfl
    linarith
  have hball_sub_U : Metric.closedBall q₀ r₀ ⊆ U := by
    intro q hq
    apply hr₁_sub
    rw [Metric.mem_ball]
    have hle : r₀ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [Metric.mem_closedBall] at hq
    linarith
  -- Step 1: Remainder Lipschitz bound for `u₀` via Mean Value Theorem on `closedBall q₀ r₀`:
  have hLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖(evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x) -
       (evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y)‖ ≤
        lam * ‖x - y‖ := by
    let rem : Vec4 → Vec4 := fun q => evalFoliationOnRect α u₀ q - evalFoliationOnRect α u₀ q₀ - L (q - q₀)
    have hrem_fderiv : ∀ q ∈ Metric.closedBall q₀ r₀,
        HasFDerivWithinAt rem (mat4ToCLM (Jfun q - J₀)) (Metric.closedBall q₀ r₀) q := by
      intro q hq
      have hqU : q ∈ U := hball_sub_U hq
      have hu_at : ∀ k : Fin 4, HasFDerivAt u₀ (gradCLM (gU q k)) (Pfun q k) := by
        intro k
        fin_cases k
        · exact hasFDerivAt_neg_log_max_east hqU.1
        · exact hasFDerivAt_neg_log_max_east hqU.2.1
        · exact hasFDerivAt_neg_log_max_north hqU.2.2.1
        · exact hasFDerivAt_neg_log_max_north hqU.2.2.2.1
      have hΨ : HasFDerivAt (evalFoliationOnRect α u₀) (mat4ToCLM (Jfun q)) q :=
        psiGradJac_hasFDerivAt α u₀ q (gU q) hu_at
      have hlin : HasFDerivAt (fun x : Vec4 => L (x - q₀)) (mat4ToCLM J₀) q := by
        have h1 := (L : Vec4 →L[ℝ] Vec4).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q₀)
        have heq : (L : Vec4 →L[ℝ] Vec4).comp (ContinuousLinearMap.id ℝ Vec4) = mat4ToCLM J₀ := by
          ext z i; simp [hL_eq]
        rw [heq] at h1
        exact h1
      have hsub := (hΨ.sub_const (evalFoliationOnRect α u₀ q₀)).sub hlin
      rw [← mat4ToCLM_sub] at hsub
      exact hsub.hasFDerivWithinAt
    have hrem_bound : ∀ q ∈ Metric.closedBall q₀ r₀, ‖mat4ToCLM (Jfun q - J₀)‖ ≤ lam := by
      intro q hq
      have hle : dist q q₀ < r₂ := by
        have h1 : r₀ ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        rw [Metric.mem_closedBall] at hq
        linarith
      have hφ_lt := hr₂_bound hle
      rw [hφ0, Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hφ_lt
      exact (opNorm_mat4ToCLM_le _).trans (le_of_lt hφ_lt)
    intro x y hx hy
    have hx_mem : q₀ + x ∈ Metric.closedBall q₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hx
    have hy_mem : q₀ + y ∈ Metric.closedBall q₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hrem_fderiv hrem_bound
      (convex_closedBall q₀ r₀) hy_mem hx_mem
    have hdiff_eq : (q₀ + x) - (q₀ + y) = x - y := by abel
    have hrem_x : rem (q₀ + x) = evalFoliationOnRect α u₀ (q₀ + x) - evalFoliationOnRect α u₀ q₀ - L x := by
      simp [rem]
    have hrem_y : rem (q₀ + y) = evalFoliationOnRect α u₀ (q₀ + y) - evalFoliationOnRect α u₀ q₀ - L y := by
      simp [rem]
    rw [hrem_x, hrem_y, hdiff_eq] at hmvt
    exact hmvt
  -- Step 2: Lipschitz bound for `v(p) = -(1/(2π)) arctan(p.2/p.1)` on `closedBall q₀ r₀`:
  let gv : Pt → Pt := fun p =>
    (-(1 / (2 * Real.pi)) * (-(p.2 / (p.1 ^ 2 + p.2 ^ 2))),
     -(1 / (2 * Real.pi)) * (p.1 / (p.1 ^ 2 + p.2 ^ 2)))
  let Jvfun : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun q =>
    psiGradJac α (q 3) (q 2) (fun k => gv (Pfun q k))
  let ψ : Vec4 → ℝ := fun q => ∑ i : Fin 4, ∑ j : Fin 4, |(Jvfun q) i j|
  have hψ_cont : ContinuousOn ψ (Metric.closedBall q₀ r₀) := by
    intro q hq
    have hpx : ∀ k : Fin 4, 0 < (Pfun q k).1 := hU_x_pos q (hball_sub_U hq)
    have hden_ne : ∀ k : Fin 4, (Pfun q k).1 ^ 2 + (Pfun q k).2 ^ 2 ≠ 0 :=
      fun k => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hpx k)) (sq_nonneg _))
    have hgv_cont : ∀ k : Fin 4,
        ContinuousAt (fun z : Vec4 => (gv (Pfun z k)).1) q ∧
        ContinuousAt (fun z : Vec4 => (gv (Pfun z k)).2) q := by
      intro k
      have h1 : ContinuousAt (fun z : Vec4 => (Pfun z k).1) q :=
        (continuous_fst.comp (hP_cont k)).continuousAt
      have h2 : ContinuousAt (fun z : Vec4 => (Pfun z k).2) q :=
        (continuous_snd.comp (hP_cont k)).continuousAt
      have hd : ContinuousAt (fun z : Vec4 => (Pfun z k).1 ^ 2 + (Pfun z k).2 ^ 2) q :=
        (h1.pow 2).add (h2.pow 2)
      exact ⟨continuousAt_const.mul ((h2.div hd (hden_ne k)).neg),
             continuousAt_const.mul (h1.div hd (hden_ne k))⟩
    have hc_entry : ∀ i j : Fin 4, ContinuousAt (fun z => (Jvfun z) i j) q :=
      fun i j => continuousAt_psiGradJac_entry α hgv_cont i j
    exact (continuousAt_sum_fin4 fun i =>
      continuousAt_sum_fin4 fun j =>
        continuous_abs.continuousAt.comp (hc_entry i j)).continuousWithinAt
  obtain ⟨M_v, hMv⟩ := (isCompact_closedBall q₀ r₀).exists_bound_of_continuousOn hψ_cont
  set lam_v : ℝ := max M_v 0
  have hlamv_nn : 0 ≤ lam_v := le_max_right _ _
  have hvLip : ∀ x y : Vec4, ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
      ‖evalFoliationOnRect α v (q₀ + x) - evalFoliationOnRect α v (q₀ + y)‖ ≤
        lam_v * ‖x - y‖ := by
    have hv_fderiv : ∀ q ∈ Metric.closedBall q₀ r₀,
        HasFDerivWithinAt (evalFoliationOnRect α v) (mat4ToCLM (Jvfun q))
          (Metric.closedBall q₀ r₀) q := by
      intro q hq
      have hpx : ∀ k : Fin 4, 0 < (Pfun q k).1 := hU_x_pos q (hball_sub_U hq)
      exact (psiGradJac_hasFDerivAt α v q (fun k => gv (Pfun q k))
        (fun k => hasFDerivAt_polarPhase (hpx k))).hasFDerivWithinAt
    have hv_bound : ∀ q ∈ Metric.closedBall q₀ r₀, ‖mat4ToCLM (Jvfun q)‖ ≤ lam_v := by
      intro q hq
      have h1 := hMv q hq
      rw [Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      exact (opNorm_mat4ToCLM_le _).trans (h1.trans (le_max_left _ _))
    intro x y hx hy
    have hx_mem : q₀ + x ∈ Metric.closedBall q₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hx
    have hy_mem : q₀ + y ∈ Metric.closedBall q₀ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hv_fderiv hv_bound
      (convex_closedBall q₀ r₀) hy_mem hx_mem
    have hdiff_eq : (q₀ + x) - (q₀ + y) = x - y := by abel
    rwa [hdiff_eq] at hmvt
  -- Step 3: Explicit positive threshold `c₀ > 0` feeding into `single_noncircular_exponential_spiral_M1`!
  set η_v : ℝ := ‖evalFoliationOnRect α v q₀‖
  have hηv_nn : 0 ≤ η_v := norm_nonneg _
  set c₀ : ℝ :=
    min (1 / (8 * Real.pi * C₀ * (lam_v + 1)))
        (r₀ / (4 * Real.pi * C₀ * (η_v + 1 / 2)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀, hc₀_pos, fun c hc_pos hc_lt θ₀ ε hε => ?_⟩
  have hcontr : C₀ * (lam + lam_v * (2 * Real.pi * c)) ≤ 1 / 2 := by
    have hc1 : c ≤ 1 / (8 * Real.pi * C₀ * (lam_v + 1)) :=
      (le_of_lt hc_lt).trans (min_le_left _ _)
    have hmul : 8 * Real.pi * C₀ * (lam_v + 1) * c ≤ 1 := by
      have hpos : 0 < 8 * Real.pi * C₀ * (lam_v + 1) := by positivity
      have := (le_div_iff₀ hpos).1 hc1
      linarith
    have hClam : C₀ * lam = 1 / 4 := by
      simp only [lam]; field_simp [ne_of_gt hC₀_pos]
    have hterm : C₀ * (lam_v * (2 * Real.pi * c)) ≤ 1 / 4 := by
      have hle : C₀ * (lam_v * (2 * Real.pi * c)) ≤ C₀ * ((lam_v + 1) * (2 * Real.pi * c)) := by
        nlinarith [show 0 < 2 * Real.pi * c by positivity]
      linarith
    nlinarith
  have hamp : 2 * C₀ * (η_v + 1 / 2) ≤ (1 / (2 * Real.pi * c)) * r₀ := by
    have hc2 : c ≤ r₀ / (4 * Real.pi * C₀ * (η_v + 1 / 2)) :=
      (le_of_lt hc_lt).trans (min_le_right _ _)
    have hpos : 0 < 4 * Real.pi * C₀ * (η_v + 1 / 2) := by positivity
    have hmul : 4 * Real.pi * C₀ * (η_v + 1 / 2) * c ≤ r₀ := by
      have := (le_div_iff₀ hpos).1 hc2
      linarith
    have h2pic : 0 < 2 * Real.pi * c := by positivity
    have hEq : (1 / (2 * Real.pi * c)) * r₀ = r₀ / (2 * Real.pi * c) := by ring
    rw [hEq, le_div_iff₀ h2pic]
    linarith
  have hw_pos : ∀ p : Pt, 0 < p.1 → 0 < w p := fun p hp =>
    lt_of_lt_of_le (by rwa [abs_of_pos hp]) (le_max_left _ _)
  have hw_hom : ∀ s : ℝ, 0 < s → ∀ p : Pt, 0 < p.1 → w (s * p.1, s * p.2) = s * w p := by
    intro s hs p _
    simp only [w, abs_mul, abs_of_pos hs, mul_max_of_nonneg _ _ (le_of_lt hs)]
  have hright : ∀ q : Vec4, ‖q - q₀‖ ≤ r₀ → ∀ k : Fin 4, 0 < (Pfun q k).1 :=
    fun q hq => hU_x_pos q (hball_sub_U (by rwa [Metric.mem_closedBall, dist_eq_norm]))
  obtain ⟨cx, cy, R_star, a_star, hRpos, hRlt, hFrect, hinj, hon⟩ :=
    single_noncircular_exponential_spiral_M1 α w q₀ L
      hc_pos hC₀_pos (le_of_lt hr₀_pos) (le_of_lt hlam_pos) hlamv_nn hr₀_lt_R
      hw_pos hw_hom hright hC₀_le hLip (le_refl η_v) hvLip hcontr hamp θ₀ hε
  exact ⟨cx, cy, R_star, a_star, hRpos, hRlt, hFrect, hinj ⟨hα0, hαpi⟩, hon⟩

end RectRigidity
