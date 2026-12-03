import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
import RectRigidity.RectBasic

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

/-- Evaluate a planar foliation `u : Pt → ℝ` on the 4 vertices of the rectangle
`rectQuadPos α q₀ q₁ q₂ q₃` (`q = (cx, cy, R, a)`). -/
noncomputable def evalFoliationOnRect (α : ℝ) (u : Pt → ℝ) (q : Vec4) : Vec4 :=
  fun k => u (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k)

/-- **Theorem 3.3 (The Inverted 4D Picket-Fence Theorem)**:
Let `u : Pt → ℝ` be a planar foliation and `α ∈ ℝ` an arbitrary rectangle diagonal angle.
Suppose that at a base rectangle parameter `q₀ = (cx₀, cy₀, R₀, a₀)` with `R₀ > r₀ ≥ 0`,
the evaluation map `Ψ_α = evalFoliationOnRect α u` is approximated by an invertible linear map
`L : Vec4 ≃L[ℝ] Vec4` (`‖L⁻¹‖ ≤ C₀`) with remainder Lipschitz constant `lam` on `B̄(0, r₀)`
satisfying `C₀ * lam ≤ 1 / 2`.
Then for EVERY integer frequency `M ≥ 1` with `C₀ ≤ (M : ℝ) * r₀` (equivalently `1 / (2M) ≤ r₀ / (2 C₀)`),
there exists a non-degenerate rectangle `Q* = rectQuadPos α cx* cy* R* a*` (`F_rect α Q* = 0`,
`R* ≥ R₀ - r₀ > 0`) and integers `j : Fin 4 → ℤ` such that ALL FOUR vertices lie simultaneously
on the picket-fence level sets `u(Q*_k) = j_k / M`! -/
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
  have hq2_pos : 0 < (q₀ + x) 2 := by
    have hx2 : |x 2| ≤ r₀ := by
      have := (norm_le_pi_norm x 2).trans (hx_norm.trans hy_bound)
      simpa [Real.norm_eq_abs] using this
    have hx2_lo := (abs_le.1 hx2).1
    simp only [Pi.add_apply]
    linarith
  refine ⟨q₀ + x, j, hq2_pos, F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hq2_pos hα0 hαpi, ?_⟩
  intro k
  exact congrFun hx_sol k

/-- **Theorem 3.4 (Quantitative Non-Smooth Stability of the Inverted 4D Picket-Fence)**:
Under any possibly nowhere-differentiable Lipschitz perturbation `ũ = u + δu` whose evaluation
remainder `δΨ(q) = evalFoliationOnRect α ũ q - evalFoliationOnRect α u q` satisfies
`‖δΨ(q₀)‖ ≤ η₀` and `‖δΨ(q₀ + x) - δΨ(q₀ + y)‖ ≤ lam_δ * ‖x - y‖` on `B̄(0, r₀)` with
`C₀ * (lam + lam_δ) ≤ 1 / 2` and `2 * C₀ * (η₀ + 1 / (2M)) ≤ r₀`, the perturbed foliation `ũ`
STILL admits a non-degenerate inscribed rectangle hitting `ũ⁻¹((1/M) · ℤ)`. -/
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
  have hq2_pos : 0 < (q₀ + x) 2 := by
    have hx2 : |x 2| ≤ r₀ := by
      have := (norm_le_pi_norm x 2).trans (hx_norm.trans hy_tilde)
      simpa [Real.norm_eq_abs] using this
    have hx2_lo := (abs_le.1 hx2).1
    simp only [Pi.add_apply]
    linarith
  refine ⟨q₀ + x, j, hq2_pos, F_rect_rectQuadPos α _ _ _ _,
    fun ⟨hα0, hαpi⟩ => rectQuadPos_injective hq2_pos hα0 hαpi, ?_⟩
  intro k
  exact congrFun hx_sol k

end RectRigidity
