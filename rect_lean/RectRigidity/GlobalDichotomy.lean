import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
import RectRigidity.RectBasic

/-!
# GlobalDichotomy: Positive-Area (Osgood) Curves via Lebesgue Density & Winding-Number Blowup

This module formalizes the sixth core pillar of the paper — the global dichotomy for
arbitrary planar Jordan curves `γ ⊂ ℝ²`:

1. **Theorem 5.1 (`positive_density_ball_finite_config`) & Theorem 5.2 (`positive_area_inscribed_rectangles`)**:
   Using Mathlib's Lebesgue density theorem (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`),
   every measurable set `E ⊂ ℝ × ℝ` with strictly positive 2D Lebesgue measure (`0 < volume E`) —
   in particular every positive-area Osgood Jordan curve — admits a radius `R₀ > 0` such that
   for EVERY diagonal angle `α ∈ ℝ`, EVERY orientation `a ∈ ℝ`, and EVERY circumradius `R ∈ (0, R₀]`,
   the set of centers `c ∈ ℝ × ℝ` whose rectangle `rectQuadPos α c.1 c.2 R a` is inscribed in `E`
   has **strictly positive 2D Lebesgue measure** (and is therefore nonempty and uncountable).
2. **Theorem 5.3 (`liouville_shift_exact`)**:
   Exact translation invariance of the Liouville symplectic action for closed curves: shifting
   `γ ↦ γ + p` changes the integrand `½ (x y' - y x')` by the exact total derivative
   `d/dt (½ (p₁ y(t) - p₂ x(t)))`.
3. **Theorem 5.4 (`closing_chord_action_bound`)**:
   Closing an open curve segment with endpoints `q₁, q₂ ∈ B̄₂(p, ε)` by a straight chord adds
   at most `½ ε²` to the centered Liouville action around `p`.
4. **Theorem 5.5 (`winding_sup_blowup_lower_bound`)**:
   Quantitative Green–Chebyshev winding-number blowup: if a measurable winding-number function `W`
   on a measurable region `D` of area `volume D ≤ ENNReal.ofReal (π * ε²)` satisfies
   `|∫ z in D, W z| ≥ δ / 2` and `∀ z ∈ D, |W z| ≤ M`, then `M ≥ δ / (2 * π * ε²)`.
-/

namespace RectRigidity

open MeasureTheory Filter Topology

/-! ### 1. Positive-Area (Osgood) Curves via Lebesgue Density -/

/-- Volume of a closed `ℓ∞` ball (`[x₁ - r, x₁ + r] × [x₂ - r, x₂ + r]`) in `ℝ × ℝ` equals
`ENNReal.ofReal ((2 * r) ^ 2)` for `0 ≤ r`. -/
lemma volume_closedBall_pt (x : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  have hset : Metric.closedBall x r = Set.Icc (x.1 - r) (x.1 + r) ×ˢ Set.Icc (x.2 - r) (x.2 + r) := by
    ext p
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq,
      Set.mem_prod, Set.mem_Icc, abs_le]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hlen : ∀ a : ℝ, a + r - (a - r) = 2 * r := fun a => by ring
  rw [hlen, hlen, ← ENNReal.ofReal_mul (by linarith), sq]

/-- Helper: `ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b` for positive reals,
specialized to `1/4`, `1/16`, `15/16`. -/
lemma ennreal_ofReal_rat (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ENNReal.ofReal (a / b) = ENNReal.ofReal a / ENNReal.ofReal b :=
  ENNReal.ofReal_div_of_pos hb

/-- **Theorem 5.1 (Quantitative High-Density Ball Theorem for 4-Point Configurations)**:
If `E ⊂ ℝ × ℝ` is measurable and `closedBall x δ` (`δ > 0`) satisfies
`volume (E ∩ closedBall x δ) > (ENNReal.ofReal (15 / 16)) * volume (closedBall x δ)`, then for
ANY four displacement vectors `v : Fin 4 → Pt` with `∀ k, ‖v k‖ ≤ δ / 2`, the set of base points
`{p ∈ closedBall x (δ / 2) | ∀ k, p + v k ∈ E}` has **strictly positive 2D Lebesgue measure**. -/
theorem positive_density_ball_finite_config
    {E : Set Pt} (hE : MeasurableSet E) (x : Pt) {δ : ℝ} (hδ : 0 < δ)
    (hdens : ENNReal.ofReal (15 / 16) * volume (Metric.closedBall x δ) <
      volume (E ∩ Metric.closedBall x δ))
    (v : Fin 4 → Pt) (hv : ∀ k : Fin 4, ‖v k‖ ≤ δ / 2) :
    0 < volume {p ∈ Metric.closedBall x (δ / 2) | ∀ k : Fin 4, p + v k ∈ E} := by
  set B := Metric.closedBall x δ
  set B' := Metric.closedBall x (δ / 2)
  have hB_vol : volume B = ENNReal.ofReal ((2 * δ) ^ 2) := volume_closedBall_pt x (le_of_lt hδ)
  have hB'_vol : volume B' = ENNReal.ofReal ((2 * (δ / 2)) ^ 2) :=
    volume_closedBall_pt x (by linarith)
  have hB_fin : volume B ≠ ⊤ := by rw [hB_vol]; exact ENNReal.ofReal_ne_top
  have hB'_eq : volume B' = ENNReal.ofReal (1 / 4) * volume B := by
    rw [hB_vol, hB'_vol]
    have h4 : (2 * (δ / 2)) ^ 2 = (1 / 4 : ℝ) * (2 * δ) ^ 2 := by ring
    rw [h4, ENNReal.ofReal_mul (by norm_num)]
  -- Bound `volume (B \ E) < ENNReal.ofReal (1 / 16) * volume B`
  have hsplit : volume (E ∩ B) + volume (B \ E) = volume B := by
    have h1 := measure_inter_add_diff (μ := (volume : Measure Pt)) B hE
    simpa [Set.inter_comm] using h1
  have hcomp_lt : volume (B \ E) < ENNReal.ofReal (1 / 16) * volume B := by
    have hEB_fin : volume (E ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono Set.inter_subset_right)
    have hBE_fin : volume (B \ E) ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono Set.diff_subset)
    have h15_fin : ENNReal.ofReal (15 / 16) * volume B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin
    have h16_fin : ENNReal.ofReal (1 / 16) * volume B ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin
    rw [← ENNReal.toReal_lt_toReal hBE_fin h16_fin]
    have hdens_r : (ENNReal.ofReal (15 / 16) * volume B).toReal < (volume (E ∩ B)).toReal :=
      (ENNReal.toReal_lt_toReal h15_fin hEB_fin).2 hdens
    have hsplit_r : (volume (E ∩ B)).toReal + (volume (B \ E)).toReal = (volume B).toReal := by
      rw [← ENNReal.toReal_add hEB_fin hBE_fin, hsplit]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hdens_r ⊢
    linarith
  -- Bad set for each vertex `k`: `Bad k = {p ∈ B' | p + v k ∉ E} ⊆ (· + v k)⁻¹' (B \ E)`
  let Bad : Fin 4 → Set Pt := fun k => {p ∈ B' | p + v k ∉ E}
  have hBad_sub : ∀ k : Fin 4, Bad k ⊆ (fun p => p + v k) ⁻¹' (B \ E) := by
    intro k p ⟨hpB', hpnotE⟩
    refine ⟨?_, hpnotE⟩
    change dist (p + v k) x ≤ δ
    calc dist (p + v k) x
        ≤ dist (p + v k) p + dist p x := dist_triangle _ _ _
      _ = ‖v k‖ + dist p x := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ δ / 2 + δ / 2 := add_le_add (hv k) hpB'
      _ = δ := by ring
  have hBad_le : ∀ k : Fin 4, volume (Bad k) ≤ volume (B \ E) := by
    intro k
    calc volume (Bad k)
        ≤ volume ((fun p => p + v k) ⁻¹' (B \ E)) := measure_mono (hBad_sub k)
      _ = volume (B \ E) := by
          rw [Measure.volume_eq_prod]
          exact measure_preimage_add_right (volume.prod volume) (v k) (B \ E)
  -- Union of the 4 bad sets has measure `< volume B'`!
  have hU_lt : volume (⋃ k : Fin 4, Bad k) < volume B' := by
    have hsum : volume (⋃ k : Fin 4, Bad k) ≤ ∑ k : Fin 4, volume (Bad k) :=
      measure_iUnion_fintype_le volume Bad
    have h4le : ∑ k : Fin 4, volume (Bad k) ≤ ENNReal.ofReal 4 * volume (B \ E) := by
      calc ∑ k : Fin 4, volume (Bad k)
          ≤ ∑ _k : Fin 4, volume (B \ E) := Finset.sum_le_sum (fun k _ => hBad_le k)
        _ = 4 * volume (B \ E) := by simp
        _ = ENNReal.ofReal 4 * volume (B \ E) := by norm_num
    have h4lt : ENNReal.ofReal 4 * volume (B \ E) < volume B' := by
      have h4ne : ENNReal.ofReal 4 ≠ 0 := by norm_num
      have h4top : ENNReal.ofReal 4 ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : ENNReal.ofReal 4 * volume (B \ E) <
          ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 16) * volume B) := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_left h4ne h4top hcomp_lt
      have heq : ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 16) * volume B) = volume B' := by
        rw [hB'_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rwa [heq] at hmul
    exact lt_of_le_of_lt (hsum.trans h4le) h4lt
  -- Good set `G = {p ∈ B' | ∀ k, p + v k ∈ E}` satisfies `B' ⊆ G ∪ ⋃ k, Bad k`, hence `0 < volume G`!
  set Good := {p ∈ B' | ∀ k : Fin 4, p + v k ∈ E}
  have hcov : B' ⊆ Good ∪ ⋃ k : Fin 4, Bad k := by
    intro p hpB'
    by_cases hall : ∀ k : Fin 4, p + v k ∈ E
    · exact Or.inl ⟨hpB', hall⟩
    · have hex : ∃ k : Fin 4, p + v k ∉ E := by
        by_contra hnone
        exact hall (fun k => by by_contra hk; exact hnone ⟨k, hk⟩)
      obtain ⟨k, hk⟩ := hex
      exact Or.inr (Set.mem_iUnion.2 ⟨k, ⟨hpB', hk⟩⟩)
  by_contra hG0
  have hGzero : volume Good = 0 := le_antisymm (not_lt.1 hG0) bot_le
  have hB'_le : volume B' ≤ volume (⋃ k : Fin 4, Bad k) := by
    calc volume B'
        ≤ volume (Good ∪ ⋃ k : Fin 4, Bad k) := measure_mono hcov
      _ ≤ volume Good + volume (⋃ k : Fin 4, Bad k) := measure_union_le _ _
      _ = volume (⋃ k : Fin 4, Bad k) := by rw [hGzero, zero_add]
  exact not_lt_of_ge hB'_le hU_lt

/-- **Theorem 5.2 (Unconditional Positive-Area / Osgood Curve Inscribed Rectangle Theorem)**:
Let `E ⊂ ℝ × ℝ` be ANY measurable set with strictly positive 2D Lebesgue measure (`0 < volume E`)
— in particular any positive-area Osgood Jordan curve. Then there exists `R₀ > 0` such that
for **EVERY** diagonal angle `α ∈ ℝ`, **EVERY** orientation `a ∈ ℝ`, and **EVERY** circumradius
`R ∈ (0, R₀]`, the set of centers `c ∈ ℝ × ℝ` for which `rectQuadPos α c.1 c.2 R a` is inscribed
in `E` (`∀ k, rectQuadPos α c.1 c.2 R a k ∈ E`) has **strictly positive 2D Lebesgue measure**
(and hence `E` contains a continuum of inscribed rectangles of every aspect ratio and orientation). -/
theorem positive_area_inscribed_rectangles
    {E : Set Pt} (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (α a R : ℝ), 0 < R → R ≤ R₀ →
      0 < volume {c : Pt | ∀ k : Fin 4, rectQuadPos α c.1 c.2 R a k ∈ E} := by
  -- Step 1: By Mathlib's Lebesgue density theorem, find a density point `x`!
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure Pt) E 1
  have hres_ne : (volume.restrict E) ≠ 0 := by
    intro h0
    have : (volume.restrict E) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at this
    exact ne_of_gt hpos this
  haveI : NeBot (ae (volume.restrict E)) := ae_neBot.2 hres_ne
  obtain ⟨x, hx⟩ := hae.exists
  -- Apply the density limit to `w n = x`, `δ n = 1 / (n + 1 : ℝ)`!
  have hδ_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => Set.mem_Ioi.2 (by positivity))⟩
  have hmem : ∀ᶠ n : ℕ in atTop, x ∈ Metric.closedBall x (1 * ((1 : ℝ) / ((n : ℝ) + 1))) :=
    Eventually.of_forall (fun n => by
      rw [Metric.mem_closedBall, dist_self]; positivity)
  have hlim := hx (fun _ : ℕ => x) (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) hδ_tend hmem
  have hlt1 : ENNReal.ofReal (15 / 16) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hev := (tendsto_order.1 hlim).1 (ENNReal.ofReal (15 / 16)) hlt1
  obtain ⟨n, hn⟩ := hev.exists
  set δ : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hB_vol := volume_closedBall_pt x (le_of_lt hδ)
  have hB_pos : volume (Metric.closedBall x δ) ≠ 0 := by
    rw [hB_vol]
    exact ne_of_gt (ENNReal.ofReal_pos.2 (by positivity))
  have hB_fin : volume (Metric.closedBall x δ) ≠ ⊤ := by
    rw [hB_vol]; exact ENNReal.ofReal_ne_top
  have hdens : ENNReal.ofReal (15 / 16) * volume (Metric.closedBall x δ) <
      volume (E ∩ Metric.closedBall x δ) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hB_pos) (Or.inl hB_fin)] at hn
  -- Step 2: Choose `R₀ := δ / 2`! For every `α, a` and `R ∈ (0, R₀]`, all 4 vertex offsets
  -- `rectQuadPos α 0 0 R a k` have `ℓ∞` norm `≤ R ≤ δ / 2`!
  refine ⟨δ / 2, by linarith, fun α a R hR hRle => ?_⟩
  let v : Fin 4 → Pt := rectQuadPos α 0 0 R a
  have hv : ∀ k : Fin 4, ‖v k‖ ≤ δ / 2 := by
    intro k
    have hcos_le : ∀ t : ℝ, |R * Real.cos t| ≤ R := fun t => by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right (le_of_lt hR) (Real.abs_cos_le_one t)
    have hsin_le : ∀ t : ℝ, |R * Real.sin t| ≤ R := fun t => by
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right (le_of_lt hR) (Real.abs_sin_le_one t)
    rw [Prod.norm_def, max_le_iff]
    fin_cases k
    · change |0 + R * Real.cos a| ≤ δ / 2 ∧ |0 + R * Real.sin a| ≤ δ / 2
      rw [zero_add, zero_add]
      exact ⟨(hcos_le a).trans hRle, (hsin_le a).trans hRle⟩
    · change |0 + R * Real.cos (a - α)| ≤ δ / 2 ∧ |0 + R * Real.sin (a - α)| ≤ δ / 2
      rw [zero_add, zero_add]
      exact ⟨(hcos_le (a - α)).trans hRle, (hsin_le (a - α)).trans hRle⟩
    · change |0 - R * Real.cos a| ≤ δ / 2 ∧ |0 - R * Real.sin a| ≤ δ / 2
      rw [zero_sub, zero_sub, abs_neg, abs_neg]
      exact ⟨(hcos_le a).trans hRle, (hsin_le a).trans hRle⟩
    · change |0 - R * Real.cos (a - α)| ≤ δ / 2 ∧ |0 - R * Real.sin (a - α)| ≤ δ / 2
      rw [zero_sub, zero_sub, abs_neg, abs_neg]
      exact ⟨(hcos_le (a - α)).trans hRle, (hsin_le (a - α)).trans hRle⟩
  have hgood_pos := positive_density_ball_finite_config hE x hδ hdens v hv
  have hsub : {p ∈ Metric.closedBall x (δ / 2) | ∀ k : Fin 4, p + v k ∈ E} ⊆
      {c : Pt | ∀ k : Fin 4, rectQuadPos α c.1 c.2 R a k ∈ E} := by
    intro c ⟨_, hc⟩ k
    have hpt : c + v k = rectQuadPos α c.1 c.2 R a k := by
      fin_cases k
      · change (c.1 + (0 + R * Real.cos a), c.2 + (0 + R * Real.sin a)) =
          (c.1 + R * Real.cos a, c.2 + R * Real.sin a)
        simp
      · change (c.1 + (0 + R * Real.cos (a - α)), c.2 + (0 + R * Real.sin (a - α))) =
          (c.1 + R * Real.cos (a - α), c.2 + R * Real.sin (a - α))
        simp
      · change (c.1 + (0 - R * Real.cos a), c.2 + (0 - R * Real.sin a)) =
          (c.1 - R * Real.cos a, c.2 - R * Real.sin a)
        ext <;> ring
      · change (c.1 + (0 - R * Real.cos (a - α)), c.2 + (0 - R * Real.sin (a - α))) =
          (c.1 - R * Real.cos (a - α), c.2 - R * Real.sin (a - α))
        ext <;> ring
    rw [← hpt]
    exact hc k
  exact lt_of_lt_of_le hgood_pos (measure_mono hsub)

/-! ### 2. Liouville Symplectic Shift, Closing Chord Bound, and Green Winding-Number Blowup -/

/-- **Theorem 5.3 (Exact Liouville 1-Form Translation Identity)**:
Shifting any differentiable planar curve `γ(t) = (x(t), y(t))` by a constant vector `p = (p₁, p₂)`
changes the Liouville integrand `½ (x y' - y x')` by the exact total derivative
`d/dt (½ (p₁ y(t) - p₂ x(t)))`. Consequently, over any closed loop, the symplectic area
`∮ γ* λ` is identically translation-invariant! -/
theorem liouville_shift_exact
    (x y : ℝ → ℝ) (p : Pt) {t x' y' : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * (p.1 * y s - p.2 * x s))
      ((1 / 2 : ℝ) * ((x t + p.1) * y' - (y t + p.2) * x') -
       (1 / 2 : ℝ) * (x t * y' - y t * x')) t := by
  have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * (p.1 * y s - p.2 * x s))
      ((1 / 2 : ℝ) * (p.1 * y' - p.2 * x')) t :=
    ((hy.const_mul p.1).sub (hx.const_mul p.2)).const_mul (1 / 2 : ℝ)
  convert h1 using 1
  ring

/-- **Theorem 5.4 (Closing-Chord $O(\varepsilon^2)$ Symplectic Action Bound)**:
For any two endpoints `q₁, q₂ ∈ ℝ²` lying in the Euclidean `ε`-disk around `p`
(`(q₁.1 - p.1)² + (q₁.2 - p.2)² ≤ ε²` and `(q₂.1 - p.1)² + (q₂.2 - p.2)² ≤ ε²`),
the centered Liouville action of the straight closing segment from `q₁` to `q₂`,
`½ ((q₁.1 - p.1)(q₂.2 - p.2) - (q₁.2 - p.2)(q₂.1 - p.1))`, has absolute value at most `½ ε²`. -/
theorem closing_chord_action_bound (p q₁ q₂ : Pt) {ε : ℝ} (hε : 0 ≤ ε)
    (hq₁ : (q₁.1 - p.1) ^ 2 + (q₁.2 - p.2) ^ 2 ≤ ε ^ 2)
    (hq₂ : (q₂.1 - p.1) ^ 2 + (q₂.2 - p.2) ^ 2 ≤ ε ^ 2) :
    |(1 / 2 : ℝ) * ((q₁.1 - p.1) * (q₂.2 - p.2) - (q₁.2 - p.2) * (q₂.1 - p.1))| ≤
      (1 / 2 : ℝ) * ε ^ 2 := by
  set u1 := q₁.1 - p.1; set u2 := q₁.2 - p.2
  set v1 := q₂.1 - p.1; set v2 := q₂.2 - p.2
  have hlag : (u1 * v2 - u2 * v1) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    nlinarith [sq_nonneg (u1 * v1 + u2 * v2)]
  have hprod : (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) ≤ (ε ^ 2) ^ 2 := by
    have h2_nn : 0 ≤ v1 ^ 2 + v2 ^ 2 := by positivity
    have hε2_nn : 0 ≤ ε ^ 2 := by positivity
    calc (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2)
        ≤ ε ^ 2 * ε ^ 2 := mul_le_mul hq₁ hq₂ h2_nn hε2_nn
      _ = (ε ^ 2) ^ 2 := by ring
  have hdet_le : |u1 * v2 - u2 * v1| ≤ ε ^ 2 := by
    have hsq : |u1 * v2 - u2 * v1| ^ 2 ≤ (ε ^ 2) ^ 2 := by
      rw [sq_abs]; exact hlag.trans hprod
    nlinarith [abs_nonneg (u1 * v2 - u2 * v1), sq_nonneg ε]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **Theorem 5.5 (Quantitative Green–Chebyshev Winding-Number Blowup)**:
Suppose `W : Pt → ℝ` is a winding-number function on a measurable set `D ⊂ ℝ²` of
area `volume D ≤ ENNReal.ofReal (Real.pi * ε²)` (`ε > 0`) such that:
1. `δ / 2 ≤ |∫ z in D, W z|`, and
2. `∀ z ∈ D, |W z| ≤ M` (`M ≥ 0`).
Then necessarily `M ≥ δ / (2 * π * ε²)`.
In particular, as `ε_k → 0⁺` with fixed symplectic action gap `δ > 0`, the supremum winding
number `sup_{z ∈ D_k} |W_k(z)|` diverges at least quadratically (`≥ δ / (2 π ε_k²) → +∞`). -/
theorem winding_sup_blowup_lower_bound
    {D : Set Pt} {W : Pt → ℝ}
    {δ ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hvol : volume D ≤ ENNReal.ofReal (Real.pi * ε ^ 2))
    (hbound : ∀ z ∈ D, |W z| ≤ M)
    (hact : δ / 2 ≤ |∫ z in D, W z|) :
    δ / (2 * Real.pi * ε ^ 2) ≤ M := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harea_pos : 0 < Real.pi * ε ^ 2 := by positivity
  have hD_fin : volume D < ⊤ := lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
  have hreal_le : (volume D).toReal ≤ Real.pi * ε ^ 2 := by
    calc (volume D).toReal
        ≤ (ENNReal.ofReal (Real.pi * ε ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      _ = Real.pi * ε ^ 2 := ENNReal.toReal_ofReal (le_of_lt harea_pos)
  have hint_le : |∫ z in D, W z| ≤ M * (volume D).toReal := by
    have hnorm : ‖∫ z in D, W z‖ ≤ M * (volume D).toReal := by
      simpa [Measure.real] using
        norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure Pt)) (s := D) (f := W)
          (C := M) hD_fin (fun z hz => by simpa [Real.norm_eq_abs] using hbound z hz)
    simpa [Real.norm_eq_abs] using hnorm
  have hdelta_le : δ / 2 ≤ M * (Real.pi * ε ^ 2) := by
    calc δ / 2 ≤ |∫ z in D, W z| := hact
      _ ≤ M * (volume D).toReal := hint_le
      _ ≤ M * (Real.pi * ε ^ 2) := mul_le_mul_of_nonneg_left hreal_le hM
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi * ε ^ 2)]
  linarith

/-- **Theorem 5.6 (End-to-End Bridge from Concentrated Liouville Arc Action to Winding Blowup)**:
Combines `liouville_shift_exact`, `closing_chord_action_bound`, and `winding_sup_blowup_lower_bound`:
if a `C¹` arc `(x, y)` on `[t₁, t₂]` has endpoints `q₁ = (x t₁, y t₁)` and `q₂ = (x t₂, y t₂)`
in the Euclidean `ε`-disk `B̄₂(p, ε)` and uncentered Liouville action
`|∫ t in t₁..t₂, ½ (x(t) y'(t) - y(t) x'(t))| ≥ δ`, with `√(p₁² + p₂²) · ε + ½ ε² ≤ δ / 2`,
then closing the `p`-centered arc with the straight segment from `q₂` to `q₁` preserves at least
`δ / 2` of centered symplectic action, and any winding-number density `W` on `D`
(`volume D ≤ π ε²`, `|W| ≤ M`) satisfying Green's identity must obey `M ≥ δ / (2 π ε²)`! -/
theorem liouville_arc_to_winding_blowup
    (x y x' y' : ℝ → ℝ) (p : Pt) {t₁ t₂ δ ε M : ℝ}
    {D : Set Pt} {W : Pt → ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M)
    (hx : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Set.uIcc t₁ t₂, HasDerivAt y (y' t) t)
    (hint_orig : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * (x t * y' t - y t * x' t)) volume t₁ t₂)
    (hint_cent : IntervalIntegrable
      (fun t => (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t)) volume t₁ t₂)
    (hq₁ : (x t₁ - p.1) ^ 2 + (y t₁ - p.2) ^ 2 ≤ ε ^ 2)
    (hq₂ : (x t₂ - p.1) ^ 2 + (y t₂ - p.2) ^ 2 ≤ ε ^ 2)
    (hact_orig : δ ≤ |∫ t in t₁..t₂, (1 / 2 : ℝ) * (x t * y' t - y t * x' t)|)
    (hsmall : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * ε + (1 / 2 : ℝ) * ε ^ 2 ≤ δ / 2)
    (hvol : volume D ≤ ENNReal.ofReal (Real.pi * ε ^ 2))
    (hbound : ∀ z ∈ D, |W z| ≤ M)
    (hgreen : (∫ z in D, W z) =
      (∫ t in t₁..t₂, (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t)) +
      (1 / 2 : ℝ) * ((x t₂ - p.1) * (y t₁ - p.2) - (y t₂ - p.2) * (x t₁ - p.1))) :
    δ / 2 ≤ |∫ z in D, W z| ∧ δ / (2 * Real.pi * ε ^ 2) ≤ M := by
  let F : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (p.1 * (y s - p.2) - p.2 * (x s - p.1))
  have hF_deriv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt F
        ((1 / 2 : ℝ) * (x t * y' t - y t * x' t) -
         (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t)) t := by
    intro t ht
    have hxc : HasDerivAt (fun s => x s - p.1) (x' t) t := (hx t ht).sub_const p.1
    have hyc : HasDerivAt (fun s => y s - p.2) (y' t) t := (hy t ht).sub_const p.2
    have hsh := liouville_shift_exact (fun s => x s - p.1) (fun s => y s - p.2) p hxc hyc
    convert hsh using 1
    ring
  have hftc :
      (∫ t in t₁..t₂,
        ((1 / 2 : ℝ) * (x t * y' t - y t * x' t) -
         (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t))) = F t₂ - F t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_orig.sub hint_cent)
  have hsub_int :
      (∫ t in t₁..t₂, (1 / 2 : ℝ) * (x t * y' t - y t * x' t)) -
      (∫ t in t₁..t₂, (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t)) = F t₂ - F t₁ := by
    rw [← intervalIntegral.integral_sub hint_orig hint_cent]
    exact hftc
  have hshift_bound : |F t₂ - F t₁| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * ε := by
    set dx := x t₂ - x t₁
    set dy := y t₂ - y t₁
    have hFdiff : F t₂ - F t₁ = (1 / 2 : ℝ) * (p.1 * dy - p.2 * dx) := by
      simp only [F, dx, dy]; ring
    have hdist_sq : dx ^ 2 + dy ^ 2 ≤ 4 * ε ^ 2 := by
      have h1 : dx = (x t₂ - p.1) - (x t₁ - p.1) := by simp only [dx]; ring
      have h2 : dy = (y t₂ - p.2) - (y t₁ - p.2) := by simp only [dy]; ring
      rw [h1, h2]
      nlinarith [sq_nonneg ((x t₂ - p.1) + (x t₁ - p.1)),
                 sq_nonneg ((y t₂ - p.2) + (y t₁ - p.2))]
    have hcs : (p.1 * dy - p.2 * dx) ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) * (dx ^ 2 + dy ^ 2) := by
      nlinarith [sq_nonneg (p.1 * dx + p.2 * dy)]
    have hsq : |F t₂ - F t₁| ^ 2 ≤ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * ε) ^ 2 := by
      rw [sq_abs, hFdiff, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hp_nn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      have hprod : (p.1 ^ 2 + p.2 ^ 2) * (dx ^ 2 + dy ^ 2) ≤ (p.1 ^ 2 + p.2 ^ 2) * (4 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hdist_sq hp_nn
      nlinarith
    have hrhs_nn : 0 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) * ε := by positivity
    nlinarith [abs_nonneg (F t₂ - F t₁)]
  have hchord_bound :
      |(1 / 2 : ℝ) * ((x t₂ - p.1) * (y t₁ - p.2) - (y t₂ - p.2) * (x t₁ - p.1))| ≤
        (1 / 2 : ℝ) * ε ^ 2 :=
    closing_chord_action_bound p (x t₂, y t₂) (x t₁, y t₁) (le_of_lt hε) hq₂ hq₁
  have hact_closed : δ / 2 ≤ |∫ z in D, W z| := by
    set A_orig := ∫ t in t₁..t₂, (1 / 2 : ℝ) * (x t * y' t - y t * x' t)
    set A_cent := ∫ t in t₁..t₂, (1 / 2 : ℝ) * ((x t - p.1) * y' t - (y t - p.2) * x' t)
    set A_chord := (1 / 2 : ℝ) * ((x t₂ - p.1) * (y t₁ - p.2) - (y t₂ - p.2) * (x t₁ - p.1))
    have hdecomp : A_orig = (A_cent + A_chord) + (F t₂ - F t₁) - A_chord := by linarith
    have htri : |A_orig| ≤ |A_cent + A_chord| + |F t₂ - F t₁| + |A_chord| := by
      calc |A_orig| = |(A_cent + A_chord) + ((F t₂ - F t₁) - A_chord)| := by
              congr 1; linarith
        _ ≤ |A_cent + A_chord| + |(F t₂ - F t₁) - A_chord| := abs_add_le _ _
        _ ≤ |A_cent + A_chord| + (|F t₂ - F t₁| + |A_chord|) := by
              linarith [abs_sub (F t₂ - F t₁) A_chord]
        _ = |A_cent + A_chord| + |F t₂ - F t₁| + |A_chord| := by ring
    rw [hgreen]
    change δ / 2 ≤ |A_cent + A_chord|
    linarith
  exact ⟨hact_closed, winding_sup_blowup_lower_bound hε hM hvol hbound hact_closed⟩

end RectRigidity
