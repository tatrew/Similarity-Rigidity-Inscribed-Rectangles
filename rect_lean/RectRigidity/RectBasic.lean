import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# RectBasic: 4D Rectangle Intersection Operator, Exact Trigonometric Jacobian, and Similarity Obstruction

This module establishes the 4D torus-intersection formulation of the inscribed rectangle problem
for an arbitrary diagonal angle `α ∈ (0, π)` (aspect ratio `tan(α / 2)`):

1. **Linear 4D rectangle operator (`F_rect`)**: encodes `(P₀ + P₂)/2 = (P₁ + P₃)/2` and
   `P₂ - P₀ = R_α (P₃ - P₁)` (intersection of the 4D torus `S = Φ(γ × γ)` with its rotated copy
   `R_α(S)`).
2. **Universal parallelogram identity (`rect_parallelogram_identity`)**: every rectangle of any
   aspect ratio satisfies `‖P₀‖₂² + ‖P₂‖₂² = ‖P₁‖₂² + ‖P₃‖₂²`.
3. **Theorem 1.1 (`det_rectMat_trig`)**: exact trigonometric determinant identity for the `4 × 4`
   rectangle Jacobian `L_α(u₀, u₁, u₂, u₃)` for all `α ∈ ℝ`:
   `det L_α = 2 (∏ r_k) (sin(a₀ - a₂) sin(a₁ - a₃) + cos(a₀ - a₂) cos(a₁ - a₃) cos α - cos(a₀ + a₂ - a₁ - a₃ - α))`.
4. **Theorem 1.2 (`det_rectMat_similarity_obstruction`)**: unified similarity degeneracy — for
   *any* rectangle `Q` (`F_rect α Q = 0`) and *any* 1-parameter similarity generator `(a, b) ∈ ℝ²`
   (covering homothety `(1, 0)`, rotation `(0, 1)`, and equiangular logarithmic spiral flows
   `(-c, 1)` simultaneously), `det L_α(a Q + b Q^⊥) = 0` identically.
5. **Theorem 1.3 (`lemma_4D_rect_contraction`)**: Banach contraction lemma for arbitrary
   aspect-ratio rectangles `α ∈ (0, π)`.
-/

namespace RectRigidity

/-- Planar point in `ℝ²`. -/
abbrev Pt := ℝ × ℝ

/-- 4-dimensional real vector with Mathlib's sup (`ℓ∞`) norm. -/
abbrev Vec4 := Fin 4 → ℝ

/-- Quadruple of planar points. -/
abbrev Quad := Fin 4 → Pt

/-- Planar rotation by angle `α`. -/
noncomputable def rot2 (α : ℝ) (p : Pt) : Pt :=
  (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)

/-- Linear 4D rectangle intersection operator `F_rect α : (ℝ²)⁴ → ℝ⁴` encoding
`P₀ - P₁ + P₂ - P₃ = 0` (common diagonal midpoint) and
`(P₂ - P₀) - R_α(P₃ - P₁) = 0` (equal diagonal lengths with angle `α`, aspect ratio `tan(α/2)`). -/
noncomputable def F_rect (α : ℝ) (P : Quad) : Vec4 :=
  ![ (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1,
     (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2,
     ((P 2).1 - (P 0).1) - (Real.cos α * ((P 3).1 - (P 1).1) - Real.sin α * ((P 3).2 - (P 1).2)),
     ((P 2).2 - (P 0).2) - (Real.sin α * ((P 3).1 - (P 1).1) + Real.cos α * ((P 3).2 - (P 1).2)) ]

/-- Explicit circumcenter-radius-angle rectangle constructor `rectQuadPos α cx cy R a`:
vertices `c + R e_r(a), c + R e_r(a - α), c - R e_r(a), c - R e_r(a - α)`, oriented so that
`P₂ - P₀ = R_α (P₃ - P₁)` and hence `F_rect α (rectQuadPos α cx cy R a) = 0`. -/
noncomputable def rectQuadPos (α cx cy R a : ℝ) : Quad :=
  ![ (cx + R * Real.cos a, cy + R * Real.sin a),
     (cx + R * Real.cos (a - α), cy + R * Real.sin (a - α)),
     (cx - R * Real.cos a, cy - R * Real.sin a),
     (cx - R * Real.cos (a - α), cy - R * Real.sin (a - α)) ]

/-- Evaluate a planar foliation `u : Pt → ℝ` on the 4 vertices of the rectangle
`rectQuadPos α (q 0) (q 1) (q 2) (q 3)` (`q = (cx, cy, R, a)`). -/
noncomputable def evalFoliationOnRect (α : ℝ) (u : Pt → ℝ) (q : Vec4) : Vec4 :=
  fun k => u (rectQuadPos α (q 0) (q 1) (q 2) (q 3) k)

lemma F_rect_rectQuadPos (α cx cy R a : ℝ) :
    F_rect α (rectQuadPos α cx cy R a) = 0 := by
  ext i
  fin_cases i
  · change (cx + R * Real.cos a) - (cx + R * Real.cos (a - α)) +
      (cx - R * Real.cos a) - (cx - R * Real.cos (a - α)) = 0
    ring
  · change (cy + R * Real.sin a) - (cy + R * Real.sin (a - α)) +
      (cy - R * Real.sin a) - (cy - R * Real.sin (a - α)) = 0
    ring
  · change ((cx - R * Real.cos a) - (cx + R * Real.cos a)) -
      (Real.cos α * ((cx - R * Real.cos (a - α)) - (cx + R * Real.cos (a - α))) -
       Real.sin α * ((cy - R * Real.sin (a - α)) - (cy + R * Real.sin (a - α)))) = 0
    rw [Real.cos_sub, Real.sin_sub]
    have htrig := Real.cos_sq_add_sin_sq α
    linear_combination 2 * R * Real.cos a * htrig
  · change ((cy - R * Real.sin a) - (cy + R * Real.sin a)) -
      (Real.sin α * ((cx - R * Real.cos (a - α)) - (cx + R * Real.cos (a - α))) +
       Real.cos α * ((cy - R * Real.sin (a - α)) - (cy + R * Real.sin (a - α)))) = 0
    rw [Real.cos_sub, Real.sin_sub]
    have htrig := Real.cos_sq_add_sin_sq α
    linear_combination 2 * R * Real.sin a * htrig

/-- Rotating `rectQuadPos α cx cy R a` by angle `φ` around the origin rotates the circumcenter
by `φ` and shifts the orientation angle to `a + φ`, preserving the circumradius `R`. -/
lemma rot2_rectQuadPos (φ α cx cy R a : ℝ) :
    (fun k => rot2 φ (rectQuadPos α cx cy R a k)) =
      rectQuadPos α (rot2 φ (cx, cy)).1 (rot2 φ (cx, cy)).2 R (a + φ) := by
  ext k
  · fin_cases k
    · change Real.cos φ * (cx + R * Real.cos a) - Real.sin φ * (cy + R * Real.sin a) =
        (Real.cos φ * cx - Real.sin φ * cy) + R * Real.cos (a + φ)
      rw [Real.cos_add]; ring
    · change Real.cos φ * (cx + R * Real.cos (a - α)) - Real.sin φ * (cy + R * Real.sin (a - α)) =
        (Real.cos φ * cx - Real.sin φ * cy) + R * Real.cos (a + φ - α)
      have harg : a + φ - α = (a - α) + φ := by ring
      rw [harg, Real.cos_add]; ring
    · change Real.cos φ * (cx - R * Real.cos a) - Real.sin φ * (cy - R * Real.sin a) =
        (Real.cos φ * cx - Real.sin φ * cy) - R * Real.cos (a + φ)
      rw [Real.cos_add]; ring
    · change Real.cos φ * (cx - R * Real.cos (a - α)) - Real.sin φ * (cy - R * Real.sin (a - α)) =
        (Real.cos φ * cx - Real.sin φ * cy) - R * Real.cos (a + φ - α)
      have harg : a + φ - α = (a - α) + φ := by ring
      rw [harg, Real.cos_add]; ring
  · fin_cases k
    · change Real.sin φ * (cx + R * Real.cos a) + Real.cos φ * (cy + R * Real.sin a) =
        (Real.sin φ * cx + Real.cos φ * cy) + R * Real.sin (a + φ)
      rw [Real.sin_add]; ring
    · change Real.sin φ * (cx + R * Real.cos (a - α)) + Real.cos φ * (cy + R * Real.sin (a - α)) =
        (Real.sin φ * cx + Real.cos φ * cy) + R * Real.sin (a + φ - α)
      have harg : a + φ - α = (a - α) + φ := by ring
      rw [harg, Real.sin_add]; ring
    · change Real.sin φ * (cx - R * Real.cos a) + Real.cos φ * (cy - R * Real.sin a) =
        (Real.sin φ * cx + Real.cos φ * cy) - R * Real.sin (a + φ)
      rw [Real.sin_add]; ring
    · change Real.sin φ * (cx - R * Real.cos (a - α)) + Real.cos φ * (cy - R * Real.sin (a - α)) =
        (Real.sin φ * cx + Real.cos φ * cy) - R * Real.sin (a + φ - α)
      have harg : a + φ - α = (a - α) + φ := by ring
      rw [harg, Real.sin_add]; ring

/-- Non-degeneracy: whenever `R > 0` and `α ∈ (0, π)`, all four vertices of
`rectQuadPos α cx cy R a` are pairwise distinct. -/
theorem rectQuadPos_injective {α cx cy R a : ℝ}
    (hR : 0 < R) (hα0 : 0 < α) (hαpi : α < Real.pi) :
    Function.Injective (rectQuadPos α cx cy R a) := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hdiff_unit : ∀ (s1 s2 : ℝ), s1 ^ 2 = 1 → s2 ^ 2 = 1 →
      (s1 * Real.cos a = s2 * Real.cos (a - α) ∧ s1 * Real.sin a = s2 * Real.sin (a - α)) →
      False := by
    intro s1 s2 hs1 hs2 ⟨hc, hs⟩
    have hcross : s1 * s2 * Real.sin α = 0 := by
      have h1 : Real.sin α = Real.sin (a - (a - α)) := by ring_nf
      rw [h1, Real.sin_sub]
      linear_combination s2 * Real.cos (a - α) * hs - s2 * Real.sin (a - α) * hc
    have hs1_ne : s1 ≠ 0 := fun h => by rw [h] at hs1; norm_num at hs1
    have hs2_ne : s2 ≠ 0 := fun h => by rw [h] at hs2; norm_num at hs2
    exact mul_ne_zero (mul_ne_zero hs1_ne hs2_ne) (ne_of_gt hsin_pos) hcross
  have hanti : ∀ (t : ℝ), (Real.cos t = -Real.cos t ∧ Real.sin t = -Real.sin t) → False := by
    intro t ⟨hc, hs⟩
    have hc0 : Real.cos t = 0 := by linarith
    have hs0 : Real.sin t = 0 := by linarith
    have h1 := Real.cos_sq_add_sin_sq t
    rw [hc0, hs0] at h1
    norm_num at h1
  intro i j hij
  have hx := congrArg Prod.fst hij
  have hy := congrArg Prod.snd hij
  fin_cases i <;> fin_cases j <;> try rfl
  · -- 0 = 1
    exfalso; apply hdiff_unit 1 1 (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 0 = 2
    exfalso; apply hanti a
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 0 = 3
    exfalso; apply hdiff_unit 1 (-1) (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 1 = 0
    exfalso; apply hdiff_unit 1 1 (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 1 = 2
    exfalso; apply hdiff_unit (-1) 1 (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 1 = 3
    exfalso; apply hanti (a - α)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 2 = 0
    exfalso; apply hanti a
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 2 = 1
    exfalso; apply hdiff_unit (-1) 1 (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 2 = 3
    exfalso; apply hdiff_unit (-1) (-1) (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 3 = 0
    exfalso; apply hdiff_unit 1 (-1) (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 3 = 1
    exfalso; apply hanti (a - α)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩
  · -- 3 = 2
    exfalso; apply hdiff_unit (-1) (-1) (by norm_num) (by norm_num)
    exact ⟨mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hx; linarith),
           mul_left_cancel₀ hR_ne (by dsimp [rectQuadPos] at hy; linarith)⟩

/-- **Universal Parallelogram Identity**: Every rectangle `F_rect α P = 0` of any aspect ratio
satisfies `‖P₀‖₂² + ‖P₂‖₂² = ‖P₁‖₂² + ‖P₃‖₂²`. -/
theorem rect_parallelogram_identity {α : ℝ} {P : Quad} (hP : F_rect α P = 0) :
    ((P 0).1 ^ 2 + (P 0).2 ^ 2) + ((P 2).1 ^ 2 + (P 2).2 ^ 2) =
      ((P 1).1 ^ 2 + (P 1).2 ^ 2) + ((P 3).1 ^ 2 + (P 3).2 ^ 2) := by
  have h0 : (P 0).1 - (P 1).1 + (P 2).1 - (P 3).1 = 0 := by simpa [F_rect] using congrFun hP 0
  have h1 : (P 0).2 - (P 1).2 + (P 2).2 - (P 3).2 = 0 := by simpa [F_rect] using congrFun hP 1
  have h2' : ((P 2).1 - (P 0).1) -
      (Real.cos α * ((P 3).1 - (P 1).1) - Real.sin α * ((P 3).2 - (P 1).2)) = 0 := by
    simpa [F_rect] using congrFun hP 2
  have h3' : ((P 2).2 - (P 0).2) -
      (Real.sin α * ((P 3).1 - (P 1).1) + Real.cos α * ((P 3).2 - (P 1).2)) = 0 := by
    simpa [F_rect] using congrFun hP 3
  have h2 : (P 2).1 - (P 0).1 =
      Real.cos α * ((P 3).1 - (P 1).1) - Real.sin α * ((P 3).2 - (P 1).2) := by linarith
  have h3 : (P 2).2 - (P 0).2 =
      Real.sin α * ((P 3).1 - (P 1).1) + Real.cos α * ((P 3).2 - (P 1).2) := by linarith
  have hdiag : ((P 2).1 - (P 0).1) ^ 2 + ((P 2).2 - (P 0).2) ^ 2 =
      ((P 3).1 - (P 1).1) ^ 2 + ((P 3).2 - (P 1).2) ^ 2 := by
    rw [h2, h3]
    have htrig := Real.cos_sq_add_sin_sq α
    calc (Real.cos α * ((P 3).1 - (P 1).1) - Real.sin α * ((P 3).2 - (P 1).2)) ^ 2 +
         (Real.sin α * ((P 3).1 - (P 1).1) + Real.cos α * ((P 3).2 - (P 1).2)) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) *
            (((P 3).1 - (P 1).1) ^ 2 + ((P 3).2 - (P 1).2) ^ 2) := by ring
      _ = ((P 3).1 - (P 1).1) ^ 2 + ((P 3).2 - (P 1).2) ^ 2 := by rw [htrig, one_mul]
  linear_combination (hdiag + ((P 0).1 + (P 2).1 + (P 1).1 + (P 3).1) * h0 +
    ((P 0).2 + (P 2).2 + (P 1).2 + (P 3).2) * h1) / 2

/-- Linearity of `F_rect α`: addition. -/
lemma F_rect_add (α : ℝ) (P Q : Quad) :
    F_rect α (fun k => ((P k).1 + (Q k).1, (P k).2 + (Q k).2)) =
      F_rect α P + F_rect α Q := by
  ext i
  fin_cases i <;> simp [F_rect] <;> ring

/-- Linearity of `F_rect α`: subtraction. -/
lemma F_rect_sub (α : ℝ) (P Q : Quad) :
    F_rect α (fun k => ((P k).1 - (Q k).1, (P k).2 - (Q k).2)) =
      F_rect α P - F_rect α Q := by
  ext i
  fin_cases i <;> simp [F_rect] <;> ring

/-- `ℓ∞` operator bound on `F_rect α`: `‖F_rect α E‖ ≤ 6 * M` whenever `∀ k, |E k .1| ≤ M ∧ |E k .2| ≤ M`. -/
lemma norm_F_rect_le (α : ℝ) (E : Quad) {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ k : Fin 4, |(E k).1| ≤ M ∧ |(E k).2| ≤ M) :
    ‖F_rect α E‖ ≤ 6 * M := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have hcos : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hsin : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  fin_cases i
  · change |(E 0).1 - (E 1).1 + (E 2).1 - (E 3).1| ≤ 6 * M
    have h0 := abs_le.1 (hE 0).1; have h1 := abs_le.1 (hE 1).1
    have h2 := abs_le.1 (hE 2).1; have h3 := abs_le.1 (hE 3).1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · change |(E 0).2 - (E 1).2 + (E 2).2 - (E 3).2| ≤ 6 * M
    have h0 := abs_le.1 (hE 0).2; have h1 := abs_le.1 (hE 1).2
    have h2 := abs_le.1 (hE 2).2; have h3 := abs_le.1 (hE 3).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · change |((E 2).1 - (E 0).1) -
      (Real.cos α * ((E 3).1 - (E 1).1) - Real.sin α * ((E 3).2 - (E 1).2))| ≤ 6 * M
    have h20 : |(E 2).1 - (E 0).1| ≤ 2 * M := by
      have ha := abs_le.1 (hE 2).1; have hb := abs_le.1 (hE 0).1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h31x : |(E 3).1 - (E 1).1| ≤ 2 * M := by
      have ha := abs_le.1 (hE 3).1; have hb := abs_le.1 (hE 1).1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h31y : |(E 3).2 - (E 1).2| ≤ 2 * M := by
      have ha := abs_le.1 (hE 3).2; have hb := abs_le.1 (hE 1).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcx : |Real.cos α * ((E 3).1 - (E 1).1)| ≤ 2 * M := by
      rw [abs_mul]; exact (mul_le_mul hcos h31x (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hsy : |Real.sin α * ((E 3).2 - (E 1).2)| ≤ 2 * M := by
      rw [abs_mul]; exact (mul_le_mul hsin h31y (abs_nonneg _) (by norm_num)).trans (by linarith)
    have htri1 := abs_sub ((E 2).1 - (E 0).1)
      (Real.cos α * ((E 3).1 - (E 1).1) - Real.sin α * ((E 3).2 - (E 1).2))
    have htri2 := abs_sub (Real.cos α * ((E 3).1 - (E 1).1)) (Real.sin α * ((E 3).2 - (E 1).2))
    linarith
  · change |((E 2).2 - (E 0).2) -
      (Real.sin α * ((E 3).1 - (E 1).1) + Real.cos α * ((E 3).2 - (E 1).2))| ≤ 6 * M
    have h20 : |(E 2).2 - (E 0).2| ≤ 2 * M := by
      have ha := abs_le.1 (hE 2).2; have hb := abs_le.1 (hE 0).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h31x : |(E 3).1 - (E 1).1| ≤ 2 * M := by
      have ha := abs_le.1 (hE 3).1; have hb := abs_le.1 (hE 1).1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h31y : |(E 3).2 - (E 1).2| ≤ 2 * M := by
      have ha := abs_le.1 (hE 3).2; have hb := abs_le.1 (hE 1).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hsx : |Real.sin α * ((E 3).1 - (E 1).1)| ≤ 2 * M := by
      rw [abs_mul]; exact (mul_le_mul hsin h31x (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hcy : |Real.cos α * ((E 3).2 - (E 1).2)| ≤ 2 * M := by
      rw [abs_mul]; exact (mul_le_mul hcos h31y (abs_nonneg _) (by norm_num)).trans (by linarith)
    have htri1 := abs_sub ((E 2).2 - (E 0).2)
      (Real.sin α * ((E 3).1 - (E 1).1) + Real.cos α * ((E 3).2 - (E 1).2))
    have htri2 := abs_add_le (Real.sin α * ((E 3).1 - (E 1).1)) (Real.cos α * ((E 3).2 - (E 1).2))
    linarith

/-! ### 4D Rectangle Jacobian Matrix & Exact Determinant Formula -/

/-- `4 × 4` Jacobian matrix `L_α(u₀, u₁, u₂, u₃)` representing `s ↦ F_rect α (fun k => s k • u k)`. -/
noncomputable def rectMat (α : ℝ) (u : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos α
  let s := Real.sin α
  !![  (u 0).1, -(u 1).1,  (u 2).1, -(u 3).1;
       (u 0).2, -(u 1).2,  (u 2).2, -(u 3).2;
      -(u 0).1, c * (u 1).1 - s * (u 1).2, (u 2).1, -(c * (u 3).1 - s * (u 3).2);
      -(u 0).2, s * (u 1).1 + c * (u 1).2, (u 2).2, -(s * (u 3).1 + c * (u 3).2) ]

lemma rectMat_mulVec (α : ℝ) (u : Quad) (s : Vec4) :
    (rectMat α u).mulVec s = F_rect α (fun k => (s k * (u k).1, s k * (u k).2)) := by
  ext i
  fin_cases i <;>
    simp [rectMat, F_rect, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

/-- Reusable explicit `4 × 4` determinant expansion along the first row. -/
lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- **Theorem 1.1 (Exact 4D Rectangle Determinant Identity)**:
For any diagonal angle `α ∈ ℝ` and any four vectors `u k = (r k * cos (a k), r k * sin (a k))`,
`det (rectMat α u) = 2 (r₀ r₁ r₂ r₃) (sin(a₀ - a₂) sin(a₁ - a₃) + cos(a₀ - a₂) cos(a₁ - a₃) cos α - cos(a₀ + a₂ - a₁ - a₃ - α))`. -/
theorem det_rectMat_trig (α : ℝ) (r a : Fin 4 → ℝ) :
    (rectMat α (fun k => (r k * Real.cos (a k), r k * Real.sin (a k)))).det =
      2 * (r 0 * r 1 * r 2 * r 3) *
        (Real.sin (a 0 - a 2) * Real.sin (a 1 - a 3) +
         Real.cos (a 0 - a 2) * Real.cos (a 1 - a 3) * Real.cos α -
         Real.cos (a 0 + a 2 - a 1 - a 3 - α)) := by
  have hdet :
      (rectMat α (fun k => (r k * Real.cos (a k), r k * Real.sin (a k)))).det =
      (r 0 * r 1 * r 2 * r 3) *
        (rectMat α (fun k => (Real.cos (a k), Real.sin (a k)))).det := by
    rw [det_fin4, det_fin4]
    simp only [rectMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet]
  have hunit :
      (rectMat α (fun k => (Real.cos (a k), Real.sin (a k)))).det =
      2 * (Real.sin (a 0 - a 2) * Real.sin (a 1 - a 3) +
           Real.cos (a 0 - a 2) * Real.cos (a 1 - a 3) * Real.cos α -
           Real.cos (a 0 + a 2 - a 1 - a 3 - α)) := by
    rw [det_fin4]
    simp only [rectMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    have hsplit : a 0 + a 2 - a 1 - a 3 - α = (a 0 + a 2) - (a 1 + a 3) - α := by ring
    rw [hsplit, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub,
      Real.cos_sub, Real.cos_sub, Real.sin_sub,
      Real.cos_add, Real.cos_add, Real.sin_add, Real.sin_add]
    have hc := Real.cos_sq_add_sin_sq α
    set c0 := Real.cos (a 0); set s0 := Real.sin (a 0)
    set c1 := Real.cos (a 1); set s1 := Real.sin (a 1)
    set c2 := Real.cos (a 2); set s2 := Real.sin (a 2)
    set c3 := Real.cos (a 3); set s3 := Real.sin (a 3)
    set ca := Real.cos α; set sa := Real.sin α
    linear_combination (c0 * s2 - s0 * c2) * (c1 * s3 - s1 * c3) * hc
  rw [hunit]
  ring

/-- **Square Specialization (`α = π / 2`) of the 4D Determinant Identity**:
At `α = π / 2`, the cosine term vanishes identically and `cos(θ - π / 2) = sin θ`, yielding
`det L_{π/2}(u) = 2 (r₀ r₁ r₂ r₃) (sin(a₀ - a₂) sin(a₁ - a₃) - sin(a₀ + a₂ - a₁ - a₃))`. -/
theorem det_rectMat_square_trig (r a : Fin 4 → ℝ) :
    (rectMat (Real.pi / 2) (fun k => (r k * Real.cos (a k), r k * Real.sin (a k)))).det =
      2 * (r 0 * r 1 * r 2 * r 3) *
        (Real.sin (a 0 - a 2) * Real.sin (a 1 - a 3) -
         Real.sin (a 0 + a 2 - a 1 - a 3)) := by
  rw [det_rectMat_trig, Real.cos_pi_div_two, Real.cos_sub_pi_div_two]
  ring

/-- Right-kernel determinant vanishing helper: if `v ≠ 0` and `A *ᵥ v = 0`, then `A.det = 0`. -/
lemma det_eq_zero_of_mulVec_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {v : Fin N → ℝ} (hv : v ≠ 0) (hker : A.mulVec v = 0) :
    A.det = 0 := by
  by_contra hdet
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  have hzero : v = 0 := by
    calc v = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec v := by simp
      _ = (A⁻¹ * A).mulVec v := by rw [Matrix.nonsing_inv_mul A hunit]
      _ = A⁻¹.mulVec (A.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = A⁻¹.mulVec 0 := by rw [hker]
      _ = 0 := by simp
  exact hv hzero

/-- **Theorem 1.2 (Unified 1-Parameter Similarity Obstruction)**:
For ANY rectangle `Q` of ANY diagonal angle `α ∈ ℝ` (`F_rect α Q = 0`) and ANY similarity
generator `(a, b) ∈ ℝ²` (`u k = a Q_k + b Q_k^⊥` — covering homothety `(1, 0)`, rotation `(0, 1)`,
and equiangular logarithmic spirals `(-c, 1)` simultaneously!), the vector `(1, 1, 1, 1)` lies
in `ker (rectMat α u)` and therefore `det (rectMat α u) = 0` identically. -/
theorem det_rectMat_similarity_obstruction (α a b : ℝ) (Q : Quad) (hQ : F_rect α Q = 0) :
    (rectMat α (fun k => (a * (Q k).1 - b * (Q k).2, a * (Q k).2 + b * (Q k).1))).det = 0 := by
  have h0 : (Q 0).1 - (Q 1).1 + (Q 2).1 - (Q 3).1 = 0 := by simpa [F_rect] using congrFun hQ 0
  have h1 : (Q 0).2 - (Q 1).2 + (Q 2).2 - (Q 3).2 = 0 := by simpa [F_rect] using congrFun hQ 1
  have h2 : ((Q 2).1 - (Q 0).1) -
      (Real.cos α * ((Q 3).1 - (Q 1).1) - Real.sin α * ((Q 3).2 - (Q 1).2)) = 0 := by
    simpa [F_rect] using congrFun hQ 2
  have h3 : ((Q 2).2 - (Q 0).2) -
      (Real.sin α * ((Q 3).1 - (Q 1).1) + Real.cos α * ((Q 3).2 - (Q 1).2)) = 0 := by
    simpa [F_rect] using congrFun hQ 3
  let v : Vec4 := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [v] at this
  refine det_eq_zero_of_mulVec_eq_zero hv ?_
  rw [rectMat_mulVec]
  ext i
  fin_cases i
  · change (1 * (a * (Q 0).1 - b * (Q 0).2)) - (1 * (a * (Q 1).1 - b * (Q 1).2)) +
      (1 * (a * (Q 2).1 - b * (Q 2).2)) - (1 * (a * (Q 3).1 - b * (Q 3).2)) = 0
    linear_combination a * h0 - b * h1
  · change (1 * (a * (Q 0).2 + b * (Q 0).1)) - (1 * (a * (Q 1).2 + b * (Q 1).1)) +
      (1 * (a * (Q 2).2 + b * (Q 2).1)) - (1 * (a * (Q 3).2 + b * (Q 3).1)) = 0
    linear_combination b * h0 + a * h1
  · change ((1 * (a * (Q 2).1 - b * (Q 2).2)) - (1 * (a * (Q 0).1 - b * (Q 0).2))) -
      (Real.cos α * ((1 * (a * (Q 3).1 - b * (Q 3).2)) - (1 * (a * (Q 1).1 - b * (Q 1).2))) -
       Real.sin α * ((1 * (a * (Q 3).2 + b * (Q 3).1)) - (1 * (a * (Q 1).2 + b * (Q 1).1)))) = 0
    linear_combination a * h2 - b * h3
  · change ((1 * (a * (Q 2).2 + b * (Q 2).1)) - (1 * (a * (Q 0).2 + b * (Q 0).1))) -
      (Real.sin α * ((1 * (a * (Q 3).1 - b * (Q 3).2)) - (1 * (a * (Q 1).1 - b * (Q 1).2))) +
       Real.cos α * ((1 * (a * (Q 3).2 + b * (Q 3).1)) - (1 * (a * (Q 1).2 + b * (Q 1).1)))) = 0
    linear_combination b * h2 + a * h3

/-! ### Theorem 1.3: General 4D Rectangle Contraction Lemma -/

/-- Convert a `4 × 4` matrix into a continuous linear map on `Vec4`. -/
noncomputable def mat4ToCLM (A : Matrix (Fin 4) (Fin 4) ℝ) : Vec4 →L[ℝ] Vec4 :=
  (Matrix.toLin' A).mkContinuous (∑ i : Fin 4, ∑ j : Fin 4, |A i j|) (fun x => by
    have hC : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |A i j| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    have hrow : ∑ j : Fin 4, |A i j| ≤ ∑ r : Fin 4, ∑ j : Fin 4, |A r j| :=
      Finset.single_le_sum (f := fun r => ∑ j : Fin 4, |A r j|)
        (fun r _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    calc |((Matrix.toLin' A) x) i|
        = |∑ j : Fin 4, A i j * x j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin 4, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 4, |A i j| * |x j| := Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j : Fin 4, |A i j| * ‖x‖ := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
            (abs_nonneg _))
      _ = (∑ j : Fin 4, |A i j|) * ‖x‖ := by rw [Finset.sum_mul]
      _ ≤ (∑ r : Fin 4, ∑ j : Fin 4, |A r j|) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hrow (norm_nonneg x))

/-- Operator norm bound for `mat4ToCLM A`: `‖mat4ToCLM A‖ ≤ ∑ i, ∑ j, |A i j|`. -/
lemma opNorm_mat4ToCLM_le (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ‖mat4ToCLM A‖ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |A i j| :=
  LinearMap.mkContinuous_norm_le _
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) _

lemma mat4ToCLM_sub (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    mat4ToCLM (A - B) = mat4ToCLM A - mat4ToCLM B := by
  ext x i
  simp [mat4ToCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Convert a nonsingular `4 × 4` real matrix (`A.det ≠ 0`) into a `ContinuousLinearEquiv`
`Vec4 ≃L[ℝ] Vec4` whose underlying continuous linear map is `mat4ToCLM A`. -/
noncomputable def mat4EquivOfDetNeZero (A : Matrix (Fin 4) (Fin 4) ℝ) (hdet : A.det ≠ 0) :
    Vec4 ≃L[ℝ] Vec4 :=
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  { toLinearEquiv :=
      { toFun := fun x => (mat4ToCLM A) x
        invFun := fun y => (mat4ToCLM A⁻¹) y
        map_add' := fun x y => (mat4ToCLM A).map_add x y
        map_smul' := fun c x => (mat4ToCLM A).map_smul c x
        left_inv := fun x => by
          change A⁻¹.mulVec (A.mulVec x) = x
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
        right_inv := fun y => by
          change A.mulVec (A⁻¹.mulVec y) = y
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec] }
    continuous_toFun := (mat4ToCLM A).continuous
    continuous_invFun := (mat4ToCLM A⁻¹).continuous }

/-- **Theorem 1.3 (Transverse 4D Rectangle Contraction Lemma)**:
Generalizes Banach fixed-point existence and local uniqueness from squares (`α = π/2`) to
inscribed rectangles of *any* aspect ratio `tan(α/2)` (`α ∈ (0, π)`):
if `6 * C_L * lam ≤ 1 / 2` and `12 * C_L * η ≤ h`, there exists a unique `s* ∈ [-12 C_L η, 12 C_L η]⁴`
such that `F_rect α (fun k => C k (s* k)) = 0`. -/
theorem lemma_4D_rect_contraction
    (α : ℝ) (Q u : Quad) (hQ : F_rect α Q = 0)
    (L_equiv : Vec4 ≃L[ℝ] Vec4) (hL : (L_equiv : Vec4 →L[ℝ] Vec4) = mat4ToCLM (rectMat α u))
    {C_L h η lam : ℝ} (hCL_nn : 0 ≤ C_L) (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (hCL : ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ ≤ C_L)
    (C : Fin 4 → ℝ → Pt)
    (hE0 : ∀ k, |(C k 0).1 - (Q k).1| ≤ η ∧ |(C k 0).2 - (Q k).2| ≤ η)
    (hELip : ∀ k, ∀ s ∈ Set.Icc (-h) h, ∀ t ∈ Set.Icc (-h) h,
      |((C k s).1 - (Q k).1 - s * (u k).1) - ((C k t).1 - (Q k).1 - t * (u k).1)| ≤ lam * |s - t| ∧
      |((C k s).2 - (Q k).2 - s * (u k).2) - ((C k t).2 - (Q k).2 - t * (u k).2)| ≤ lam * |s - t|)
    (h_contr : 6 * C_L * lam ≤ 1 / 2)
    (h_rad : 12 * C_L * η ≤ h) :
    ∃ s : Vec4, ‖s‖ ≤ 12 * C_L * η ∧ F_rect α (fun k => C k (s k)) = 0 ∧
      (∀ t : Vec4, ‖t‖ ≤ 12 * C_L * η → F_rect α (fun k => C k (t k)) = 0 → t = s) := by
  set ρ : ℝ := 12 * C_L * η
  have hρ_nn : 0 ≤ ρ := by positivity
  let E : Fin 4 → ℝ → Pt := fun k s =>
    ((C k s).1 - (Q k).1 - s * (u k).1, (C k s).2 - (Q k).2 - s * (u k).2)
  set G : Vec4 → Vec4 := fun s => -(L_equiv.symm (F_rect α (fun k => E k (s k))))
  have hdecomp : ∀ s : Vec4,
      F_rect α (fun k => C k (s k)) = (rectMat α u).mulVec s + F_rect α (fun k => E k (s k)) := by
    intro s
    let U : Quad := fun k => (s k * (u k).1, s k * (u k).2)
    let QU : Quad := fun k => ((Q k).1 + (U k).1, (Q k).2 + (U k).2)
    have hpt : (fun k => C k (s k)) =
        (fun k => ((QU k).1 + (E k (s k)).1, (QU k).2 + (E k (s k)).2)) := by
      ext k <;> simp [QU, U, E]
    rw [hpt, F_rect_add α QU (fun k => E k (s k)),
      F_rect_add α Q U, hQ, zero_add, rectMat_mulVec]
  have hfix_iff : ∀ s : Vec4, G s = s ↔ F_rect α (fun k => C k (s k)) = 0 := by
    intro s
    constructor
    · intro hG
      have h1 : L_equiv s = -(F_rect α (fun k => E k (s k))) := by
        have := congrArg L_equiv hG
        simpa [G, map_neg] using this.symm
      have h2 : (rectMat α u).mulVec s = -(F_rect α (fun k => E k (s k))) := by
        have : (L_equiv : Vec4 →L[ℝ] Vec4) s = (rectMat α u).mulVec s := by rw [hL]; rfl
        exact this.symm.trans h1
      rw [hdecomp s, h2, neg_add_cancel]
    · intro hF
      rw [hdecomp s] at hF
      have h1 : F_rect α (fun k => E k (s k)) = -(L_equiv s) := by
        have : L_equiv s = (rectMat α u).mulVec s := by
          change (L_equiv : Vec4 →L[ℝ] Vec4) s = _; rw [hL]; rfl
        rw [this]
        exact eq_neg_of_add_eq_zero_right hF
      simp [G, h1, map_neg]
  have hG_lip : ∀ s t : Vec4, ‖s‖ ≤ ρ → ‖t‖ ≤ ρ →
      ‖G s - G t‖ ≤ (1 / 2 : ℝ) * ‖s - t‖ := by
    intro s t hs ht
    have hsub : G s - G t = -(L_equiv.symm (F_rect α (fun k =>
        ((E k (s k)).1 - (E k (t k)).1, (E k (s k)).2 - (E k (t k)).2)))) := by
      simp only [G]
      rw [F_rect_sub, map_sub]
      abel
    rw [hsub, norm_neg]
    have hcoord : ∀ k, |(E k (s k)).1 - (E k (t k)).1| ≤ lam * ‖s - t‖ ∧
        |(E k (s k)).2 - (E k (t k)).2| ≤ lam * ‖s - t‖ := by
      intro k
      have hsk : s k ∈ Set.Icc (-h) h := by
        have habs : |s k| ≤ ρ := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm s k).trans hs
        exact abs_le.1 (habs.trans h_rad)
      have htk : t k ∈ Set.Icc (-h) h := by
        have habs : |t k| ≤ ρ := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm t k).trans ht
        exact abs_le.1 (habs.trans h_rad)
      have hst : |s k - t k| ≤ ‖s - t‖ := by
        simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (s - t) k
      have hlip := hELip k (s k) hsk (t k) htk
      exact ⟨hlip.1.trans (mul_le_mul_of_nonneg_left hst hlam),
        hlip.2.trans (mul_le_mul_of_nonneg_left hst hlam)⟩
    have hFb := norm_F_rect_le α
      (fun k => ((E k (s k)).1 - (E k (t k)).1, (E k (s k)).2 - (E k (t k)).2))
      (mul_nonneg hlam (norm_nonneg (s - t))) hcoord
    calc ‖L_equiv.symm (F_rect α _)‖
        ≤ ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ * ‖F_rect α _‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_L * (6 * (lam * ‖s - t‖)) := mul_le_mul hCL hFb (norm_nonneg _) hCL_nn
      _ = (6 * C_L * lam) * ‖s - t‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖s - t‖ := mul_le_mul_of_nonneg_right h_contr (norm_nonneg _)
  have hG0 : ‖G 0‖ ≤ ρ / 2 := by
    simp only [G, norm_neg]
    have hFb := norm_F_rect_le α (fun k => E k 0) hη (fun k => by simpa [E] using hE0 k)
    calc ‖L_equiv.symm (F_rect α (fun k => E k 0))‖
        ≤ ‖(L_equiv.symm : Vec4 →L[ℝ] Vec4)‖ * ‖F_rect α (fun k => E k 0)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_L * (6 * η) := mul_le_mul hCL hFb (norm_nonneg _) hCL_nn
      _ = ρ / 2 := by ring
  have hG_mem : ∀ s : Vec4, ‖s‖ ≤ ρ → ‖G s‖ ≤ ρ := by
    intro s hs
    have h0 : ‖(0 : Vec4)‖ ≤ ρ := by simpa using hρ_nn
    have hdiff := hG_lip s 0 hs h0
    simp only [sub_zero] at hdiff
    calc ‖G s‖ = ‖(G s - G 0) + G 0‖ := by abel_nf
      _ ≤ ‖G s - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖s‖ + ρ / 2 := add_le_add hdiff hG0
      _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by linarith
      _ = ρ := by ring
  let B := Metric.closedBall (0 : Vec4) ρ
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hB_mem : ∀ x : B, ‖x.1‖ ≤ ρ := fun x => by
    have hx : x.1 ∈ Metric.closedBall (0 : Vec4) ρ := x.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  let GB : B → B := fun x =>
    ⟨G x.1, by
      change G x.1 ∈ Metric.closedBall (0 : Vec4) ρ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hG_mem x.1 (hB_mem x)⟩
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hGB_contr : ContractingWith K GB := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change dist (G x.1) (G y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hG_lip x.1 y.1 (hB_mem x) (hB_mem y)
  let x0 : B := ⟨0, by
    change (0 : Vec4) ∈ Metric.closedBall (0 : Vec4) ρ
    simp [Metric.mem_closedBall, hρ_nn]⟩
  have : Nonempty B := ⟨x0⟩
  obtain ⟨x_star, hx_fix, _, _⟩ := hGB_contr.exists_fixedPoint x0 (edist_ne_top _ _)
  refine ⟨x_star.1, hB_mem x_star, (hfix_iff x_star.1).1 (congrArg Subtype.val hx_fix), ?_⟩
  intro t ht hFt
  let xt : B := ⟨t, by
    change t ∈ Metric.closedBall (0 : Vec4) ρ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ht⟩
  have hxt_fix : Function.IsFixedPt GB xt := by
    apply Subtype.ext
    exact (hfix_iff t).2 hFt
  have heq : xt = x_star :=
    (hGB_contr.fixedPoint_unique hxt_fix).trans (hGB_contr.fixedPoint_unique hx_fix).symm
  exact congrArg Subtype.val heq

end RectRigidity
