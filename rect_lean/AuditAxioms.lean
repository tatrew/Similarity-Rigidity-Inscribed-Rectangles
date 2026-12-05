import RectRigidity

/-!
# AuditAxioms: Complete Axiom Audit for `RectRigidity`

Verifies that every main theorem across all five modules depends ONLY on the three standard
Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero custom axioms, and zero `Lean.ofReduceBool`.
-/

-- Module 1: RectBasic (8 theorems)
#print axioms RectRigidity.F_rect_rectQuadPos
#print axioms RectRigidity.rectQuadPos_injective
#print axioms RectRigidity.rect_parallelogram_identity
#print axioms RectRigidity.norm_F_rect_le
#print axioms RectRigidity.det_rectMat_trig
#print axioms RectRigidity.det_rectMat_square_trig
#print axioms RectRigidity.det_rectMat_similarity_obstruction
#print axioms RectRigidity.lemma_4D_rect_contraction

-- Module 2: RigidityPDE (15 theorems)
#print axioms RectRigidity.det_walshRectMat
#print axioms RectRigidity.psiJetJac_hasDerivAt
#print axioms RectRigidity.det_DPsi_leading_R3
#print axioms RectRigidity.rigidity_integrability_complex_pde
#print axioms RectRigidity.rigidity_classification_polarized
#print axioms RectRigidity.ellipse_nondegenerate_R3
#print axioms RectRigidity.ellipse_nondegenerate_square_R3
#print axioms RectRigidity.log_ellipse_nondegenerate_R3
#print axioms RectRigidity.polar_spiral_rigidity_iff_exponential
#print axioms RectRigidity.psiGradJac_hasFDerivAt
#print axioms RectRigidity.det_psiGradJac_eq_R_mul_det_rectMat
#print axioms RectRigidity.polyRigidity_eq_eight_phase_trig
#print axioms RectRigidity.polyRigidity_square_factorization
#print axioms RectRigidity.linf_square_foliation_nondegenerate
#print axioms RectRigidity.log_linf_square_foliation_nondegenerate

-- Module 3: InvertedPicket (9 theorems)
#print axioms RectRigidity.banach_surjective_open_cube
#print axioms RectRigidity.banach_local_inverse_lip
#print axioms RectRigidity.lattice_hit_in_closed_cube
#print axioms RectRigidity.inverted_4D_picket_fence
#print axioms RectRigidity.inverted_4D_picket_fence_perturbed
#print axioms RectRigidity.inverted_4D_picket_fence_single_level_M1
#print axioms RectRigidity.single_noncircular_exponential_spiral_M1
#print axioms RectRigidity.single_noncircular_exponential_spiral_M1_perturbed
#print axioms RectRigidity.linf_exponential_spiral_inscribed_rectangles

-- Module 4: SpiralTheorem (8 theorems)
#print axioms RectRigidity.spiral_no_monotone_radius_rectangle
#print axioms RectRigidity.exponential_spiral_no_rectangle_of_c_ge_one
#print axioms RectRigidity.exponential_spiral_scaling_freeze
#print axioms RectRigidity.subexponential_equiv_turn_ratio_one
#print axioms RectRigidity.spiral_step1_unique_continuous_gamma
#print axioms RectRigidity.subexponential_pigeonhole_outer_phase_growth
#print axioms RectRigidity.nested_IVT_inscribed_rectangle_on_spiral
#print axioms RectRigidity.log_ratio_strictAntiOn_lt_one

-- Module 5: GlobalDichotomy (6 theorems)
#print axioms RectRigidity.positive_density_ball_finite_config
#print axioms RectRigidity.positive_area_inscribed_rectangles
#print axioms RectRigidity.liouville_shift_exact
#print axioms RectRigidity.closing_chord_action_bound
#print axioms RectRigidity.winding_sup_blowup_lower_bound
#print axioms RectRigidity.liouville_arc_to_winding_blowup
