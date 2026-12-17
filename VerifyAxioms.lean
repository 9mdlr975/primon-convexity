import PrimonConvexity
import Lean.Util.CollectAxioms

/-! Fail closed if a headline or supporting result gains a nonstandard dependency. -/

open PrimonConvexity

#print axioms PrimonConvexity.sharp_continuous_threshold
#print axioms PrimonConvexity.log_zeta_iff
#print axioms PrimonConvexity.log_zeta_differential_inequality
#print axioms PrimonConvexity.capacity_monotonicity
#print axioms PrimonConvexity.finite_mfree_thresholds
#print axioms PrimonConvexity.spectrum_prefix_strictConvex
#print axioms PrimonConvexity.sharp_fermionic_threshold
#print axioms PrimonConvexity.sharp_bosonic_threshold
#print axioms PrimonConvexity.exact_convexity_dichotomy

run_cmd do
  let required := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``sharp_continuous_threshold, ``sStar_bracket, ``scale_negative, ``scale_convex_iff,
    ``scale_strictConvex, ``scale_deriv2_pos, ``hasDerivAt_Cs, ``hasDerivAt_deriv_Cs,
    ``integer_scale_corollary, ``Bounds.scale_warm, ``Bounds.normalized_decreasing,
    ``Bounds.above_witness, ``Bounds.scale_upper_middle, ``Bounds.secant_sound,
    ``logZeta_third, ``logZeta_fourth, ``logZeta_identity, ``logZeta_pointwise_iff,
    ``log_zeta_iff, ``log_zeta_differential_inequality, ``capacity_monotonicity,
    ``bosonic_finite_strictMono, ``bosonic_limit_deriv_pos, ``bosonic_limit_strictMono,
    ``mfree_deriv_pos, ``mfree_strictMono, ``subcritical_inflection, ``bosonic_wall_crossing,
    ``BosonInflection.unique, ``Bounds.drift_at_zero, ``finite_mfree_thresholds,
    ``ZmFin_product, ``finite_capacity_scaling, ``hasDerivAt_CmFin, ``hasDerivAt_deriv_CmFin,
    ``finite_order_cutoff, ``spectrum_curvature, ``spectrum_prefix_strictConvex,
    ``spectrum_gap_strictConvex, ``spectrum_series_strictConvex,
    ``bosonic_curvature_upper, ``bosonic_curvature_lower, ``bosonic_curvature_max,
    ``bosonic_curvature_min, ``higher_order_uniform_lower,
    ``fermion_mode_threshold, ``boson_mode_threshold,
    ``sharp_fermionic_threshold, ``sharp_bosonic_threshold, ``exact_convexity_dichotomy,
    ``fermionic_cutoff, ``fermionic_strictMono_iff, ``fermionic_wall_negative,
    ``fermionic_wall_bounds, ``fermionic_decrease_near_one, ``schottky_peak,
    ``bosonic_cutoff, ``bosonic_strictConvex_iff, ``bosonic_wall_negative,
    ``bosonic_wall_bounds, ``bosonic_concave_near_one, ``bosonic_not_convex,
    ``ZB_hasProd, ``ZF_hasProd, ``Zm_hasProd, ``ZF_eq_Zm_two, ``ofReal_ZB, ``ofReal_Zm,
    ``tendsto_ZBFin, ``tendsto_ZFFin,
    ``tendsto_CBFin, ``tendsto_CFFin, ``tendsto_deriv_CBFin, ``tendsto_deriv_CFFin,
    ``tendsto_deriv2_CBFin, ``tendsto_deriv2_CFFin,
    ``fermionic_limit_deriv_pos, ``fermionic_limit_strictMono, ``bosonic_limit_deriv2_pos,
    ``bosonic_limit_strictConvex, ``capacity_scaling, ``curvature_scaling,
    ``pauli_capacity, ``pauli_curvature, ``pauli_window, ``pauli_unique_window,
    ``pauli_strict_shape, ``order_two_unique_window, ``order_two_concavity, ``order_two_not_convex,
    ``fermionic_concavity, ``fermionic_not_convex, ``normalized_curvature_comparison,
    ``higher_order_deriv2_pos, ``higher_order_strictConvex,
    ``mfree_negative_iff, ``mfree_curvature_iff, ``mfree_convex_iff, ``mfree_strictConvex_iff]
  for result in results do
    let deps ← Lean.collectAxioms result
    unless deps.size == required.size && required.all deps.contains do
      throwError "{result} has unexpected dependencies {deps}"
  Lean.logInfo m!"Verified {results.size} results with exactly {required.toList}"
  let header := (← Lean.getEnv).header
  let mut modules : ℕ := 0
  let mut checked : ℕ := 0
  for name in header.moduleNames, mod in header.moduleData do
    if (`PrimonConvexity).isPrefixOf name then
      modules := modules + 1
      for decl in mod.constants do
        if decl.isTheorem then
          let deps ← Lean.collectAxioms decl.name
          unless deps.all required.contains do
            throwError "{decl.name} has unexpected dependencies {deps}"
          checked := checked + 1
  unless decide (modules > 0 ∧ checked ≥ results.size) do
    throwError "Incomplete module scan"
  Lean.logInfo m!"Checked {checked} theorem declarations across {modules} library modules"
