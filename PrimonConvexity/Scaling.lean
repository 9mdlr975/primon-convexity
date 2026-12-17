import PrimonConvexity.Thermodynamics

/-!
# Scaling of the order-`m` gas

All derivative equalities are local to the open domain. In particular no
differentiation crosses the pole of either zeta function.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace PrimonConvexity

variable {m : ℕ} {β T : ℝ}

theorem order_ge_two (hm : 2 ≤ m) : (2 : ℝ) ≤ m := by exact_mod_cast hm

theorem scaled_beta (hm : 2 ≤ m) (hβ : 1 < β) : 1 < (m : ℝ) * β :=
  hβ.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hβ).le (by linarith [order_ge_two hm]))

theorem scaled_temperature (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    T / m ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm]
  exact ⟨div_pos hT.1 hp, (div_lt_one hp).mpr (by linarith [order_ge_two hm, hT.2])⟩

theorem log_Zm (hm : 2 ≤ m) (hβ : 1 < β) :
    log (Zm m β) = log (ZB β) - log (ZB (m * β)) :=
  log_div (ZB_pos hβ).ne' (ZB_pos (scaled_beta hm hβ)).ne'

theorem hasDerivAt_logZm (hm : 2 ≤ m) (hβ : 1 < β) :
    HasDerivAt (fun b => log (Zm m b))
      (meanSum 1 β - meanSum 1 (m * β) * m) β := by
  have h := (bosonic_logSeries.first (scaled_beta hm hβ)).comp β
    ((hasDerivAt_id' β).const_mul (m : ℝ))
  rw [mul_one] at h
  apply ((bosonic_logSeries.first hβ).fun_sub h).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hβ] with b hb using log_Zm hm hb

theorem hasDerivAt_deriv_logZm (hm : 2 ≤ m) (hβ : 1 < β) :
    HasDerivAt (deriv (fun b => log (Zm m b)))
      (varianceSum 1 β - varianceSum 1 (m * β) * (m : ℝ) ^ 2) β := by
  have h := ((hasDerivAt_meanSum le_rfl (scaled_beta hm hβ)).comp β
    ((hasDerivAt_id' β).const_mul (m : ℝ))).mul_const (m : ℝ)
  refine (((hasDerivAt_meanSum le_rfl hβ).fun_sub h).congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioi_mem_nhds hβ] with b hb using (hasDerivAt_logZm hm hb).deriv

/-- Exact capacity scaling for the quotient of zeta functions. -/
theorem capacity_scaling (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    Cm m T = CB T - CB (T / m) := by
  have hβ := (one_lt_inv₀ hT.1).mpr hT.2
  rw [Cm, CB, heat, heat, heat, (hasDerivAt_deriv_logZm hm hβ).deriv,
    (bosonic_logSeries.second hβ).deriv, inv_div, div_eq_mul_inv (m : ℝ) T,
    (bosonic_logSeries.second (scaled_beta hm hβ)).deriv]
  ring

theorem hasDerivAt_Cm (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Cm m) (deriv CB T - deriv CB (T / m) / m) T := by
  have h := ((hasDerivAt_CB (scaled_temperature hm hT)).differentiableAt.hasDerivAt).comp T
    ((hasDerivAt_id' T).div_const (m : ℝ))
  refine ((((hasDerivAt_CB hT).differentiableAt.hasDerivAt).fun_sub h).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using capacity_scaling hm ht

theorem hasDerivAt_deriv_Cm (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (Cm m))
      (deriv (deriv CB) T - ((m : ℝ) ^ 2)⁻¹ * deriv (deriv CB) (T / m)) T := by
  have h := (((hasDerivAt_deriv_CB (scaled_temperature hm hT)).differentiableAt.hasDerivAt).comp T
    ((hasDerivAt_id' T).div_const (m : ℝ))).div_const (m : ℝ)
  refine ((((hasDerivAt_deriv_CB hT).differentiableAt.hasDerivAt).fun_sub h).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using (hasDerivAt_Cm hm ht).deriv

/-- The two chain-rule factors give exactly `m⁻²`. -/
theorem curvature_scaling (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (Cm m)) T =
      deriv (deriv CB) T - ((m : ℝ) ^ 2)⁻¹ * deriv (deriv CB) (T / m) :=
  (hasDerivAt_deriv_Cm hm hT).deriv

theorem curvature_eq_difference (hm : 2 ≤ m) (hT : T ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (Cm m)) T =
      (T⁻¹) ^ 2 * (series (bend 1) T⁻¹ - series (bend 1) (m * T⁻¹)) := by
  have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm]
  rw [curvature_scaling hm hT, (hasDerivAt_deriv_CB hT).deriv,
    (hasDerivAt_deriv_CB (scaled_temperature hm hT)).deriv,
    inv_div, div_eq_mul_inv (m : ℝ) T, mul_pow, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (m : ℝ) ^ 2 ≠ 0), one_mul, mul_sub]

theorem pauli_capacity (hT : T ∈ Ioo (0 : ℝ) 1) : Cm 2 T = CF T := by
  have h : (fun b => log (Zm 2 b)) =ᶠ[𝓝 T⁻¹] (fun b => log (ZF b)) := by
    filter_upwards [Ioi_mem_nhds ((one_lt_inv₀ hT.1).mpr hT.2)] with b hb
    exact congrArg log (ZF_eq_Zm_two hb).symm
  rw [Cm, CF, heat, heat, h.deriv.deriv_eq]

theorem pauli_curvature (hT : T ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (Cm 2)) T = deriv (deriv CF) T := by
  have h : Cm 2 =ᶠ[𝓝 T] CF := by
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using pauli_capacity ht
  exact h.deriv.deriv_eq

end PrimonConvexity
