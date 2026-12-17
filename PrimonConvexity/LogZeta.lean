import PrimonConvexity.Limits

/-!
# A differential identity on the real zeta half-line

The heat definition gives L''(β) = C_B(1/β)/β². Differentiating this
identity twice uses only the two already established physical derivatives.
In particular, the third and fourth derivatives here really exist.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace PrimonConvexity

def logZeta (β : ℝ) := Real.log (riemannZeta (β : ℂ)).re

variable {β : ℝ}

private theorem physical (hb : 1 < β) : β⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (zero_lt_one.trans hb), (inv_lt_one₀ (zero_lt_one.trans hb)).mpr hb⟩

theorem logZeta_third (hb : 1 < β) :
    HasDerivAt (deriv (deriv logZeta))
      (-deriv CB β⁻¹ / β ^ 4 - 2 * CB β⁻¹ / β ^ 3) β := by
  have hp := zero_lt_one.trans hb
  have h := (hasDerivAt_CB (physical hb)).differentiableAt.hasDerivAt.comp β
    (hasDerivAt_inv hp.ne')
  refine ((h.fun_div ((hasDerivAt_id' β).fun_pow 2) (by positivity)).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hb] with b hb'
    have hp' : 0 < b := zero_lt_one.trans (mem_Ioi.mp hb')
    simp only [Function.comp_apply, CB, heat, inv_inv]
    change deriv (deriv logZeta) b = b ^ 2 * deriv (deriv logZeta) b / b ^ 2
    field_simp

theorem logZeta_fourth (hb : 1 < β) :
    HasDerivAt (deriv (deriv (deriv logZeta)))
      (deriv (deriv CB) β⁻¹ / β ^ 6 + 6 * deriv CB β⁻¹ / β ^ 5 + 6 * CB β⁻¹ / β ^ 4) β := by
  have hp := zero_lt_one.trans hb
  have hi := hasDerivAt_inv hp.ne'
  have h := (hasDerivAt_CB (physical hb)).differentiableAt.hasDerivAt.comp β hi
  have d := (hasDerivAt_deriv_CB (physical hb)).differentiableAt.hasDerivAt.comp β hi
  have p := hasDerivAt_id' β
  have h₁ := d.fun_neg.fun_div (p.fun_pow 4) (by positivity)
  have h₂ := (h.const_mul 2).fun_div (p.fun_pow 3) (by positivity)
  refine ((h₁.fun_sub h₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hb] with b hb' using (logZeta_third hb').deriv

theorem logZeta_identity (hb : 1 < β) :
    6 * β ^ 2 * deriv (deriv logZeta) β +
    6 * β ^ 3 * deriv (deriv (deriv logZeta)) β +
    β ^ 4 * deriv (deriv (deriv (deriv logZeta))) β = deriv (deriv CB) β⁻¹ / β ^ 2 := by
  have hp := zero_lt_one.trans hb
  have e : CB β⁻¹ = β ^ 2 * deriv (deriv logZeta) β := by rw [CB, heat, inv_inv]; rfl
  rw [(logZeta_fourth hb).deriv, (logZeta_third hb).deriv, e]
  field_simp
  ring

theorem logZeta_pointwise_iff (hb : 1 < β) :
    0 < deriv (deriv CB) β⁻¹ ↔
      0 < 6 * β ^ 2 * deriv (deriv logZeta) β +
        6 * β ^ 3 * deriv (deriv (deriv logZeta)) β +
        β ^ 4 * deriv (deriv (deriv (deriv logZeta))) β := by
  have hp := zero_lt_one.trans hb
  rw [logZeta_identity hb, lt_div_iff₀ (by positivity), zero_mul]

end PrimonConvexity
