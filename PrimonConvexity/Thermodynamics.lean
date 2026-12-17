import PrimonConvexity.Euler

/-!
# Physical derivatives in the thermodynamic limit

The series identities are derived from the logarithm of each partition
function. Positivity of a formal mode sum alone would not suffice for
the physical heat capacity defined by two differentiations.
-/

noncomputable section

open Real Filter Set
open scoped Topology

namespace PrimonConvexity

def meanSum (a β : ℝ) : ℝ := ∑' i, occupation a (β * energy i) * energy i
def varianceSum (a β : ℝ) : ℝ := ∑' i, variance a (β * energy i) * energy i ^ 2

variable {a β T : ℝ} {Z : ℝ → ℝ}

theorem summable_mean (ha : a ≤ 1) (hβ : 1 < β) :
    Summable fun i => occupation a (β * energy i) * energy i := by
  simpa only [pow_one] using ((occupation_decays ha).with_energy 1).summable hβ

theorem hasDerivAt_log_series (ha : a ≤ 1) (ha' : a ^ 2 = 1) (hβ : 1 < β) :
    HasDerivAt (series (logMode a)) (meanSum a β) β := by
  have h : Dominated (fun i b => occupation a (b * energy i) * energy i) := by
    simpa only [pow_one] using (occupation_decays ha).with_energy 1
  exact dominated_deriv (F := fun i b => logMode a (b * energy i)) h
    (fun i _ hb => hasDerivAt_logFactor ha ha' (energy_pos i) (zero_lt_one.trans hb))
    (summable_logMode a hβ) hβ

theorem hasDerivAt_meanSum (ha : a ≤ 1) (hβ : 1 < β) :
    HasDerivAt (meanSum a) (varianceSum a β) β :=
  dominated_deriv (F := fun i b => occupation a (b * energy i) * energy i)
    ((variance_decays ha).with_energy 2)
    (fun i _ hb => hasDerivAt_meanFactor ha (energy_pos i) (zero_lt_one.trans hb))
    (summable_mean ha hβ) hβ

/-- A log partition function given by the indicated series on its open domain. -/
structure LogSeries (Z : ℝ → ℝ) (a : ℝ) : Prop where
  le : a ≤ 1
  sq : a ^ 2 = 1
  formula : ∀ {b : ℝ}, 1 < b → log (Z b) = series (logMode a) b

theorem bosonic_logSeries : LogSeries ZB 1 :=
  ⟨le_rfl, by norm_num, fun {_} => log_ZB⟩

theorem fermionic_logSeries : LogSeries ZF (-1) :=
  ⟨by norm_num, by norm_num, fun {_} => log_ZF⟩

namespace LogSeries

theorem first (h : LogSeries Z a) (hβ : 1 < β) :
    HasDerivAt (fun b => log (Z b)) (meanSum a β) β := by
  apply (hasDerivAt_log_series h.le h.sq hβ).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hβ] with b hb using h.formula hb

theorem second (h : LogSeries Z a) (hβ : 1 < β) :
    HasDerivAt (deriv (fun b => log (Z b))) (varianceSum a β) β := by
  apply (hasDerivAt_meanSum h.le hβ).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hβ] with b hb using (h.first hb).deriv

theorem capacity (h : LogSeries Z a) (hT : T ∈ Ioo (0 : ℝ) 1) :
    heat Z T = series (mode a) T⁻¹ := by
  rw [heat, (h.second ((one_lt_inv₀ hT.1).mpr hT.2)).deriv, varianceSum, series, ← tsum_mul_left]
  exact tsum_congr fun i => (mode_eq_variance _ _ _).symm

theorem first_temperature (h : LogSeries Z a) (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (heat Z) (T⁻¹ * series (slope a) T⁻¹) T := by
  have hi := hasDerivAt_inv hT.1.ne'
  have hm := (series_mode_deriv h.le ((one_lt_inv₀ hT.1).mpr hT.2)).comp T hi
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hp := hT.1
    field_simp
  · filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using h.capacity ht

theorem second_temperature (h : LogSeries Z a) (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (heat Z)) ((T⁻¹) ^ 2 * series (bend a) T⁻¹) T := by
  have hi := hasDerivAt_inv hT.1.ne'
  have hs := (series_slope_deriv h.le ((one_lt_inv₀ hT.1).mpr hT.2)).comp T hi
  refine ((hi.fun_mul hs).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have hp := hT.1
    simp only [Function.comp_apply, inv_inv]
    field_simp
    ring
  · filter_upwards [Ioo_mem_nhds hT.1 hT.2] with t ht using (h.first_temperature ht).deriv

end LogSeries

theorem CB_eq_series (hT : T ∈ Ioo (0 : ℝ) 1) : CB T = series (mode 1) T⁻¹ :=
  bosonic_logSeries.capacity hT

theorem CF_eq_series (hT : T ∈ Ioo (0 : ℝ) 1) : CF T = series (mode (-1)) T⁻¹ :=
  fermionic_logSeries.capacity hT

theorem hasDerivAt_CB (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt CB (T⁻¹ * series (slope 1) T⁻¹) T :=
  bosonic_logSeries.first_temperature hT

theorem hasDerivAt_CF (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt CF (T⁻¹ * series (slope (-1)) T⁻¹) T :=
  fermionic_logSeries.first_temperature hT

theorem hasDerivAt_deriv_CB (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv CB) ((T⁻¹) ^ 2 * series (bend 1) T⁻¹) T :=
  bosonic_logSeries.second_temperature hT

theorem hasDerivAt_deriv_CF (hT : T ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv CF) ((T⁻¹) ^ 2 * series (bend (-1)) T⁻¹) T :=
  fermionic_logSeries.second_temperature hT

end PrimonConvexity
