import PrimonConvexity.BosonicCutoff
import PrimonConvexity.Thermodynamics

/-!
# Thermodynamic limits

The finite capacities and their derivatives converge to the corresponding
physical derivatives. Strictness follows from a fixed, strictly positive
prefix plus a nonnegative remaining series.
-/

noncomputable section

open Finset Filter Set
open scoped Topology

namespace PrimonConvexity

variable {β T : ℝ} {f : ℝ → ℝ}

theorem tendsto_prefix (hf : Decays f) (hβ : 1 < β) :
    Tendsto (fun k => prefixSum f k β) atTop (𝓝 (series f β)) :=
  (hf.summable hβ).hasSum.tendsto_sum_nat

theorem prefix_le_series (hf : Decays f) (hβ : 1 < β) {k : ℕ}
    (h : ∀ i, k ≤ i → 0 ≤ f (β * energy i)) :
    prefixSum f k β ≤ series f β :=
  (hf.summable hβ).sum_le_tsum (range k) (fun i hi => h i (by simpa using hi))

theorem series_le_prefix (hf : Decays f) (hβ : 1 < β) {k : ℕ}
    (h : ∀ i, k ≤ i → f (β * energy i) ≤ 0) :
    series f β ≤ prefixSum f k β := by
  have e := prefix_le_series hf.neg hβ (k := k) (fun i hi => neg_nonneg.mpr (h i hi))
  simpa only [prefixSum, series, sum_neg_distrib, tsum_neg, neg_le_neg_iff] using e

theorem tendsto_CBFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => CBFin k T) atTop (𝓝 (CB T)) := by
  simp only [CBFin_eq _ hT.1, CB_eq_series hT]
  exact tendsto_prefix (mode_decays le_rfl) ((one_lt_inv₀ hT.1).mpr hT.2)

theorem tendsto_CFFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => CFFin k T) atTop (𝓝 (CF T)) := by
  simp only [CFFin_eq _ hT.1, CF_eq_series hT]
  exact tendsto_prefix (mode_decays (by norm_num)) ((one_lt_inv₀ hT.1).mpr hT.2)

theorem tendsto_deriv_CBFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => deriv (CBFin k) T) atTop (𝓝 (deriv CB T)) := by
  simp only [(hasDerivAt_CBFin _ hT.1).deriv, (hasDerivAt_CB hT).deriv]
  exact (tendsto_prefix (slope_decays le_rfl) ((one_lt_inv₀ hT.1).mpr hT.2)).const_mul _

theorem tendsto_deriv_CFFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => deriv (CFFin k) T) atTop (𝓝 (deriv CF T)) := by
  simp only [(hasDerivAt_CFFin _ hT.1).deriv, (hasDerivAt_CF hT).deriv]
  exact (tendsto_prefix (slope_decays (by norm_num)) ((one_lt_inv₀ hT.1).mpr hT.2)).const_mul _

theorem tendsto_deriv2_CBFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => deriv (deriv (CBFin k)) T) atTop (𝓝 (deriv (deriv CB) T)) := by
  simp only [(hasDerivAt_deriv_CBFin _ hT.1).deriv, (hasDerivAt_deriv_CB hT).deriv]
  exact (tendsto_prefix (bend_decays le_rfl) ((one_lt_inv₀ hT.1).mpr hT.2)).const_mul _

theorem tendsto_deriv2_CFFin (hT : T ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => deriv (deriv (CFFin k)) T) atTop (𝓝 (deriv (deriv CF) T)) := by
  simp only [(hasDerivAt_deriv_CFFin _ hT.1).deriv, (hasDerivAt_deriv_CF hT).deriv]
  exact (tendsto_prefix (bend_decays (by norm_num)) ((one_lt_inv₀ hT.1).mpr hT.2)).const_mul _

/-- Positive derivative of the infinite Pauli gas throughout its physical domain. -/
theorem fermionic_limit_deriv_pos (hT : T ∈ Ioo (0 : ℝ) 1) : 0 < deriv CF T := by
  have hβ := (one_lt_inv₀ hT.1).mpr hT.2
  rw [(hasDerivAt_CF hT).deriv]
  refine mul_pos (inv_pos.mpr hT.1) ((fermion_prefix_pos le_rfl hβ.le).trans_le ?_)
  exact prefix_le_series (slope_decays (by norm_num)) hβ
    (fun _ hi => (fermion_slope_tail hβ.le hi).le)

theorem fermionic_limit_strictMono : StrictMonoOn CF (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_CF ht).continuousAt.continuousWithinAt)
    (fun _ ht => fermionic_limit_deriv_pos (interior_subset ht))

/-- Positive second derivative for the Riemann zeta gas. -/
theorem bosonic_limit_deriv2_pos (hT : T ∈ Ioo (0 : ℝ) 1) : 0 < deriv (deriv CB) T := by
  have hβ := (one_lt_inv₀ hT.1).mpr hT.2
  rw [(hasDerivAt_deriv_CB hT).deriv]
  refine mul_pos (pow_pos (inv_pos.mpr hT.1) _) ((boson_prefix_pos le_rfl hβ.le).trans_le ?_)
  exact prefix_le_series (bend_decays le_rfl) hβ
    (fun _ hi => (boson_bend_pos (tail_energy hβ.le hi)).le)

theorem bosonic_limit_strictConvex : StrictConvexOn ℝ (Ioo 0 1) CB :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (fun _ ht => (hasDerivAt_CB ht).continuousAt.continuousWithinAt)
    (fun _ ht => bosonic_limit_deriv2_pos ht)

end PrimonConvexity
