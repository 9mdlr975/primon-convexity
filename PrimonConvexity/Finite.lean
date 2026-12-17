import PrimonConvexity.SingleMode

/-!
# Finite products

All derivative formulas below hold on the open positive temperature axis.
In particular the derivatives at the Hagedorn temperature are two-sided.
-/

noncomputable section

open Finset Filter Real
open scoped Topology

namespace PrimonConvexity

variable {k : ℕ} {a β T : ℝ}

theorem log_ZBFin (k : ℕ) (hβ : 0 < β) :
    log (ZBFin k β) = prefixSum (logMode 1) k β := by
  unfold ZBFin prefixSum
  simp_rw [← q_energy]
  rw [log_prod (fun i _ => inv_ne_zero (sub_pos.mpr
    (q_lt_one (mul_pos hβ (energy_pos i)))).ne')]
  simp [logMode, den, log_inv]

theorem log_ZFFin (k : ℕ) (β : ℝ) :
    log (ZFFin k β) = prefixSum (logMode (-1)) k β := by
  unfold ZFFin prefixSum
  simp_rw [← q_energy]
  rw [log_prod (fun i _ => (add_pos zero_lt_one (q_pos _)).ne')]
  simp [logMode, den]

theorem heat_prefix {Z : ℝ → ℝ} (ha : a ≤ 1) (ha' : a ^ 2 = 1)
    (hZ : ∀ b : ℝ, 0 < b → log (Z b) = prefixSum (logMode a) k b) (hT : 0 < T) :
    heat Z T = prefixSum (mode a) k T⁻¹ := by
  have hβ := inv_pos.mpr hT
  let U := fun b => ∑ i ∈ range k, occupation a (b * energy i) * energy i
  have hU : deriv (fun b => log (Z b)) =ᶠ[𝓝 T⁻¹] U := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have h : HasDerivAt (fun b => prefixSum (logMode a) k b) (U b) b :=
      HasDerivAt.fun_sum (fun i _ => hasDerivAt_logFactor ha ha' (energy_pos i) hb)
    exact (h.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hb] with y hy using hZ y hy)).deriv
  have dU : HasDerivAt U
      (∑ i ∈ range k, variance a (T⁻¹ * energy i) * energy i ^ 2) T⁻¹ :=
    HasDerivAt.fun_sum (fun i _ => hasDerivAt_meanFactor ha (energy_pos i) hβ)
  rw [heat, hU.deriv_eq, dU.deriv, mul_sum, prefixSum]
  exact sum_congr rfl fun i _ => (mode_eq_variance _ _ _).symm

theorem CBFin_eq (k : ℕ) (hT : 0 < T) :
    CBFin k T = prefixSum (mode 1) k T⁻¹ :=
  heat_prefix le_rfl (by norm_num) (fun _ => log_ZBFin k) hT

theorem CFFin_eq (k : ℕ) (hT : 0 < T) :
    CFFin k T = prefixSum (mode (-1)) k T⁻¹ :=
  heat_prefix (by norm_num) (by norm_num) (fun b _ => log_ZFFin k b) hT

theorem hasDerivAt_capacityPrefix {C : ℝ → ℝ} (ha : a ≤ 1)
    (hC : ∀ t, 0 < t → C t = prefixSum (mode a) k t⁻¹) (hT : 0 < T) :
    HasDerivAt C (T⁻¹ * prefixSum (slope a) k T⁻¹) T := by
  rw [prefixSum, mul_sum]
  have h : HasDerivAt (fun t => prefixSum (mode a) k t⁻¹)
      (∑ i ∈ range k, T⁻¹ * slope a (T⁻¹ * energy i)) T :=
    HasDerivAt.fun_sum (fun i _ => hasDerivAt_capacityFactor ha (energy_pos i) hT)
  exact h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hT] with t ht using hC t ht)

theorem hasDerivAt_slopePrefix {C : ℝ → ℝ} (ha : a ≤ 1)
    (hC : ∀ t, 0 < t → C t = prefixSum (mode a) k t⁻¹) (hT : 0 < T) :
    HasDerivAt (deriv C) ((T⁻¹) ^ 2 * prefixSum (bend a) k T⁻¹) T := by
  rw [prefixSum, mul_sum]
  have h : HasDerivAt (fun t : ℝ => ∑ i ∈ range k, t⁻¹ * slope a (t⁻¹ * energy i))
      (∑ i ∈ range k, (T⁻¹) ^ 2 * bend a (T⁻¹ * energy i)) T :=
    HasDerivAt.fun_sum (fun i _ => hasDerivAt_slopeFactor ha (energy_pos i) hT)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hT] with t ht
  rw [(hasDerivAt_capacityPrefix ha hC ht).deriv, prefixSum, mul_sum]

theorem hasDerivAt_CFFin (k : ℕ) (hT : 0 < T) :
    HasDerivAt (CFFin k) (T⁻¹ * prefixSum (slope (-1)) k T⁻¹) T :=
  hasDerivAt_capacityPrefix (by norm_num) (fun _ => CFFin_eq k) hT

theorem hasDerivAt_CBFin (k : ℕ) (hT : 0 < T) :
    HasDerivAt (CBFin k) (T⁻¹ * prefixSum (slope 1) k T⁻¹) T :=
  hasDerivAt_capacityPrefix le_rfl (fun _ => CBFin_eq k) hT

theorem hasDerivAt_deriv_CBFin (k : ℕ) (hT : 0 < T) :
    HasDerivAt (deriv (CBFin k)) ((T⁻¹) ^ 2 * prefixSum (bend 1) k T⁻¹) T :=
  hasDerivAt_slopePrefix le_rfl (fun _ => CBFin_eq k) hT

theorem hasDerivAt_deriv_CFFin (k : ℕ) (hT : 0 < T) :
    HasDerivAt (deriv (CFFin k)) ((T⁻¹) ^ 2 * prefixSum (bend (-1)) k T⁻¹) T :=
  hasDerivAt_slopePrefix (by norm_num) (fun _ => CFFin_eq k) hT

end PrimonConvexity
