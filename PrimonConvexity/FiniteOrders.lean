import PrimonConvexity.Bounds.FiniteOrders
import PrimonConvexity.Scaling

/-! # Finite prime products with an occupation cap -/

noncomputable section
open Set Real Filter Finset
open scoped Topology

namespace PrimonConvexity

/-- Finite analogue of the zeta quotient. -/
def ZmFin (m k : ℕ) (β : ℝ) := ZBFin k β / ZBFin k (m * β)

def CmFin (m k : ℕ) := heat (ZmFin m k)

variable {m k : ℕ} {β T : ℝ}

theorem ZmFin_product (m : ℕ) (k : ℕ) (hb : 0 < β) :
    ZmFin m k β = ∏ i ∈ range k, ∑ j ∈ range m, ((prime i : ℝ) ^ (-β)) ^ j := by
  rw [ZmFin, ZBFin, ZBFin, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have hp : (prime i : ℝ) ^ (-β) < 1 := by
    rw [← q_energy]
    exact q_lt_one (mul_pos hb (energy_pos i))
  rw [show -(m * β) = -β * m by ring, Real.rpow_mul_natCast (prime_pos i).le,
      div_inv_eq_mul, inv_mul_eq_div]
  exact ((eq_div_iff (sub_pos.mpr hp).ne').mpr (geom_sum_mul_neg _ _)).symm

private theorem finite_log_derivs (k : ℕ) (hb : 0 < β) :
    let f := fun b => log (ZBFin k b)
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (deriv f) β := by
  let U := fun b => ∑ i ∈ range k, occupation 1 (b * energy i) * energy i
  have h {b : ℝ} (hp : 0 < b) : HasDerivAt (fun y => log (ZBFin k y)) (U b) b := by
    have he : HasDerivAt (prefixSum (logMode 1) k) (U b) b :=
      HasDerivAt.fun_sum (fun i _ => hasDerivAt_logFactor le_rfl (by norm_num) (energy_pos i) hp)
    exact he.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hp] with y hy using log_ZBFin k hy)
  have d : HasDerivAt U
      (∑ i ∈ range k, variance 1 (β * energy i) * energy i ^ 2) β :=
    HasDerivAt.fun_sum (fun i _ => hasDerivAt_meanFactor le_rfl (energy_pos i) hb)
  exact ⟨(h hb).differentiableAt, (d.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hb] with b he using (h he).deriv)).differentiableAt⟩

private theorem finite_log (hm : 2 ≤ m) (k : ℕ) (hb : 0 < β) :
    log (ZmFin m k β) = log (ZBFin k β) - log (ZBFin k (m * β)) := by
  have h {b : ℝ} (he : 0 < b) : 0 < ZBFin k b := by
    unfold ZBFin
    simp_rw [← q_energy]
    exact prod_pos (fun i _ => inv_pos.mpr (sub_pos.mpr (q_lt_one (mul_pos he (energy_pos i)))))
  exact log_div (h hb).ne' (h (mul_pos (by linarith [order_ge_two hm] : 0 < (m : ℝ)) hb)).ne'

theorem finite_capacity_scaling (hm : 2 ≤ m) (k : ℕ) (ht : 0 < T) :
    CmFin m k T = CBFin k T - CBFin k (T / m) := by
  have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm]
  let f := fun b => log (ZBFin k b)
  let g := fun b => log (ZmFin m k b)
  have h {b : ℝ} (hb : 0 < b) :
      HasDerivAt g (deriv f b - deriv f (m * b) * m) b := by
    have he := (finite_log_derivs k (mul_pos hp hb)).1.hasDerivAt.comp b
      ((hasDerivAt_id' b).const_mul (m : ℝ))
    rw [mul_one] at he
    exact ((finite_log_derivs k hb).1.hasDerivAt.fun_sub he).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hb] with y hy using finite_log hm k hy)
  have hb := inv_pos.mpr ht
  have he := ((finite_log_derivs k (mul_pos hp hb)).2.hasDerivAt.comp T⁻¹
    ((hasDerivAt_id' T⁻¹).const_mul (m : ℝ))).mul_const (m : ℝ)
  have hd : HasDerivAt (deriv g)
      (deriv (deriv f) T⁻¹ - deriv (deriv f) (m * T⁻¹) * (m : ℝ) ^ 2) T⁻¹ := by
    refine (((finite_log_derivs k hb).2.hasDerivAt.fun_sub he).congr_deriv ?_).congr_of_eventuallyEq ?_
    · unfold f
      ring
    · filter_upwards [Ioi_mem_nhds hb] with b he using (h he).deriv
  change T⁻¹ ^ 2 * deriv (deriv g) T⁻¹ = T⁻¹ ^ 2 * deriv (deriv f) T⁻¹ -
    (T / m)⁻¹ ^ 2 * deriv (deriv f) (T / m)⁻¹
  rw [hd.deriv, inv_div, div_eq_mul_inv (m : ℝ) T]
  ring

theorem hasDerivAt_CmFin (hm : 2 ≤ m) (k : ℕ) (ht : 0 < T) :
    HasDerivAt (CmFin m k) (deriv (CBFin k) T - deriv (CBFin k) (T / m) / m) T := by
  have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm]
  have h := (hasDerivAt_CBFin k (div_pos ht hp)).differentiableAt.hasDerivAt.comp T
    ((hasDerivAt_id' T).div_const (m : ℝ))
  refine (((hasDerivAt_CBFin k ht).differentiableAt.hasDerivAt.fun_sub h).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [Ioi_mem_nhds ht] with t he using finite_capacity_scaling hm k he

theorem hasDerivAt_deriv_CmFin (hm : 2 ≤ m) (k : ℕ) (ht : 0 < T) :
    HasDerivAt (deriv (CmFin m k)) (T⁻¹ ^ 2 * prefixSum (gap (bend 1) m) k T⁻¹) T := by
  have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm]
  have h := ((hasDerivAt_deriv_CBFin k (div_pos ht hp)).comp T
    ((hasDerivAt_id' T).div_const (m : ℝ))).div_const (m : ℝ)
  refine (((hasDerivAt_deriv_CBFin k ht).fun_sub h).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [inv_div, div_eq_mul_inv (m : ℝ) T]
    simp only [prefixSum, gap, sum_sub_distrib, mul_assoc]
    field_simp
  · filter_upwards [Ioi_mem_nhds ht] with t he using (hasDerivAt_CmFin hm k he).deriv

/-- Both curvature and chord formulations, with a genuine counterexample
for every nonempty prefix below the cutoff. -/
structure FiniteOrderCutoff (m K : ℕ) : Prop where
  curvature : ∀ k, (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (deriv (CmFin m k)) T) ↔ K ≤ k
  strict : ∀ k, StrictConvexOn ℝ (Ioc 0 1) (CmFin m k) ↔ K ≤ k
  below : ∀ k, 1 ≤ k → k < K → ¬ ConvexOn ℝ (Ioc 0 1) (CmFin m k) ∧
    ∃ T ∈ Ioc (0 : ℝ) 1, deriv (deriv (CmFin m k)) T < 0

theorem finite_order_cutoff {K : ℕ} {bs : List Bounds.Band} (hm : 3 ≤ m)
    (hK : 61 ≤ K) (hK' : K ≤ 1250) (hc : Bounds.orderCheck m K bs = true) :
    FiniteOrderCutoff m K := by
  have hm' : 2 ≤ m := by omega
  have pos {k : ℕ} (hk : K ≤ k) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      0 < deriv (deriv (CmFin m k)) t := by
    rw [(hasDerivAt_deriv_CmFin hm' k ht.1).deriv]
    exact mul_pos (pow_pos (inv_pos.mpr ht.1) _)
      (Bounds.order_pos hm hK hc hk ((one_le_inv₀ ht.1).mpr ht.2))
  have neg (k : ℕ) (hk : 1 ≤ k) (hu : k < K) :
      ¬ ConvexOn ℝ (Ioc 0 1) (CmFin m k) ∧
        ∃ T ∈ Ioc (0 : ℝ) 1, deriv (deriv (CmFin m k)) T < 0 := by
    obtain ⟨b, hb, he⟩ := Bounds.order_neg hm hK' hc hk hu
    have hp := zero_lt_one.trans_le hb
    have ht : b⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hp, inv_le_one_of_one_le₀ hb⟩
    have hn : deriv (deriv (CmFin m k)) b⁻¹ < 0 := by
      rw [(hasDerivAt_deriv_CmFin hm' k ht.1).deriv, inv_inv]
      exact mul_neg_of_pos_of_neg (by positivity) he
    refine ⟨fun h => hn.not_ge ?_, _, ht, hn⟩
    have hmono := h.monotoneOn_deriv (fun _ h => (hasDerivAt_CmFin hm' k h.1).differentiableAt)
    rw [← (hasDerivAt_deriv_CmFin hm' k ht.1).differentiableAt.derivWithin
      (uniqueDiffOn_Ioc 0 1 _ ht)]
    exact hmono.derivWithin_nonneg
  have strict (k : ℕ) :
      (∀ T ∈ Ioc (0 : ℝ) 1, 0 < deriv (deriv (CmFin m k)) T) →
      StrictConvexOn ℝ (Ioc 0 1) (CmFin m k) :=
    strictConvexOn_of_deriv2_pos' (convex_Ioc _ _)
      (fun _ ht => (hasDerivAt_CmFin hm' k ht.1).continuousAt.continuousWithinAt)
  have necessary (k : ℕ) (h : StrictConvexOn ℝ (Ioc 0 1) (CmFin m k)) : K ≤ k := by
    by_contra! hn
    by_cases h0 : k = 0
    · subst k
      have hi := h.strictMonoOn_deriv (fun _ ht => (hasDerivAt_CmFin hm' 0 ht.1).differentiableAt)
      have he := hi (show (1 / 2 : ℝ) ∈ Set.Ioc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
        (by norm_num)
      have hp : 0 < (m : ℝ) := by linarith [order_ge_two hm']
      rw [(hasDerivAt_CmFin hm' 0 (by norm_num)).deriv, (hasDerivAt_CmFin hm' 0 zero_lt_one).deriv,
        (hasDerivAt_CBFin 0 (by norm_num)).deriv, (hasDerivAt_CBFin 0 (div_pos (by norm_num) hp)).deriv,
        (hasDerivAt_CBFin 0 zero_lt_one).deriv, (hasDerivAt_CBFin 0 (div_pos zero_lt_one hp)).deriv] at he
      simp [prefixSum] at he
    exact (neg k (by omega) hn).1 h.convexOn
  exact ⟨fun k => ⟨fun h => necessary k (strict k h), fun hk => pos hk⟩,
    fun k => ⟨necessary k, fun hk => strict k (pos hk)⟩, neg⟩

end PrimonConvexity
